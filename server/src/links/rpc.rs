//! JSON-RPC over `Content-Length` framed streams, as language servers speak it.
//!
//! Only what a client needs: requests, notifications, and polite answers to the requests
//! a server sends back while it works.

use anyhow::{anyhow, bail, Context, Result};
use serde_json::{json, Value};
use std::io::{BufRead, BufReader, Read, Write};
use std::sync::mpsc::{channel, Receiver};
use std::thread;
use std::time::Duration;

/// Reads one framed message; `None` at a clean end of stream.
pub(crate) fn read_message(reader: &mut impl BufRead) -> Result<Option<Value>> {
    let mut length = None;
    loop {
        let mut line = String::new();
        if reader.read_line(&mut line)? == 0 {
            return Ok(None);
        }
        let line = line.trim_end();
        if line.is_empty() {
            break;
        }
        if let Some((name, value)) = line.split_once(':') {
            if name.eq_ignore_ascii_case("content-length") {
                length = Some(value.trim().parse::<usize>().context("bad Content-Length")?);
            }
        }
    }
    let length = length.context("a message without Content-Length")?;
    let mut body = vec![0; length];
    reader.read_exact(&mut body)?;
    Ok(Some(serde_json::from_slice(&body).context("a message that is not JSON")?))
}

pub(crate) fn write_message(writer: &mut impl Write, message: &Value) -> Result<()> {
    let body = serde_json::to_vec(message)?;
    write!(writer, "Content-Length: {}\r\n\r\n", body.len())?;
    writer.write_all(&body)?;
    writer.flush()?;
    Ok(())
}

/// A client end of a JSON-RPC connection.
pub struct RpcClient {
    writer: Box<dyn Write + Send>,
    inbox: Receiver<Result<Value, String>>,
    next_id: i64,
    timeout: Duration,
}

impl RpcClient {
    /// Starts reading `reader` in the background; every answer is waited for `timeout`.
    pub fn new(reader: impl Read + Send + 'static, writer: impl Write + Send + 'static, timeout: Duration) -> Self {
        let (sender, inbox) = channel();
        thread::spawn(move || {
            let mut reader = BufReader::new(reader);
            loop {
                match read_message(&mut reader) {
                    Ok(Some(message)) => {
                        if sender.send(Ok(message)).is_err() {
                            break;
                        }
                    }
                    Ok(None) => {
                        let _ = sender.send(Err("the server closed the connection".to_string()));
                        break;
                    }
                    Err(error) => {
                        let _ = sender.send(Err(error.to_string()));
                        break;
                    }
                }
            }
        });
        Self { writer: Box::new(writer), inbox, next_id: 1, timeout }
    }

    pub fn notify(&mut self, method: &str, params: Value) -> Result<()> {
        write_message(&mut self.writer, &json!({ "jsonrpc": "2.0", "method": method, "params": params }))
    }

    /// Sends a request and waits for its answer. Requests the server sends meanwhile are
    /// answered with an empty result, and its notifications are ignored.
    pub fn request(&mut self, method: &str, params: Value) -> Result<Value> {
        let id = self.next_id;
        self.next_id += 1;
        write_message(&mut self.writer, &json!({ "jsonrpc": "2.0", "id": id, "method": method, "params": params }))?;
        loop {
            let message = self
                .inbox
                .recv_timeout(self.timeout)
                .map_err(|_| anyhow!("no answer to `{method}` within {} seconds", self.timeout.as_secs()))?
                .map_err(|reason| anyhow!("{reason}"))?;
            match (message.get("id"), message.get("method")) {
                (Some(server_id), Some(server_method)) => {
                    let result = match server_method.as_str() {
                        // The answer to a configuration request has one entry per item.
                        Some("workspace/configuration") => {
                            let items = message["params"]["items"].as_array().map_or(0, Vec::len);
                            Value::Array(vec![Value::Null; items])
                        }
                        _ => Value::Null,
                    };
                    write_message(&mut self.writer, &json!({ "jsonrpc": "2.0", "id": server_id, "result": result }))?;
                }
                (Some(answered), None) if *answered == json!(id) => {
                    if let Some(error) = message.get("error") {
                        bail!("`{method}` failed: {}", error["message"].as_str().unwrap_or("unknown error"));
                    }
                    return Ok(message.get("result").cloned().unwrap_or(Value::Null));
                }
                _ => {}
            }
        }
    }
}
