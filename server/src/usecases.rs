//! Use cases: one shortest path from the entry to every output branch that ends the run.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// A path through functions that ends at a terminal output branch.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UseCasePath {
    /// Functions from the entry to the one whose branch ends the run.
    pub functions: Vec<u32>,
    /// The terminal output branch of the last function.
    pub branch_index: usize,
}

/// One shortest path per terminal branch reachable from `entry`.
///
/// A branch is terminal when no function follows it. Linear in the graph, unlike
/// listing every path.
pub fn shortest_paths(
    branches: &BTreeMap<(u32, usize), BTreeSet<u32>>,
    entry: u32,
) -> Vec<UseCasePath> {
    let mut successors: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
    for ((function, _), next) in branches {
        successors.entry(*function).or_default().extend(next);
    }

    let mut previous: BTreeMap<u32, Option<u32>> = BTreeMap::from([(entry, None)]);
    let mut queue = VecDeque::from([entry]);
    while let Some(function) = queue.pop_front() {
        for next in successors.get(&function).into_iter().flatten() {
            if !previous.contains_key(next) {
                previous.insert(*next, Some(function));
                queue.push_back(*next);
            }
        }
    }

    branches.iter()
        .filter(|((function, _), next)| next.is_empty() && previous.contains_key(function))
        .map(|((function, branch_index), _)| {
            let mut functions = vec![*function];
            let mut current = *function;
            while let Some(Some(parent)) = previous.get(&current) {
                functions.push(*parent);
                current = *parent;
            }
            functions.reverse();
            UseCasePath { functions, branch_index: *branch_index }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn graph(edges: &[(u32, usize, &[u32])]) -> BTreeMap<(u32, usize), BTreeSet<u32>> {
        edges.iter()
            .map(|(function, branch, next)| ((*function, *branch), next.iter().copied().collect()))
            .collect()
    }

    #[test]
    fn each_terminal_branch_gets_its_shortest_path() {
        // 1 -> 2 -> 4 and 1 -> 3 -> 2; 4 ends on branch 0, 3 ends on branch 1.
        let paths = shortest_paths(&graph(&[
            (1, 0, &[2, 3]),
            (2, 0, &[4]),
            (3, 0, &[2]),
            (3, 1, &[]),
            (4, 0, &[]),
        ]), 1);
        assert_eq!(paths, [
            UseCasePath { functions: vec![3], branch_index: 1 }.with_prefix(1),
            UseCasePath { functions: vec![1, 2, 4], branch_index: 0 },
        ]);
    }

    #[test]
    fn a_loop_does_not_hang_and_a_branch_inside_it_is_not_terminal() {
        let paths = shortest_paths(&graph(&[(1, 0, &[2]), (2, 0, &[1]), (2, 1, &[])]), 1);
        assert_eq!(paths, [UseCasePath { functions: vec![1, 2], branch_index: 1 }]);
    }

    #[test]
    fn unreachable_terminals_are_left_out() {
        let paths = shortest_paths(&graph(&[(1, 0, &[]), (9, 0, &[])]), 1);
        assert_eq!(paths, [UseCasePath { functions: vec![1], branch_index: 0 }]);
    }

    impl UseCasePath {
        fn with_prefix(mut self, entry: u32) -> Self {
            self.functions.insert(0, entry);
            self
        }
    }
}
