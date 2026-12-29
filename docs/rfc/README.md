# Language proposals

Written proposals, not decisions. Each one states the problem, shows before and
after, and says what it costs. Tect's aim is to help someone think about the data
first, then the functions that process it, so every proposal is judged against
that, not against expressive power.

| # | Proposal | Short answer |
|---|----------|--------------|
| 1 | [Entry points](0001-entry-points.md) | Withdrawn: one `main` |
| 2 | [`next`](0002-next-as-disambiguator.md) | Keep it as an exception, lint the redundant ones |
| 3 | [Parallelism by data](0003-parallelism-by-data.md) | Report parallel groups, then joins, then `read` |
| 5 | [Namespaces and groups](0005-namespaces-and-groups.md) | Qualified names, nested groups |
| 6 | [Pinned scenarios](0006-pinned-scenarios.md) | Not yet; `tect cases` first |
