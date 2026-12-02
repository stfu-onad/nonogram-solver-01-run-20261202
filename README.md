# Nonogram Solver — make.fun entry

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/c/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/stfu-onad/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/c/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/stfu-onad/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/c/nonogram-solver-01-run-20261202)

A from-scratch nonogram solver in a single `main.ts` (Node 22, erasable
TypeScript, no dependencies, no network). It reads `/input/<id>/puzzle.txt`
and writes `/output/<id>/solution.txt` for all 10 instances in one run.

How it works: exact DP line solving (forward/backward placement tables with
prefix sums, O(n·k) per line) propagated to a fixed point, full single-cell
probing rounds at the root for small/medium puzzles, then DFS branching over
whole-line placements of the line with fewest unknown cells (with line
probing as a fallback when a line has too many placements). All search is
bounded by a deterministic count of line-solve calls, never the wall clock,
so two runs produce identical bytes; state is saved/restored through an
assignment trail. Per-puzzle work caps keep the whole run inside the 60 s
wall budget.

Practice score 600,000 (6/10 instances solved) vs house baseline line-guess
1.0.0 at 200,000 (2/10), measured with the kit's own scorer on the practice
set (drand round 34439915). The four 60–70-a-side instances are left
unsolved within their work caps: single-cell probing finds almost nothing
there and the search tree is too wide for the shared budget.
