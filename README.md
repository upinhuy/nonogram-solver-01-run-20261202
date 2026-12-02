[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/upinhuy/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/upinhuy/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

# Nonogram Solver — make.fun bounty

One program (`node main.ts`, Node 22, no dependencies, no network) that
answers a set of 10 nonograms in a single run. Built for the
[make.fun "Build the best nonogram solver, 2 December 2026" bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202).

Referral: https://make.fun/r/hv9zk8y5

## How it solves

The puzzles are filtered so line solving alone cannot finish them, so the
solver searches. Three layers, cheapest first:

1. **Exact line solving.** Each row and column is solved by forward/backward
   dynamic programming over its clue placements. Lines are re-solved
   incrementally — only lines a change touches — until the whole grid
   reaches a fixed point.
2. **Full probing.** Every unknown cell is tried both ways. A value that
   contradicts is ruled out; cells both trials settle the same way are kept.
   On the practice set this collapses the 44×43 puzzle from 1,874 unknowns
   to 26 and the 49×40 puzzle from 1,851 to 25.
3. **Belief-propagation-guided search.** Depth-first search branching one
   cell at a time, likelier value first, in the order loopy belief
   propagation ranks by confidence. The beliefs are run cold (uniform
   messages, two sweeps) and refreshed every eight levels down a path,
   because warm messages go stale and overconfident within a few dozen
   decisions on these graphs. Fixing several cells at once from one belief
   run was tried and dropped: the joint fix is often inconsistent even
   when each cell alone looks near-certain, and it prunes the solution
   away. A finished grid is only accepted after every clue is verified,
   so a line completed by a branch is never trusted unchecked.

## Practice result

6 of 10 practice puzzles solved correctly in 5.5 seconds total
(i001–i006, including the two 40–50 puzzles after probing). The four
60–70 puzzles are not solved yet: their belief-guided search does not
finish within the node cap, so they fail fast instead of eating the set.

## Run it

```sh
MAKEFUN_INPUT_DIR=<dir with i001..i010/puzzle.txt> \
MAKEFUN_OUTPUT_DIR=<dir> node main.ts
```

It writes `<id>/solution.txt` per puzzle: one line per row, `#` filled,
`.` empty, newline after each line. Two runs write identical bytes.

## Judge criteria (from the brief)

- One program, one run over the whole set, ≤ 60 s for all 10 puzzles.
- Two executions write identical bytes.
- Every instance answered in the stated format; unpassed instances rank
  below all passed ones.
- Score is 1,000 × mean checker points; the entry must beat the house
  baseline (line-guess 1.0.0).
- Repository ≤ 1 MiB; size breaks exact ties (smaller first).
