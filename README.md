# Bitmask propagation nonogram solver

[![make.fun bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/ifulchina-ops/nonogram-solver-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/ifulchina-ops/nonogram-solver-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

An entry for make.fun's [Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202) bounty ($150 in USDC, program/v1, Node 22).

## What it does

`main.ts` reads every instance under `/input/<id>/puzzle.txt` (width and height, then the row clues top to bottom and the column clues left to right) and writes `/output/<id>/solution.txt`: one line per row, `#` for a filled cell and `.` for an empty one. The set holds 10 puzzles of mixed sizes (15–25 up to 60–70 a side) under one shared 60-second wall.

## How it solves

- **Exact line solving.** Each clue is solved with a forward/backward block DP over the line: the tables say which blocks fit in every prefix and suffix given the cells already set, so the solver derives every cell that all placements of the clue agree on — or proves no placement fits.
- **Propagation.** Line results flow through a queue of dirty lines until a fixed point: a cell settled by its row re-queues its column, and so on.
- **Probing.** When propagation stalls, unknown cells (most constrained lines first) are tried both ways. A value whose trial contradicts is ruled out; deductions both trials agree on are kept. Probing repeats while it keeps moving the grid, and its deduction counts pick the branching cell and value order.
- **Placement branching.** When a line has only a handful of placements left, the search branches on whole placements of that line, ordered by agreement with the crossing lines' placement counts (from a capped counting variant of the same DP).
- **Restarts.** A search that passes its node limit restarts with different deterministic tie-breaking from a PRNG seeded by the puzzle itself, escaping the heavy-tailed thrashing of a single fixed order.
- **Deterministic budgeting.** Work is counted in line solves, never by the clock, so two runs on the same set produce byte-identical output. Small puzzles are solved first with a modest budget; leftover budget is redistributed to the puzzles still unsolved. Every instance always gets a format-valid answer file, even when its budget runs out.

Pure TypeScript (erasable syntax only), no dependencies, no network, no randomness beyond the puzzle-seeded PRNG.

## Local check

```
mkdir -p out
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

On the kit's practice set the solver answers all 10 instances in the stated format and solves 6 of them outright — every 15–30-side and 40–50-side puzzle — in about 18 seconds of the 60-second wall (two runs byte-identical). The four 60–70-side puzzles are the hard core: at roughly 51% fill density, line solving alone settles only about 5% of their cells, so the probing, placement branching, and restarts spend the leftover budget there and return the best partial grid found when it runs out. For comparison, the house baseline (line solving plus 100 shallow guesses) solves 2 of the 10 practice puzzles.

## License

0BSD — see [LICENSE](LICENSE).
