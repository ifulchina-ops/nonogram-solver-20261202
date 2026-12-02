# BP-guided nonogram solver

[![make.fun bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/c/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/ifulchina-ops/nonogram-solver-20261202/rank.svg)](https://make.fun/c/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/ifulchina-ops/nonogram-solver-20261202/reward.svg)](https://make.fun/c/nonogram-solver-01-run-20261202)

Entry for make.fun's [Build the best nonogram solver](https://make.fun/c/nonogram-solver-01-run-20261202) bounty. `main.ts` reads `/input/<id>/puzzle.txt` and writes `/output/<id>/solution.txt` (`#` filled, `.` empty) for 10 puzzles under one 60-second wall.

## How it solves

- **Exact line DP.** Each clue compiles to a small automaton; forward/backward passes give exact forced cells, placement counts, belief marginals, and min-cost marginals per line.
- **Belief propagation.** Sum-product messages between rows and columns (damped, clamped) produce per-cell beliefs; the best rounding seen during BP seeds local search.
- **Local search + min-conflicts/SA.** Alternating min-cost re-placement of rows and columns, then flip-based repair with exact delta costs, WalkSAT noise, tabu, and a simulated-annealing polish.
- **Freeing + exact search.** Cells the incumbent grid gets wrong (violated lines, smallest flip-delta cells, whole regions) are freed and re-solved exactly by placement-branching DFS with probing, propagation, and randomized restarts.
- **Deterministic work budget.** Effort is counted in DP work units, never the clock, so two runs write byte-identical output. Small puzzles go first; leftover budget flows to the unsolved ones across resumable phases. Every instance always gets a format-valid answer.

## Local check

```
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Practice set: 10/10 solved. On eight independently generated sets from the kit generator it solves 7–10 of 10 (mean 9), worst set ~30s of the 60s wall locally.

## License

0BSD — see [LICENSE](LICENSE).
