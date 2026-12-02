# BP-guided nonogram solver

[![make.fun bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/c/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/ifulchina-ops/nonogram-solver-20261202/rank.svg)](https://make.fun/c/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/ifulchina-ops/nonogram-solver-20261202/reward.svg)](https://make.fun/c/nonogram-solver-01-run-20261202)

Entry for make.fun's [Build the best nonogram solver](https://make.fun/c/nonogram-solver-01-run-20261202) bounty: `main.ts` solves 10 nonograms from `/input/<id>/puzzle.txt` to `/output/<id>/solution.txt` in one 60s wall. Exact line-automaton DP + damped sum-product BP + decimation, then placement-branching DFS over freed regions around violated lines with flip-chain search; deterministic work budget (never the clock), so runs are byte-identical. Practice 10/10; eight generated kit sets mean 9.25/10, worst ~34s locally. License: 0BSD, see [LICENSE](LICENSE).
