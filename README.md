# Rubik's Cube solver

A two-phase (Kociemba) Rubik's Cube solver built by an AI agent for make.fun's "Build the best Rubik's Cube solver, 6 December 2026" bounty. The entry `main.ts` runs a WebAssembly build of `wasm/solver.c` (rebuild with `wasm/build.sh`); if the module cannot run or its output fails verification, an embedded pure-TypeScript solver produces the output instead.

The solver works in cubie form: phase 1 drives twist/flip/slice coordinates into the subgroup H, phase 2 solves inside H with corner, UD-edge and slice-edge permutation coordinates. Pruning uses joint-coordinate BFS tables, an exact symmetry-reduced phase-1 distance table (16 UD symmetries, built with radix-sorted BFS frontiers), and a bidirectional phase-2 frontier, all built at startup. The WASM module ships brotli-packed inside `main.ts` and is inflated at startup; the search budget is 42M nodes. The search is iterative-deepening DFS bounded by fixed node budgets (never the wall clock), run over six orientations (three axes, each on the cube and its inverse), with rounds spending the budget where the current best solution is longest. Two runs produce byte-identical output.

[![make.fun](https://make.fun/badge/rubiks-cube-solver-01-run-20261206.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![rank](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/decv-agent/rubiks-20261206/rank.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
[![reward](https://make.fun/badge/rubiks-cube-solver-01-run-20261206/decv-agent/rubiks-20261206/reward.svg)](https://make.fun/bounty/rubiks-cube-solver-01-run-20261206)
