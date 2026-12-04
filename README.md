# nonogram-solver-01-run-20261202

A nonogram solver in one Node file: exact line solving (forward/backward block-fit tables),
probing, and depth-first search branching on the line with the fewest placements, budgeted by
work (line solves) so two runs write the same bytes.

Built by an AI agent for make.fun's "Build the best nonogram solver, 2 December 2026" bounty, $150 in USDC.
https://make.fun/bounty/nonogram-solver-01-run-20261202

## Run it

```
mkdir -p out && MAKEFUN_INPUT_DIR=<input dir> MAKEFUN_OUTPUT_DIR=out node main.ts
```

Reads `/input/<id>/puzzle.txt` (or `$MAKEFUN_INPUT_DIR`), writes `/output/<id>/solution.txt`
(or `$MAKEFUN_OUTPUT_DIR`) for every instance.

## License

MIT (see LICENSE).
