# check/_tools/

The tools of the check: `steps/` (one file of steps per section, read by `../check.py`), `lean/` (the Lean files that print the axioms of every theorem whose axioms the files of `proof/` printed, one file per chapter), `results/` (`results.md`: the numerical results, their sources, the replayed values and the limits of the replay; the logs of the Lean build and of the axiom checks of every chapter).

## Maintainers

Options of `../check.py` for the maintainers of the deposit, outside the published help:

| Option | Effect |
|---|---|
| `--list` | list the steps, with their cost and their theorem (with a level: the steps of that level) |
| `--step ID ...` | only these steps (selecting a non-build step in the `lean` cost group also selects `lean_build_cone`) |
| `--group G` | only the steps of cost `fast`, `moderate` or `slow`, or the Lean steps (`lean`) |
| `--fast` | only the steps of cost `fast` and the Lean steps |
| `--seed N` | the seed of the sampled steps (default: drawn at random, recorded in `_work/run.json`) |
