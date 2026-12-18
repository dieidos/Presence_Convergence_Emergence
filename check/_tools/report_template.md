# {{title}}

> **{{verdict}}**

## 1. Summary

{{summary_table}}

![Result of the check by folder, on the diagram of the 16 theorems]({{fig_map}})

## 2. Paper and deposit

{{paper_and_deposit}}

## 3. Environment and commands

{{environment_table}}

The commands of the run, from the root of the deposit:

{{commands}}

## 4. The demonstration, folder by folder

Each folder of `check/` replays one part of the diagram of the 16 theorems: the theorems and sections of the paper it covers, their Lean declarations, the numbers the paper publishes, and the steps that recompute them. The folders come in the order of the check.

{{folders}}

## 5. The chain

{{chain}}

## 6. Statistics

{{statistics}}

![Deviation over tolerance of every replayed number, by folder]({{fig_deviations}})

![Time spent in each folder of the check]({{fig_time}})

## 7. Discrepancies, not run, fingerprints

### Discrepancies

{{discrepancies}}

### Not run

{{not_run}}

### Fingerprints

{{fingerprints}}

---

*Written by `check.py` at the end of the run. Figures in `check/_work/report/`; raw results in `check/_work/summary.json` and `check/_work/run.json`.*
