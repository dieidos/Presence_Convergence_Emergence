# Steps of `check.py`

Each `*.json` file here holds `{"steps": [ ... ]}`: one file per chapter of the article (`2_Emergence.json` to `9_Conclusion.json`, `7z_The_engine.json` included), named after the folder of `check/` its steps run in, and `lean.json` for the Lean steps, which cross every chapter. Files are read in name order and their steps in the order written. Before execution, the driver moves the selected Lake builds to the front, preserving the order within each group.

For example, the step `band_squares_rt_long_5000_k4` of `7_The_E_cycle.json`, as it is:

```json
{
  "id": "band_squares_rt_long_5000_k4",
  "what": "Same stretch, T = 5000, 360 wheels, squares of 4 (long.py 5000 360 4): certified lower bound positive",
  "group": "slow",
  "cwd": "check/7_The_E_cycle/74_Band_squares/04_Observation_7_4_b",
  "run": ["python", "long.py", "5000", "360", "4"],
  "produces": ["results/triples_rt_T5000_N360_k4.json"],
  "tol": 1e-06,
  "timeout": 43200,
  "admitted": [{"path_regex": "/blocks", "rel": null, "reason": "block decomposition returned by an SDP solver (clarabel): it is not unique and changes at the 3rd digit; the script rechecks it in balls (blocks_pd), which is the certificate"}, {"path_regex": "/(tau|certified_lower|rowsum)$", "rel": 1e-05, "reason": "tau and certified lower bound drawn from these blocks: relative gap ~1e-7"}],
  "expected": [{"label": "blocks positive definite (certified)", "from": {"json": "results/triples_rt_T5000_N360_k4.json", "path": "blocks_pd"}, "check": {"equal": true}}, {"label": "certified lower bound at q = 4", "from": {"json": "results/triples_rt_T5000_N360_k4.json", "path": "certified_lower"}, "check": {"close": [0.003205989098309593, 1e-08]}}, {"label": "certified lower bound > 0", "from": {"json": "results/triples_rt_T5000_N360_k4.json", "path": "certified_lower"}, "check": {"positive": true}}, {"label": "width S = 0.55 * 2 pi / log(T / 2 pi) at T = 5000", "from": {"json": "results/triples_rt_T5000_N360_k4.json", "path": "S"}, "check": {"close": [0.5173810992431814, 1e-12]}}]
}
```

| Field | Meaning |
|---|---|
| `id`, `what` | identifier and one-line description, in English |
| `group` | the step cost, `fast`, `moderate` or `slow`, or `lean` for a Lean step: at a level, among selected theorems, moderate steps require `convergence` or `emergence` and slow steps require `emergence`, except for steps with a `sized.run` template, which run at the requested size |
| `thesis` | the theorem whose steps the step serves, `presence`, `convergence` or `emergence`, when its folder does not say it (`check.py`, `THESES`: `7_The_E_cycle/73_Convergence` is convergence; `2_Emergence`, and the moderate and slow steps of `5_The_P_cycle/52_Certified_window` and `7_The_E_cycle/74_Band_squares`, are emergence; any other folder is presence) |
| `sized` | the step takes a size of the level: `by` (`isolation_height` or `zero_numbers`); `run` and `what`, templates in `{T}`, `{a}`, `{b}` (a step with a template runs at every level, at the level's size); `reduced`, the fields of the reduced instances whose values are published, by size (`"50"`, `"1_10"`); a step without `run` reads the size from `CHECK_ISOLATION_HEIGHT` and `CHECK_ZERO_NUMBERS` |
| `cwd` | folder the step runs in, relative to the repository root |
| `run` | `["python", script, args...]` (run with `-I -X utf8` in `cwd`), `["lean", reader, folder...]` (run as `lake env lean --run` from `proof/`; paths relative to `cwd`), or `["lean_check", file.lean, ...]` (each file compiled as `lake env lean` from `proof/`, one after the other, for a file without `main`; its output, the `#print axioms` lines, is compared with the committed log, so a non-standard axiom fails the step), or `["lake_build", library...]` (run as `lake build` from `proof/`, for a library that the default build leaves out, such as the heavy instances; `lean_build_cone`, in the short check, builds what its readers import) |
| `produces` | files the step must write, relative to `cwd`; each is compared with the committed file at the same path, and an output with no committed file fails the step unless it is listed in `not_committed` |
| `not_committed` | outputs of `produces` that are deliberately not committed (an executable, an intermediate read by later steps, a file too large to publish): each must be produced; it is then checked only by the step's exit code, its `expected` or `same_as`, and by the steps that read it |
| `tol`, `tol_abs` | relative and absolute tolerance for floats (default `1e-12`, `0`) |
| `admitted` | admitted differences: `path_regex` with `rel` (relative gap), `abs` (both values below this), or `rel: null` (any gap), and a `reason` |
| `expected` | numbers stated by the paper, read from a JSON output (`json`, `path`) or from standard output (`stdout_regex`, first group), with a check: `equal`, `prefix`, `positive`, `round_up` (the paper's number bounds the certified value from above), `close: [value, tolerance]` |
| `chain` | the file read by this step must be byte-identical to a file produced earlier |
| `same_as` | `[{"produced": file, "committed": path}]`: a file this step regenerates (relative to `cwd`) must be byte-identical to a committed file elsewhere in the repository, for example a Lean module of `proof/` |
| `expect_exit` | the exit code the step must return (default `0`); a negative control, which must be refused, sets `1` and reads `sorryAx` in its `expected` |
| `timeout`, `online`, `env`, `note` | seconds before the step is stopped; the step needs the network and the SDK (not run with `--no-sdk`); environment variables added for the step; a remark for the reader, not checked |
| `compare_stdout_with` | the standard output must equal this committed log, line by line (or these logs, one after the other) |
| `compare_stdout_json_with` | the standard output is a JSON document, compared with this committed JSON file like a produced file (tolerances, admitted differences, timing fields ignored) |

Produced `.json` files are compared value by value; produced `.jsonl` files line by line, each line as JSON.
