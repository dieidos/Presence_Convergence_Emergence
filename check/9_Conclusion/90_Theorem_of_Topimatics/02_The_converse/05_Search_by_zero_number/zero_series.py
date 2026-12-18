"""Run the public zero-number prover cold, with no act, and record state, attempts and time.

    python zero_series.py FOLDER MODE ZERO_NUMBER [ZERO_NUMBER ...]

MODE is one of parent, methods, blessing, two-lenses (see search_from_zero.py).
One JSON file per run is written to FOLDER, and a summary line is printed.
"""
import json
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent


def trials(result):
    for key in ("attempts", "lenses", "tries", "visits"):
        value = result.get(key)
        if isinstance(value, list):
            return len(value)
        if isinstance(value, int):
            return value
    return None


def main():
    out, mode, *ranks = sys.argv[1:]
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    for rank in ranks:
        start = time.perf_counter()
        done = subprocess.run([sys.executable, "-B", str(HERE / "search_from_zero.py"), mode, rank],
                              capture_output=True, text=True)
        seconds = round(time.perf_counter() - start, 2)
        line = {"mode": mode, "zero_number": int(rank), "seconds": seconds}
        if done.returncode:
            line.update(state="error", reason=done.stderr.strip().splitlines()[-1][:200])
        else:
            result = json.loads(done.stdout)
            (out / f"{mode}_{rank}.json").write_text(json.dumps(result, ensure_ascii=False), encoding="utf-8")
            parent = result.get("parent", {}).get("last_band", {})
            line.update(state=result.get("state"), attempts=trials(result), band=parent.get("band"),
                        N_low=parent.get("N_low"), N_high=parent.get("N_high"))
        print(json.dumps(line, ensure_ascii=False), flush=True)


if __name__ == "__main__":
    main()
