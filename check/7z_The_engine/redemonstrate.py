"""Re-demonstrate the engine through the SDK, as any data scientist: the three Hands, then the return.

    pip install risen-learning
    python redemonstrate.py            a sign-in with Google or Microsoft, through the SDK

Runs 1_First_Hand/write.py, 2_Second_Hand/decide.py, 3_Third_Hand/read_and_deliberate.py and 4_The_return/resume.py
in turn, each in its own process (the return is read by another process than the one that wrote), on two fresh
trails of your own; each opens the door with your sign-in. Then compares what the engine answered with
expected.json (four blocks, excluding transmitted metadata; receipt files are not compared byte for byte): the zero numbers 1 to 100 of the article. The fingerprints depend only on what is
sealed: anyone who seals the same outcomes reads the same fingerprints. At another level (CHECK_ZERO_NUMBERS "a b" other
than "1 100"), the replay is not run (exit code 3).
Use --write-expected to record expected.json from an online run of zero numbers 1 to 100: it writes over the deposited file, and `sha256sum -c SHA256SUMS` then reports it as changed if the answers differ. Last, the two receipts this run was handed (Decide: the honest trail, and the altered trail taken up again)
are verified online by 2_Second_Hand/verify_sdk.py, as the receipts of the deposit are: the four gestures, "Write", "Read", "Deliberate" and "Decide" (step engine_replay of
`python ../check.py long`).

Exit code 3: the zero numbers are not 1 to 100, or no trail can be held here (no system credential store here, where the SDK keeps what opens your trails). The check records
the step as not run.
"""
import json
import os
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOT_RUN_EXIT = 3
STEPS = ["1_First_Hand/write.py", "2_Second_Hand/decide.py", "3_Third_Hand/read_and_deliberate.py", "4_The_return/resume.py"]
KEEP = {"1_first_hand.json": ("outcomes_accepted", "outcomes_altered_accepted", "honest_after_sealing",
                              "altered_after_sealing"),
        "2_second_hand.json": ("honest", "altered"),
        "3_third_hand.json": None,
        "4_return.json": None}


def observed():
    out = {}
    for name, fields in KEEP.items():
        d = json.loads((HERE / "out" / name).read_text(encoding="utf-8"))
        out[name.removesuffix(".json")] = {k: d[k] for k in fields} if fields else d
    return out


def step(*args):
    """A script in its own process; its exit code 3 (no sign-in possible here) is the run's."""
    code = subprocess.run([sys.executable, "-I", "-X", "utf8", "-B", *map(str, args)]).returncode
    if code == NOT_RUN_EXIT:
        sys.exit(NOT_RUN_EXIT)
    return code


EXPECTED = HERE / "expected.json"    # the only file published: the zero numbers 1 to 100 of the article


def article_range():
    return tuple(map(int, os.environ.get("CHECK_ZERO_NUMBERS", "1 100").split())) == (1, 100)


def main():
    if not article_range():
        print("Only expected.json is published, for the zero numbers 1 to 100 of the article: not run at this level.")
        sys.exit(NOT_RUN_EXIT)
    want_file = EXPECTED
    if not want_file.exists() and "--write-expected" not in sys.argv:
        print("expected.json is missing: not run.")
        sys.exit(NOT_RUN_EXIT)
    for s in STEPS:
        if step(HERE / s):
            sys.exit(f"{s} failed")
    got = observed()
    want = json.loads(want_file.read_text(encoding="utf-8")) if want_file.exists() else {}
    gaps = [k for k in sorted(got.keys() | want.keys()) if k not in got or k not in want or got[k] != want[k]]
    for k in sorted(got.keys() | want.keys()):
        print(f"{'ok  ' if k not in gaps else 'DIFF'} {k}")
    for name in ("receipt_transmitted.json", "receipt_rectified.json"):
        print(f"fresh receipt, {name}:", flush=True)
        if step(HERE / "2_Second_Hand" / "verify_sdk.py", HERE / "out" / name):
            gaps.append(f"fresh receipt {name}")
    if "--write-expected" in sys.argv:
        want_file.write_text(json.dumps(got, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    sys.exit(1 if gaps else 0)


if __name__ == "__main__":
    main()
