"""Replay the archived prime contours and the Lean implication for the verification rectangle of zero number 47.

    python lean_check_47.py            replay the contours, then the Lean check
    python lean_check_47.py --contours replay the contours only

The Lean step compiles CountRemainder.lean, then Zero47Check.lean, inside the proof/ project.
"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
sys.path.insert(1, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '_library'))  # the shared library of 02_The_converse
import json
import os
from fractions import Fraction
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = Path(os.environ.get("PROOF_DIR", HERE.parents[4] / "proof"))


def contours():
    from flint import ctx
    from zero_in_band import contour_count
    from zero_by_counts import analytic
    from verify import EulerMaclaurin, N, ORDER

    ctx.prec = 128
    rank = json.loads((HERE / "data" / "request_zero_47.json").read_text(encoding="utf-8-sig"))["absolute_zero_number"]
    report = analytic(rank, 16384, 16, 24)
    if report != json.loads((HERE / "results" / "lean_check_47_zero.json").read_bytes()):
        raise ValueError("the prime-count replay differs from the receipt of the zero")
    band = report["last_band"]
    if (band["N_low"], band["N_high"]) != (rank - 1, rank):
        raise ValueError("the zero is not isolated")
    donor = {}
    for a, b in [(136, 140), (139, 140)]:
        count, nodes = contour_count(EulerMaclaurin(), Fraction(a), Fraction(b), 16384)
        donor[f"{a}..{b}"] = {"count": count, "nodes": nodes}
    receipt = {"precision_bits": ctx.prec, "N": N, "order": ORDER, "zero_number": rank,
               "contours": donor, "neighbour_zero_number": 48, "requested_copy": 0,
               "zero_order": 1, "copy_1": "absent"}
    if (donor["136..140"]["count"], donor["139..140"]["count"]) != (2, 1):
        raise ValueError("block and precedent do not match the Lean premises")
    if receipt != json.loads((HERE / "results" / "lean_check_47_block.json").read_bytes()):
        raise ValueError("block receipt mismatch")
    print("Replayed zero number 47 and independent contours of the block and precedent.", flush=True)


def proof():
    lean = os.environ.get("LEAN")         # set by `lake env`: the Lean of the toolchain of proof/
    if not lean:
        sys.exit("--proof runs under `lake env` from proof/: run lean_check_47.py without arguments")
    with tempfile.TemporaryDirectory() as tmp:
        env = {**os.environ, "LEAN_PATH": tmp + os.pathsep + os.environ["LEAN_PATH"]}
        subprocess.run([lean, "-o", str(Path(tmp) / "CountRemainder.olean"), "CountRemainder.lean"],
                       cwd=HERE.parents[1] / "04_Soundness" / "lean", env=env, check=True)
        subprocess.run([lean, "Zero47Check.lean"], cwd=HERE, env=env, check=True)


if __name__ == "__main__":
    if sys.argv[1:] == ["--proof"]:
        proof()
    else:
        contours()
        if sys.argv[1:] != ["--contours"]:
            subprocess.run(["lake", "env", sys.executable, "-B", str(Path(__file__).resolve()), "--proof"],
                           cwd=PROJECT, check=True)
