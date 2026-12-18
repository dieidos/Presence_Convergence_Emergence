"""Check 1: the transmitted receipt, verified online with the Risen Learning SDK (step engine_receipt_sdk).

The receipt of receipts/honest.json is presented to the door with the gesture Decide
(`trail.decide(receipt=...)`); the service answers whether it holds and why, with
its seal and the hundred outcomes it seals, in order (zero numbers 1 to 100). Nothing is kept by the
service. Checks, in order:
  1. the receipt holds and was sealed by the engine that serves the door: the service checks the seal against the
     engine in service;
  2. the outcomes it seals for the zero numbers of the level (CHECK_ZERO_NUMBERS "a b"; all hundred in the
     article) are the outcomes recomputed here, offline, from the public pieces; for the altered trail taken up
     again, its refused outcomes (-1), then the recomputed outcomes of their rectifications;
  3. a forged copy (one outcome flipped) does not hold;
  4. a copy under another signer (its signer changed: kid up to v5, signer_id from v6) is not accepted, and
     the service says why.

This step needs the network and a sign-in with Google or Microsoft through the SDK (`Client.login()`), as for any
data scientist.

    pip install risen-learning
    python verify_sdk.py                 the receipt of the deposit, receipts/honest.json
    python verify_sdk.py <receipt.json>  another receipt, e.g. one a run of redemonstrate.py transmits
                                         (../out/receipt_transmitted.json, ../out/receipt_rectified.json), or the
                                         altered trail taken up again of the deposit (receipts/altered_rectified.json)
    prints one line per check, exit code 0 if all hold

Exit code 3: the step could not run, and says so; check.py writes it "not run", neither passed nor failed. Run
`python redemonstrate.py` once, then the check again.
"""
import copy
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import engine_door as door  # noqa: E402

NOT_RUN_EXIT = door.NOT_RUN_EXIT


def not_run(text):
    print(text)
    sys.exit(NOT_RUN_EXIT)


def verify(c, receipt):
    """The gesture Decide with a receipt: whether it holds, why, its signer, seal, outcomes."""
    from risen_learning import RisenLearningError
    try:
        answer = c.trail("riemann-verify").decide(receipt=receipt)
    except RisenLearningError as e:
        raise SystemExit(f"FAIL verify refused: {e}")
    if "refused" in answer:
        raise SystemExit(f"FAIL verify refused: {answer['refused']}")
    return answer


def main(path=None):
    path = Path(path or (sys.argv[1] if len(sys.argv) > 1 else HERE / "receipts" / "honest.json"))
    receipt = json.loads(path.read_text(encoding="utf-8"))["receipt"]
    deposited = path.name == "honest.json"
    if "rectified" not in path.name:
        door.honest_level(receipt.get("lesson"), deposited)
    c = door.client("riemann-verify")
    a = verify(c, receipt)
    if "signer_is_engine_in_service" not in a and "engine_key" in a:
        raise SystemExit("FAIL the door serves the names of an older version of the SDK; update risen-learning")
    if a.get("signer_is_engine_in_service") is None or a.get("reason") == "ENGINE_IN_SERVICE_NOT_YET_SEEN":
        not_run("The step cannot answer now: not run. Run `python redemonstrate.py` once, then run the check "
                "again.")
    checks = {}
    checks["seal holds, sealed by the engine of this service"] = a.get("verified") is True and a.get("signer_is_engine_in_service") is True
    if "rectified" in path.name:
        # the altered trail taken up again: its refused acts, then their rectifications by the recomputed outcomes
        # the deposited receipt seals zero numbers 1 to 10, whatever the level; a fresh one, the level's first min(10, n)
        ranks = list(door.DEPOSITED_ALTERED if path.name == "altered_rectified.json" else door.altered_ranks())
        refused, recomputed = door.altered_outcomes(ranks=ranks), door.outcomes(zeros=ranks)
        want = [refused[k] for k in ranks] + [recomputed[k] for k in ranks]
        sealed = a.get("outcomes") or []
        name = f"{len(ranks)} refused + {len(ranks)} rectified outcomes = recomputed"
    else:
        outcomes, zeros = door.outcomes(), door.zero_numbers()
        want = [outcomes[k] for k in sorted(outcomes)]
        sealed = door.honest_level(a.get("outcomes"), deposited)
        name = f"{len(zeros)} sealed outcomes = {len(zeros)} recomputed outcomes"
    checks[name] = len(sealed) == len(want) and all(float(x) == float(w) for x, w in zip(sealed, want))
    forged = copy.deepcopy(receipt)
    forged["lesson"][0][-1] = 0.0 if forged["lesson"][0][-1] != 0 else 1.0     # one outcome changed
    f = verify(c, forged)
    checks["forged copy refused"] = f.get("verified") is False and f.get("signer_is_engine_in_service") is True
    field = "signer_id" if receipt.get("version", 0) >= 6 else "kid"     # kid up to v5, signer_id from v6
    other = dict(receipt, **{field: "ed25519-" + "0" * 16})     # well formed, not the engine in service
    o = verify(c, other)
    checks["copy under another signer not accepted"] = o.get("verified") is False and o.get("signer_is_engine_in_service") is False
    for name, ok in checks.items():
        print(f"{'ok  ' if ok else 'FAIL'} {name}")
    print(f"reason: {a.get('reason')}; forged: {f.get('reason')}; another signer: {o.get('reason')}")
    print(f"signer_id: {a.get('signer_id')}; seal: {a.get('seal')}")
    return all(checks.values())


if __name__ == "__main__":
    sys.exit(0 if door.run(main) else 1)
