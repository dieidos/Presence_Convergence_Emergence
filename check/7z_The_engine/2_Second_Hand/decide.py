"""Second Hand: receive, test, transmit.

Reads both paths, then has the engine transmit the receipt of the honest path. Your receipt is written to
../out/receipt_transmitted.json. The receipt of the deposit, receipts/honest.json,
is never touched; verify_sdk.py has it verified online with the SDK, and verify_outcomes.py recomputes its outcomes
offline.

    python decide.py          writes ../out/receipt_transmitted.json and ../out/2_second_hand.json
"""
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import engine_door as door  # noqa: E402


def main():
    run = door.run_id()
    c = door.client(f"riemann-{run['id']}")
    honest, altered = door.trails(c, run)
    t = honest.decide()
    receipt = t["receipt"]
    door.save("receipt_transmitted.json", {"receipt": receipt})
    print(door.save("2_second_hand.json", {
        "honest": door.reading(honest.read()), "altered": door.reading(altered.read()),
        "transmitted": {"signer_id": receipt.get("signer_id"), "version": receipt.get("version")}}))


if __name__ == "__main__":
    door.run(main)
