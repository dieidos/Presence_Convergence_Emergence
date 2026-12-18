"""Shared by the scripts of 7z_The_engine/: the outcomes, the client of the public door, the two trails.

The zero numbers are those of the level, [a, b] (check.py passes them as CHECK_ZERO_NUMBERS="a b"; by default
1 to 100, the article): one outcome per zero number, and the altered prover on the first min(10, n) of them.

The engine is reached only through the Risen Learning SDK (`pip install risen-learning`), that is through the
public door: a trail of outcomes and four gestures, `write`, `read`, `deliberate` and `decide`. A trail carries
neither a Verb nor an Idea: only outcomes. Nothing here contains or calls the engine's code.

The door is opened as any data scientist opens it: a sign-in with Google or Microsoft through the SDK
(`Client.login()`). A trail is always
your own, held on this machine. Without the system's credential store (where the SDK keeps what opens your trails), the
scripts stop with exit code 3, "not run".

Signing in opens your personal space at dieidos; what it keeps, and for how long, is listed at
https://risen-learning.com/privacy (sections 4 and 6). `risen-learning logout` erases the kept sign-in. It does not
erase your personal space: to have it erased, write to the address of section 9 of that page.
"""
import hashlib
import json
import os
from pathlib import Path

HERE = Path(__file__).resolve().parent
HUNDRED = HERE.parent / "9_Conclusion" / "90_Theorem_of_Topimatics" / "01_The_receipt_theorem" / "hundred"
# the pieces of f of the hundred receipts are pieces of the band up to 238: one copy only, found by this table
F_TABLE = HUNDRED.parent / "data" / "f_pieces_in_up_to_238.json"
BAND = HERE.parent / "9_Conclusion" / "90_Theorem_of_Topimatics" / "02_The_converse" / "02_Verified_height_238" / "up_to_238"
OUT = HERE / "out"
HONEST, ALTERED = "honest-prover", "altered-prover"
ALTERED_AT_MOST = 10
DEPOSITED_ALTERED = range(1, ALTERED_AT_MOST + 1)    # the altered prover's claims in the deposited receipt


def zero_numbers():
    """The zero numbers of the level, a to b: CHECK_ZERO_NUMBERS="a b", by default 1 to 100 (the article)."""
    a, b = map(int, os.environ.get("CHECK_ZERO_NUMBERS", "1 100").split())
    return range(a, b + 1)


def honest_level(values, deposited):
    """Check the complete sequence before selecting the requested zero numbers."""
    zeros = zero_numbers()
    if not 1 <= zeros.start < zeros.stop <= 101:
        raise SystemExit("FAIL invalid zero range")
    size = 100 if deposited else len(zeros)
    if not isinstance(values, list) or len(values) != size:
        raise SystemExit(f"FAIL expected exactly {size} honest entries before selection")
    return values[zeros.start - 1:zeros.stop - 1] if deposited else values


def altered_ranks():
    """The ranks the altered prover claims: the first min(10, n) zero numbers of the level."""
    return zero_numbers()[:ALTERED_AT_MOST]


def hundred_dir():
    """The folder of the hundred pieces: the published one, or the one given by RISEN_HUNDRED."""
    return Path(os.environ.get("RISEN_HUNDRED", HUNDRED))


def piece_file(folder, name):
    """The file of a piece named in receipts.json: in the folder, or, for a piece of f that the folder does not
    hold, the piece of the band with the same bytes, by the table."""
    path = Path(folder) / name
    if path.exists() or not name.endswith("_f.json"):
        return path
    table = json.loads(F_TABLE.read_text(encoding="utf-8"))
    return BAND / (table[name[:-len("_f.json")]] + ".json")


CONTROLS = 6    # per zero number: the state, the count and the fingerprint of the piece of f, then of f'


def _summary(folder):
    folder = Path(folder or hundred_dir())
    return folder, {r["zero_number"]: r for r in json.loads((folder / "receipts.json").read_text(encoding="utf-8"))}


def controls(folder=None, altered=False, ranks=None):
    """Zero number of the level -> the 6 controls of its two pieces, each True if it holds: for f, then f', the state
    is "accepted", the count is the one of the side (1 for f, 0 for f'), the bytes are the ones the summary fingerprints.

    `altered`: the altered prover's claims, the first min(10, n) zero numbers, whose piece of f has its last byte changed.
    `ranks`: these zero numbers instead of the level's.
    The pieces and `receipts.json` are produced by the public arithmetic (hundred_receipts.py) and read by the Lean
    readers; this function only re-reads them: nothing of the engine enters a control."""
    folder, summary = _summary(folder)
    out = {}
    for n in (ranks if ranks is not None else altered_ranks() if altered
              else [k for k in sorted(summary) if k in zero_numbers()]):
        held = []
        for side, count in (("f", 1), ("f_prime", 0)):
            piece = summary[n][side]
            data = bytearray(piece_file(folder, piece["file"]).read_bytes())
            if altered and side == "f":
                data[-1] ^= 1
            held += [piece["state"] == "accepted", piece["count"] == count,
                     hashlib.sha256(bytes(data)).hexdigest() == piece["sha256"]]
        out[n] = held
    return out


def outcome(held):
    """+1 if all the controls hold, -1 if one fails: a fingerprint that no longer matches is a "no", never silence."""
    return 1 if all(held) else -1


def confidence(held):
    """The part of the controls that hold: a ratio of two counts, no threshold set."""
    return sum(held) / len(held)


def outcomes(folder=None, zeros=None):
    """Zero number of the level (or of `zeros`) -> its outcome (+1 if both pieces are accepted and fingerprinted, else -1)."""
    return {n: outcome(h) for n, h in controls(folder, ranks=zeros).items()}


def confidences(folder=None):
    """Zero number of the level -> the part of its 6 controls that hold (1 for the honest prover)."""
    return {n: confidence(h) for n, h in controls(folder).items()}


def altered_outcomes(folder=None, ranks=None):
    """The altered prover's claims: the piece of f no longer matches its fingerprint, so each is refused (-1)."""
    return {n: outcome(h) for n, h in controls(folder, altered=True, ranks=ranks).items()}


def altered_confidences(folder=None, ranks=None):
    """The altered prover's claims: 5 of the 6 controls hold (only the fingerprint of f falls), 5/6."""
    return {n: confidence(h) for n, h in controls(folder, altered=True, ranks=ranks).items()}


NOT_RUN_EXIT = 3    # no sign-in possible here: check.py writes the step "not run", neither passed nor failed


def client(session):
    """The door, opened by the SDK as for any data scientist: the sign-in it keeps, else Google or Microsoft."""
    from risen_learning import Client
    return Client.login(session=session)


def run(main):
    """Run a script; without the system's credential store (where the SDK keeps what opens your trails), no trail can be held: exit code 3, "not run"."""
    from risen_learning import RisenLearningError
    from risen_learning.oauth import LoginError
    try:
        return main()
    except (RisenLearningError, LoginError) as e:
        if getattr(e, "code", None) == "SECURE_STORE_UNAVAILABLE":
            print(f"no trail can be held here (no system credential store here, where the SDK keeps what opens your trails): {e}")
            raise SystemExit(NOT_RUN_EXIT)
        raise


def run_id():
    """One run = one pair of trails, named once by 1_First_Hand and reused by the other Hands."""
    f = OUT / "run.json"
    return json.loads(f.read_text(encoding="utf-8"))


def trails(c, run):
    return c.trail(f"{HONEST}-{run['id']}"), c.trail(f"{ALTERED}-{run['id']}")


def reading(r):
    return {"codes": r.codes, "acts": r.acts, "fingerprint": r.fingerprint}


def save(name, obj):
    OUT.mkdir(exist_ok=True)
    (OUT / name).write_text(json.dumps(obj, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    return obj
