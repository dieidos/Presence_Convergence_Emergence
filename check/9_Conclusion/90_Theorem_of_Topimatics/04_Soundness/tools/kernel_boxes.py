"""Replay of the boxes of the binary pieces by the Lean kernel.

For each piece `X.bin` the script writes Lean files that prove, on the bytes of the piece,

    theorem accepted : VerifyBoxesBin bytes = true

(`VerifyBoxesDeriv` for a piece of the derivative, label "DZ"). By the generic theorems
`verifyBoxesBin_sound` and `verifyBoxesDeriv_sound`, an accepted piece has sound boxes (`BinSound
bytes`, `BinDerivSound bytes`): no native evaluation, the kernel alone.

The test is in slices of 16 consecutive panels of one side. Per piece: one file holds the bytes, a few
files hold one statement `VerifyChunk … = true := by decide +kernel` per slice (the memory of the
kernel stays bounded), and a last file reads the number of slices and the parameters from the bytes
and assembles `accepted`; a missing slice fails it.

    python kernel_boxes.py piece  FILE.bin [FILE.bin ...]              the given pieces
    python kernel_boxes.py sample --pieces DIR [DIR ...] [--seed S]    a random draw of panels (short check),
                                                                       among the pieces of at most 100 KiB
    python kernel_boxes.py full   --pieces DIR [DIR ...] --jobs N      every piece (long)

The bytes are written as one natural-number literal per panel (little-endian), not as a list of
bytes: `bytesOf` rebuilds the list inside Lean. The parameters of the test (precision, cut and
order of Euler–Maclaurin, number of terms) follow from the height of the cut by the rule of the Lean
test, repeated here; Lean recomputes them from the bytes.

Printed lines (read by check.py): "seed N", "all drawn panels accepted: true|false",
"failures = K".
"""
import argparse
import concurrent.futures
import hashlib
import json
import math
import os
import random
import subprocess
import sys
import time
from fractions import Fraction
from pathlib import Path

P_BITS = 96
M_ZETA = 20
D_EXP = 24
N_LOG = 110


# ---- reading a binary piece (the format of binary_piece.py / receiveBin) ---------------------------------

def read_nat(data, pos):
    shift, value = 0, 0
    while True:
        b = data[pos]
        pos += 1
        if b < 128:
            return value + (b << shift), pos
        value += (b - 128) << shift
        shift += 7


def read_int(data, pos):
    m, pos = read_nat(data, pos)
    return (m // 2 if m % 2 == 0 else -((m + 1) // 2)), pos


def read_rat(data, pos):
    z, pos = read_int(data, pos)
    d, pos = read_nat(data, pos)
    return Fraction(z, d), pos


def parse(data):
    """Header fields and the byte offsets of the panels."""
    derivative = data[:2] == b"DZ"
    pos = 2 if derivative else 0
    w, pos = read_rat(data, pos)
    a, pos = read_rat(data, pos)
    k, pos = read_nat(data, pos)
    pi_lo, pos = read_rat(data, pos)
    pi_hi, pos = read_rat(data, pos)
    top, pos = read_rat(data, pos)
    blocks, pos = read_nat(data, pos)
    count, pos = read_nat(data, pos)
    npanels, pos = read_nat(data, pos)
    offsets = [pos]
    for _ in range(npanels):
        for _ in range(12):
            _, pos = read_int(data, pos)
        offsets.append(pos)
    if pos != len(data):
        raise ValueError("bytes after the last panel")
    return {"derivative": derivative, "w": w, "a": a, "k": k, "top": top, "blocks": blocks,
            "count": count, "panels": npanels, "offsets": offsets}


# ---- the parameters of the test -------------------------------------------------------------------------

SLICE_LEN = 16      # `sliceLen` of the Lean test


def choose_params(head, K=None):
    """The parameters of a piece that carries none: the rule `defaultParams` of the Lean test, from the
    height of the cut. Lean recomputes them from the bytes; a mismatch fails the replay."""
    top = head["top"]
    T = top.numerator // top.denominator + 1
    N = T // 2 + 24
    return {"P": P_BITS, "K": 8, "N": N, "kk": 9 + T // 26, "M": M_ZETA, "d": D_EXP,
            "k0": ((T + 2) * N.bit_length()).bit_length(), "k1": 4, "rho": 1 << (P_BITS - 2),
            "nl": N_LOG, "np": 0}


# ---- the Lean file of one piece -------------------------------------------------------------------------

def literal(chunk):
    return "(%d, %d)" % (len(chunk), int.from_bytes(chunk, "little"))


def lean_source(module, name, data, head, params, panel=None, evaluate=False, slices=None, path=None):
    offs = head["offsets"]
    start = 2 if head["derivative"] else 0
    chunks = [data[:start]] if start else []
    chunks.append(data[start:offs[0]])
    chunks += [data[offs[i]:offs[i + 1]] for i in range(head["panels"])]
    pr = "⟨%d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %d⟩" % (
        params["P"], params["K"], params["N"], params["kk"], params["M"], params["d"],
        params["k0"], params["k1"], params["rho"], params["nl"], params["np"])
    lines = ["import %s" % module, "", "open Topimatic.BoxCheck", "", "namespace Piece", "",
             "set_option maxRecDepth 1000000 in",
             "/-- The bytes of `%s`, one literal per panel. -/" % name,
             "def chunks : List (Nat × Nat) := ["]
    lines.append(",\n".join("  " + literal(c) for c in chunks))
    lines += ["]", "", "def bytes : ByteArray := ByteArray.mk (bytesOf chunks).toArray", ""]
    if path is not None:
        lines += ["/-- Lean reads the file of the piece and compares it with `bytes`. -/",
                  "def sameAsFile : IO Unit := do",
                  "  let file ← IO.FS.readBinFile %s" % json.dumps(str(Path(path).resolve()).replace("\\", "/"),
                                                                  ensure_ascii=False),
                  "  if file.data.toList == bytes.data.toList then",
                  "    IO.println \"bytes of the statement = bytes of the file (%d)\"" % len(data),
                  "  else",
                  "    throw (IO.userError \"the bytes of the statement differ from the file\")", "",
                  "#eval sameAsFile", ""]
    if slices is not None:
        L, m, todo = slices
        for (side, c) in todo:
            if head["derivative"]:
                stmt = "VerifyChunkDeriv %s bytes %d %d %d %d" % (pr, L, m, side, c)
            else:
                stmt = "VerifyChunk %s 0 bytes.data.toList %d %d %d %d" % (pr, L, m, side, c)
            if evaluate:
                lines += ["#eval %s" % stmt, ""]
            else:
                lines += ["set_option maxRecDepth 1000000 in",
                          "theorem slice_%d_%d : %s = true := by decide +kernel" % (side, c, stmt), ""]
    elif panel is None:
        test = "VerifyBoxesDerivWith" if head["derivative"] else "VerifyBoxesBinWith"
        if evaluate:        # diagnosis only: the interpreter, not the kernel; proves nothing
            lines += ["#eval %s %s bytes" % (test, pr), ""]
        else:
            lines += ["set_option maxRecDepth 1000000 in",
                      "theorem accepted : %s %s bytes = true := by decide +kernel" % (test, pr), ""]
    else:
        test = "VerifyPanelDerivWith" if head["derivative"] else "VerifyPanelBinWith"
        for i in panel:
            if evaluate:
                lines += ["#eval %s %s bytes %d" % (test, pr, i), ""]
            else:
                lines += ["set_option maxRecDepth 1000000 in",
                          "theorem accepted_%d : %s %s bytes %d = true := by decide +kernel" % (i, test, pr, i),
                          ""]
    lines += ["end Piece", ""]
    return "\n".join(lines)


def lean_environment(proof, extra):
    """The environment of `lake env`, read once; `extra` is put in front of LEAN_PATH.
    The variables are printed by this same Python under `lake env`: no Unix-only program is needed."""
    show = "import json, os; print(json.dumps([os.environ.get('LEAN_PATH', ''), os.environ.get('LEAN', '')]))"
    read = subprocess.run(["lake", "env", sys.executable, "-c", show], cwd=proof, capture_output=True, text=True)
    if read.returncode != 0:
        sys.exit("`lake env` failed in %s (exit code %d):\n%s"
                 % (proof, read.returncode, (read.stderr + read.stdout).strip()))
    out, lean = json.loads(read.stdout.strip().splitlines()[-1])
    env = dict(os.environ)
    env["LEAN_PATH"] = (extra + os.pathsep + out) if extra else out
    exe = lean or "lean"
    return env, exe


def run_one(job):
    path, work, module, env, exe, proof, K, panel, evaluate, slices = job
    data = Path(path).read_bytes()
    head = parse(data)
    params = choose_params(head, K)
    name = Path(path).name
    tag = "" if panel is None else "_p" + "_".join(str(i) for i in panel)
    if slices is not None:
        tag = "_s%d_%d" % slices[2][0]
    lean_file = Path(work) / (Path(path).stem + tag + ".lean")
    lean_file.write_text(lean_source(module, name, data, head, params, panel, evaluate, slices, path), encoding="utf-8")
    t0 = time.time()
    done = subprocess.run([exe, str(lean_file)], cwd=proof, env=env, capture_output=True, text=True)
    seconds = round(time.time() - t0, 1)
    ok = done.returncode == 0 and "error" not in done.stdout and "error" not in done.stderr
    if evaluate:
        ok = ok and "false" not in done.stdout and "true" in done.stdout
    if slices is not None:
        npanels = sum(min(slices[0], head["blocks"] - c * slices[0]) for (_, c) in slices[2])
    else:
        npanels = head["panels"] if panel is None else len(panel)
    row = {"piece": name, "function": "f'" if head["derivative"] else "f", "panels": npanels,
           "drawn": panel, "N": params["N"], "m": 2 * params["kk"], "K": params["K"], "accepted": ok,
           "seconds": seconds}
    if slices is not None:
        row["slices"] = ["%d.%d" % sc for sc in slices[2]]
    if not ok:
        row["output"] = done.stdout + done.stderr          # whole: it goes to the .fail.log
    return row


def module_name(path):
    """A Lean module name for the files of a piece."""
    return "KB_" + "".join(ch if ch.isalnum() else "_" for ch in Path(path).stem)


def free_gb():
    """Free physical memory in GiB, or None when it cannot be read."""
    try:
        if os.name == "nt":
            import ctypes

            class Status(ctypes.Structure):
                _fields_ = [("length", ctypes.c_ulong), ("load", ctypes.c_ulong)] + [
                    (name, ctypes.c_ulonglong) for name in (
                        "total", "avail", "total_page", "avail_page", "total_virtual", "avail_virtual", "extended")]
            st = Status()
            st.length = ctypes.sizeof(Status)
            ctypes.windll.kernel32.GlobalMemoryStatusEx(ctypes.byref(st))
            return st.avail / 2 ** 30
        with open("/proc/meminfo") as fh:
            for line in fh:
                if line.startswith("MemAvailable"):
                    return int(line.split()[1]) / 2 ** 20
    except Exception:
        return None
    return None


MIN_FREE_GB = 0.0       # set by --min-free-gb: a Lean process starts only above this
NOT_RUN = "not run: stopped after a failure"
STOP = {"flag": False}  # set at the first failure with --stop-on-failure
START_LOCK = __import__("threading").Lock()


def run_lean(exe, env, proof, work, stem):
    """Compile work/stem.lean into work/stem.olean; returns (ok, seconds, output)."""
    if STOP["flag"]:
        return False, 0.0, NOT_RUN
    src = Path(work) / (stem + ".lean")
    with START_LOCK:                      # one start at a time, and only with enough free memory
        while MIN_FREE_GB > 0:
            free = free_gb()
            if free is None or free >= MIN_FREE_GB or STOP["flag"]:
                break
            time.sleep(15)
        t0 = time.time()
        proc = subprocess.Popen([exe, "-R", str(Path(work)), "-o", str(Path(work) / (stem + ".olean")), str(src)],
                                cwd=proof, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if MIN_FREE_GB > 0:
            time.sleep(20)                # let it load its imports before the next start is weighed
    out = proc.communicate()[0]
    return proc.returncode == 0 and "error" not in out, round(time.time() - t0, 1), out


def write_failure(work, stem, out):
    """The whole output of Lean for a failed file, written at once in work/stem.fail.log."""
    (Path(work) / (stem + ".fail.log")).write_text(out, encoding="utf-8")


def summarize(rows):
    # a piece with a failed file is a failure, even if files after the stop were not run
    failed = [bool(r.get("failed")) or (not r["accepted"] and not r.get("not_run")) for r in rows]
    failures = sum(failed)
    by_piece = {}
    for r in rows:
        by_piece.setdefault(r["piece"], []).append(r["accepted"])
    return {"pieces": len(by_piece), "panels": sum(r["panels"] for r in rows),
            "pieces_accepted": sum(all(v) for v in by_piece.values()), "failures": failures,
            "not_run": sum(bool(r.get("not_run")) and not f for r, f in zip(rows, failed))}


def write_out(out_path, rows, complete):
    """The JSON of --out: rewritten after every file (complete = false), and once more at the end."""
    if not out_path:
        return
    rows = list(rows)
    tmp = Path(str(out_path) + ".tmp")
    tmp.write_text(json.dumps({**summarize(rows), "complete": complete, "rows": [
        {k: v for k, v in r.items() if k not in ("seconds", "slowest_file", "output")} for r in rows]},
        indent=1), encoding="utf-8")
    for attempt in range(20 if complete else 5):     # a reader may hold the file open (Windows)
        try:
            os.replace(tmp, out_path)
            return
        except PermissionError:
            time.sleep(0.5)
    if complete:
        raise PermissionError("cannot write %s" % out_path)
    # a partial JSON that cannot be written now is written at the next file: the run goes on


def sliced_sources(module, path, K, L, per_file):
    """The Lean files of one piece tested in slices: its bytes, its slices, and the assembly.
    Returns (row, (stem, source) of the bytes, [(stem, source)] of the slices, (stem, source) of the assembly)."""
    data = Path(path).read_bytes()
    head = parse(data)
    params = choose_params(head, K)
    mod = module_name(path)
    pr = "⟨%d, %d, %d, %d, %d, %d, %d, %d, %d, %d, %d⟩" % (
        params["P"], params["K"], params["N"], params["kk"], params["M"], params["d"],
        params["k0"], params["k1"], params["rho"], params["nl"], params["np"])
    offs = head["offsets"]
    start = 2 if head["derivative"] else 0
    chunks = ([data[:start]] if start else []) + [data[start:offs[0]]]
    chunks += [data[offs[i]:offs[i + 1]] for i in range(head["panels"])]
    ns = "Piece." + mod
    bytes_src = "\n".join([
        "import %s" % module, "", "open Topimatic.BoxCheck", "", "namespace %s" % ns, "",
        "set_option maxRecDepth 1000000 in",
        "/-- The bytes of `%s`, one literal per panel. -/" % Path(path).name,
        "def chunks : List (Nat × Nat) := [", ",\n".join("  " + literal(c) for c in chunks), "]", "",
        "def bytes : ByteArray := ByteArray.mk (bytesOf chunks).toArray", "",
        "def pr : Params := %s" % pr, "",
        "/-- Lean reads the file of the piece and compares it with `bytes`; a difference stops the replay. -/",
        "def sameAsFile : IO Unit := do",
        "  let file ← IO.FS.readBinFile %s" % json.dumps(str(Path(path).resolve()).replace("\\", "/"), ensure_ascii=False),
        "  if file.data.toList == bytes.data.toList then",
        "    IO.println \"bytes of the statement = bytes of the file (%d)\"" % len(data),
        "  else",
        "    throw (IO.userError \"the bytes of the statement differ from the file\")", "",
        "#eval sameAsFile", "",
        "end %s" % ns, ""])
    n = head["blocks"]
    m = -(-n // L)
    deriv = head["derivative"]

    def stmt(side, c):
        if deriv:
            return "VerifyChunkDeriv pr bytes %d %d %d %s" % (L, m, side, c)
        return "VerifyChunk pr 0 bytes.data.toList %d %d %d %s" % (L, m, side, c)

    todo = [(side, c) for side in range(4) for c in range(m)]
    slice_files = []
    for i in range(0, len(todo), per_file):
        lines = ["import %s_bytes" % mod, "", "open Topimatic.BoxCheck", "", "namespace %s" % ns, ""]
        for (side, c) in todo[i:i + per_file]:
            lines += ["set_option maxRecDepth 1000000 in",
                      "theorem slice_%d_%d : %s = true := by decide +kernel" % (side, c, stmt(side, c)), ""]
        lines += ["end %s" % ns, ""]
        slice_files.append(("%s_s%d" % (mod, i // per_file), "\n".join(lines)))
    lines = ["import %s" % stem for stem, _ in slice_files]
    lines += ["", "open Topimatic.BoxCheck", "", "namespace %s" % ns, ""]
    count = "sliceCountDeriv bytes %d" % L if deriv else "sliceCount bytes.data.toList %d" % L
    lines += ["/-- The number of slices, read from the bytes. -/",
              "theorem slices : %s = %d := by decide +kernel" % (count, m), ""]
    for side in range(4):
        lines += ["theorem side_%d : ∀ c < %d, %s = true := by" % (side, m, stmt(side, "c")),
                  "  intro c hc", "  interval_cases c"]
        lines += ["  · exact slice_%d_%d" % (side, c) for c in range(m)]
        lines += [""]
    head_name = "VerifyBoxesDerivSlicedWith" if deriv else "VerifyBoxesSlicedWith"
    of = "verifyDerivSliced_of_slices" if deriv else "verifySliced_of_slices"
    lines += ["/-- Every slice of `%s` is accepted. -/" % Path(path).name,
              "theorem accepted_slices : %s pr %d bytes = true := by" % (head_name, L),
              "  refine %s slices (by norm_num) fun s hs c hc => ?_" % of,
              "  interval_cases s",
              "  · exact side_0 c hc", "  · exact side_1 c hc", "  · exact side_2 c hc", "  · exact side_3 c hc",
              ""]
    if deriv:
        lines += ["/-- The parameters of the test, read from the bytes. -/",
                  "theorem params : paramsOfDeriv bytes = some pr := by decide +kernel", "",
                  "/-- **The test of `%s` passes.** -/" % Path(path).name,
                  "theorem accepted : VerifyBoxesDeriv bytes = true := verifyBoxesDeriv_of params accepted_slices"]
    else:
        lines += ["/-- The parameters of the test, read from the bytes. -/",
                  "theorem params : paramsOf bytes.data.toList = some pr := by decide +kernel", "",
                  "/-- **The test of `%s` passes.** -/" % Path(path).name,
                  "theorem accepted : VerifyBoxesBin bytes = true := verifyBoxesBin_of params accepted_slices"]
    lines += ["", "end %s" % ns, "", "#print axioms %s.accepted" % ns, ""]
    row = {"piece": Path(path).name, "function": "f'" if deriv else "f", "panels": head["panels"],
           "N": params["N"], "m": 2 * params["kk"], "K": params["K"], "slice": L, "slices": 4 * m}
    return row, (mod + "_bytes", bytes_src), slice_files, (mod, "\n".join(lines))


def run_sliced(files, args, env, exe):
    """Three stages: the bytes of every piece, every file of slices, every assembly."""
    work = Path(args.work)
    env = dict(env)
    env["LEAN_PATH"] = str(work) + os.pathsep + env["LEAN_PATH"]
    plans = [sliced_sources(args.module, path, args.terms, args.slice, args.per_file) for path in files]
    rows = {}
    for row, b, sl, fin in plans:
        row.update({"accepted": True, "seconds": 0.0, "slowest_file": 0.0})
        rows[row["piece"]] = row
        for stem, src in [b] + sl + [fin]:
            (work / (stem + ".lean")).write_text(src, encoding="utf-8")

    def stage(items):
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            futs = {pool.submit(run_lean, exe, env, args.proof, work, stem): (piece, stem) for piece, stem in items}
            for fut in concurrent.futures.as_completed(futs):
                piece, stem = futs[fut]
                ok, seconds, out = fut.result()
                r = rows[piece]
                r["seconds"] = round(r["seconds"] + seconds, 1)
                r["slowest_file"] = max(r["slowest_file"], seconds)
                for line in out.splitlines():
                    if "depends on axioms" in line:
                        r["axioms"] = line.split("depends on axioms:", 1)[1].strip()
                    elif line.startswith("bytes of the statement"):
                        r["bytes_check"] = line.strip()
                if not ok and out == NOT_RUN:
                    r["accepted"] = False
                    r.setdefault("not_run", []).append(stem)
                    print(json.dumps({"file": stem, "ok": None, "not_run": True}), flush=True)
                else:
                    if not ok:
                        r["accepted"] = False
                        r.setdefault("failed", []).append(stem)
                        r["output"] = r.get("output", "") + "[%s]\n%s\n" % (stem, out[-2000:])
                        write_failure(work, stem, out)
                        if args.stop_on_failure:
                            STOP["flag"] = True
                    print(json.dumps({"file": stem, "ok": ok, "seconds": seconds}), flush=True)
                write_out(args.out, rows.values(), False)

    stage([(row["piece"], b[0]) for row, b, sl, fin in plans])
    slices = [(row["piece"], stem) for row, b, sl, fin in plans for stem, _ in sl]
    if args.only_first:
        slices = slices[:1]
    stage(slices)
    if args.only_first:
        for r in rows.values():
            r["partial"] = True
    else:
        stage([(row["piece"], fin[0]) for row, b, sl, fin in plans if rows[row["piece"]]["accepted"]])
    return list(rows.values())


MAX_KB = 100   # the short check draws only among pieces of at most 100 KiB (see the README of 04_Soundness)


def pieces_of(folders, max_kb=None):
    """Every distinct .bin piece under the given folders, in a fixed order; with `max_kb`, only the
    pieces of at most `max_kb` KiB. Two files with the same bytes are the same piece: the population is
    that of the distinct pieces (by SHA-256), the first path in sorted order standing for the piece."""
    found = {}
    for folder in folders:
        for p in Path(folder).rglob("*.bin"):
            found[str(p.resolve())] = str(p)
    files, seen = [], set()
    for k in sorted(found):
        digest = hashlib.sha256(Path(found[k]).read_bytes()).hexdigest()
        if digest not in seen:
            seen.add(digest)
            files.append(found[k])
    if max_kb is not None:
        files = [f for f in files if Path(f).stat().st_size <= max_kb * 1024]
    return files


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["piece", "sample", "full"])
    ap.add_argument("files", nargs="*")
    ap.add_argument("--pieces", nargs="+", default=[], help="folders of the .bin pieces")
    ap.add_argument("--proof", default=".", help="root of the Lake project of the proof")
    ap.add_argument("--lean-path", default="", help="folder of extra .olean files, put in front")
    ap.add_argument("--module", default="Chunk", help="Lean module that holds VerifyBoxesBinWith")
    ap.add_argument("--work", default="kernel_boxes_work")
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--seed", type=int, default=None)
    ap.add_argument("--draw-pieces", type=int, default=25)
    ap.add_argument("--draw-panels", type=int, default=3)
    ap.add_argument("--terms", type=int, default=None, help="unused: the parameters follow the rule of the test")
    ap.add_argument("--out", default=None)
    ap.add_argument("--slice", type=int, default=SLICE_LEN,
                    help="panels per slice: `sliceLen` of the Lean test (0: the whole piece in one statement)")
    ap.add_argument("--per-file", type=int, default=8, help="slices per Lean file")
    ap.add_argument("--only-first", action="store_true", help="timing: the first file of slices only")
    ap.add_argument("--max-kb", type=float, default=None,
                    help="only pieces of at most this many KiB (the sample uses 100 by default)")
    ap.add_argument("--min-free-gb", type=float, default=0.0,
                    help="start a Lean process only when this much memory is free (GiB)")
    ap.add_argument("--stop-on-failure", action="store_true", help="start nothing more after a failure")
    ap.add_argument("--eval", action="store_true",
                    help="diagnosis: run the test in the interpreter instead of the kernel (proves nothing)")
    args = ap.parse_args()

    global MIN_FREE_GB
    MIN_FREE_GB = args.min_free_gb
    args.work = str(Path(args.work).resolve())   # Lean runs in the proof tree: the files are given by absolute paths
    Path(args.work).mkdir(parents=True, exist_ok=True)
    env, exe = lean_environment(args.proof, args.lean_path)
    max_kb = args.max_kb if args.max_kb is not None else (MAX_KB if args.mode == "sample" else None)
    files = args.files if args.mode == "piece" else pieces_of(args.pieces, max_kb)
    if args.mode == "sample":
        print("pieces of at most %g KiB: %d" % (max_kb, len(files)), flush=True)
    jobs = []
    if args.mode == "sample":
        seed = args.seed
        if seed is None:
            seed = int(os.environ.get("CHECK_SEED", random.SystemRandom().randrange(10 ** 9)))
        print("seed %d" % seed, flush=True)
        rng = random.Random(seed)
        for path in rng.sample(files, min(args.draw_pieces, len(files))):
            n = parse(Path(path).read_bytes())["panels"]
            drawn = sorted(rng.sample(range(n), min(args.draw_panels, n)))
            jobs.append((path, args.work, args.module, env, exe, args.proof, args.terms, drawn, args.eval, None))
    elif args.slice > 0 and not args.eval:
        jobs = None
    else:
        jobs = [(path, args.work, args.module, env, exe, args.proof, args.terms, None, args.eval, None)
                for path in files]

    rows = []
    if jobs is None:
        rows = run_sliced(files, args, env, exe)
        for row in rows:
            print(json.dumps({k: v for k, v in row.items() if k != "output"}), flush=True)
            if not row["accepted"]:
                print(row.get("output", ""), flush=True)
    else:
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for row in pool.map(run_one, jobs):
                rows.append(row)
                if not row["accepted"]:
                    tag = "_".join(str(i) for i in (row.get("drawn") or []))
                    write_failure(args.work, Path(row["piece"]).stem + ("_p" + tag if tag else ""), row.get("output", ""))
                write_out(args.out, rows, False)
                print(json.dumps({k: v for k, v in row.items() if k != "output"}), flush=True)
                if not row["accepted"]:
                    print(row["output"], flush=True)
    summary = summarize(rows)
    failures = summary["failures"] + summary["not_run"]
    write_out(args.out, rows, True)
    if args.mode == "sample":
        print("all drawn panels accepted: %s" % ("true" if failures == 0 else "false"))
    print("failures = %d" % failures)
    print(json.dumps(summary))
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
