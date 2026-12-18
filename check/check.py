"""Replays the public computations of the paper: every step of the level runs, and each discrepancy is reported.

    python check.py short            presence: isolated up to height 50, zero numbers 1 to 10 (reduced instance)
    python check.py medium           presence and convergence: up to 120, zero numbers 1 to 38 (reduced instance)
    python check.py long             presence, convergence and emergence: the article (238, 1 to 100)
    python check.py my_level.json    six settings of your own, as in check/levels/demo.json
    python check.py short --no-sdk   without the SDK (also medium, long): the steps through the
                                     engine's door are not run (the receipt's outcomes are still recomputed)

A level is a JSON file of six settings (check/levels/short.json, medium.json, long.json, demo.json):
  isolation_height   the height up to which the band of pieces isolates the zeros (238 in the article);
  zero_numbers       [a, b]: the zero numbers whose receipts are made, read by Lean and sealed by the engine
                     (1 to 100 in the article); every one of them lies below isolation_height;
  presence, convergence, emergence   the steps of Theorem A, of T (ii) (7_The_E_cycle/73_Convergence), and of
                     T (i), Lemma H and Theorem W with the costly certificates of 5.2 and 7.4; presence also runs the
                     steps that serve every theorem;
  lean_from_scratch  true: the Lean build starts again without its cache (proof/.lake/build).
Each step has a cost, fast, moderate or slow: a moderate step runs when convergence or emergence is true, a
slow step when emergence is true. A step that takes isolation_height or zero_numbers runs at every level, at
the level's size. A size other than the article's is a reduced instance: it is compared with the value
published for that size (short and medium), never with the article's; a size with no published value is run
and checked by its own script and by Lean, and reported as beyond the published instances.

Run from check/, after `pip install -r requirements.txt`. check.py sets its own output to UTF-8, and runs every
step with `python -I -X utf8`.

The steps are declared in check/_tools/steps/*.json (format: check/_tools/steps/README.md), read in file-name order.
Nothing is written outside check/_work/, except the Lean build in proof/.lake/. The whole check/ folder is
first copied to check/_work/, and every
step runs in that copy, so each output it produces is compared with the committed file at the same
path. A step is judged on three things:
  1. each produced file equals the committed one: same SHA-256, or, for JSON, the same values
     (integers, booleans and strings exact, floats to the step's tolerance, Arb balls by overlap of their
     exact decimal end points, timing fields ignored); an output declared in "not_committed" has no committed
     file and must only be produced; any other output without a committed file fails the step;
  2. the numbers the paper states are read back from the output ("expected");
  3. for chains, a file read by the step is byte-identical to the file another step produced ("chain").
The check builds proof/ itself, before every other step (after `lake exe cache get`, run once by hand):
every level builds the cone of the head statements (380 modules); emergence adds the 55 other modules, the
Gram instances of 7.4, so that the long check builds all of proof/. Lean steps then run from proof/ with
`lake env lean --run`.
A summary is written to check/_work/summary.json, and the conditions of the run to check/_work/run.json
(machine, versions, seed, level, durations per step cost). The seed reaches every step as the variable
CHECK_SEED; the level's size as CHECK_ISOLATION_HEIGHT and CHECK_ZERO_NUMBERS ("a b").
The report of the run is written last, by check/_tools/report.py: check/_work/report.md (with its figures in
check/_work/report/) and check/_work/junit.xml; a run whose report cannot be written fails."""
import argparse
import hashlib
import json
import math
import os
import platform
import random
import re
import shutil
import subprocess
import sys
import time
from pathlib import Path

CHECK = Path(__file__).resolve().parent
REPO = CHECK.parent
PROOF = REPO / 'proof'
WORK = CHECK / '_work'
STEPS = CHECK / '_tools' / 'steps'
IGNORED_KEYS = {'seconds', 'secs', 'elapsed', 'elapsed_seconds', 'time', 'duration', 'date', 'timestamp',
                'script_sha256', 'cost', 'seconds_total', 'seconds_explore'}
BALL = re.compile(r'^\[?\s*([-+0-9.eE]+)\s*\+/-\s*([-+0-9.eE]+)\s*\]?$')
BALL0 = re.compile(r'^\[\s*\+/-\s*([-+0-9.eE]+)\s*\]$')
GROUPS = ('fast', 'moderate', 'slow', 'lean')   # step costs (lean: the Lean steps, after the build of the cone)
LEVELS = CHECK / 'levels'
LEVEL_KEYS = {'isolation_height': int, 'zero_numbers': list, 'presence': bool, 'convergence': bool,
              'emergence': bool, 'lean_from_scratch': bool}
ARTICLE = {'isolation_height': 238, 'zero_numbers': [1, 100]}
COVERAGE = CHECK / '9_Conclusion' / '90_Theorem_of_Topimatics' / '02_The_converse' / '03_Practised_coverage' / 'practised_coverage'
# the theorem whose steps a folder holds; any other folder serves every theorem and runs with presence
THESES = (('check/7_The_E_cycle/73_Convergence', 'convergence', ('fast', 'moderate', 'slow', 'lean')),
          ('check/2_Emergence', 'emergence', ('fast', 'moderate', 'slow', 'lean')),
          ('check/5_The_P_cycle/52_Certified_window', 'emergence', ('moderate', 'slow')),   # the costly certificates of 5.2
          ('check/7_The_E_cycle/74_Band_squares', 'emergence', ('moderate', 'slow')))       # and of 7.4
PINNED = {'python-flint': '0.9.0', 'numpy': '2.5.1', 'mpmath': '1.4.1', 'scipy': '1.18.1', 'cvxpy': '1.9.3',
          'clarabel': '0.11.1'}   # the versions of README.md, at the root of the deposit (risen-learning: steps engine_receipt_sdk and engine_replay only)


NOT_RUN = "not run (--no-sdk: the SDK step is not run)"
NOT_SIGNED_IN = "not run (no one at a terminal here: the SDK's sign-in, Google or Microsoft, needs you there)"
NOT_RUN_EXIT = 3    # an online step that could not run (no sign-in possible here, or the door could not authenticate the engine's seal)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def ball(s):
    if not isinstance(s, str):
        return None
    m = BALL.match(s.strip())
    if m:
        c, r = float(m.group(1)), float(m.group(2))
        return c - r, c + r
    m = BALL0.match(s.strip())
    if m:
        r = float(m.group(1))
        return -r, r
    return None


DECIMAL = re.compile(r'^([-+]?)(\d*)(?:\.(\d*))?(?:[eE]([-+]?\d+))?$')


def decimal_exact(s):
    """A decimal string as an exact pair (m, e), value m * 10**e: no rounding, any exponent."""
    d = DECIMAL.match(s)
    if not d or not (d.group(2) or d.group(3)):
        raise ValueError(f'not a decimal number: {s!r}')
    frac = d.group(3) or ''
    m = int((d.group(2) or '0') + frac)
    return (-m if d.group(1) == '-' else m), int(d.group(4) or 0) - len(frac)


def sign_of_sum(terms):
    """Exact sign of a sum of a few terms m * 10**e, even when the exponents are far apart: a term that cannot reach
    the partial sum is not expanded (a few terms below 10**t sum below 10**(t+1))."""
    top = lambda m, e: e + len(str(abs(m)))      # 10**(top-1) <= |m * 10**e| < 10**top
    am, ae = 0, 0
    for m, e in sorted((t for t in terms if t[0]), key=lambda t: top(*t), reverse=True):
        if am and top(m, e) + 1 <= top(am, ae) - 1:
            break
        if not am:
            am, ae = m, e
        else:
            k = min(ae, e)
            am, ae = am * 10 ** (ae - k) + m * 10 ** (e - k), k
    return (am > 0) - (am < 0)


def ball_exact(s):
    """Centre and radius of a ball as exact decimals (decimal_exact), or None."""
    if not isinstance(s, str):
        return None
    m = BALL.match(s.strip())
    if m:
        return decimal_exact(m.group(1)), decimal_exact(m.group(2))
    m = BALL0.match(s.strip())
    if m:
        return (0, 0), decimal_exact(m.group(1))
    return None


def overlap(ba, bb):
    """Exact test: the balls (c1 +/- r1) and (c2 +/- r2) meet, that is |c1 - c2| <= r1 + r2."""
    (c1, r1), (c2, r2) = ba, bb
    neg = lambda t: (-t[0], t[1])
    return (sign_of_sum([c1, neg(c2), neg(r1), neg(r2)]) <= 0
            and sign_of_sum([c2, neg(c1), neg(r1), neg(r2)]) <= 0)


def midpoint(v):
    if isinstance(v, (int, float)) and not isinstance(v, bool):
        return float(v)
    b = ball(v)
    return (b[0] + b[1]) / 2 if b else None


def compare(a, b, path='', tol=1e-12, tol_abs=0.0, out=None):
    """Recursive comparison of two JSON values; returns the list of (path, replayed, committed)."""
    out = [] if out is None else out
    if isinstance(a, dict) and isinstance(b, dict):
        for k in sorted(set(a) | set(b)):
            if k in IGNORED_KEYS or k.startswith(('duration', 'seconds')) or k.endswith(('_duration', '_seconds')):
                continue
            if k not in a or k not in b:
                out.append((f'{path}/{k}', 'absent' if k not in a else 'present', 'absent' if k not in b else 'present'))
            else:
                compare(a[k], b[k], f'{path}/{k}', tol, tol_abs, out)
    elif isinstance(a, list) and isinstance(b, list):
        if len(a) != len(b):
            out.append((path, f'{len(a)} items', f'{len(b)} items'))
        for i, (x, y) in enumerate(zip(a, b)):
            compare(x, y, f'{path}[{i}]', tol, tol_abs, out)
    elif isinstance(a, bool) or isinstance(b, bool) or a is None or b is None:
        if type(a) is not type(b) or a != b:     # JSON tells true from 1
            out.append((path, a, b))
    elif isinstance(a, int) and isinstance(b, int):
        if a != b:
            out.append((path, a, b))
    elif isinstance(a, (int, float)) and isinstance(b, (int, float)):
        if not (a == b or (math.isfinite(a) and math.isfinite(b)
                           and abs(a - b) <= max(tol * max(abs(a), abs(b), 1e-300), tol_abs))):
            out.append((path, a, b))
    elif isinstance(a, str) and isinstance(b, str):
        if a != b:
            ba, bb = ball_exact(a), ball_exact(b)
            if not (ba and bb and overlap(ba, bb)):
                out.append((path, a[:120], b[:120]))
    elif a != b:
        out.append((path, repr(a)[:120], repr(b)[:120]))
    return out


def admitted_by(r, x, y):
    if 'abs' in r:
        try:
            return abs(float(x)) <= r['abs'] and abs(float(y)) <= r['abs']
        except (TypeError, ValueError):
            return False
    if r.get('rel') is None:
        return True
    mx, my = midpoint(x), midpoint(y)
    return mx is not None and my is not None and abs(mx - my) / max(abs(mx), abs(my), 1e-300) <= r['rel']


def admitted(rules, path, x, y):
    # a gap is admitted if any rule whose path_regex matches admits it
    return any(re.search(r['path_regex'], path) and admitted_by(r, x, y) for r in rules)


def get(d, path):
    for k in path.split('/'):
        if k:
            d = d[int(k)] if isinstance(d, list) else d[k]
    return d


def read_value(src, stdout, cwd):
    if 'json' in src:
        return get(json.loads((cwd / src['json']).read_text(encoding='utf-8')), src.get('path', ''))
    m = re.search(src['stdout_regex'], stdout, re.M)
    if not m:
        raise KeyError(f"pattern not found: {src['stdout_regex']}")
    return m.group(1)


def judge(value, check):
    if 'equal' in check:
        return str(value) == str(check['equal'])
    if 'prefix' in check:
        return str(value).startswith(check['prefix'])
    if 'positive' in check:
        b = ball_exact(value)
        return sign_of_sum([b[0], (-b[1][0], b[1][1])]) > 0 if b else float(value) > 0
    if 'round_up' in check:                       # the paper's number bounds the certified value from above
        b, (m, e) = ball_exact(value), decimal_exact(str(check['round_up']))
        return sign_of_sum([*b, (-m, e)]) <= 0 if b else float(value) <= float(check['round_up'])
    if 'close' in check:
        v, t = check['close']
        return abs(float(midpoint(value) if midpoint(value) is not None else value) - float(v)) <= float(t)
    raise ValueError(f'unknown check {check}')


def load_steps():
    steps = []
    for f in sorted(STEPS.glob('*.json')):
        for s in json.loads(f.read_text(encoding='utf-8'))['steps']:
            s['_file'] = f.name
            steps.append(s)
    ids = [s['id'] for s in steps]
    dup = {i for i in ids if ids.count(i) > 1}
    if dup:
        sys.exit(f'duplicate step ids: {sorted(dup)}')
    return steps


def load_level(arg):
    """short, medium, long (check/levels/<name>.json) or the path of a JSON file of the same six settings."""
    path = LEVELS / f'{arg}.json' if arg in ('short', 'medium', 'long') else Path(arg)
    if not path.exists():
        sys.exit(f'refused: no level {arg!r} (short, medium, long, or the path of a JSON file such as levels/demo.json)')
    try:
        level = json.loads(path.read_text(encoding='utf-8'))
    except json.JSONDecodeError as e:
        sys.exit(f'refused: {path} is not JSON ({e})')
    if not isinstance(level, dict) or set(level) != set(LEVEL_KEYS):
        missing = [k for k in LEVEL_KEYS if not isinstance(level, dict) or k not in level]
        extra = sorted(set(level) - set(LEVEL_KEYS)) if isinstance(level, dict) else []
        sys.exit(f'refused: {path} must hold the six settings {", ".join(LEVEL_KEYS)} and they only'
                 + (f'; missing: {", ".join(missing)}' if missing else '') + (f'; not a setting: {", ".join(extra)}' if extra else ''))
    for k, t in LEVEL_KEYS.items():
        if type(level[k]) is not t:
            sys.exit(f'refused: {k} must be {"an integer" if t is int else "true or false" if t is bool else "[a, b]"}, not {level[k]!r}')
    T, z = level['isolation_height'], level['zero_numbers']
    if not (len(z) == 2 and all(type(n) is int for n in z) and 1 <= z[0] <= z[1] <= 100):
        sys.exit(f'refused: zero_numbers must be [a, b] with 1 <= a <= b <= 100 (the hundred receipts), not {z!r}')
    tops = {json.loads(l)['top'] for l in (COVERAGE / 'contours.jsonl').read_text(encoding='utf-8').splitlines() if l.strip()}
    if not (14 < T <= 238 and str(T) in tops):
        sys.exit(f'refused: isolation_height {T}: it must end a cell of the practised coverage, that is an even integer '
                 f'from 16 to 238 (the coverage goes up to 238)')
    top_b = next(r['slice'][1] for r in json.loads((COVERAGE / 'zero_numbers.json').read_text(encoding='utf-8'))
                 if r['zero_number'] == z[1])
    if eval_fraction(top_b) > T:
        sys.exit(f'refused: zero number {z[1]} is not below isolation_height {T}: its cell of the practised coverage '
                 f'ends at {top_b}; every zero number received must lie in the isolated band (raise isolation_height '
                 f'or lower b)')
    if not level['presence']:
        sys.exit('refused: presence must be true (it runs the steps that serve every theorem)')
    return path, level


def eval_fraction(s):
    from fractions import Fraction
    return Fraction(s)


def thesis(step):
    if 'thesis' in step:
        return step['thesis']
    for folder, name, costs in THESES:
        if step['cwd'].startswith(folder) and step.get('group', 'fast') in costs:
            return name
    return 'presence'


def in_level(step, level):
    """A step runs if its theorem is chosen and its cost is allowed; a step with a size template runs at every level."""
    if not level[thesis(step)]:
        return False
    if 'run' in step.get('sized', {}):
        return True
    cost = step.get('group', 'fast')
    return (cost in ('fast', 'lean') or (cost == 'moderate' and (level['convergence'] or level['emergence']))
            or (cost == 'slow' and level['emergence']))


def at_size(step, level):
    """The step at the level's size: itself at the article's size; else its template, with the overrides published
    for that size (a reduced instance), or with no committed file to compare with (beyond the published instances)."""
    sized = step.get('sized')
    if not sized:
        return step
    by = sized['by']
    if level[by] == ARTICLE[by]:
        return dict(step, instance='article')
    T, (a, b) = level['isolation_height'], level['zero_numbers']
    key = str(T) if by == 'isolation_height' else f'{a}_{b}'
    fill = lambda v: v.format(T=T, a=a, b=b) if isinstance(v, str) else v
    out = {k: v for k, v in step.items() if k != 'sized'}
    if 'run' in sized:
        out['run'] = [fill(x) for x in sized['run']]
        out['what'] = fill(sized['what'])
    if key in sized.get('reduced', {}):
        out.update(sized['reduced'][key], instance='reduced')
    elif 'run' not in sized:                     # it reads the size itself and compares with what is deposited
        out['instance'] = 'reduced'
    else:
        if 'run' in sized:
            for k in ('produces', 'same_as', 'expected', 'compare_stdout_with', 'compare_stdout_json_with', 'chain'):
                out.pop(k, None)
        out['instance'] = 'beyond'
    out['size'] = {by: level[by]}
    return out


def prepare_work():
    if WORK.exists():
        shutil.rmtree(WORK)
    shutil.copytree(CHECK, WORK, ignore=shutil.ignore_patterns('_work', '__pycache__'))


def command(step, cwd):
    run = step['run']
    if run[0] == 'python':
        return [sys.executable, '-I', '-X', 'utf8', *run[1:]], cwd
    if run[0] == 'lean':
        args = [str((cwd / a).resolve()) if (cwd / a).exists() else a for a in run[1:]]
        return ['lake', 'env', 'lean', '--run', *args], PROOF
    if run[0] == 'lean_check':                   # compile a file without `main`; its output is its #print axioms
        args = [str((cwd / a).resolve()) if (cwd / a).exists() else a for a in run[1:]]
        return ['lake', 'env', 'lean', *args], PROOF
    if run[0] == 'lake_build':                   # build a Lake library that `lake build` leaves out (heavy instances)
        return ['lake', 'build', *run[1:]], PROOF
    raise ValueError(f"step {step['id']}: unknown runner {run[0]}")


def run_shown(cmd, where, env, timeout):
    """Run a step through the engine's door: its lines are printed as they come (the sign-in asks you to type a code
    on the dieidos page) and kept for the expected values."""
    import threading
    p = subprocess.Popen(cmd, cwd=where, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         encoding='utf-8', errors='replace')
    lines = []

    def read():
        for line in p.stdout:
            lines.append(line)
            print('    | ' + line, end='', flush=True)
    t = threading.Thread(target=read, daemon=True)
    t.start()
    try:
        code = p.wait(timeout=timeout)
    except subprocess.TimeoutExpired:
        p.kill()
        raise
    t.join()
    return ''.join(lines), code


def run_step(step):
    res = {'id': step['id'], 'what': step['what'], 'group': step.get('group', 'fast'), 'problems': []}
    res.update({k: step[k] for k in ('instance', 'size', 'X') if k in step})
    cwd = WORK / Path(step['cwd']).relative_to('check') if step['cwd'].startswith('check') else WORK / step['cwd']
    for p in step.get('produces', []):
        (cwd / p).unlink(missing_ok=True)
    # a lean_check of several files compiles them one after the other; their outputs follow each other
    parts = [dict(step, run=['lean_check', f]) for f in step['run'][1:]] if step['run'][0] == 'lean_check' else [step]
    env = dict(os.environ, PYTHONIOENCODING='utf-8', **step.get('env', {}))
    t0 = time.time()
    stdout, code = '', 0
    try:
        for part in parts:
            cmd, where = command(part, cwd)
            if step.get('online'):   # the SDK's sign-in (Google or Microsoft) speaks to you: its lines are shown as they come
                out, c = run_shown(cmd, where, env, step.get('timeout', 3600))
            else:
                r = subprocess.run(cmd, cwd=where, env=env, capture_output=True, text=True, encoding='utf-8',
                                   errors='replace', timeout=step.get('timeout', 3600))
                out, c = r.stdout + r.stderr, r.returncode
            stdout, code = stdout + out, code or c
    except subprocess.TimeoutExpired:
        stdout, code = 'timeout', -1
    res['seconds'] = round(time.time() - t0, 1)
    (WORK / 'logs').mkdir(exist_ok=True)
    (WORK / 'logs' / f"{step['id']}.txt").write_text(stdout, encoding='utf-8')
    if step.get('online') and code == NOT_RUN_EXIT:   # neither passed nor failed: the step says why
        lines = [l.strip() for l in stdout.splitlines() if l.strip()]
        res.update(ok=None, not_run='not run: ' + (lines[-1] if lines else 'the online step could not run'))
        return res
    if code != step.get('expect_exit', 0):        # a negative control must fail: expect_exit 1
        res['problems'].append(f"exit code {code}, expected {step.get('expect_exit', 0)}")
    committed_root = CHECK / Path(step['cwd']).relative_to('check') if step['cwd'].startswith('check') else REPO / step['cwd']
    for p in step.get('produces', []):
        new, old = cwd / p, committed_root / p
        if not new.exists():
            res['problems'].append(f'{p}: not produced')
            continue
        if not old.exists():
            if p not in step.get('not_committed', []):
                res['problems'].append(f'{p}: no committed file to compare with')
            continue
        if sha(new) == sha(old):
            continue
        if p.endswith(('.json', '.jsonl')):
            try:
                if p.endswith('.jsonl'):
                    load = lambda f: [json.loads(l) for l in f.read_text(encoding='utf-8').splitlines() if l.strip()]
                else:
                    load = lambda f: json.loads(f.read_text(encoding='utf-8'))
                gaps = compare(load(new), load(old), tol=step.get('tol', 1e-12), tol_abs=step.get('tol_abs', 0.0))
            except json.JSONDecodeError as e:
                gaps = [('', 'invalid JSON', str(e))]
            gaps = [g for g in gaps if not admitted(step.get('admitted', []), *g)]
            res['problems'] += [f'{p}{g[0]}: replayed {g[1]!r}, committed {g[2]!r}' for g in gaps[:20]]
        else:
            res['problems'].append(f'{p}: bytes differ from the committed file')
    if 'compare_stdout_with' in step:            # one log, or several that follow each other
        logs = step['compare_stdout_with'] if isinstance(step['compare_stdout_with'], list) else [step['compare_stdout_with']]
        missing = [l for l in logs if not (REPO / l).exists()]
        if missing:
            res['problems'].append(f"no committed log to compare with: {', '.join(missing)}")
        else:
            want = [l.rstrip() for ref in logs for l in (REPO / ref).read_text(encoding='utf-8').splitlines() if l.strip()]
            got = [l.rstrip() for l in stdout.splitlines() if l.strip()]
            if want != got:
                res['problems'].append(f"stdout differs from {', '.join(logs)}")
    if 'compare_stdout_json_with' in step:
        ref, _, key = step['compare_stdout_json_with'].partition('#')   # file#field: the value of one field of the file
        try:
            got = json.loads(stdout[stdout.index('{'):stdout.rindex('}') + 1]) if '{' in stdout else json.loads(stdout)
            want = json.loads((REPO / ref).read_text(encoding='utf-8'))
            gaps = compare(got, (want[int(key)] if isinstance(want, list) else want[key]) if key else want,
                           tol=step.get('tol', 1e-12), tol_abs=step.get('tol_abs', 0.0))
            gaps = [g for g in gaps if not admitted(step.get('admitted', []), *g)]
            res['problems'] += [f'stdout{g[0]}: replayed {g[1]!r}, committed {g[2]!r}' for g in gaps[:20]]
        except (ValueError, json.JSONDecodeError) as e:
            res['problems'].append(f"stdout is not the JSON of {step['compare_stdout_json_with']}: {e}")
    for e in step.get('expected', []):
        try:
            v = read_value(e['from'], stdout, cwd)
            held = judge(v, e['check'])
            res.setdefault('values', []).append({'label': e['label'], 'value': str(v), 'check': e['check'], 'ok': held})
            if not held:
                res['problems'].append(f"expected {e['label']}: got {v!r}, check {e['check']}")
        except Exception as ex:
            res['problems'].append(f"expected {e['label']}: {ex}")
    for c in step.get('same_as', []):             # a regenerated file equals a committed file elsewhere (e.g. in proof/)
        new, old = cwd / c['produced'], REPO / c['committed']
        if not (new.exists() and old.exists() and sha(new) == sha(old)):
            res['problems'].append(f"{c['produced']}: not byte-identical to {c['committed']}")
    for c in step.get('chain', []):
        a, b = WORK / Path(c['reads']).relative_to('check'), WORK / Path(c['same_as']).relative_to('check')
        if not (a.exists() and b.exists() and sha(a) == sha(b)):
            res['problems'].append(f"chain broken: {c['reads']} is not {c['same_as']}")
    res['ok'] = not res['problems']
    return res


def run_conditions(a, seed, results, total):
    """Machine, versions, seed and durations of the run (written next to the logs, never compared)."""
    import importlib.metadata as md
    versions = {}
    for name in ('python-flint', 'numpy', 'mpmath', 'scipy', 'cvxpy', 'clarabel', 'risen-learning'):
        try:
            versions[name] = md.version(name)
        except md.PackageNotFoundError:
            versions[name] = None
    try:
        if not any(r['group'] == 'lean' for r in results):
            raise OSError('no Lean step in this run')
        lean = subprocess.run(['lake', 'env', 'lean', '--version'], cwd=PROOF, capture_output=True, text=True,
                              encoding='utf-8', errors='replace', timeout=120).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        lean = None
    groups = {}
    for r in results:
        g = groups.setdefault(r['group'], {'steps': 0, 'failed': 0, 'not_run': 0, 'seconds': 0.0})
        g['steps'] += 1
        g['failed'] += r['ok'] is False
        g['not_run'] += r['ok'] is None
        g['seconds'] = round(g['seconds'] + r['seconds'], 1)
    return {'arguments': sys.argv[1:], 'seed': seed, 'started': time.strftime('%Y-%m-%d %H:%M:%S', time.localtime(time.time() - total)),
            'seconds_total': round(total, 1), 'groups': groups,
            'passed': sum(r['ok'] is True for r in results), 'failed': [r['id'] for r in results if r['ok'] is False],
            'no_sdk': bool(a.no_sdk), 'not_run': {r['id']: r['not_run'] for r in results if r['ok'] is None},
            'machine': {'system': platform.platform(), 'processor': platform.processor(), 'cpus': os.cpu_count()},
            'python': platform.python_version(), 'packages': versions, 'lean': lean}


def main():
    for stream in (sys.stdout, sys.stderr):   # UTF-8 on every console, Windows included, without -X utf8
        stream.reconfigure(encoding='utf-8', errors='replace')
    ap = argparse.ArgumentParser()
    ap.add_argument('level', nargs='?',
                    help='short, medium, long (check/levels/), or the path of a JSON file of the same six settings')
    ap.add_argument('--no-sdk', action='store_true',
                    help='without the SDK: the steps that use the SDK are not run (neither passed nor failed)')
    # for the maintainers (check/_tools/README.md, section Maintainers): not in the published help
    ap.add_argument('--fast', action='store_true', help=argparse.SUPPRESS)
    ap.add_argument('--group', choices=GROUPS, help=argparse.SUPPRESS)
    ap.add_argument('--step', nargs='+', help=argparse.SUPPRESS)
    ap.add_argument('--list', action='store_true', help=argparse.SUPPRESS)
    ap.add_argument('--seed', type=int, help=argparse.SUPPRESS)
    a = ap.parse_args()
    seed = a.seed if a.seed is not None else random.SystemRandom().randrange(1, 2 ** 31)
    os.environ['CHECK_SEED'] = str(seed)
    steps = load_steps()
    level_path, level = load_level(a.level) if a.level else (None, None)
    if level:
        steps = [s for s in steps if in_level(s, level)]
    size = level or json.loads((LEVELS / 'long.json').read_text(encoding='utf-8'))   # no level: the article's size
    os.environ['CHECK_ISOLATION_HEIGHT'] = str(size['isolation_height'])
    os.environ['CHECK_ZERO_NUMBERS'] = ' '.join(map(str, size['zero_numbers']))
    steps = [at_size(s, size) for s in steps]
    level_steps = [s['id'] for s in steps]
    if a.step:
        chosen = [s for s in steps if s['id'] in a.step]
        # proof/ is built only when a chosen step needs Lean: the cone, before the Lean steps
        if any(s.get('group') == 'lean' and s['run'][0] != 'lake_build' for s in chosen):
            chosen = [s for s in steps if s['id'] == 'lean_build_cone' and s not in chosen] + chosen
        steps = chosen
    if a.group:
        steps = [s for s in steps if s.get('group', 'fast') == a.group]
    if a.fast:
        steps = [s for s in steps if s.get('group', 'fast') in ('fast', 'lean')]
    # the builds of proof/ come first: steps of every chapter may call Lean (stable order otherwise)
    steps = [s for s in steps if s['run'][0] == 'lake_build'] + [s for s in steps if s['run'][0] != 'lake_build']
    if a.list:
        for s in steps:
            off = f' [{NOT_RUN}]' if a.no_sdk and s.get('online') else ''
            print(f"{s['id']:32} {s.get('group', 'fast'):8} {thesis(s):11} {s['what']}{off}")
        return
    import importlib.metadata as md
    found = {}
    for name in PINNED:
        try:
            found[name] = md.version(name)
        except md.PackageNotFoundError:
            found[name] = None
    print(f'python {platform.python_version()} ({sys.executable})', flush=True)
    wrong = {n: v for n, v in found.items() if v != PINNED[n]}
    if wrong:
        sys.exit('refused: ' + ', '.join(f'{n} {v or "missing"} (needs {PINNED[n]})' for n, v in wrong.items())
                 + '; run check.py from the environment of README.md, at the root of the deposit')
    if level and level['lean_from_scratch'] and any(s['run'][0] == 'lake_build' for s in steps):
        print('lean_from_scratch: the build starts again without its cache (proof/.lake/build is set aside)', flush=True)
        shutil.rmtree(PROOF / '.lake' / 'build', ignore_errors=True)
    prepare_work()
    results = []
    start = time.time()
    for s in steps:
        print(f"[{s.get('group', 'fast')}] {s['id']} ... ", end='', flush=True)
        if a.no_sdk and s.get('online'):
            results.append({'id': s['id'], 'group': s.get('group', 'fast'), 'ok': None, 'not_run': NOT_RUN,
                            'seconds': 0.0, 'problems': [], **{k: s[k] for k in ('instance', 'size', 'X') if k in s}})
            print(NOT_RUN)
            continue
        # Someone can sign in only with a keyboard: decided on stdin alone, so that `check.py | tee log` still runs the
        # online steps (stdout may be a pipe while the person reads the screen)
        if s.get('online') and not sys.stdin.isatty():   # no one here to sign in through the SDK
            results.append({'id': s['id'], 'group': s.get('group', 'fast'), 'ok': None, 'not_run': NOT_SIGNED_IN,
                            'seconds': 0.0, 'problems': [], **{k: s[k] for k in ('instance', 'size', 'X') if k in s}})
            print(NOT_SIGNED_IN)
            continue
        if s.get('online'):
            print(flush=True)
        r = run_step(s)
        results.append(r)
        print('ok' if r['ok'] else ('not run' if r['ok'] is None else 'FAIL'), f"({r['seconds']} s)")
        if r['ok'] is None:
            print('    ' + r['not_run'])
        for p in r['problems'][:10]:
            print('    ' + p)
    (WORK / 'summary.json').write_text(json.dumps(results, ensure_ascii=False, indent=1), encoding='utf-8')
    conditions = run_conditions(a, seed, results, time.time() - start)
    conditions['level'] = {'name': (a.level if a.level in ('short', 'medium', 'long') else level_path.name) if level else None,
                           'settings': level, 'steps': level_steps,
                           'article': level is not None and all(level[k] == v for k, v in ARTICLE.items())}
    (WORK / 'run.json').write_text(json.dumps(conditions, ensure_ascii=False, indent=1), encoding='utf-8')
    failed = [r['id'] for r in results if r['ok'] is False]
    not_run = [r['id'] for r in results if r['ok'] is None]
    print(f"{sum(r['ok'] is True for r in results)} passed, {len(failed)} failed" + (f": {failed}" if failed else '')
          + (f"; {len(not_run)} not run: {not_run}" if not_run else ''))
    import importlib.util
    spec = importlib.util.spec_from_file_location('report', CHECK / '_tools' / 'report.py')
    report = importlib.util.module_from_spec(spec)
    try:
        spec.loader.exec_module(report)
        written = report.write_report(results, json.loads((WORK / 'run.json').read_text(encoding='utf-8')), WORK)
        print('report: ' + ', '.join(str(p.relative_to(CHECK)) for p in written))
    except Exception as e:                        # the report is part of the check: no report, no pass
        print(f'report: FAILED ({type(e).__name__}: {e})')
        sys.exit(1)
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
