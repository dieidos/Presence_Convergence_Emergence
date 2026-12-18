# -*- coding: utf-8 -*-
"""Replay the records of replay_inventory/: for each record, run the same call again and compare its exit code and
its output with the record (durations aside).

    python replay_inventory.py                 # every record
    python replay_inventory.py cut57 lens_*    # some records (names without .json, shell patterns allowed)

A record holds the arguments of one call, its exit code and its output (the JSON the program printed). The program
is the first argument when it ends in .py; otherwise it is the cohomology transmission check of the Hand
(check/7_The_E_cycle/72_Alicias_Hand/14_An_arithmetic_request_for_the_Hand). Programs of ../_library/ run in that
folder, zero_check.py runs in ../05_Search_by_zero_number/ with the requests of ../_library/data/; an argument that
starts with check/ is a path from the root of the deposit.

Prints one JSON object: the status of each record (identical, or the first gaps), and the counts. Exit code 1 if a
record is not given back.
"""
import fnmatch
import json
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
RECORDS = HERE / 'replay_inventory'
CONVERSE = HERE.parent
ROOT = next(p.parent for p in HERE.parents if p.name == 'check')
HAND = ROOT / 'check/7_The_E_cycle/72_Alicias_Hand/14_An_arithmetic_request_for_the_Hand'
LIBRARY = CONVERSE / '_library'
IGNORED = {'seconds', 'elapsed', 'time', 'duration'}


def call(arguments):
    """The command line and the folder of a recorded call."""
    args = [str(ROOT / a) if a.startswith('check/') else a for a in arguments]
    if not args[0].endswith('.py'):
        return [sys.executable, 'cohomology_transmission_check.py', *args], HAND
    if args[0] == 'zero_check.py':
        rest = [str(LIBRARY / 'data' / a) if a == 'requests.json' else a for a in args[1:]]
        return [sys.executable, 'zero_check.py', *rest], CONVERSE / '05_Search_by_zero_number'
    return [sys.executable, *args], LIBRARY


def gaps(got, want, path=''):
    if isinstance(want, dict) and isinstance(got, dict):
        out = []
        for k in sorted(set(want) | set(got)):
            if k in IGNORED:
                continue
            if k not in got or k not in want:
                out.append(f'{path}/{k}: {"missing" if k not in got else "added"}')
            else:
                out += gaps(got[k], want[k], f'{path}/{k}')
        return out
    if isinstance(want, list) and isinstance(got, list):
        if len(want) != len(got):
            return [f'{path}: {len(got)} items, recorded {len(want)}']
        return [g for i, (a, b) in enumerate(zip(got, want)) for g in gaps(a, b, f'{path}[{i}]')]
    return [] if got == want else [f'{path}: {got!r}, recorded {want!r}']


def main():
    names = sorted(p.stem for p in RECORDS.glob('*.json'))
    if sys.argv[1:]:
        names = [n for n in names if any(fnmatch.fnmatch(n, pat) for pat in sys.argv[1:])]
    status, start = {}, time.time()
    for name in names:
        record = json.loads((RECORDS / f'{name}.json').read_text(encoding='utf-8'))
        command, cwd = call(record['arguments'])
        run = subprocess.run(command, cwd=cwd, capture_output=True, text=True, encoding='utf-8')
        found = [] if run.returncode == record['exit'] else [f'exit {run.returncode}, recorded {record["exit"]}']
        try:
            out = run.stdout
            found += gaps(json.loads(out[out.index('{'):out.rindex('}') + 1]), record['output'])
        except ValueError as e:
            found.append(f'output is not JSON: {e}')
        status[name] = 'identical' if not found else found[:5]
        print(f'{name}: {"identical" if not found else "DIFFERS"}', file=sys.stderr, flush=True)
    identical = sum(s == 'identical' for s in status.values())
    print(json.dumps({'records': status, 'identical': identical, 'total': len(status),
                      'seconds': round(time.time() - start, 1)}, indent=1))
    sys.exit(0 if identical == len(status) else 1)


if __name__ == '__main__':
    main()
