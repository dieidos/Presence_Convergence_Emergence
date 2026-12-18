"""Replays the zero-number series 1 to 60 as deposited in results/zero_series_1_60/: each zero number searched
from the primes, and the two surveys. zero_series.py is the producer of the series, run zero number by zero number;
this script runs it again in one go and rebuilds the surveys from the per-rank outputs, as the protocol of the
missing arm describes (protocols/missing_arm_51_53.md).

    python replay_zero_series.py FOLDER

For every zero number n from 1 to 60, `search_from_zero.py blessing n` (the lens that blesses the zero number);
for twelve of them, `search_from_zero.py methods n` (the other methods). Each output is written as it is
printed, in FOLDER/blessing_n.json and FOLDER/methods_n.json; the surveys survey_blessing.jsonl and
survey_methods.jsonl give one line per zero number, read from these outputs, with the duration of the run.
"""
import json
import os
import subprocess
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
METHODS = (1, 2, 11, 14, 17, 22, 25, 26, 29, 36, 55, 58)


def run(mode, n, out):
    t0 = time.time()
    text = subprocess.run([sys.executable, '-I', '-X', 'utf8', str(HERE / 'search_from_zero.py'), mode, str(n)],
                          capture_output=True, text=True, encoding='utf-8', check=True).stdout
    (out / f'{mode}_{n}.json').write_text(text, encoding='utf-8')
    return json.loads(text), round(time.time() - t0, 2)


def main():
    out = Path(sys.argv[1])
    out.mkdir(parents=True, exist_ok=True)
    with open(out / 'survey_blessing.jsonl', 'w', encoding='utf-8', newline='\n') as survey:
        for n in range(1, 61):
            r, seconds = run('blessing', n, out)
            band = r['parent'].get('last_band', {})
            survey.write(json.dumps({'zero_number': r['request']['lens_blessing_zero_number'], 'state': r['state'],
                                     'attempts': len(r['attempts']), 'band': band.get('band'), 'N_low': band.get('N_low'),
                                     'N_high': band.get('N_high'), 'parent_state': r['parent']['state'],
                                     'seconds': seconds}) + '\n')
    with open(out / 'survey_methods.jsonl', 'w', encoding='utf-8', newline='\n') as survey:
        for n in METHODS:
            r, seconds = run('methods', n, out)
            survey.write(json.dumps({'mode': 'methods', 'zero_number': r['request']['methods_zero_number'], 'seconds': seconds,
                                     'state': r['state'], 'attempts': len(r['attempts']), 'band': None, 'N_low': None,
                                     'N_high': None}) + '\n')
    print(json.dumps({'blessing': 60, 'methods': len(METHODS)}))


if __name__ == '__main__':
    main()
