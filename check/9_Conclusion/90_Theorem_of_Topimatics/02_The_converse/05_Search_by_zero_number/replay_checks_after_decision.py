"""Replay a check made after a decision: the decision by the public programs, then the independent FLINT check.

    python replay_checks_after_decision.py absolute_zero_numbers_check
    python replay_checks_after_decision.py successor_43_check
    python replay_checks_after_decision.py local_zero_2_cell_20_26

absolute_zero_numbers_check  the Rouche check of the disk returned for zero number 30 (../_library/verify.py), and
                             the 42 intervals of results/zero_1_128_30_resumed.json, each holding the zero of FLINT
                             with the same index;
successor_43_check           the Rouche check of the disk of zero number 43 (undecided at the ceiling), and the FLINT
                             indexing of the same disk (zero_check.py);
local_zero_2_cell_20_26      the second local zero number of the cell 20-26 (../06_Relay_and_moments/zero_by_moments.py),
                             and the FLINT zero found in the transmitted interval of heights.
Prints the JSON of the check.
"""
import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

from flint import arb, acb, ctx, fmpq

HERE = Path(__file__).resolve().parent
LIBRARY = HERE.parent / '_library'
RELAY = HERE.parent / '06_Relay_and_moments'
sys.path.insert(0, str(HERE))
from zero_check import count_disk  # noqa: E402


def run(folder, *args):
    out = subprocess.run([sys.executable, '-I', '-X', 'utf8', *args], cwd=folder, capture_output=True, text=True,
                         encoding='utf-8', check=True).stdout
    return json.loads(out[out.index('{'):out.rindex('}') + 1])


def ball(q):
    q = Fraction(q)
    return arb(fmpq(q.numerator, q.denominator))


def absolute_zero_numbers_check():
    ctx.prec = 160
    resumed = json.loads((HERE / 'results' / 'zero_1_128_30_resumed.json').read_text(encoding='utf-8'))
    confirmed = []
    for index, (low, high) in enumerate(resumed['intervals'], 1):
        y = acb.zeta_zero(index).imag
        if y > ball(low) and y < ball(high):
            confirmed.append(index)
    return {'FLINT_zero_numbers_confirmed': confirmed,
            'rouche_check_of_returned_disk': run(LIBRARY, 'verify.py', 'rank30', '--disk', '1/2', '405/4', '1/4')}


def successor_43_check():
    rouche = run(LIBRARY, 'verify.py', 'successor43', '--disk', '1/2', '519/4', '1/4')
    ctx.prec = 160
    return {'rouche': rouche, 'FLINT_indexing': count_disk(Fraction(1, 2), Fraction(519, 4), Fraction(1, 4))}


def local_zero_2_cell_20_26():
    receipt = run(RELAY, 'zero_by_moments.py', '2', '--cell', '20', '26', '1/8')
    ctx.prec = 53                         # the default precision of python-flint, that of the recorded check
    low, high = (arb(h) for h in receipt['requested_height'])
    bottom, top = Fraction(receipt['request']['rectangle'][0]), Fraction(receipt['request']['rectangle'][1])
    start = ball(bottom).zeta_nzeros().unique_fmpz()
    end = ball(top).zeta_nzeros().unique_fmpz()
    found = [(i, acb.zeta_zero(i).imag) for i in range(int(start) + 1, int(end) + 1)]
    inside = [(i, y) for i, y in found if y > low and y < high]
    if len(inside) != 1:
        raise ArithmeticError(f'{len(inside)} FLINT zeros in the transmitted interval')
    index, y = inside[0]
    return {'receipt': receipt, 'check_after_decision': {'flint_index': index, 'height': y.str(15), 'in_interval': True}}


if __name__ == '__main__':
    checks = {f.__name__: f for f in (absolute_zero_numbers_check, successor_43_check, local_zero_2_cell_20_26)}
    if sys.argv[1:2] == [] or sys.argv[1] not in checks:
        sys.exit(f'usage: replay_checks_after_decision.py {{{",".join(checks)}}}')
    print(json.dumps(checks[sys.argv[1]](), indent=2))
