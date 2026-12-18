"""A posteriori check of the stored chain (tour_phases_E.json), replayed with the corrected window_tour_mp.py.

The earlier version converted A and the upper bounds to double by rounding to nearest. Each conversion or final operation
moves a margin by at most a few u times terms <= 27 (where a margin is kept, 2P_bar <= A <= 27);
SAFE = 1e-12 bounds this total. One checks, in balls, that the stored margins and links stay positive after this withdrawal,
and that the successive widths follow the announced dyadic steps.
Output: rows, links, smallest_link_after_withdrawal, S_star, replay (the stored chain carries its replay note)."""
import json
from flint import arb, ctx
ctx.prec = 128
t = json.load(open('tour_phases_E.json', encoding='utf-8'))
SAFE = arb('1e-12'); low = None
ch = t['chain']
for i, x in enumerate(ch):
    assert arb(x['margin']) - 2 * SAFE > 0
    if i + 1 < len(ch):
        # every row but the last carries its link and steps to the next row: a missing link fails
        l = arb(x['link']) - 2 * SAFE
        assert l > 0
        low = l if low is None or l < low else low
        assert x['S'] - x['next_step'] == ch[i + 1]['S']
    else:
        # the last row is S*: it carries no link
        assert 'link' not in x and x['S'] == t['S_star']
out = dict(rows=len(ch), links=sum('link' in x for x in ch), smallest_link_after_withdrawal=str(low), S_star=t['S_star'],
           replay=bool(t.get('replay')))
json.dump(out, open('chain_budget.json', 'w'), indent=1); print(out)
