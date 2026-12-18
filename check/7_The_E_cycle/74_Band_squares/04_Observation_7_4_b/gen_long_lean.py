"""Writes the Lean instance of a long stretch of Observation 7.4.b (360 wheels) from cert_long_T*_N*.json
(proto_long.py) and its export (export_long_*.json, for the centres and the width).
Usage: python gen_long_lean.py T1000_N360 OUT.lean"""
import os, sys, json
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))


def lst(v):
    return '[' + ', '.join(f'({x})' if x < 0 else str(x) for x in v) + ']'


def exact60(x):
    v = Fr(x) * (1 << 60); assert v.denominator == 1; return v.numerator


def tree(names):
    """Binary tree: even indices left, odd right (RowTree.get)."""
    if not names: return '.nil'
    if len(names) == 1: return f'.leaf {names[0]}'
    return f'.node ({tree(names[0::2])}) ({tree(names[1::2])})'


def main():
    tag, out = sys.argv[1], sys.argv[2]
    c = json.load(open(os.path.join(HERE, f'cert_long_{tag}.json')))
    e = json.load(open(os.path.join(HERE, 'results', f'export_long_{tag}.json')))
    n, K, B, P, Q = c['n'], c['K'], c['B'], c['P'], c['Q']
    T = int(round(c['T']))
    W = {2: 'two', 3: 'three', 4: 'four', 5: 'five', 6: 'six'}[B]     # the blocks are on B consecutive wheels
    # column i of C, from the diagonal up: Cc i e = C (i - e) i
    cc = [list(reversed(col)) for col in c['col']]
    ns = f'Topimatic.BandSquaresLong{T}' if n == 360 else f'Topimatic.BandSquaresLong{T}N{n}'   # 360: name of the verified file
    L = [f'/- A long stretch of the band squares of Observation 7.4.b ({n} wheels, q = {B}), read by T12.\n'
         'Principal attachment: T12; location: Proof.\nUsed by the 33 anchors: none. -/',
         'import Proof.«7_The_E_cycle».«74_Band_squares».T12_19_GramBand', '',
         f'/-! # Observation 7.4.b, {n} wheels at t = {T}: blocks on {W} consecutive wheels + rest ⇒ bound',
         '',
         f'The entries `|i − j| < {K}` are known in boxes (Arb, and floats with error bounds from the IEEE 754 rules alone,',
         'rounded outward to `2^-64`); beyond, each row carries the published crude bound of the sum of its far',
         f'entries. By T12 (`gramBand_blocks`): `σ I + Cᵀ C` is a sum of rank-one squares on {W} consecutive wheels',
         'and the Weil form on these wheels is `⪰ μ I`. Only the boxes and the far bounds are hypotheses.',
         'No `sorry`, no `axiom`, no `native_decide`. -/', '',
         'open Finset Topimatic Topimatic.GramCertificate', '', f'namespace {ns}', '',
         f'def gramP : ℕ := {P}', f'def gramQ : ℕ := {Q}', f'def gramN : ℕ := {n}', f'def gramK : ℕ := {K}', f'def gramB : ℕ := {B}', '']
    for nm, rows in (('mb', c['Mb']), ('rb', c['Rb']), ('cc', cc)):
        for i, r in enumerate(rows):
            L.append(f'def {nm}_{i} : List ℤ := {lst(r)}')
        L.append(f'def {nm}T : RowTree := {tree([f"{nm}_{i}" for i in range(n)])}')
    for i, f in enumerate(c['far']):
        L.append(f'def far_{i} : List ℤ := [{f}]')
    L.append(f'def farT : RowTree := {tree([f"far_{i}" for i in range(n)])}')
    L += ['', 'def Mb : ℕ → ℕ → ℤ := mbT.get2', 'def Rb : ℕ → ℕ → ℤ := rbT.get2',
          'def far (i : ℕ) : ℤ := farT.get2 i 0',
          '/-- The factor: `C k i = Cc i (i − k)` on the band. -/',
          'def C (k i : ℕ) : ℤ := ccT.get2 i (i - k)',
          f'def sigma : ℤ := {c["sigma"]}', f'def mu : ℤ := {c["mu"]}', '',
          f'noncomputable def S : ℝ := ({exact60(e["S"])} : ℝ) / 2 ^ 60',
          f'def ctrNums : List ℤ := {lst([exact60(x) for x in e["centres"]])}',
          'noncomputable def ctr (i : ℕ) : ℝ := (ctrNums.getD i 0 : ℝ) / 2 ^ 60', '',
          'theorem bandCheck : gramBandCheck gramN gramP gramQ gramK gramB Mb Rb far sigma C mu = true := by',
          '  decide +kernel', '',
          f'/-- **Observation 7.4.b, {n} wheels at t = {T}: blocks on {W} wheels + rest ⇒ bound.** If the near entries of the',
          'Weil form lie in the boxes and the far rows obey the bounds, then `σ I + Cᵀ C` is a sum of squares on',
          f'{W} consecutive wheels and the form is `⪰ (μ / 2^P) I` (μ ≈ {float(Fr(c["mu"], 1 << P)):.5f}). -/',
          'theorem long_weil {ι : Type*} (Z : Spectrum ι)',
          '    (hnear : ∀ i < gramN, ∀ j < gramN, near gramK i j →',
          '      |wheelForm Z S (ctr i) (ctr j) - (symm (bandUp gramK Mb) i j : ℝ) / 2 ^ gramP| ≤',
          '        |(symm (bandUp gramK Rb) i j : ℝ)| / 2 ^ gramP)',
          '    (hfar : ∀ i < gramN, ∑ j ∈ (range gramN).filter (fun j => ¬ near gramK i j),',
          '      |wheelForm Z S (ctr i) (ctr j)| ≤ (far i : ℝ) / 2 ^ gramP) :',
          '    BlockSum gramB gramN (fun i j => (if i = j then (sigma : ℝ) / 2 ^ gramP else 0) +',
          '        ∑ k ∈ range gramN, (bandC gramB C k i : ℝ) / 2 ^ gramQ * ((bandC gramB C k j : ℝ) / 2 ^ gramQ))',
          '        ((sigma : ℝ) / 2 ^ gramP) ∧',
          '      ∀ x, (mu : ℝ) / 2 ^ gramP * ∑ i ∈ range gramN, x i ^ 2 ≤',
          '        qform gramN (fun i j => wheelForm Z S (ctr i) (ctr j)) x :=',
          '  gramBand_blocks (by decide) (by decide) bandCheck _ (fun i j => wheelForm_symm Z _ _ _) hnear hfar', '',
          'theorem mu_pos : 0 < mu := by decide', '',
          f'end {ns}', '']
    open(out, 'w', encoding='utf-8', newline='\n').write('\n'.join(L) + '\n')
    print('n', n, 'mu', float(Fr(c['mu'], 1 << P)), 'bytes', sum(len(x) for x in L))


if __name__ == '__main__':
    main()
