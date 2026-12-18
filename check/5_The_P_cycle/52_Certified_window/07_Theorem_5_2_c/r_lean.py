"""Independent re-check of hmus and hG1, from the Lean definitions:
 thmQV_R and thmQV_Dmu (Proof/1_Framework/T01_01_Foundation.lean), termR + remainder (thmQV_R_le),
 nuTrudgian (Proof/1_Framework/T01_01_Foundation.lean), trudE / trudG (Proof/2_Emergence/T16_03_CertifiedBounds.lean),
 H = Registry.verifiedHeight.
Usage: python r_lean.py"""
from flint import arb, ctx
ctx.prec = 256

H = arb(3000175332800)
PI = arb.pi()
c112, c278, c251 = arb('0.112'), arb('0.278'), arb('2.51')   # balls around the Lean decimal literals


def trudE(T):
    return c112 * T.log() + c278 * T.log().log() + c251


def trudG(T):
    return 4 * PI * trudE(T) / (T / (2 * PI)).log()


def nu(t):
    return (1 / (2 * PI)) * ((t + 1) / (2 * PI)).log() + 2 * (c112 * (t + 1).log() + c278 * (t + 1).log().log() + c251) + 1


def termR(mu, D, s, j):
    return nu(H + j) * (((arb(1) / 4 + D ** 2 - (mu + j) ** 2) / s ** 2).exp()
                        + ((arb(1) / 4 + D ** 2 - (H + j) ** 2) / s ** 2).exp())


def Rbound(mu, D, s, N=40):
    """Upper bound of thmQV_R by thmQV_R_le: sum j<=N + termR_N * q(2-q)/(1-q)^2."""
    tot = sum((termR(mu, D, s, j) for j in range(N + 1)), arb(0))
    q = (-(2 * (mu + N) + 1) / s ** 2).exp()
    rest = termR(mu, D, s, N) * (q * (2 - q) / (1 - q) ** 2)
    return tot + rest, tot, rest


def Dmu(G1, mu):
    if G1 / 2 <= mu:
        return G1 / 2
    if G1 / 2 > mu:
        return G1
    raise ValueError('Dmu undecided')


def fixG(d1):
    g = trudG(H - d1)
    for _ in range(80):
        g = trudG(H - d1 - g - 1)
    return g


S_dec = arb('0.5384307013639258')          # WindowFull.SW: Lean decimal literal
S_dbl = arb(0.5384307013639258)            # IEEE double (exact, dyadic): sw_arb.py
MU = arb('1.876110')

print('S_dec - S_dbl =', (S_dec - S_dbl).str(5))
# hmus and its growth justification for nu (assumption hnu of thmQV_R_le): nu(H+N+1+m) <= (m+2) nu(H+N)
# nu is increasing and nu(H+N+1+m)/nu(H+N) = 1 + O(m/H) <= 2: checked below for m <= 10^6 as a control
assert nu(H + 41 + 10 ** 6) < 2 * nu(H + 40)

G1_14 = fixG(arb('14.17350'))
G1_100 = fixG(arb(100))
print('fixed point G1 (d1=14.17350) =', G1_14.str(25))
print('fixed point G1 (d1=100)      =', G1_100.str(25))
G1_sw = arb('3.1127497327778969596780904639333011353734670211494330858848') + arb(10) ** -30  # ~ value of sw_arb.json
cands = {'G1_sw_arb(d1=14.17)': G1_sw, 'G1_art=3.11275': arb('3.11275'), 'G1_fix100+1e-30': arb(G1_100.upper()) + arb(10) ** -30}
for name, G1 in cands.items():
    lean = trudG(H - 100 - G1 - 1) - G1          # hG1 of lambdaR_le_S_W_cert (d1 = 100)
    art = trudG(H - arb('14.17350') - G1 - 1) - G1  # form of the article (d1 = 14.17350)
    mus = trudG(H - MU - G1 - 1) - G1             # form posited in the instruction (H - mu* - G1 - 1)
    print(f'{name}: G1={G1.str(20)}')
    print('   trudG(H-100-G1-1)-G1      =', lean.str(6), ' <=0 :', bool(lean <= 0), ' >0 :', bool(lean > 0))
    print('   trudG(H-14.1735-G1-1)-G1  =', art.str(6), ' <=0 :', bool(art <= 0))
    print('   trudG(H-mu*-G1-1)-G1      =', mus.str(6), ' <=0 :', bool(mus <= 0))
    for sname, S in (('S_dec', S_dec), ('S_dbl', S_dbl)):
        D = Dmu(G1, MU)
        R, tot, rest = Rbound(MU, D, S)
        print(f'   R(mu*, Dmu, {sname}) <= {R.str(20)}  remainder={rest.str(3)}  1-R={(1 - R).str(6)}  R<1 : {bool(R < 1)}')

# margin on mu*: root of R(mu, G1/2, S_dec) = 1 by bisection (in balls, decision by certified comparison)
G1 = arb('3.11275')
lo, hi = arb('1.87'), arb('1.876110')
for _ in range(60):
    m = (lo + hi) / 2
    R = Rbound(m, G1 / 2, S_dec)[0]
    if R < 1:
        hi = m
    elif R > 1:
        lo = m
    else:
        break
print('mu root of R=1 (G1=3.11275, S_dec) in [', lo.str(15), ',', hi.str(15), ']  margin mu*-mu0 =', (MU - lo).str(5))
# control: on the same interval, the truncated sum alone (lower bound of R) exceeds 1 just below the root
print('R(100, 62, S_dec) =', Rbound(arb(100), arb(62), S_dec)[0].str(5))
