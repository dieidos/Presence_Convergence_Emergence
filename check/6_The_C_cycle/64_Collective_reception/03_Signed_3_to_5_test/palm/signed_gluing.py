"""Fresh prime-side 3 -> 5 term Schur computation, all signs retained.
Arb bounds are external numerical certificates, not Lean proofs of analytic enclosures.
tau_numeric below is NOT the mirror identification error tau in Topimatics.
"""
import json, math, time, hashlib, re
from fractions import Fraction
import os
from pathlib import Path
from flint import arb, acb, arb_mat, ctx
import sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))   # alicia_balls.py sits next to this script
from alicia_balls import ldl

HERE = Path(__file__).resolve().parent
def _proof_dir():
    """The Lean proof: proof/ at the repository root (the parent of check/),
    found as the first ancestor of this folder holding proof/Proof/."""
    for up in HERE.parents:
        if (up/'proof'/'Proof').is_dir():
            return up/'proof'
    raise SystemExit('Lean proof not found: expected proof/Proof/ at the repository root')
LEAN_CASE = _proof_dir()/'Proof'/'6_The_C_cycle'/'64_Collective_reception'/'A12_13_RationalBudget.lean'
# The reorganized canonical file already owns these two results. Never recreate
# the retired root-level SignedGluingCases.lean or duplicate their declarations.
canonical = LEAN_CASE.read_text(encoding='utf-8')
assert 'namespace Topimatic.SignedGluingCases' in canonical
ctx.prec = 256
start = time.time()
X = 1000000
S = arb(6)/5
centre = arb('9878.218713195596715481518238918202175610')
grid = list(range(-2,3))
sieve = bytearray(b'\1')*(X+1)
sieve[:2] = b'\0\0'
for p in range(2, math.isqrt(X)+1):
    if sieve[p]:
        sieve[p*p::p] = b'\0'*((X-p*p)//p+1)
sums = [arb(0) for _ in range(9)]
count = 0
psi_cut = arb(0)
prime_digest = hashlib.sha256()
for p in range(2,X+1):
    if not sieve[p]: continue
    lp = arb(p).log()
    q = p
    while q <= X:
        l = arb(q).log()
        w = lp/arb(q).sqrt()*(-S*S*l*l/4).exp()
        step = (l/10).cos()
        a = ((centre-arb(4)/10)*l).cos()
        b = ((centre-arb(3)/10)*l).cos()
        sums[0] += w*a
        sums[1] += w*b
        for k in range(2,9):
            a,b = b,2*step*b-a
            sums[k] += w*b
        count += 1
        psi_cut += lp
        prime_digest.update(f'{p}:{q}\n'.encode('ascii'))
        q *= p
print('signed prime sums:',count, 'seconds:',time.time()-start,flush=True)
u = arb(X).log()
v = u-1/(S*S)
assert 1/u-arb(1)/2-S*S*u/2 < 0
elementary_tail = (1/(4*S*S)).exp()*(2/(S*S)*(-S*S*v*v/4).exp()
    +arb.pi().sqrt()/(S*S*S)*(S*v/2).erfc())
# Use the SAME Bbar remainder as SignedGluingCases.primeTailBound in Lean.
# Evaluating this expression in Arb is still distinct from proving its
# rational enclosure in Lean; its validity as an analytic majorant is proved.
theta = arb(4).log()*(1+u/(arb(2).log()*arb(X).sqrt()))
fx = (-S*S*u*u/4).exp()/arb(X).sqrt()
tail_integral = arb.pi().sqrt()/S*(1/(4*S*S)).exp()*(S*v/2).erfc()
tail = -psi_cut*fx+theta*(X*fx+tail_integral)
assert tail>0
ks = []
kernel_records = []
for k in range(9):
    m = centre+arb(k-4)/10
    def integrand(z, analytic):
        t = m+S*z
        return (-z*z).exp()*((acb(arb(1)/4)+acb(0,arb(1)/2)*t).digamma()
            +(acb(arb(1)/4)-acb(0,arb(1)/2)*t).digamma())/2
    arch = S*acb.integral(integrand,-20,20,rel_tol=arb(2)**-180).real/(2*arb.pi())
    # Reuse the elementary bound (J) already proved in the arithmetic note:
    # |Re psi(1/4+it/2)| <= 6+|t|. No unrecorded logarithmic estimate.
    atail = (S*arb.pi().sqrt()*(6+abs(m))*arb(20).erfc()
             + S*S*arb(-400).exp())/(2*arb.pi())
    pole = 2*(-((acb(0,arb(1)/2)-m)/S)**2).exp().real
    log_pi = S/(2*arb.pi().sqrt())*arb.pi().log()
    prime_term = S/arb.pi().sqrt()*sums[k]
    error = S/arb.pi().sqrt()*tail+atail
    ks.append(pole+arch-log_pi-prime_term+arb(0,error.upper()))
    kernel_records.append(dict(midpoint_offset=str(Fraction(k-4,10)),
        midpoint=m.str(75),prime_sum=sums[k].str(75),
        subtracted_prime_term=prime_term.str(75),pole=pole.str(75),
        archimedean_integral=arch.str(75),subtracted_log_pi=log_pi.str(75),
        prime_tail=(S/arb.pi().sqrt()*tail).str(75),
        archimedean_tail=atail.str(75),total_tail=error.str(75),kernel=ks[-1].str(75)))
W = [[(-((arb(i-j)/5)**2)/(4*S*S)).exp()*ks[i+j] for j in range(5)] for i in range(5)]
old, new = [1,2,3], [0,4]
A = arb_mat([[W[i][j] for j in old] for i in old])
B = arb_mat([[W[i][j] for j in new] for i in old])
D = arb_mat([[W[i][j] for j in new] for i in new])
old_check = ldl([[W[i][j] for j in old] for i in old])
assert old_check['status']=='positive_definite'
schur = D-B.transpose()*A.inv()*B
assert schur[0,0]>0

def frac(x): return Fraction(str(x.fmpq()))
def dyadic(x, bits=60):
    return Fraction(int((x*2**bits).floor().fmpq()),2**bits)
def ball(q): return arb(q.numerator)/q.denominator
def dump(M): return [[M[i,j].str(75) for j in range(M.ncols())] for i in range(M.nrows())]

# A signed triangular change of coordinates removes the midpoint coupling.
c = dyadic((schur[0,1]/schur[0,0]).mid())
T = arb_mat([[1,0],[-ball(c),1]])
H = T*schur*T.transpose()
h = [[dyadic(H[i,j].mid()) for j in range(2)] for i in range(2)]
e = max(max(abs(frac(H[i,j].lower())-h[i][j]),abs(frac(H[i,j].upper())-h[i][j]))
        for i in range(2) for j in range(2))
# Round the error upward to a simple dyadic. Matrix H is symmetric exactly.
e = Fraction(math.ceil(e*2**90),2**90)
ell = min(h[0][0],h[1][1])
r = abs(h[0][1])
tau_numeric = 2*e
delta = ell-r-tau_numeric
assert delta>0
for i in range(2):
    assert H[i,i] > ball(ell-e)
assert abs(H[0,1]) < ball(r+e)
raw_margins = [schur[i,i]-abs(schur[i,1-i]) for i in range(2)]
result = dict(bits=ctx.prec, cutoff=X, prime_powers=count, S='6/5',
    centre='9878.218713195596715481518238918202175610', old_offsets=['-1/5','0','1/5'],
    new_offsets=['-2/5','2/5'], entry_tail=(S/arb.pi().sqrt()*tail).str(50),
    W=[[x.str(75) for x in row] for row in W],
    W_exact=[[dict(mid=str(x.mid().fmpq()),rad=str(x.rad().fmpq())) for x in row] for row in W],
    old_check=old_check,
    schur=dump(schur), raw_row_margins=[x.str(50) for x in raw_margins],
    triangular_coefficient=str(c), transformed=dump(H),
    ell=str(ell), r=str(r), entry_error=str(e), tau_numeric=str(tau_numeric),
    certified_lower_bound=str(delta), certified_lower_bound_decimal=ball(delta).str(30),
    mirror_identification_error=None,
    prime_enumeration_sha256=prime_digest.hexdigest(),
    prime_tail_method='Bbar: -psi(N)*fX(N,S)+thetaXe(N)*(N*fX(N,S)+tailI(N,S))',
    prime_tail_components=dict(psi=psi_cut.str(75),theta=theta.str(75),fX=fx.str(75),
        tailI=tail_integral.str(75),bound=tail.str(75),elementary_bound_for_comparison=elementary_tail.str(75)),
    kernel_records=kernel_records,
    old_indices=old,new_indices=new,old_block=dump(A),cross_block=dump(B),added_block=dump(D),
    chain=dict(test='exp(-(r-c)^2/(2*S^2)); individual translates, not even wheels',
        prime_weight='log(p)/sqrt(p^k)*exp(-S^2*log(p^k)^2/4)',
        kernel='pole + archimedean_integral - subtracted_log_pi - subtracted_prime_term +/- total_tail',
        matrix='W[i,j] = exp(-((i-j)/5)^2/(4*S^2))*kernel_records[i+j].kernel',
        schur='D - transpose(B)*inverse(A)*B',
        congruence='T*schur*transpose(T), T=[[1,0],[-triangular_coefficient,1]], det(T)=1',
        budget='ell-r-2*entry_error',
        analytic_bounds='Topimatic.SignedGluingCases.prime_cut_error_closed and arch_window_error',
        remainder_theorem='Topimatic.SignedGluingCases.zeta_kernel_truncation',
        analytic_remainder_formula_verified_by_lean=True,
        exact_zeta_identification='Topimatic.EmergenceReturn.primeMatrix_eq_Wm',
        lean_conclusion='Topimatic.SignedGluingCases.finite_volume_positive',
        lean_enclosure_premises=['ell-err <= H00','ell-err <= H11','abs(H01) <= coupling+err'],
        analytic_enclosures_verified_by_lean=False),
    scope='Finite zeta family certified by Arb using formally proved analytic remainder formulas. Rational enclosures of finite sums, quadrature and remainder values are not yet Lean proofs; no mirror gap claim.',
    seconds=time.time()-start, script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
(HERE/'signed_gluing.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
print(json.dumps({k:result[k] for k in ['ell','r','entry_error','tau_numeric','certified_lower_bound_decimal','raw_row_margins','seconds']},indent=2),flush=True)

# Export exact rational arithmetic and the general, all-vectors consequence to Lean.
def lean(q):
    q=Fraction(q)
    return f'({q.numerator} / {q.denominator} : ℝ)'
# Compare the three numerical instances with the Lean file; never write into proof/.
# If they differ, write the proposed file next to this script, show the difference and exit with code 1.
code=canonical
for name,value in [('ell',ell),('coupling',r),('err',e)]:
    code,count_replaced=re.subn(r'^def '+name+r' : ℝ := .+$',
                                f'def {name} : ℝ := {lean(value)}',code,flags=re.MULTILINE)
    assert count_replaced==1, name
if code != canonical:
    import difflib
    proposed=HERE/'A12_13_RationalBudget.proposed.lean'
    proposed.write_text(code,encoding='utf-8')
    print(''.join(difflib.unified_diff(canonical.splitlines(True),code.splitlines(True),
                                       str(LEAN_CASE),str(proposed))),flush=True)
    raise SystemExit('the Lean instances differ from this computation: see '+proposed.name)
