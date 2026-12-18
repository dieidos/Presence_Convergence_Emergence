# Export of a long stretch of Observation 7.4.b (360 wheels), for the Gram certificate in band.
# Same computation as long.py (in this folder): the entries |i - j| < NEAR in balls
# (2*pair_ball + mirror_bound, cert_lib_rt.py), and beyond NEAR the same rigorous crude bound of each entry.
# The centres and the width are read from the published triples file, so that the matrix is the same.
# Usage: python export_long.py triples_rt_T1000_N360.json  ->  export_long_T1000_N360.json
import os, sys, json, time
HERE = os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE, 'cert_lib_rt.py'), encoding='utf-8').read())
def set_S(Snew):
    global S, ARG, WQ, relW, Sa, phiX, intphi, TAIL, g0f
    S = Snew; ARG = (S*LQ)**2/4; WQ = lp/np.sqrt(q)*rexp_neg(ARG)
    relW = err_weight(float(ARG.max()))
    Sa = arb(S); phiX = arb(X)**arb(-0.5)*(-(Sa*lX)**2/4).exp()
    intphi = (arb.pi().sqrt()/Sa)*(1/(4*Sa*Sa)).exp()*((Sa*lX/2-1/(2*Sa)).erfc())
    TAIL = THETA*(arb(X)*phiX+intphi); g0f = Sa/(2*arb.pi().sqrt())
def me(x):
    return [int(a) for a in x.man_exp()]
src = json.load(open(sys.argv[1]))
C = src['centres']; N = len(C); set_S(src['S']); NEAR = 6
t0 = time.time()
band = [[None]*NEAR for _ in range(N)]          # band[i][d] = entry (i, i + d)
for i in range(N):
    for d in range(NEAR):
        j = i + d
        if j < N:
            v = 2*pair_ball(C[i], C[j]); mb = mirror_bound(C[i], C[j])
            v = arb(v.mid(), v.rad()+mb.upper())
            band[i][d] = [me(v.mid()), me(v.rad())]
print('balls', round(time.time()-t0), 's', flush=True)
farrow = [arb(0)]*N                              # sum over |i - j| >= NEAR of the bound of |W_ij|
farmax = arb(0)
for i in range(N):
    for j in range(i+NEAR, N):
        A = (-(arb(C[i])-arb(C[j]))**2/(4*Sa*Sa)).exp(); m = (C[i]+C[j])/2
        br = 2*(1/(4*Sa*Sa)).exp()+(arb(2)+arb(m)).log()+5+g0f*(arb.pi().log()+2*arb(float(WQ.sum())*1.01)+2*TAIL)
        e = arb((2*A*br+mirror_bound(C[i], C[j])).upper())
        farrow[i] = farrow[i] + e; farrow[j] = farrow[j] + e
        if e.upper() > farmax.upper(): farmax = e
json.dump(dict(T=src['T'], S=src['S'], N=N, NEAR=NEAR, centres=C, band=band,
               farrow=[me(arb(x.upper()).mid()) for x in farrow], farmax=float(farmax.upper()),
               seconds=round(time.time()-t0)),
          open(os.path.join(HERE, 'results', 'export_long_T%d_N%d.json' % (int(src['T']), N)), 'w'))
print('done', round(time.time()-t0), 's', 'max far row', max(float(x.upper()) for x in farrow), flush=True)
