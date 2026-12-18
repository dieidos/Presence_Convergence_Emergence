# Theorem B witness with two wheels: Q = <G, G> on the primes side and on the zeros side, with and without one fake off-line quadruplet.
import os, sys
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from common import *
def g(z,S): return np.exp(-z**2/(2*S*S))
def Gt(z,g0,eta,S):   # G = F_{g0+eta} - F_{g0-eta}, F_c(z)=g(z-c)+g(z+c)
    return g(z-g0-eta,S)+g(z+g0+eta,S)-g(z-g0+eta,S)-g(z+g0-eta,S)
def Q_zeros(g0,eta,S,extra=None):
    q=sum(2*Gt(gm,g0,eta,S)**2 for gm in G_ZEROS)                 # each real zero and its conjugate
    if extra: q+=4*np.real(Gt(complex(g0,-extra),g0,eta,S)**2)      # off-line quadruplet at height g0
    return float(np.real(q))
def Q_primes(g0,eta,S):
    c1,c2=g0+eta,g0-eta
    W=lambda a,b: sum(weil_pair(x,y,S) for x in (a,-a) for y in (b,-b))
    return W(c1,c1)-2*W(c1,c2)+W(c2,c2)
G_ZEROS=np.load(os.path.join(HERE,"..","..","..","data","gammas.npy"))
out=[]
for g0 in (17.6, 100.07, 230.0):
    d=np.min(np.abs(G_ZEROS-g0)); S=0.5; eta=S
    qp=Q_primes(g0,eta,S); qz=Q_zeros(g0,eta,S)
    row={"t0":g0,"dist":float(d),"Q_real_primes":qp,"Q_real_zeros":qz,"fake":{}}
    for dl in (0.1,0.01,0.001):
        row["fake"][str(dl)]=Q_zeros(g0,eta,S,dl)
    out.append(row); print(row)
# limit S -> 0 (zeros side): eta = pi S^2/(2 delta), the negative term dominates
print("\nLimit S->0, delta=0.01, t0=17.6:")
for S in (0.5,0.2,0.1,0.05,0.03):
    dl=0.01; eta=min(S,np.pi*S*S/(2*dl))
    print(f"  S={S}: real Q={Q_zeros(17.6,eta,S):.3e}   Q with fake zero={Q_zeros(17.6,eta,S,dl):.3e}")
json.dump(out,open(os.path.join(HERE,"witness_theorem_b.json"),"w"),default=float)
print("\nLimit S->0 at dense heights, delta=0.01:")
for g0 in (100.07,230.0):
    for S in (0.5,0.3,0.2,0.1,0.05):
        dl=0.01; eta=min(S,np.pi*S*S/(2*dl))
        print(f"  t0={g0} S={S}: real Q={Q_zeros(g0,eta,S):.3e}   Q with fake zero={Q_zeros(g0,eta,S,dl):.3e}")
