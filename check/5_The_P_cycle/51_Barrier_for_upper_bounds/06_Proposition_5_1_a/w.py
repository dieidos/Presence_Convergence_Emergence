import numpy as np, math, json, os
from scipy.special import erfc
HERE=os.path.dirname(os.path.abspath(__file__))
# prime powers up to N with Lambda
def sieve(N):
    s=np.ones(N+1,bool); s[:2]=False
    for i in range(2,int(N**.5)+1):
        if s[i]: s[i*i::i]=False
    return np.nonzero(s)[0]
N=10**7
P=sieve(N); q=[];lp=[]
for p in P:
    v=int(p); l=math.log(p)
    while v<=N: q.append(v); lp.append(l); v*=int(p)
q=np.array(q,float); lp=np.array(lp); LQ=np.log(q)
psiN=lp.sum()
def B(S):
    """rigorous upper bound for sum_n Lambda(n) n^-1/2 exp(-S^2 log^2 n/4)  (tail via psi(x)<=1.03883x, Rosser-Schoenfeld)"""
    head=np.sum(lp/np.sqrt(q)*np.exp(-(S*LQ)**2/4))
    phiN=N**-0.5*math.exp(-(S*math.log(N))**2/4)
    I=math.exp(1/(4*S*S))*math.sqrt(math.pi)/S*erfc(S/2*(math.log(N)-1/S**2))/2*2  # int_{logN}^inf e^{u/2-S^2u^2/4}du
    I=math.exp(1/(4*S*S))*(math.sqrt(math.pi)/S)*0.5*erfc(S/2*(math.log(N)-1/S**2))*2
    tail=-psiN*phiN+1.03883*(N*phiN+I)
    return head+max(tail,0)+1e-9
# check I formula: int_a^inf exp(-(S^2/4)(u-u0)^2)du = (sqrt(pi)/S) * erfc(S/2 (a-u0))  ... (full gaussian integral = 2sqrt(pi)/S)
_SG=np.linspace(0.2,10,4901); _BG=None
def Bup(S):
    """conservative: B decreasing, so B(S) <= B(grid point just below S)"""
    global _BG
    if _BG is None:
        fn=os.path.join(HERE,'Bgrid.npy')
        if os.path.exists(fn): _BG=np.load(fn)
        else: _BG=np.array([B(s) for s in _SG]); np.save(fn,_BG)
    if S<_SG[0]: return B(S)
    i=np.searchsorted(_SG,S,side='right')-1
    return _BG[i]
def margin(S,c):
    """lower bound of 2sqrt(pi)/S * k_S(c) for c>=100, S<=10 (Theorem W)"""
    cm=c-10*S
    assert cm>2, 'Theorem W needs c > 10S + 2'
    arch=math.log(cm/2)-4/cm/cm-1e-30*(1+math.log(c))
    poles=2*math.exp(max((0.25-c*c)/S**2,-700.0))*2*math.sqrt(math.pi)/S
    return arch-math.log(math.pi)-2*Bup(S)-poles
def S0(c):
    lo,hi=0.05,10
    if margin(hi,c)<=0: return None
    for _ in range(60):
        m=(lo+hi)/2
        if margin(m,c)>0: hi=m
        else: lo=m
    return hi
if __name__=='__main__':
    out={}
    for S in [0.3,0.4,0.5,0.6,0.7,0.8,1,1.5,2,3]:
        out[f"B({S})"]=B(S)
        print("B",S,B(S), " asymptotic 2sqrt(pi)/S e^{1/4S^2} =",2*math.sqrt(math.pi)/S*math.exp(1/(4*S*S)))
    for c in [1e3,1e4,1e6,1e9,3e12-1000,1e13,1e20,1e50,1e100,1e300]:
        s=S0(c); out[f"S0({c:g})"]=s; print("S0(%g)="%c, s)
    # monotonicity of B on a grid
    Ss=np.linspace(0.2,10,400); Bs=[B(s) for s in Ss]
    print("B decreasing on grid:", all(np.diff(Bs)<0))
    json.dump(out,open(os.path.join(HERE,"w.json"),"w"),indent=1)
