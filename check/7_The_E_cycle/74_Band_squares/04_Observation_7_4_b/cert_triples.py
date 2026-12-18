# Certificate in balls of the decomposition of the Weil form (adapted family, prime side) into
# positive blocks on three consecutive wheels. No assumption on the libm (cert_lib_rt.py, rtrig.py).
# Usage: python cert_triples.py windows|stretches  ->  cert_triples_rt_<which>.json
# Reads ../04_Observation_7_4_b/data/weil_scale.json.
import os
import numpy as np, json, time, sys, cvxpy as cp
HERE=os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE,'cert_lib_rt.py'),encoding='utf-8').read())
def set_S(Snew):
    global S,ARG,WQ,relW,Sa,phiX,intphi,TAIL,g0f
    S=Snew; ARG=(S*LQ)**2/4; WQ=lp/np.sqrt(q)*rexp_neg(ARG)
    relW=err_weight(float(ARG.max()))
    Sa=arb(S); phiX=arb(X)**arb(-0.5)*(-(Sa*lX)**2/4).exp()
    intphi=(arb.pi().sqrt()/Sa)*(1/(4*Sa*Sa)).exp()*((Sa*lX/2-1/(2*Sa)).erfc())
    TAIL=THETA*(arb(X)*phiX+intphi); g0f=Sa/(2*arb.pi().sqrt())
def ball_band(C,k):
    n=len(C); M={}
    for i in range(n):
        for j in range(i,min(n,i+k)):
            v=2*pair_ball(C[i],C[j]); mb=mirror_bound(C[i],C[j])
            M[(i,j)]=arb(v.mid(),v.rad()+mb.upper())
    return M
def offband_bound(C,k):
    # |W_ij| ≤ 2 e^{-(a-b)²/4S²}·[ 2e^{1/4S²}... ]: crude but rigorous bound of each off-band entry
    n=len(C); tot=arb(0)
    for i in range(n):
        for j in range(i+k,n):
            A=(-(arb(C[i])-arb(C[j]))**2/(4*Sa*Sa)).exp()
            m=(C[i]+C[j])/2
            br=2*(1/(4*Sa*Sa)).exp()+(arb(2)+arb(m)).log()+5+g0f*(arb.pi().log()+2*arb(float(WQ.sum())*1.01)+2*TAIL)
            e=2*A*br+mirror_bound(C[i],C[j])
            tot+=2*e*e
    return tot
def sdp(B,k,eps=1e-7):
    n=B.shape[0]; t=cp.Variable(); Ps=[]; Ssum=0
    for a in range(n-k+1):
        P=cp.Variable((k,k),PSD=True); Ps.append((a,P))
        E=np.zeros((n,k)); E[a:a+k,:]=np.eye(k); Ssum=Ssum+E@P@E.T
    cons=[B-t*np.eye(n)==Ssum]+[P>>eps*np.eye(k) for _,P in Ps]
    cp.Problem(cp.Maximize(t),cons).solve(solver='CLARABEL')
    return float(t.value),[(a,np.array(P.value)) for a,P in Ps]
def arb_pd(P):
    k=len(P); L=[[arb(0)]*k for _ in range(k)]
    for i in range(k):
        for j in range(i+1):
            s_=arb(float(P[i][j]))
            for t in range(j): s_-=L[i][t]*L[j][t]
            if i==j:
                if not s_>0: return False
                L[i][i]=s_.sqrt()
            else: L[i][j]=s_/L[j][j]
    return True
data=json.load(open(os.path.join(HERE, '..', '04_Observation_7_4_b', 'data', 'weil_scale.json')))
which=sys.argv[1] if len(sys.argv)>1 else 'windows'
out=[]; k=3; t0=time.time()
for w in data[which]:
    set_S(w['S']); C=w['centres']; n=len(C); Wf=np.array(w['w'])
    Mb=ball_band(C,n)
    mid=np.zeros((n,n)); rad=np.zeros((n,n))
    for (i,j),v in Mb.items(): mid[i,j]=mid[j,i]=float(v.mid()); rad[i,j]=rad[j,i]=float(v.rad())
    agree=float(np.max(np.abs(mid-Wf)))
    I_,J_=np.indices((n,n)); bandmask=np.abs(I_-J_)<k
    tau,Ps=sdp(np.where(bandmask,mid,0.0),k)
    tau=tau*(1-1e-6)
    ok=all(arb_pd(P) for _,P in Ps)
    # D = band(W) - tau I - sum P, in balls; Frobenius bound
    F2=arb(0)
    acc=np.zeros((n,n));
    for a,P in Ps: acc[a:a+k,a:a+k]+=P
    for (i,j),v in Mb.items():
        d=v-(arb(tau) if i==j else arb(0))-arb(float(acc[i,j]) if abs(i-j)<k else 0.0)
        # acc computed in floats: add its rounding (3 terms) to the ball
        d=arb(d.mid(),d.rad()+3*abs(acc[i,j])*2.0**-52)
        mag=abs(d).upper(); F2+=(1 if i==j else 2)*mag*mag
    cert=arb(tau)-F2.sqrt()
    lam=float(np.linalg.eigvalsh(Wf)[0])
    row=dict(T=round(w['T']),S=w['S'],wheels=n,blocks_pd=ok,tau=tau,frob=float(F2.sqrt().upper()),certified_lower=float(cert.lower()),lambda_min_float=lam,agree_float=agree,max_rad=float(rad.max()))
    out.append(row); print(row,flush=True)
json.dump(dict(k=k,X=X,hypothesis="none on the libm (rtrig, log in balls, theta_X)",rows=out,seconds=round(time.time()-t0)),open(os.path.join(HERE,'results',f'cert_triples_rt_{which}.json'),'w'),indent=1)
