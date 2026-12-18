# Idea 12: nested dissection over wheels on the 3-band of the adapted Weil form (zero side; = prime side
# by the explicit formula).
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import numpy as np, json, time, sys, os
from lib import *
def layout(n,L):
    # [leaf L][sep 2][leaf L]...[leaf], separators = pairs of consecutive wheels
    seps=[]; i=L
    while i+2+L<=n: seps.append([i,i+1]); i+=2+L
    return seps
def schur(M,E,R):
    return M[np.ix_(R,R)]-M[np.ix_(R,E)]@np.linalg.solve(M[np.ix_(E,E)],M[np.ix_(E,R)])
def hier(B,L):
    n=len(B); seps=layout(n,L); allsep=sorted(sum(seps,[]))
    interior=[i for i in range(n) if i not in allsep]
    levels=[]
    # level 0: each leaf eliminated (leaves decouple given separators); record leaf pivot blocks
    leaves=[]; cur=[]
    for i in interior:
        if cur and i!=cur[-1]+1: leaves.append(cur); cur=[]
        cur.append(i)
    leaves.append(cur)
    lam0=[np.linalg.eigvalsh(B[np.ix_(lf,lf)])[0] for lf in leaves]
    M=schur(B,interior,allsep)      # one shot == leaf-by-leaf (leaves are independent given seps)
    idx={w:k for k,w in enumerate(allsep)}; S=[ [idx[a],idx[b]] for a,b in seps]
    def stats(M,S):
        diag=[np.linalg.eigvalsh(M[np.ix_(s,s)])[0] for s in S]
        cpl=[np.linalg.norm(M[np.ix_(S[k],S[k+1])],2) for k in range(len(S)-1)]
        return diag,cpl
    d,c=stats(M,S)
    levels.append(dict(level=0,eliminated=len(leaves),piv_min=float(min(lam0)),sep_diag_min=float(min(d)),
                       coupling_max=float(max(c)) if c else 0.0,lam_complement=float(np.linalg.eigvalsh(M)[0])))
    lev=1
    while len(S)>1:
        E=[w for k,s in enumerate(S) if k%2==1 for w in s]; Rk=[s for k,s in enumerate(S) if k%2==0]
        piv=[np.linalg.eigvalsh(M[np.ix_(s,s)])[0] for k,s in enumerate(S) if k%2==1]
        Rw=[w for s in Rk for w in s]; M=schur(M,E,Rw)
        S=[[2*k,2*k+1] for k in range(len(Rk))]
        d,c=stats(M,S)
        levels.append(dict(level=lev,eliminated=len(piv),piv_min=float(min(piv)),sep_diag_min=float(min(d)),
                           coupling_max=float(max(c)) if c else 0.0,lam_complement=float(np.linalg.eigvalsh(M)[0])))
        lev+=1
    final_w=[allsep[i] for i in Rw] if lev>1 else allsep
    return levels, M, final_w, seps
def sequential(B,keep):
    # eliminate every other wheel one at a time in natural order (Gaussian pivoting), record scalar pivots
    n=len(B); M=B.copy(); alive=list(range(n)); piv=[]
    for w in range(n):
        if w in keep: continue
        k=alive.index(w); p=M[k,k]; piv.append(p)
        M=M-np.outer(M[:,k],M[k,:])/p; M=np.delete(np.delete(M,k,0),k,1); alive.pop(k)
    return M, np.array(piv)
def riccati_states(B):
    n=len(B); Q=B[:2,:2].copy(); lq=[np.linalg.eigvalsh(Q)[0]]; piv=[]
    for k in range(2,n):
        c=np.array([B[k-2,k],B[k-1,k]]); d=B[k,k]; piv.append(d-c@np.linalg.solve(Q,c))
        J=np.zeros((3,3)); J[:2,:2]=Q; J[:2,2]=c; J[2,:2]=c; J[2,2]=d
        Q=J[1:,1:]-np.outer(J[1:,0],J[0,1:])/J[0,0]; lq.append(np.linalg.eigvalsh(Q)[0])
    return np.array(piv), np.array(lq)
if __name__=='__main__':
    out=[]
    cfg=[(1e3,[60,120,240,360]),(1e4,[60,120,240,360]),(1e5,[60,120,360]),(1e7,[60,120,360]),(1e9,[60,120,360]),(1.37e8,[120])]
    for T,Ns in cfg:
        S,C,zs=setup(T,max(Ns)); Wfull,_=W_zero(C,S,zs)
        for N in Ns:
            W=Wfull[:N,:N]; B=band(W); lamB=float(np.linalg.eigvalsh(B)[0])
            pv,lq=riccati_states(B)
            for L in (4,8):
                levels,Mh,keep,seps=hier(B,L)
                Ms,sp=sequential(B,set(keep))
                Md=schur(B,[i for i in range(N) if i not in keep],keep)
                rel=float(np.linalg.norm(Mh-Ms)/np.linalg.norm(Ms)); rel2=float(np.linalg.norm(Mh-Md)/np.linalg.norm(Md))
                row=dict(T=T,S=S,N=N,L=L,lam_band=lamB,lam_W=float(np.linalg.eigvalsh(W)[0]),riccati_min_pivot=float(pv.min()),
                         riccati_min_state=float(lq.min()),seq_min_pivot=float(sp.min()),levels=levels,
                         final_size=len(keep),rel_hier_vs_seq=rel,rel_hier_vs_direct=rel2)
                out.append(row)
                print('T %.3g N %d L %d lamB %.4f ricc_piv %.4f ricc_state %.4f | '%(T,N,L,lamB,pv.min(),lq.min())+
                      ' '.join('[%d: piv %.4f sepdiag %.4f cpl %.1e lamC %.4f]'%(l['level'],l['piv_min'],l['sep_diag_min'],l['coupling_max'],l['lam_complement']) for l in levels)+
                      ' | final %d rel(seq) %.1e rel(direct) %.1e'%(len(keep),rel,rel2),flush=True)
    json.dump(out,open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'idea12.json'),'w'),indent=1)
