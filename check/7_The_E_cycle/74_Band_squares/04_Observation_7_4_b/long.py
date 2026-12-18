# A long stretch certified in triples (T = 1000, 360 wheels by default), then the primes regenerated from the blocks alone.
# Usage: python long.py [T0] [N] [k]  ->  triples_rt_T<T0>_N<N>.json (k = 3, the default), triples_rt_T<T0>_N<N>_k<k>.json otherwise.
import os
import numpy as np, json, time, sys, mpmath as mp
HERE=os.path.dirname(os.path.abspath(__file__))
exec(open(os.path.join(HERE,'cert_triples.py'),encoding='utf-8').read().split("data=json.load")[0])
T0=float(sys.argv[1]) if len(sys.argv)>1 else 1000.0; N=int(sys.argv[2]) if len(sys.argv)>2 else 360
s=0.55; S=s*2*np.pi/np.log(T0/(2*np.pi)); set_S(S)
n0=int(mp.nzeros(T0)); g=[float(mp.grampoint(m)) for m in range(n0-1,n0+N)]
C=[(g[i]+g[i+1])/2 for i in range(N)]
t0=time.time(); NEAR=6; k=int(sys.argv[3]) if len(sys.argv)>3 else 3   # side of the squares
M={}
for i in range(N):
    for j in range(i,min(N,i+NEAR)):
        v=2*pair_ball(C[i],C[j]); mb=mirror_bound(C[i],C[j]); M[(i,j)]=arb(v.mid(),v.rad()+mb.upper())
print('balls',round(time.time()-t0),'s',flush=True)
mid=np.zeros((N,N))
for (i,j),v in M.items(): mid[i,j]=mid[j,i]=float(v.mid())
I_,J_=np.indices((N,N)); band=np.abs(I_-J_)<k
tau,Ps=sdp(np.where(band,mid,0.0),k); tau*=(1-1e-6)
ok=all(arb_pd(P) for _,P in Ps)
acc=np.zeros((N,N))
for a,P in Ps: acc[a:a+k,a:a+k]+=P
F2=arb(0); rows=[arb(0) for _ in range(N)]
for (i,j),v in M.items():
    dd=v-(arb(tau) if i==j else arb(0))-arb(float(acc[i,j]) if abs(i-j)<k else 0.0)
    dd=arb(dd.mid(),dd.rad()+3*abs(acc[i,j])*2.0**-52)
    mag=abs(dd).upper(); F2+=(1 if i==j else 2)*mag*mag
    rows[i]+=mag
    if i!=j: rows[j]+=mag
# beyond NEAR: rigorous crude bound of each entry
far=arb(0)
for i in range(N):
    for j in range(i+NEAR,N):
        A=(-(arb(C[i])-arb(C[j]))**2/(4*Sa*Sa)).exp(); m=(C[i]+C[j])/2
        br=2*(1/(4*Sa*Sa)).exp()+(arb(2)+arb(m)).log()+5+g0f*(arb.pi().log()+2*arb(float(WQ.sum())*1.01)+2*TAIL)
        e=2*A*br+mirror_bound(C[i],C[j]); far+=2*e*e; eu=e.upper(); rows[i]+=eu; rows[j]+=eu
F2+=far
rowmax=max(rows,key=lambda x: float(x.upper()))
nrm=arb(min(float(F2.sqrt().upper()),float(rowmax.upper())))
cert=arb(tau)-arb(float(rowmax.upper()))
print(dict(T=T0,S=S,N=N,k=k,blocks_pd=ok,tau=tau,frob=float(F2.sqrt().upper()),rowsum=float(rowmax.upper()),far=float(far.sqrt().upper()),certified_lower=float(cert.lower()),seconds=round(time.time()-t0)),flush=True)
json.dump(dict(T=T0,S=S,centres=C,tau=tau,blocks=[[a,P.tolist()] for a,P in Ps],certified_lower=float(cert.lower()),rowsum=float(rowmax.upper()),blocks_pd=ok,hypothesis="none on the libm (rtrig, log in balls, theta_X)"),open(os.path.join(HERE,'results',f'triples_rt_T{int(T0)}_N{N}'+('' if k==3 else f'_k{k}')+'.json'),'w'))
