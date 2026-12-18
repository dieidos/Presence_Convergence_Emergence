# Fetch Gram midpoints (N wheels) and all zeros (mpmath, all below 3e12 hence verified on the line)
# covering [C0-12S, C_{N-1}+12S] for a stretch starting at height T. Cached to zeros/T.json.
import mpmath as mp, numpy as np, json, sys, time, os
mp.mp.dps=25
T=float(sys.argv[1]); N=int(sys.argv[2]) if len(sys.argv)>2 else 80
out=os.path.join(os.path.dirname(os.path.abspath(__file__)),'zeros','%g.json'%T)
os.makedirs(os.path.dirname(out), exist_ok=True)
t0=time.time(); S=0.55*2*np.pi/np.log(T/(2*np.pi))
m0=int(mp.floor(mp.siegeltheta(T)/mp.pi))
g=[float(mp.grampoint(m)) for m in range(m0,m0+N+1)]
C=[(g[i]+g[i+1])/2 for i in range(N)]
lo,hi=C[0]-12*S,C[-1]+12*S
n=m0+1; z=float(mp.zetazero(n).imag)
while z>lo: n-=1; z=float(mp.zetazero(n).imag)
zs={n:z}
while z<hi:
    n+=1; z=float(mp.zetazero(n).imag); zs[n]=z
idx=sorted(zs); json.dump(dict(T=T,S=S,N=N,gram=g,centres=C,zero_index=idx,zeros=[zs[i] for i in idx],seconds=time.time()-t0),open(out,'w'))
print(T,len(zs),round(time.time()-t0),'s',flush=True)
