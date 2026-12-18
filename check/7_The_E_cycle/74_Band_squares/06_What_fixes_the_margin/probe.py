import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import numpy as np
from lib import *
from idea12 import riccati_states
S,C,zs=setup(1e9,360); W,F=W_zero(C,S,zs); B=band(W)
ev,V=np.linalg.eigh(B); v=V[:,0]; i=np.argmax(abs(v))
print('lamB',ev[:3],'lamW',np.linalg.eigvalsh(W)[:2],'loc wheel',i,'centre',C[i])
print('spacings near', np.round(np.diff(C[i-4:i+5]),3), 'S',S)
print('zeros near', np.round(zs[(zs>C[i]-3)&(zs<C[i]+3)]-C[i],3))
print('|v| top', np.round(abs(v[i-5:i+6]),3))
for lo in (i-12,i-6):
    sub=B[lo:lo+24,lo:lo+24]; print('lam band sub window',lo,np.linalg.eigvalsh(sub)[0])
