"""Independent zero-side enclosure comparison; never sharpens the prime certificate."""
import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))  # sibling modules, also under python -I
import json
from pathlib import Path
from flint import arb,acb,ctx
from alicia_balls import shell_tail
ctx.prec=256
here=Path(__file__).resolve().parent
zs=list(acb.zeta_zeros(9939,122))
assert all(z.real==arb(1)/2 for z in zs)
L=((zs[0].imag+zs[1].imag)/2).mid()
U=((zs[-2].imag+zs[-1].imag)/2).mid()
assert L.zeta_nzeros()==9939 and U.zeta_nzeros()==10059
assert arb(10).zeta_nzeros()==0
x=arb('9878.218713195596715481518238918202175610')
S=arb('1.2')
cs=[x+arb(k)/5 for k in range(-7,8)]
tail=(9939*((arb(1)/4-(cs[0]-L)**2)/(S*S)).exp()
      +shell_tail(U,U-cs[-1],S)+shell_tail(arb(10),cs[0]+10,S))
Z=[]
for a in cs:
    row=[]
    for b in cs:
        m=(a+b)/2
        pref=(-((a-b)*(a-b))/(4*S*S)).exp()
        q=pref*sum(((-(sign*z.imag-m)*(sign*z.imag-m)/(S*S)).exp()
                    for z in zs[1:-1] for sign in (-1,1)),arb(0))
        row.append(q+arb(0,tail.upper()))
    Z.append(row)
EXPECTED=('prime_reference_10000000_256.json','prime_reference_10000000_512.json')   # the archived certificates
found=tuple(sorted(f.name for f in here.glob('prime_reference_*_*.json')))
assert found==EXPECTED,found
checks=[]
for name in EXPECTED:
    data=json.loads((here/name).read_text(encoding='utf8'))
    W=[[arb(data['W'][i][j]) for j in range(15)] for i in range(15)]
    overlaps=sum(W[i][j].overlaps(Z[i][j]) for i in range(15) for j in range(15))
    inside=sum(W[i][j].contains(Z[i][j]) for i in range(15) for j in range(15))   # zero-side ball inside the prime-side ball
    assert overlaps==225 and inside==225,(name,overlaps,inside)
    checks.append(dict(file=name,overlapping_entries=overlaps,zero_inside_prime_entries=inside))
print(json.dumps(dict(zero_tail=tail.str(40),files=len(checks),checks=checks),indent=2))
