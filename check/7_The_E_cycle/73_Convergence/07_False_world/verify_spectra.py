"""Check with python-flint the signs of the wheels on the small spectra of the received file.

    python verify_spectra.py finite_spectra.json

The file exposes the finite inputs and the announced signs. The ball function is the one of
control B2, which defines each coefficient and each ordinate as the given binary64.
"""
import argparse
import json
from pathlib import Path
from flint import arb, acb, ctx

def ball(zeros,k,d,center,control):
    left,right=arb(center-0.1),arb(center+0.1)
    scale=-1/(2*arb(0.2)**2)
    def wheel(z,c):
        return (scale*(z-c)**2).exp()+(scale*(z+c)**2).exp()
    v=arb(0)
    for i,g in enumerate(zeros):
        z=acb(arb(g),arb(d) if i==k and not control else 0)
        G=wheel(z,left)-wheel(z,right)
        v+=(2 if i==k else 1)*(G*G).real
    return v

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("spectra",type=Path)
    args=parser.parse_args()
    data=json.loads(args.spectra.read_bytes());ctx.prec=160
    counts={}
    for r in data["probes"]:
        zeros=data["windows"][r["window"]]
        signs=[]
        for control in (False,True):
            value=ball(zeros,r["k"],r["delta"],r["centre"],control)
            signs.append("Positive" if value>0 else "Negative" if value<0 else "Undecided")
        if signs!=[r["sign"],r["double_sign"]]:
            raise ValueError(f"discordant signs for {r['id']}: {signs}")
        counts[r["arm"]]=counts.get(r["arm"],0)+int(signs[0]=="Negative")
    print(json.dumps({"verified_signs":2*len(data["probes"]),"exclusions_by_arm":counts},ensure_ascii=False))
if __name__=="__main__":main()
