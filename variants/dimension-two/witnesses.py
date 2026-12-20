"""Exact-rational regression cases for the affine disjunction, separate from proof."""
from fractions import Fraction as F
import json
from pathlib import Path
import sys
from skfd.proof.witness import Witness
from check import digest, require


def q(p):
    return 9 - sum(x*x for x in p)


def reading(model, x, p):
    if model == "flat":
        return sum((a-b)**2 for a,b in zip(x,p))
    a = 9 - sum(i*j for i,j in zip(x,p))
    require(q(x)>0 and q(p)>0 and a>0, "point outside the positive chart")
    return a*a / (q(x)*q(p))


def check(pin, model, u, v, points, expected):
    pts = [tuple(map(F, p)) for p in points]
    if model != "control":
        require(u!=v, "sites coincide")
        for x in pts:
            require(reading(model,x,u)==reading(model,x,v), "unequal readings")
    # Z between X,Y. X between Z,Y. Y between X,Z. The literal layer
    # requires the same s,t in both coordinate equations of one disjunct.
    orders = ((0,2,1),(2,0,1),(0,1,2))
    frames = [[[[str(pts[k][j]) for k in order]] for j in (0,1)] for order in orders]
    spec = {"schema":"skfd.witness.v1","sha256":pin,"vertices":["first","second"],
            "edges":[[0,1]],"extract":None,"rules":{"hcplane":"literal"},
            "layers":[{"name":"order","values":["Z","X","Y"],"allowed":[[0,1,2]]*2,
                       "maps":[[0,1,2]]},
                      {"name":"transport","literal":"literal","frames":frames}]}
    witness = Witness.read(json.dumps(spec).encode())
    witness.check(pin,["hcplane"])
    lit = next(row for row in witness.levels if row["name"]=="literal")
    ids = list(lit["survivors"])
    require(ids==expected, (model,ids,expected))
    solutions = {}
    for i in ids:
        step = lit["attempts"][i]
        s,t = map(F,step["weights"])
        p,m,r = (pts[k] for k in orders[i])
        require(s>=0 and t>=0 and s+t==1 and
                all(s*p[j]+t*r[j]==m[j] for j in (0,1)), "affine reconstruction")
        solutions["ZXY"[i]] = [str(s),str(t)]
    return {"model":model,"sites":[u,v] if model!="control" else None,
            "points":pts,"middle_to_weights":solutions}


def main():
    data=Path(sys.argv[1]).read_bytes()
    require(b"hcplane $p" in data and b"pp2indep $p" in data, "use the assembled direct database")
    pin=digest(data)
    rows = [
        ("disk",(0,0),(F(9,5),0),[(1,-2),(1,2),(1,1)],[0]),
        ("disk",(0,0),(0,F(9,5)),[(-2,1),(0,1),(1,1)],[2]),
        ("disk",(1,-1),(-1,1),[(0,0),(-1,-1),(1,1)],[1]),
        ("disk",(1,0),(-1,0),[(0,0),(0,0),(0,1)],[1,2]),
        ("flat",(0,0),(2,0),[(1,-2),(1,2),(1,1)],[0]),
        ("flat",(0,0),(0,2),[(0,1),(0,1),(0,1)],[0,1,2]),
        ("control",None,None,[(0,0),(2,2),(1,F(1,2))],[]),
    ]
    print(json.dumps({"sha256":pin,"tests":[check(pin,*r) for r in rows]},default=str,indent=2))

if __name__ == "__main__":
    main()
