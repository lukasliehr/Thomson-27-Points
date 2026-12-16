"""Three short sides in a crossed quadrilateral. Exact rational and Bernstein checks."""
import json
from pathlib import Path
import sys
from flint import fmpq as Q, fmpq_mat

HERE=Path(__file__).parent.resolve()
sys.path.insert(0,str(HERE.parent/"zonal"))
from check import require, get_h, make_forms, bound, prove_lp, S
sys.path.insert(0,str(HERE.parent/"links"))
from check_pair import tab

def impossible(d,r=5810,s=5810,u=5810,v=9000,e=9000):
    # The four rows bound the scaled arc coefficients and the norm ratio.
    # Use the first three to cancel the fourth with nonnegative multipliers.
    D,E=Q(d,10000)**2/2,Q(e,10000)**2/2
    R,S,U,V=[1-Q(t,10000)**2/2 for t in (r,s,u,v)]
    M=fmpq_mat([[D,U-R,1-D],[-D,V-S,1],[S-R,E,-S]])
    y=fmpq_mat([[U-V,E,V]])*M.inv()
    weights=y.tolist()[0]
    rhs=[U,V,E-1]
    return min(weights)>=0 and sum(a*b for a,b in zip(weights,rhs))<1

def first(lo,hi,f):
    # Only the true endpoint is used in the proof. No monotonicity assumed.
    require(f(hi))
    while hi-lo>1:
        mid=(lo+hi)//2
        if f(mid): hi=mid
        else:lo=mid
    return hi

def bounds(d,step):
    high=first(5810,6800,lambda r: impossible(d,r))
    out=[]
    for r in range(5810,high,step):
        s=first(5810,7300,lambda s:impossible(d,r,s))
        u=first(5810,7300,lambda u:impossible(d,r,5810,u))
        low=10000-first(10000-d,1000,lambda p:impossible(10000-p,r))
        e=10000-first(1000,2000,lambda p:impossible(d,r,e=10000-p))
        out.append([r,min(high,r+step),s,u,low,e,d])
    return out


def special(C,A,lo1,hi1,lo2,hi2):
    a,b,c,d=[Q(i,10000) for i in [lo1,hi1,lo2,hi2]]
    require(0<a<b<2 and 0<c<d<2)
    H,V,I,_=tab(A,a,b,2)
    M,D,J,_=tab(A,c,d,2)
    K=(H@D.T+I[:,None])+(M@V.T+J[:,None]).T
    return C+Q(int(K.min()), S*S)


def verified_layer(record,rectangles,p,n):
    row,c,values=record
    require(all(type(z) is int for z in [*row,c,*values]))
    a,b=row[:2]
    h=get_h(p,[Q(z,10**14) for z in values])
    forms=make_forms(p,h,Q(c,10**14),Q(a,10000),Q(b,10000))
    lower=min(23*bound(C,A,Q(581,1000),n)+sum(special(C,A,*q) for q in rectangles)
              for C,A in forms)
    print(row,"margin",float(lower),flush=True)
    return lower


def verify(rows,d,n):
    data=json.loads((HERE.parent/"zonal"/"certificate.json").read_text())
    p=[Q(z,data["scale"]) for z in data["p"]]
    prove_lp(p)
    # First exclude short peripheral sides. Entries in a row use units of 10^-4.
    s0,u0,r=5860,5900,5810
    require(rows[0][0][:2]==[5810,s0] and rows[1][0][:2]==[5810,u0])
    R=first(5810,6800,lambda p:impossible(d,p))
    V=first(9000,11000,lambda w:impossible(d,v=w))
    E=10000-first(1000,2000,lambda p:impossible(d,e=10000-p))
    require(impossible(d,R) and impossible(d,v=V) and impossible(d,e=E))
    require(impossible(9536))
    require(verified_layer(rows[0],[[5810,R,9536,d],[E,9000,9000,V]],p,n)>0)
    require(verified_layer(rows[1],[[5810,R,E,9000],[9536,d,9000,V]],p,n)>0)
    # Then mark the side between the two remaining vertices.
    for row,c,values in rows[2:]:
        require(all(type(z) is int for z in [*row,c,*values]))
        a,b,s,u,low,e,hi=row
        require(r==a and a<b<9000 and hi==d and low<hi)
        require(impossible(d,a,s,u0) and impossible(d,a,s0,u))
        require(impossible(low,a,s0,u0) and impossible(d,a,s0,u0,e=e))
        lower=verified_layer([row,c,values],[[s0,s,low,d],[u0,u,e,9000]],p,n)
        require(lower>0)
        r=b
    require(impossible(d,r,s0,u0))
    print("PASS. At chord <=",d/10000,"every crossed contact joins common contacts.")


if __name__=="__main__":
    verify(json.loads((HERE/"cross_energy.json").read_text()),9800,28)
