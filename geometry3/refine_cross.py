"""Fit two outer short-edge tests and then a range of middle-edge tests."""
from fit_cross import propose, Pool, HERE, json, sys
from cross_energy import bounds, first, impossible


def inner(d,s0,u0,step):
    a0=5810
    rmax=first(5810,6800,lambda p:impossible(d,p))
    high=first(5810,6800,lambda p:impossible(d,p,s0,u0))
    hi=first(9000,11000,lambda w:impossible(d,v=w))
    e=10000-first(1000,2000,lambda p:impossible(d,e=10000-p))
    side0=[[5810,s0,0,0,0,0,d],[[a0,rmax,9536,d],[e,9000,9000,hi]]]
    side1=[[5810,u0,0,0,1,0,d],[[a0,rmax,e,9000],[9536,d,9000,hi]]]
    work=[side0,side1]
    for r in range(5810,high,step):
        s=first(s0,7300,lambda x:impossible(d,r,x,u0))
        u=first(u0,7300,lambda x:impossible(d,r,s0,x))
        l=10000-first(10000-d,1000,lambda x:impossible(10000-x,r,s0,u0))
        e=10000-first(1000,2000,lambda x:impossible(d,r,s0,u0,e=10000-x))
        work.append([[r,min(r+step,high),s,u,l,e,d],[[s0,s,l,d],[u0,u,e,9000]]])
    return work


def one(task):
    return propose(task[0],override=task[1])


if __name__=="__main__":
    d,s0,u0,step=map(int,sys.argv[1:5])
    work=inner(d,s0,u0,step)
    with Pool(2) as pool:
        rows=pool.map(one,work,chunksize=1)
    (HERE/f"refined_{d}_{s0}_{u0}.json").write_text(json.dumps(rows,indent=1))
