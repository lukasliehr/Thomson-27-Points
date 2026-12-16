"""Constraint on a crossed contact whose endpoints are both common contacts."""
from math import isqrt
import json
import numpy as np
from cross_energy import HERE, Q, require, prove_lp, make_forms, get_h, S, bound, tab, impossible
from check import bern,x

LO=Q(581,1000)
HI=Q(9,10)
T=2**20

def weights(n):
    W=[]
    lengths=[LO+i*i*(3*n-2*i)*(HI-LO)/n**3 for i in range(n+1)]
    for a,b in zip(lengths,lengths[1:]):
        d,e=bern(x**3,a,b,33),bern(x**5,a,b,33)
        section=[]
        for u,v in zip(d,e,strict=True):
            l=(v/u-a*a)/(b*b-a*a)
            require(0<=l<=1)
            section.append([int(((1-l)*T).floor()),int((l*T).floor())])
        W.append(section)
    return np.array(W,dtype=np.int64),lengths

def altitude(t,lengths):
    Z=[]
    for r in lengths:
        u=1-r*r/2
        row=[]
        for s in lengths:
            v=1-s*s/2
            z=1-(u*u+v*v-2*t*u*v)/(1-t*t)
            require(0<z<=1)
            row.append(isqrt(int((z*T*T).floor())))
        Z.append(row)
    return np.asarray(Z,dtype=np.int64)

def marks(C,A,z,W,lam):
    H,V,I,rr=tab(A,LO,HI,len(W))
    n=len(W)
    require(rr==[(LO+i*i*(3*n-2*i)*(HI-LO)/n**3)**2 for i in range(n+1)])
    M=H@V.T+I[:,None]
    P=M+M.T
    require(S==2**24 and 0<=lam<=3 and T**3==2**60)
    # Nonnegative interpolation weights sum to at most T. Both matrix products
    # therefore have partial sums bounded by T^3.
    W0,W1=W[:,:,0],W[:,:,1]
    v=(W0[:,:,None]*z[:-1,None,:]+W1[:,:,None]*z[1:,None,:]).reshape(len(P),-1)
    floors=[]
    for i in range(len(W)):
        L=v[:,i,None]*W0[i]+v[:,i+1,None]*W1[i]
        a=P[:,34*i:34*(i+1)]+(L//(2**36))*int((lam*S).floor())
        floors.append(int(a.min()))
    return C+Q(min(floors),S*S)-lam*Q(45,100)

def run(data,d0,d1,record,n=32,n0=24):
    p=[Q(z,data["scale"]) for z in data["p"]]
    k,c,L,h=record
    require(9000<=d0<d1==k and all(type(z) is int for z in [k,c,L,*h]))
    d,e=Q(d0,10000),Q(d1,10000)
    forms=make_forms(p,get_h(p,[Q(z,10**14) for z in h]),Q(c,10**14),d,e)
    W,lengths=weights(n)
    a,b=altitude(1-e*e/2,lengths),altitude(1-d*d/2,lengths)
    res=[]
    for (C,A),z in zip(forms,[a,(a+b)//2,b],strict=True):
        x0=bound(C,A,LO,n0,HI)
        x1=marks(C,A,z,W,Q(L,10**14))
        res.append(23*x0+2*x1)
    print(d0,d1,n,n0,[float(v) for v in res],flush=True)
    return min(res)

if __name__=="__main__":
    data=json.loads((HERE.parent/"zonal"/"certificate.json").read_text())
    prove_lp([Q(z,data["scale"]) for z in data["p"]])
    for d0,d1 in [(9000,9030),(9030,9050)]:
        record=json.loads((HERE/f"double{d1}.json").read_text())
        surplus=run(data,d0,d1,record,24,24)
        require(surplus>0)
        if d1==9030:
            require(surplus>Q(record[2],10**14)*Q(2,1000))
    print("PASS. A nonedge with exactly two adjacent common contacts has chord > 0.905.")
    require(impossible(9020,e=9020))
    print("PASS. The graph of all chords at most 0.902 has no crossings.")
