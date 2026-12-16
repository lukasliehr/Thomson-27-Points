"""Numerical fitting for chords across a short nonedge."""
import json
import os
from pathlib import Path
import sys
for env in ["OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"]:
    os.environ[env]="1"
from multiprocessing import Pool
from math import pi
import numpy as np
import scipy.sparse as sp
import clarabel
from cross_energy import bounds
from direct import basis, gram

HERE=Path(__file__).parent.resolve()
data=json.loads((HERE.parent/"zonal"/"certificate.json").read_text())
p=np.array(data["p"])/data["scale"]

def propose(row,n=25,iters=4,override=None):
    a,b,u,v,d,e,h=row
    r0,r1,d1,d2,t1,t2,x=[v/10000 for v in row]
    d=r1
    t=1-d*d/2
    G=gram(t,p,3)
    B=np.linalg.inv(np.linalg.cholesky(G).T)
    K=len(G)
    C=1/d+12.5*(25*p[0]-sum(p))-287.302616
    q=np.r_[np.zeros(K),-(1+t)/d,-23,-1,-1]
    P=sp.diags(np.r_[np.ones(K),np.zeros(4)],format="csc")
    settings=clarabel.DefaultSettings()
    settings.max_threads=1
    settings.verbose=False
    settings.tol_gap_abs=1.e-10
    settings.tol_gap_rel=1.e-10
    settings.tol_feas=1.e-10
    windows=np.array([[.581,2,.581,2],[.581,d1,t1,x],[.581,d2,t2,.9]])
    if override is not None:
        windows[1:]=np.asarray(override)/1.e4
    grid=.5-.5*np.cos(np.linspace(0,pi,n))
    X0=np.vstack([np.stack(np.meshgrid(l+(h-l)*grid,r+(s-r)*grid,[j])).reshape(3,-1).T
                  for j,(l,h,r,s) in enumerate(windows)])
    X0=X0[(X0[:,2]>0)|(X0[:,0]<=X0[:,1]+1.e-10)]
    X=X0.copy()
    for it in range(iters+1):
        X=np.unique(X,axis=0)
        r,s,j=X.T
        u=1-r*r/2
        v=1-s*s/2
        F=basis(t,u,v,p,3)@B
        stat=(v-t*u)/r**3+(u-t*v)/s**3
        M=np.c_[-F,-stat,np.eye(3)[j.astype(int)]]
        sol=clarabel.DefaultSolver(P,q,sp.csc_matrix(M),1/r+1/s,
            [clarabel.NonnegativeConeT(len(M))],settings).solve()
        y=np.array(sol.x)
        gap=C-sol.obj_val
        if it==iters:break
        idx=np.argsort(np.asarray(sol.z))
        delta=np.stack(np.meshgrid(*[np.linspace(-1,1,5)]*2,[0])).reshape(3,-1).T
        new=(X[idx[-40:],None,:]+delta*1.9/n*.38**it).reshape(-1,3)
        w=windows[new[:,2].astype(int)]
        new[:,0]=np.clip(new[:,0],w[:,0],w[:,1])
        new[:,1]=np.clip(new[:,1],w[:,2],w[:,3])
        X=np.vstack([X0,X[idx[-90:]],new])
    print(row,gap,flush=True)
    c=round(1.e14*y[K])
    v=[round(1.e14*z) for z in B@y[:K]]
    return [row,c,v]

if __name__=="__main__":
    maxd,step=map(int,sys.argv[1:3])
    rows=bounds(maxd,step)
    with Pool(2) as pool:
        got=pool.map(propose,rows,chunksize=1)
    (HERE/f"proposals_{maxd}.json").write_text(json.dumps(got,indent=1)+"\n")
