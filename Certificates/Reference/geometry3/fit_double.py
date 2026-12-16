"""Numerical proposal for the opposite pair of two triangles sharing a contact."""
from fit_cross import p,HERE,basis,gram,Pool,sp,np,pi,clarabel,json

def propose(k,n=29,iters=4):
    d=k/10000
    t=1-d*d/2
    G=gram(t,p,3)
    B=np.linalg.inv(np.linalg.cholesky(G).T)
    K=len(G)
    C=1/d+12.5*(25*p[0]-sum(p))-287.302616
    q=np.r_[np.zeros(K),-(1+t)/d,-23,-2,0]
    P=sp.diags(np.r_[np.ones(K),np.zeros(4)],format="csc")
    settings=clarabel.DefaultSettings()
    settings.max_threads=1
    settings.verbose=False
    settings.tol_gap_abs=1.e-10
    settings.tol_gap_rel=1.e-10
    settings.tol_feas=1.e-10
    windows=np.array([[.581,2,.9,2],[.581,.9,.581,.9]])
    grid=.5-.5*np.cos(np.linspace(0,pi,n))
    X0=np.vstack([np.stack(np.meshgrid(l+(h-l)*grid,r+(s-r)*grid,[j])).reshape(3,-1).T
                  for j,(l,h,r,s) in enumerate(windows)])
    X0=X0[X0[:,0]<=X0[:,1]+1.e-10]
    X=X0.copy()
    for it in range(iters+1):
        X=np.unique(X,axis=0)
        r,s,j=X.T
        u=1-r*r/2
        v=1-s*s/2
        F=basis(t,u,v,p,3)@B
        stat=(v-t*u)/r**3+(u-t*v)/s**3
        z=np.sqrt(np.maximum(0,(1+2*t*u*v-t*t-u*u-v*v)/(1-t*t)))
        M=np.c_[-F,-stat,np.eye(2)[j.astype(int)],j*(.45-z)]
        M=np.vstack([M,np.r_[np.zeros(K+3),-1]])
        sol=clarabel.DefaultSolver(P,q,sp.csc_matrix(M),np.r_[1/r+1/s,0],
            [clarabel.NonnegativeConeT(len(M))],settings).solve()
        y=np.array(sol.x)
        gap=C-sol.obj_val
        if it==iters:break
        idx=np.argsort(np.asarray(sol.z)[:-1])
        delta=np.stack(np.meshgrid(*[np.linspace(-1,1,5)]*2,[0])).reshape(3,-1).T
        new=(X[idx[-40:],None,:]+delta*1.9/n*.38**it).reshape(-1,3)
        w=windows[new[:,2].astype(int)]
        new[:,0]=np.clip(new[:,0],w[:,0],w[:,1])
        new[:,1]=np.clip(new[:,1],w[:,2],w[:,3])
        X=np.vstack([X0,X[idx[-90:]],new])
    print(k,gap,y[K:],flush=True)
    c=round(1.e14*y[K])
    v=[round(1.e14*z) for z in B@y[:K]]
    row=[k,c,round(1.e14*y[-1]),v]
    (HERE/f"double{k}_generated.json").write_text(json.dumps(row))
    return row

if __name__=="__main__":
    with Pool(2) as pool:
        rows=pool.map(propose,[9030,9050],chunksize=1)
