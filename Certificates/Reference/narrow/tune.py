from stable import *
def tune(L,p,K=2,step=0):
    path=Path(f"../tmp/narrow/shullcot{L}_{p}.npy")
    H=np.load(path)[:21]
    old=Robust(20,3,False,True,True)
    B0=np.load(path)[old.B]
    m=Robust(20,K,False,True,True)
    cols=np.r_[m.B,m.A,m.mu,m.tr]
    obj=np.r_[2*np.pi,.5*np.array([50-2*L+p,2*L-2*p,p]),np.zeros(2*(K+1))]
    H0=351*H[0]-13.5*H[1:].sum()-U
    n=48
    X=m.grid(n)
    X=X[m.valid(X)]
    W,w=m.rows(X)
    b=w-W[:,m.H]@H
    Z=W[:,cols].copy()
    del W
    extra=-np.eye(len(cols))[np.array([2])]
    extra[:,1]=1
    extra=np.vstack([extra, np.r_[0,-1,2,-1,np.zeros(2*(K+1))]]) # enforce p bonus >=0
    bounds=[(B0-.005,B0+.005)]+[(None,None)]*3+[(0,.15)]*(2*K+2)
    M=np.arange(len(X))[::16]
    Y=np.zeros((0,len(cols)));q=np.empty(0)
    for it in range(13):
        sol=linprog(-obj,np.vstack([Z[M],extra,Y]),np.r_[b[M],0,0,q],bounds=bounds,method='highs',options={'dual_feasibility_tolerance':1e-8,'primal_feasibility_tolerance':1e-9,'threads':1})
        if not sol.success:print(sol.message);return
        v=sol.x
        y=Z@v-b
        I=np.argsort(y)[-30:]
        M=np.unique(np.r_[M,I])
        for a in range(3):
            use=X[:,3]==a
            x=X[use][np.argmax(y[use])]
            w0=x[3]
            def ff(r):
                T=np.array([np.r_[r,w0]])
                W,f=m.rows(T)
                return (f-W[:,m.H]@H-W[:,cols]@v)[0]
            rs=minimize(ff,x[:3],bounds=[(.9,1.086)]*a+[(.581,.9)]*(3-a),method='L-BFGS-B',tol=1e-12)
            if rs.fun < -1e-9 and m.valid(np.array([np.r_[rs.x,w0]]))[0]:
                W,f=m.rows(np.array([np.r_[rs.x,w0]]))
                Y=np.vstack([Y,W[:,cols]]);q=np.r_[q,f-W[:,m.H]@H]
    print('tune',L,p,'surplus',H0+obj@v,'vals',v,'maxgap',max(y))
    print("losses",[(w,np.max(y[X[:,3]==w]),X[X[:,3]==w][np.argmax(y[X[:,3]==w])])for w in range(3)])
    np.save(f'../tmp/narrow/f{L}_{p}',np.r_[H,v])
if __name__=="__main__":
    for a in sys.argv[1:]:
        L,p=map(int,a.split('_'));tune(L,p)
