from scalar import *
from scipy.optimize import minimize
class Robust(Tester):
    def __init__(self,D=20,K=3,opp=True,hull=False,cotan=False):
        super().__init__(D,K,opp,hull)
        self.cotan=cotan
    def rows(self,M):
        V,y=super().rows(M)
        if self.cotan:
            r=M[:,:3];w=M[:,3].astype(int)
            t=1-r*r/2
            x,b,z=t.T
            D=np.sqrt(1+2*x*b*z-x*x-b*b-z*z)
            V[:,self.mu]=0
            for i in [0,1]:
                W=lag(r[:,i],self.K)*(w[:,None]>i)
                num=(np.sum(r*r,axis=1)-2*r[:,i]**2)/np.prod(r[:,[j for j in range(3) if j!=i]],axis=1)
                V[:,self.mu]+=W*num[:,None]
        return V,y
    def free(self,n):
        r=np.linspace(.9,2,20*n)
        W=np.pad(h(r,self.D),((0,0),(0,self.size-self.D-1)))
        if not self.opp:return W,1/r
        X,Y=np.meshgrid(np.linspace(.9,1.086,n),np.linspace(.9,2,n*3))
        M=(Y>=X) if not self.hull else np.full(X.shape,True)
        X,Y=X[M],Y[M]
        A=np.pad(h(Y,self.D),((0,0),(0,self.size-self.D-1)))
        A[:,self.c]=lag(X,self.K)
        A[:,self.g]=-Y[:,None]**2*lag(X,self.K)
        return np.vstack([W,A]),np.r_[1/r,1/Y]
    def sol(self,L,p,iters=24,n=10,verbose=False):
        obj=np.zeros(self.size)
        obj[self.H]=np.r_[351,-13.5*np.ones(self.D)]
        obj[self.B]=2*np.pi
        obj[self.A]=.5*np.array([50-2*L+p,2*L-2*p,p])
        M=self.grid(n)
        F,f=self.free(15)
        H,t=self.free(160)
        T=self.grid(34);T=T[self.valid(T)]
        B,q=self.rows(T)
        bounds=self.bounds.copy()
        for i in range(self.mu.start,self.c.stop):
            bounds[i]=(max(bounds[i][0] or -2,-2) if bounds[i][0] is None else bounds[i][0],bounds[i][1] if bounds[i][1] is not None else .15)
        Extra=np.empty((0,4))
        for it in range(iters):
            M=M[self.valid(M)]
            W,w=self.rows(M)
            sol=linprog(-obj,np.vstack([W,F]),np.r_[w,f],bounds=bounds,method='highs',options={'dual_feasibility_tolerance':1e-8,'primal_feasibility_tolerance':1e-9,'threads':1})
            if not sol.success:print(sol.message);return
            v=sol.x
            z=-sol.fun-U
            b=B@v-q
            y=H@v-t
            if verbose:print(it,z,len(M),len(F),max(b),max(y),flush=True)
            a=-sol.ineqlin.marginals[:len(M)]
            I=np.flatnonzero(a>1e-6)
            if it+1==iters:break
            X=M[I,:]
            delta=np.stack(np.meshgrid(*[np.linspace(-1,1,5)]*3)).reshape(3,-1).T
            Y=X[:,None,:3]+delta[None,:,:]*(.33/n*.58**it)
            J=X[:,None,3:]>np.arange(3)[None,None,:]
            Y=np.clip(Y,np.where(J,.9,.581),np.where(J,1.086,.9))
            Y=-np.sort(-Y,axis=-1)
            M1=np.c_[Y.reshape(-1,3),np.repeat(X[:,3],len(delta))]
            extra=T[np.argsort(b)[-20:]]
            extra=extra[b[np.argsort(b)[-20:]]>1e-7]
            Extra=np.unique(np.vstack([Extra,extra]),axis=0)
            M=np.unique(np.vstack([M[np.argsort(w-W@v)[:350]],M1,Extra]),axis=0)
            use=np.argsort(y)[-50:]
            q0=F@v-f
            iu=np.argsort(q0)[-150:]
            F=np.vstack([F[iu],H[use]]);f=np.r_[f[iu],t[use]]
        print('MODEL',L,p,round(z,7),'B',round(v[self.B],4),'A',np.round(v[self.A],4),'mu',np.round(v[self.mu],4),flush=True)
        if verbose:
            print(np.c_[M[I],2*a[I]],flush=True)
            print('other',v[self.tr],v[self.c],v[self.g])
        return v,z
if __name__=="__main__":
    mode=sys.argv[1]
    m=Robust(20,3,'opp' in mode,'hull' in mode,'cot' in mode)
    for L,p in [(10,0),(6,3),(7,2),(9,1)]:
        v,z=m.sol(L,p,verbose=True)
        np.save('../tmp/narrow/'+mode+str(L)+'_'+str(p),v)
