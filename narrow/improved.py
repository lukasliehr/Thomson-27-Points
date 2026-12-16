from roles import *
def star_detail(q,p):
    out=[]
    for d in range(3,8):
        for a,b,e,c,s in product(range(min(d,q)+1),range(min(d,q)+1),range(min(d,p)+1),range(min(d,p)+1),range(min(d,p)+1)):
            g=a+b+c+e+s
            if g>d or a+b>q or c+e+s>p:continue
            if d==3 and g<2 or d==6 and g>3 or d==7 and g>1:continue
            out.append((d,d-g,a,2*b,e,2*c,s,c,s))
    return np.array(sorted(set(out)))
class Detail(Role):
    def __init__(self,q,p,nclass=6,D=20,K=2,spread=.32,variable=False,select=None):
        super().__init__(q,p,nclass,D,K,spread)
        self.variable=variable
        if variable:
            self.profiles=allprofiles()
            self.profiles=self.profiles[(self.profiles[:,5]<=q)&(self.profiles[:,6]==p)]
        if select is not None:self.profiles=self.profiles[select(self.profiles)]
        self.Ks=star_detail(q,p)
        self.Ks=self.Ks[np.max(self.profiles[:,self.Ks[:,0]-3],axis=0)>0]
        self.alpha=np.array([1.13,1.59,.898,1.59,.898,.898,.825,1.31])
        y=2*np.pi-self.Ks[:,1:]@self.alpha
        gaps=self.Ks[:,0]-self.Ks[:,1]
        labels=np.clip(np.rint(y/spread).astype(int)+nclass//2,0,nclass-1)
        classes=[(k,int(g==1))for k,g in zip(labels,gaps)]
        self.keys=sorted(set(classes));self.ki=np.array([self.keys.index(v)for v in classes])
        self.J=len(self.keys)
        self.var=np.arange(10*self.J).reshape(self.J,10)+self.oldsize
        self.θ=self.oldsize+10*self.J+np.arange(5)
        self.val=self.θ[-1]+1
        self.size=self.val+1
        self.bounds=self.bounds[:self.oldsize]
        self.bounds[self.tr.start:self.tr.stop]=[(-.1,.1)]*self.tail
        for label,g in self.keys:
            self.bounds+=[(-.25,.25)]*8+[(-.1,.1),(0,1 if g==1 else 0)]
        self.bounds+=[(-.5,.5)]*5+[(None,None)]
        mid=np.argmin([abs(i-nclass//2)for i,g in self.keys])
        for k in self.var[mid,[0,1,3,6,8]]:self.bounds[k]=(0,0)
        if p==0:self.bounds[self.tr.start:self.tr.stop]=[(0,0)]*self.tail
    def fixed(self):
        K,A=self.Ks,self.profiles
        V=np.zeros((len(K)+len(A),self.size))
        I=np.arange(len(K))
        V[I,self.θ[K[:,0]-3]]=1
        V[I[:,None],self.var[self.ki,:9]]=-np.column_stack([K[:,1:],np.full(len(K),2*np.pi)])
        V[len(K):,self.val]=1
        V[np.ix_(np.arange(len(K),len(V)),self.θ)]=-A[:,:5]
        obj=np.zeros(self.size)
        obj[self.H]=np.r_[351,-13.5*np.ones(self.D)]
        obj[self.B]=2*np.pi
        L=A[:,5]+2*A[:,6]
        V[len(K):,self.A]=-np.column_stack([50-2*L+A[:,6],2*L-2*A[:,6],A[:,6]])
        obj[self.val]=.5
        return obj,V
    def role(self,w):
        return np.array([[0,0,0],[1,2,2],[7,7,6],[3,4,5]],dtype=int)[w]
    def grid(self,n):
        X=super().grid(n)
        ear=X[X[:,3]==1]
        if self.q==0:X=X[X[:,3]!=1]
        if self.p:
            M=ear.copy();M[:,3]=3
            X=np.vstack([X,M,M[:,[0,2,1,3]]])
        return X
    def valid(self,M):
        X=M.copy();X[X[:,3]==3,3]=1
        return super().valid(X)
    def eval(self,M,z=None):
        X=M[:,:4].copy()
        tag=X[:,3].astype(int)
        X[tag==3,3]=1
        V,w=Robust.rows(self,X)
        V[tag==1,self.tr]=0
        W=X[:,3].astype(int)
        R=self.role(tag)
        a=angles(X[:,:3]);I=np.arange(len(X))
        f=np.maximum(.71-X[:,:3],0)**2
        f=(f.sum(1,keepdims=True)-f)*np.where(W[:,None]==0,1,-1)
        if z is None:labels=M[:,4:7].astype(int)
        else:labels=np.zeros_like(R)
        for k in range(3):
            if z is not None:labels[:,k]=np.argmax(z[self.var[:,R[:,k]]]+z[self.var[:,8],None]*a[:,k]+z[self.var[:,9],None]*f[:,k],axis=0)
            V[I,self.var[labels[:,k],R[:,k]]]+=1
            V[I,self.var[labels[:,k],8]]+=a[:,k]
            V[I,self.var[labels[:,k],9]]+=f[:,k]
        if z is None:return V,w
        return V@z-w,labels
    def test(self,iters=55,verbose=True,n=20):
        obj,A=self.fixed()
        F,f=self.free(28)
        H,t=self.free(240)
        T=self.grid(n);T=T[self.valid(T)]
        T=T[T[:,3]<= (3 if self.p else 1)]
        M=self.grid(4);M=M[self.valid(M)]
        M=M[M[:,3]<= (3 if self.p else 1)]
        X=np.vstack([np.column_stack([M,np.full((len(M),3),j)]) for j in range(self.J)])
        best=None
        for it in range(iters):
            W,w=self.eval(X)
            V=np.vstack([A,F,W]);bounds=np.r_[np.zeros(len(A)),f,w]
            sol=linprog(-obj,V,bounds,bounds=self.bounds,method='highs',options={'dual_feasibility_tolerance':1e-8,'primal_feasibility_tolerance':1e-9,'threads':1})
            if not sol.success:print(sol.message);return
            v=sol.x
            z=obj@v-U
            b,labels=self.eval(T,v)
            y=H@v-t
            a=-sol.ineqlin.marginals[-len(M)*0-len(X):]
            gap=z-25*max(b.max(),0)-276*max(y.max(),0)
            if best is None or gap>best[0]:best=(gap,v.copy())
            if verbose:print(it,len(X),round(z,7),round(max(b),7),round(max(y),8),round(gap,6),sol.nit,flush=True)
            indices=np.concatenate([J[np.argsort(b[J])[-25:]] for J in [np.flatnonzero(T[:,3]==r) for r in range(4)]])
            extra=np.column_stack([T[indices],labels[indices]])
            if it>=3:
                active=np.argsort(a)[-55:]
                L=X[active,:4]
                dist=.02*.75**max(0,it-20)
                δ=dist*np.stack(np.meshgrid(*[np.linspace(-1,1,3)]*3)).reshape(3,-1).T
                r=L[:,None,:3]+δ[None,:,:]
                J=np.where(L[:,None,3:]==3,1,L[:,None,3:])>np.arange(3)[None,None,:]
                r=np.clip(r,np.where(J,.9,.581),np.where(J,1.086,.9))
                r=np.column_stack([r.reshape(-1,3),np.repeat(L[:,3],len(δ))]);r=r[self.valid(r)]
                if len(r):
                    val,k=self.eval(r,v)
                    I=np.argsort(val)[-60:]
                    extra=np.vstack([extra,np.column_stack([r[I],k[I]])])
            if it==iters-1:break
            X=np.unique(np.vstack([X[np.argsort(w-W@v)[:1700]],extra]),axis=0)
            f0=np.argsort(y)[-18:]
            F=np.vstack([F,H[f0]]);f=np.r_[f,t[f0]]
        print('ROLE',self.q,self.p,'z',z,'best',best[0],'β',np.round(v[self.var[:,8]],5),'short',np.round(v[self.var[:,9]],4),'B',v[self.B],'mu',v[self.mu],flush=True)
        if verbose:
            I=np.flatnonzero(a>1e-4)
            print(np.round(np.c_[X[I],a[I]*2],4))
            active=-sol.ineqlin.marginals[:len(self.Ks)]
            I=np.flatnonzero(active>1e-4)
            print('stars',np.round(np.c_[self.Ks[I],self.ki[I],active[I]*2],4))
        return v,best
if __name__=="__main__":
    for w in sys.argv[1:]:
        q,p=map(int,w[:2])
        m=Detail(q,p,variable=len(w)>2)
        v,best=m.test()
        np.save('../tmp/narrow/i'+w,v)
