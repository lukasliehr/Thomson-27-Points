from improved import *
import time
class Strict(Detail):
    def __init__(self,q,D=29,K=2,spread=.44,variable=False):
        super().__init__(q,1,D=D,K=K,variable=variable)
        C=np.where(self.Ks[:,4]>0,1,np.where(self.Ks[:,5]>0,2,np.where(self.Ks[:,6]>0,3,0)))
        y=(2*np.pi-self.Ks[:,1:]@self.alpha)
        labels=np.clip(np.rint(y/spread).astype(int),-1,1)
        classes=list(zip(C,labels))
        self.keys=sorted(set(classes));self.ki=np.array([self.keys.index(v)for v in classes])
        self.J=len(self.keys)
        self.colors=[np.flatnonzero([i==j for i,u in self.keys])for j in range(4)]
        self.var=np.arange(10*self.J).reshape(self.J,10)+self.oldsize
        self.θ=self.oldsize+10*self.J+np.arange(5)
        self.val=self.θ[-1]+1
        self.fee=np.arange(9).reshape(3,3)+self.val+1
        self.size=self.val+10
        self.bounds=self.bounds[:self.oldsize]
        for c,b in self.keys:
            possible=[0,1,2]
            if c==1:possible.append(3)
            if c==2:possible.extend([4,6])
            if c==3:possible.extend([5,7])
            self.bounds+=[(-.25,.25) if j in possible else (0,0) for j in range(8)]+[(-.1,.1),(0,0)]
        self.bounds+=[(-.5,.5)]*5+[(None,None)]+[(-.08,.08),(-.15,.15),(-.4,.4)]*3
        self.bounds[self.g.start:self.c.stop]=[(0,0)]*(2*self.tail)
        self.bounds[self.H]=[(0,1.3)]*(self.D+1)
        self.bounds[self.A]=[(-4,4)]*3
        self.k0=self.g.start
        self.bounds[self.k0]=(0,.05)
        self.threshold=1.085
        self.pair={(1,2):0,(1,3):1,(3,3):2}
        self.patterns=[]
        for t in range(4):
            pats=[]
            for abc in product(range(4),repeat=3):
                if t==3 and abc!=(1,2,3) or t==2 and abc!=(3,3,2):continue
                if t<2:
                    if 0 not in abc:continue
                    if t==1 and min(abc[1:])>0:continue
                    nz=tuple(sorted(x for x in abc if x))
                    if len(nz)==2 and nz not in self.pair:continue
                pats.append(abc)
            self.patterns.append(pats)
    def valid(self,T):
        # Deliberately enlarge each triangle domain to the whole chord cube.
        return np.ones(len(T),dtype=bool)
    def free(self,n):
        A,b=super().free(n)
        r=1/b
        I=r*r<=self.threshold
        V=A[I].copy()
        V[:,self.k0]=self.threshold-r[I]**2
        return np.vstack([A,V]),np.r_[b,b[I]]
    def common(self,X):
        x=X[:,:4].copy()
        tag=x[:,3].astype(int)
        x[tag==3,3]=1
        V,w=Robust.rows(self,x)
        V[tag==1,self.tr]=0
        # γ(d) on short chords and long diagonals of quadrilaterals
        r=x[:,:3]
        short=np.arange(3)[None,:]>=x[:,3,None]
        G=np.where(short,(10*np.maximum(r-.8,0))**2,np.where(tag[:,None]==1,(1-((1.086-r)/.186)**5),0))
        x0=self.threshold+3*r*r-2*np.sum(r*r,axis=1,keepdims=True)
        adj=2*np.maximum(self.threshold+r*r-.9**2-3*.581**2,0)*short*(tag[:,None]>0)
        V[:,self.k0]=-np.sum(G*(x0-adj),axis=1)
        return V,w
    def rows(self,M):
        V,w=self.common(M)
        tag=M[:,3].astype(int)
        R=self.role(tag)
        a=angles(M[:,:3]);I=np.arange(len(M))
        labels=M[:,4:7].astype(int)
        colors=np.array([c for c,b in self.keys])[labels]
        for k in range(3):
            V[I,self.var[labels[:,k],R[:,k]]]+=1
            V[I,self.var[labels[:,k],8]]+=a[:,k]
            pair=np.sort(colors[:,[(k+1)%3,(k+2)%3]],axis=1)
            for p,f in self.pair.items():
                J=np.flatnonzero((pair==p).all(1)&((tag<2)|((tag==2)&(k==2))|((tag==3)&(k!=0))))
                r=M[J,k]-.67
                V[np.ix_(J,self.fee[f])]+=np.c_[np.ones(len(J)),r,r*r]*np.where(tag[J,None]<2,-1,1)
        return V,w
    def cuts(self,T,v,limit,init=False):
        V,w=self.common(T)
        tag=T[:,3].astype(int)
        R=self.role(tag)
        a=angles(T[:,:3])
        base=V@v-w
        scores=np.zeros((4,len(T),3));label=np.zeros_like(scores,dtype=int)
        for c,J in enumerate(self.colors):
            for k in range(3):
                vals=v[self.var[:,R[:,k]]][J]+v[self.var[J,8],None]*a[:,k]
                h0=np.argmax(vals,axis=0)
                scores[c,:,k]=vals[h0,np.arange(len(h0))]
                label[c,:,k]=J[h0]
        r=T[:,:3]-.67
        fee=v[self.fee[:,0,None,None]]+r*v[self.fee[:,1,None,None]]+r*r*v[self.fee[:,2,None,None]]
        extras=[];worst=np.full(4,-100.)
        for t,pats in enumerate(self.patterns):
            I=np.flatnonzero(tag==t)
            if not len(I):continue
            for abc in pats:
                y=base[I].copy()
                for k,c in enumerate(abc):
                    y+=scores[c,I,k]
                    f=self.pair.get(tuple(sorted([abc[(k+1)%3],abc[(k+2)%3]])))
                    if f is not None and (t<2 or (t==2 and k==2) or (t==3 and k!=0)):y+=(1 if t>=2 else -1)*fee[f,I,k]
                worst[t]=max(worst[t],max(y))
                pick=np.argpartition(y,-min(limit,len(I)))[-limit:]
                J=I[pick if init else pick[y[pick]>1e-8]]
                if len(J):
                    extras.append(np.column_stack([T[J],*[label[c,J,k]for k,c in enumerate(abc)]]))
        return (np.vstack(extras) if extras else np.empty((0,7))),worst
    def solve(self,iters=50,verbose=True,n=16):
        obj,A=self.fixed()
        F,f=self.free(28)
        H,t=self.free(240)
        T=self.grid(n);T=T[self.valid(T)]
        M=self.grid(4);M=M[self.valid(M)]
        X=self.cuts(M,np.zeros(self.size),3,init=True)[0]
        # ensure all angular classes receive a first sample
        x1=[]
        for row in X:
            x1.extend([np.r_[row[:4],*[self.colors[self.keys[int(j)][0]][k%len(self.colors[self.keys[int(j)][0]])] for j in row[4:]]] for k in range(3)])
        X=np.unique(np.vstack([X,*x1]),axis=0)
        best=None
        np.random.seed(410)
        dense=self.grid(42)
        if self.q==0:dense=dense[dense[:,3]!=1]
        previous=np.zeros((0,7))
        
        start=time.monotonic()
        for it in range(iters):
            W,w=self.rows(X)
            V=np.vstack([A,F,W]);bounds=np.r_[np.zeros(len(A)),f,w]
            sol=linprog(-obj,V,bounds,bounds=self.bounds,method='highs',options={'dual_feasibility_tolerance':1e-8,'primal_feasibility_tolerance':1e-9,'threads':1})
            if not sol.success:print(sol.message);return
            v=sol.x
            z=obj@v-U
            extra,worst=self.cuts(T,v,limit=3)
            y=H@v-t
            a=-sol.ineqlin.marginals[-len(X):]
            if it>=20:
                for t0 in range(4):
                    R=dense[dense[:,3]==t0]
                    if not len(R):continue
                    y0,w0=self.cuts(R,v,limit=2)
                    extra=np.vstack([extra,y0])
                    worst=np.maximum(worst,w0)
            if it>=3:
                active=np.argsort(a)[-55:]
                L=X[active,:4]
                dist=.02*.7**max(0,it-14)
                δ=dist*np.stack(np.meshgrid(*[np.linspace(-1,1,3)]*3)).reshape(3,-1).T
                r=L[:,None,:3]+δ[None,:,:]
                J=np.where(L[:,None,3:]==3,1,L[:,None,3:])>np.arange(3)[None,None,:]
                r=np.clip(r,np.where(J,.9,.581),np.where(J,1.086,.9))
                r=np.column_stack([r.reshape(-1,3),np.repeat(L[:,3],len(δ))]);r=r[self.valid(r)]
                if len(r):
                    extra1,worst1=self.cuts(r,v,limit=3)
                    extra=np.vstack([extra,extra1]);worst=np.maximum(worst,worst1)
            if it>=16:
                W0,w0=self.rows(extra)
                valid=W0@v-w0
                T1=extra[valid>1e-8][:,:4]
                if not len(T1):T1=X[np.argsort(a)[-20:],:4]
                for step in [.006,.003,.0015,.00075,.00035,.00016,.00008,.00004]:
                    δ=step*np.stack(np.meshgrid(*[np.linspace(-1,1,3)]*3)).reshape(3,-1).T
                    T2=T1[:,None,:3]+δ[None,:,:]
                    J=np.where(T1[:,None,3:]==3,1,T1[:,None,3:])>np.arange(3)[None,None,:]
                    rs=np.clip(T2,np.where(J,.9,.581),np.where(J,1.086,.9))
                    T2=np.column_stack([rs.reshape(-1,3),np.repeat(T1[:,3],len(δ))])
                    e2,w2=self.cuts(T2,v,limit=2)
                    if len(e2)==0:break
                    worst=np.maximum(worst,w2)
                    T1=e2[:,:4]
                    if step<.0002:extra=np.vstack([extra,e2])
            gap=z-25*max(worst.max(),0)-276*max(y.max(),0)
            if best is None or gap>best[0]:best=(gap,v.copy())
            if verbose:print(it,len(X),round(z,7),np.round(worst,6),round(gap,6),sol.nit,round(time.monotonic()-start,1),flush=True)
            if it==iters-1:break
            X=np.unique(np.vstack([X,extra]),axis=0)
            f0=np.argsort(y)[-18:]
            F=np.vstack([F,H[f0]]);f=np.r_[f,t[f0]]
        print('STRICT',self.q,'z',z,'best',best[0],'β',np.round(v[self.var[:,8]],5),'fee',np.round(v[self.fee],4),'B',v[self.B],'mu',v[self.mu],flush=True)
        if verbose:
            I=np.flatnonzero(a>1e-4)
            print(np.round(np.c_[X[I],a[I]*2],4))
            active=-sol.ineqlin.marginals[:len(self.Ks)]
            I=np.flatnonzero(active>1e-4)
            print('stars',np.round(np.c_[self.Ks[I],self.ki[I],active[I]*2],4))
        return v,best
if __name__=="__main__":
    for w in sys.argv[1:]:
        q=int(w[0])
        m=Strict(q,variable=len(w)>1)
        v,best=m.solve(iters=37)
        np.save('../tmp/narrow/precision'+w,v)
