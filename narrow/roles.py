from stable import *
from itertools import product
from pathlib import Path
import numpy as np
from functools import lru_cache
import sys
root=Path(__file__).resolve().parents[1]
def permitted(r):
    a,b,c,d,e,q,p=r
    f=q+p
    return 2*a<=4*q+5*p<=a*min(3,f)+b*min(4,f)+c*min(5,f)+d*min(3,f)+e*min(1,f) and a<=f*(f-1)
def allprofiles():
    data=np.loadtxt(root/'defects/faces.txt',dtype=int)
    return data[np.array([permitted(r) and 2*r[5]+7*r[6]<=19 for r in data])]
def stars(q,p):
    out=[]
    for d in range(3,8):
        for a,b,c,e in product(range(min(d,q+2*p)+1),range(min(d,q)+1),range(min(d,p)+1),range(min(d,2*p)+1)):
            g=a+b+c+e
            if g>d or g>q+p or c+e>p:continue
            if d==3 and g<2 or d==6 and g>3 or d==7 and g>1:continue
            # t,ear tip,ear shoulder,central tip,central shoulder
            out.append((d,d-g,a,2*b+2*c+e,c,e))
    return np.array(sorted(set(out)))
def angles(r):
    t=1-r*r/2
    v=np.sqrt(1-t*t)
    return np.arccos((t-np.roll(t,1,1)*np.roll(t,-1,1))/(np.roll(v,1,1)*np.roll(v,-1,1)))
class Role(Robust):
    def __init__(self,q,p,nclass=8,D=20,K=2,spread=.25,mult=1,select=None):
        super().__init__(D,K,False,True,True)
        self.oldsize=self.size
        self.q,self.p=q,p
        self.J=nclass
        self.profiles=allprofiles()
        self.profiles=self.profiles[(self.profiles[:,5]==q)&(self.profiles[:,6]==p)]
        if select is not None:self.profiles=self.profiles[select(self.profiles)]
        self.Ks=stars(q,p)
        self.Ks=self.Ks[np.max(self.profiles[:,self.Ks[:,0]-3],axis=0)>0]
        self.var=np.arange(6*self.J).reshape(self.J,6)+self.oldsize
        self.θ=self.oldsize+6*self.J+np.arange(5)
        self.val=self.θ[-1]+1
        self.size=self.val+1
        self.bounds[self.g.start:self.c.stop]=[(0,0)]*(2*self.tail)
        self.bounds[self.mu.start:self.mu.stop]=[(0,.2)]*self.tail
        self.bounds[self.tr.start:self.tr.stop]=[(0,.04)]*self.tail
        self.bounds[self.B]=(-3,0)
        self.bounds+=([(-.3,.3)]*5+[(-.12,.12)])*self.J+[(-1,1)]*5+[(None,None)]
        mid=nclass//2
        for k in self.var[mid,[0,1,3,5]]:self.bounds[k]=(0,0)
        self.alpha=np.array([1.13,1.59,.898,.825,1.31])
        self.weights=np.array([1,1.3,.7,.7,.7])
        y=(2*np.pi-self.Ks[:,1:]@self.alpha)/(self.Ks[:,1:]@self.weights)*6*mult
        self.ki=np.clip(np.rint(y/spread).astype(int)+mid,0,nclass-1)
    def fixed(self):
        K,A=self.Ks,self.profiles
        V=np.zeros((len(K)+len(A),self.size))
        I=np.arange(len(K))
        V[I,self.θ[K[:,0]-3]]=1
        V[I[:,None],self.var[self.ki]]=-np.column_stack([K[:,1:],np.full(len(K),2*np.pi)])
        V[len(K):,self.val]=1
        V[np.ix_(np.arange(len(K),len(V)),self.θ)]=-A[:,:5]
        obj=np.zeros(self.size)
        obj[self.H]=np.r_[351,-13.5*np.ones(self.D)]
        obj[self.B]=2*np.pi
        L=self.q+2*self.p
        obj[self.A]=.5*np.array([50-2*L+self.p,2*L-2*self.p,self.p])
        obj[self.val]=.5
        return obj,V
    def role(self,w):
        return np.array([[0,0,0],[1,2,2],[4,4,3]],dtype=int)[w]
    def eval(self,M,z=None):
        X=M[:,:4]
        V,w=super().rows(X)
        W=X[:,3].astype(int)
        R=self.role(W)
        a=angles(X[:,:3]);I=np.arange(len(X))
        if z is None:
            labels=M[:,4:].astype(int)
        else:
            labels=np.zeros_like(R)
        for k in range(3):
            if z is not None:
                labels[:,k]=np.argmax(z[self.var[:,R[:,k]]]+z[self.var[:,5],None]*a[:,k],axis=0)
            V[I,self.var[labels[:,k],R[:,k]]]+=1
            V[I,self.var[labels[:,k],5]]+=a[:,k]
        if z is None:return V,w
        return V@z-w,labels
    def test(self,iters=32,verbose=True,n=23):
        obj,A=self.fixed()
        F,f=self.free(28)
        H,t=self.free(240)
        T=self.grid(n);T=T[self.valid(T)]
        T=T[T[:,3]<= (2 if self.p else 1)]
        M=self.grid(6);M=M[self.valid(M)]
        M=M[M[:,3]<= (2 if self.p else 1)]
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
            a=-sol.ineqlin.marginals[-len(X):]
            gap=z-25*max(b.max(),0)-276*max(y.max(),0)
            if best is None or gap>best[0]:best=(gap,v.copy())
            if verbose:print(it,len(X),round(z,7),round(max(b),7),round(max(y),8),round(gap,6),sol.nit,flush=True)
            indices=np.argsort(b)[-70:]
            extra=np.column_stack([T[indices],labels[indices]])
            Xnew=[]
            if it>=3:
                active=np.argsort(a)[-20:]
                L=X[active,:4]
                dist=.028*.7**max(0,it-7)
                δ=dist*np.stack(np.meshgrid(*[np.linspace(-1,1,3)]*3)).reshape(3,-1).T
                r=L[:,None,:3]+δ[None,:,:]
                J=L[:,None,3:]>np.arange(3)[None,None,:]
                r=np.clip(r,np.where(J,.9,.581),np.where(J,1.086,.9))
                r=np.column_stack([r.reshape(-1,3),np.repeat(L[:,3],len(δ))]);r=r[self.valid(r)]
                if len(r):
                    val,k=self.eval(r,v)
                    I=np.argsort(val)[-45:]
                    extra=np.vstack([extra,np.column_stack([r[I],k[I]])])
            if it==iters-1:break
            X=np.unique(np.vstack([X,extra]),axis=0)
            f0=np.argsort(y)[-18:]
            F=np.vstack([F,H[f0]]);f=np.r_[f,t[f0]]
        print('ROLE',self.q,self.p,'z',z,'best',best[0],'β',np.round(v[self.var[:,-1]],5),'B',v[self.B],'mu',v[self.mu],flush=True)
        if verbose:
            I=np.flatnonzero(a>1e-4)
            print(np.round(np.c_[X[I],a[I]*2],4))
            active=-sol.ineqlin.marginals[:len(self.Ks)]
            I=np.flatnonzero(active>1e-4)
            print('stars',np.round(np.c_[self.Ks[I],self.ki[I],active[I]*2],4))
        return v,best
if __name__=="__main__":
    for w in sys.argv[1:]:
        q,p=map(int,w)
        m=Role(q,p)
        v,best=m.test()
        np.save('../tmp/narrow/v'+w,v)
