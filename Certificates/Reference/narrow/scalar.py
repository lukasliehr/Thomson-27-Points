"""Diagnostic LP for arbitrary configurations of short diagonal triangulations."""
import numpy as np
from numpy.polynomial.legendre import legvander as LP
from scipy.optimize import linprog
from math import comb
from itertools import product
from pathlib import Path
import sys
U=287.302616
def h(r,D):return LP(1-.5*r*r,D)
def lag(d,k):
    t=(d-.9)/.186
    return np.stack([comb(k,i)*t**i*(1-t)**(k-i) for i in range(k+1)],axis=-1)
class Tester:
    def __init__(self,D=20,K=3,opp=True,hull=False):
        self.D=D;self.K=K;self.opp=opp;self.hull=hull
        self.tail=K+1
        self.size=D+5+4*self.tail
        self.H=slice(0,D+1);self.B=D+1;self.A=slice(D+2,D+5)
        self.mu=slice(D+5,D+5+self.tail)
        self.tr=slice(self.mu.stop,self.mu.stop+self.tail)
        self.g=slice(self.tr.stop,self.tr.stop+self.tail)
        self.c=slice(self.g.stop,self.g.stop+self.tail)
        self.bounds=[(None,None)]+[(0,None)]*D+[(None,None)]*4+[(0,None)]*(2*self.tail)+([(0,None)]*self.tail+[(None,None)]*self.tail if opp else [(0,0)]*(2*self.tail))
    def rows(self,M):
        r=M[:,:3]
        w=M[:,3].astype(int)
        V=np.zeros((len(w),self.size))
        V[:,self.H]=h(r,self.D).sum(1)
        V[np.arange(len(w)),self.D+2+w]=1
        t=1-r*r/2
        x,y,z=t.T
        det=1+2*x*y*z-x*x-y*y-z*z
        V[:,self.B]=2*np.arctan2(np.sqrt(np.clip(det,0,1)),1+t.sum(1))
        for i in [0,1]:
            B=lag(r[:,i],self.K)*(w[:,None]>i)
            a=r[:,i]*r[:,i];b=(r*r).sum(1)-a
            z0=b-a
            if self.hull:
                z0=b-.5*a-.405
            V[:,self.mu]+=B*z0[:,None]
            V[:,self.tr]+=B*(3-2*w[:,None])
            V[:,self.g]+=B*(2*b-a)[:,None]
            V[:,self.c]-=B
        return V,np.sum(1/r,1)
    def grid(self,n):
        r=np.linspace(.581,.9,n)
        t=np.linspace(.9,1.086,n)
        M=[]
        for w in [0,1,2]:
            X=np.stack(np.meshgrid(*([t]*w+[r]*(3-w)))).reshape(3,-1).T
            X=X[(X[:,0]>=X[:,1])&(X[:,1]>=X[:,2])]
            M.append(np.c_[X,np.full(len(X),w)])
        return np.vstack(M)
    def valid(self,M):
        if not self.hull:return np.ones(len(M),bool)
        x=M[:,:3];T=1-x*x/2;D=1+2*np.prod(T,1)-np.sum(T*T,1)
        I=D>=.840**2*((x*x).sum(1)**2-2*(x**4).sum(1))/4
        I&=x[:,2]<=np.where(M[:,3]==0,.856,np.where(M[:,3]==1,.83,.78))
        return I
    def free(self,n):
        r=np.linspace(.9,2,20*n)
        W=np.pad(h(r,self.D),((0,0),(0,self.size-self.D-1)))
        if not self.opp:return W,1/r
        X,Y=np.meshgrid(np.linspace(.9,1.086,n),np.linspace(.9,2,n*3))
        X,Y=X[Y>=X],Y[Y>=X]
        A=np.pad(h(Y,self.D),((0,0),(0,self.size-self.D-1)))
        A[:,self.c]=lag(X,self.K)
        A[:,self.g]=-Y[:,None]**2*lag(X,self.K)
        return np.vstack([W,A]),np.r_[1/r,1/Y]
    def sol(self,L,p,iters=7,n=14,verbose=False):
        obj=np.zeros(self.size)
        obj[self.H]=np.r_[351,-13.5*np.ones(self.D)]
        obj[self.B]=2*np.pi
        obj[self.A]=.5*np.array([50-2*L+p,2*L-2*p,p])
        M=self.grid(n)
        F,f=self.free(15)
        H,t=self.free(128)
        for it in range(iters):
            M=M[self.valid(M)]
            W,w=self.rows(M)
            sol=linprog(-obj,np.vstack([W,F]),np.r_[w,f],bounds=self.bounds,method='highs',options={'dual_feasibility_tolerance':1e-8,'primal_feasibility_tolerance':1e-9,'threads':1})
            if not sol.success:print(sol.message);return
            v=sol.x
            z=-sol.fun-U
            if verbose:print(it,z,len(M),len(F),flush=True)
            a=-sol.ineqlin.marginals[:len(M)]
            I=np.flatnonzero(a>1e-6)
            if it+1==iters:break
            X=M[I,:]
            delta=np.stack(np.meshgrid(*[np.linspace(-1,1,5)]*3)).reshape(3,-1).T
            Y=X[:,None,:3]+delta[None,:,:]*(.33/n*.42**it)
            J=X[:,None,3:]>np.arange(3)[None,None,:]
            Y=np.clip(Y,np.where(J,.9,.581),np.where(J,1.086,.9))
            Y=-np.sort(-Y,axis=-1)
            M1=np.c_[Y.reshape(-1,3),np.repeat(X[:,3],len(delta))]
            M=np.unique(np.vstack([M[np.argsort(w-W@v)[:200]],M1]),axis=0)
            q=H@v-t
            use=np.argsort(q)[-50:]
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
    m=Tester(20,3,'opp' in mode,'hull' in mode)
    for L,p in [(13,0),(12,0),(10,0),(8,0),(6,0),(4,0),(10,3),(8,3),(6,3),(6,2)]:
        m.sol(L,p,verbose=True)
