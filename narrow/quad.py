from precision import Strict
from improved import *
class Quad(Strict):
    def __init__(self,q,D=27,K=2,spread=.32,variable=False,select=None):
        Detail.__init__(self,q,0,D=D,K=K,spread=spread,variable=variable,select=select)
        self.colors=[np.arange(self.J)]
        self.pair={}
        self.patterns=[[(0,0,0)],[(0,0,0)],[],[]]
        self.keys=[(0,j)for j in range(self.J)]
        self.bounds[self.g.start:self.c.stop]=[(0,0)]*(2*self.tail)
        self.bounds[self.H]=[(0,1.3)]*(self.D+1)
        self.bounds[self.A]=[(-4,4)]*3
        self.k0=self.g.start
        self.bounds[self.k0]=(0,.05)
        self.threshold=1.085
        self.fee=np.zeros((3,3),dtype=int)
    def rows(self,M):
        V,w=Strict.rows(self,M)
        f0=M[:,3]==0
        h=np.maximum(.71-M[:,:3],0)**2
        f=(h.sum(1,keepdims=True)-h)*np.where(f0[:,None],1,-1)
        for k in range(3):V[np.arange(len(M)),self.var[M[:,k+4].astype(int),9]]+=f[:,k]
        return V,w
    def cuts(self,T,v,limit,init=False):
        V,w=self.common(T)
        tag=T[:,3].astype(int)
        R1=self.role(tag)
        a=angles(T[:,:3])
        base=V@v-w
        n=len(T)
        label=np.zeros((n,3),dtype=int)
        h=np.maximum(.71-T[:,:3],0)**2
        f=(h.sum(1,keepdims=True)-h)*np.where(tag[:,None]==0,1,-1)
        for k in range(3):
            vals=v[self.var[:,R1[:,k]]]+v[self.var[:,8],None]*a[:,k]+v[self.var[:,9],None]*f[:,k]
            label[:,k]=np.argmax(vals,axis=0)
            base+=np.max(vals,axis=0)
        worst=np.full(4,-100.)
        extras=[]
        for t in range(2):
            I=np.flatnonzero(tag==t)
            if not len(I):continue
            worst[t]=np.max(base[I]);cnt=min(len(I),12*limit)
            J=I[np.argpartition(base[I],-cnt)[-cnt:]]
            if not init:J=J[base[J]>1e-8]
            if len(J):
                if init:
                    extras.extend(np.c_[T[J],np.full((len(J),3),k)]for k in range(self.J))
                else:extras.append(np.c_[T[J],label[J]])
        return (np.vstack(extras) if extras else np.empty((0,7))),worst
if __name__=="__main__":
    for w in sys.argv[1:]:
        q=int(w[0]);m=Quad(q,variable=len(w)>1)
        v,best=m.solve(iters=33)
        np.save('../tmp/narrow/quad'+w,v)
