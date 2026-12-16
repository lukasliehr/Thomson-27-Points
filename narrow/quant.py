import numpy as np
from pathlib import Path
import json,sys
def quant(w,eps):
    old=w.startswith('v')
    f=Path('../tmp/narrow/'+w+'.npy')
    v=np.rint(np.load(f)*10**13).astype('int64').tolist()
    h=v[:21];B=v[21];A=v[22:25];mu=v[25:28];tr=v[28:31]
    if old:
        C=np.array(v[37:-6]).reshape(-1,6)
        g=[[a,b,c,b,c,c,d,e,t,0]for a,b,c,d,e,t in C.tolist()]
        if any(tr):
            # Main envelope uses opposite signs only in pentagonal ears.
            pass
    else:g=np.array(v[37:-6]).reshape(-1,10).tolist()
    D=dict(H=h,B=B,A=A,mu=mu,transfer=tr,labels=g,eps=[int(e*10**7)for e in eps],roles=[0,1,2,3])
    Path(w+'.json').write_text(json.dumps(D,indent=1)+'\n')
if __name__=='__main__':quant(sys.argv[1],list(map(int,sys.argv[2:])))
