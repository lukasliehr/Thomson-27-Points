import json
from precision import Strict, np, Path, sys
def gen(name,eps):
    m=Strict(6,variable=True)
    v=np.rint(np.load('../tmp/narrow/'+name+'.npy')*1e13).astype('int64')
    J=dict(H=v[m.H].tolist(),B=int(v[m.B]),A=v[m.A].tolist(),mu=v[m.mu].tolist(),transfer=v[m.tr].tolist(),labels=[v[m.var[I,:9]].tolist() for I in m.colors],fee=v[m.fee].tolist(),k=int(v[m.k0]),eps=[int(e*1e7)for e in eps])
    Path(name+'.json').write_text(json.dumps(J,indent=1)+'\n')
if __name__=="__main__":gen(sys.argv[1],list(map(float,sys.argv[2:])))
