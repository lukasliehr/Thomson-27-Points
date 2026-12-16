"""Optional higher degree search for low numerical margins."""

from find_pentagon import *


def refine(args):
    d, i, line = args
    A = decode(line, True)
    lo, hi = narrow(A, 0.595, 0.83122, 0.3728)
    F = np.load(d / "fit" / ("F%d.npy" % i))
    h = np.random.default_rng(42).normal(size=(13, 14, 27)) * 0.0001
    h[:9] = F
    F, m = run(0, d=13, rank=14, boxes=(lo, hi), iters=2450, verb=0, retry=True, F=h)
    (d / "second").mkdir(exist_ok=True)
    np.save(d / "second" / ("F%d" % i), F)
    return i, m


if __name__ == "__main__":
    d = Path(sys.argv[1])
    rows = (d / "face5.codes").read_text().splitlines()
    ix = [
        int(i)
        for i, m in (s.split() for s in (d / "fullpent.log").read_text().splitlines())
        if float(m) < 0.006
    ]
    tasks = [
        (d, i, rows[i])
        for i in sorted(ix)
        if not (d / "second" / ("F%d.npy" % i)).exists()
    ]
    with mp.Pool(int(sys.argv[2])) as p:
        for i, m in p.imap_unordered(refine, tasks):
            print(i, m, flush=True)
