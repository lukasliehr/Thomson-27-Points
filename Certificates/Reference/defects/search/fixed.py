from tri_model import TriModel, np, sys


class Fixed(TriModel):
    def __init__(self, n4, n7, D=15, forbid=True):
        self.target = (n4, n7)
        n5 = 12 - 2 * n4 + n7
        n6 = 27 - n4 - n5 - n7
        self.degree = np.array([n4, n5, n6, n7])
        super().__init__(D, np.array([self.degree]))
        if forbid:
            self.labels = [
                label
                for label in self.labels
                if np.all(np.bincount(label, minlength=4) <= self.degree)
            ]

    def objective(self, weights):
        q, A, b = super().objective(weights)
        q[-1] = -1
        return q, A, b

    def rows(self, F):
        self.last = F.copy()
        return super().rows(F)

    def show(self, z, sol):
        I = self.last[:, 3] > 0
        T = self.last[I]
        a = 7 if getattr(self, "positivegamma", False) else 3
        J = np.array(sol.z)[a : a + len(I)][(~I).sum() :] * 2
        print("gap", -1 - sol.obj_val / z[-1])
        print("T", T.shape, J.shape, J.sum())
        for label in self.labels:
            i = (T[:, :3] == label).all(1)
            w = J[i].sum()
            if w > 1e-4:
                print(label, round(w, 3), np.round(J[i] @ T[i, 3:] / w, 4))
        for k, (i, j) in enumerate(self.ij):
            cnt = np.array(
                [
                    int((x[0] == i and x[1] == j))
                    + int((x[0] == i and x[2] == j))
                    + int((x[1] == i and x[2] == j))
                    for x in T[:, :3]
                ]
            )
            print(i, j, round(cnt @ J / 2, 4))


if __name__ == "__main__":
    n4, n7 = map(int, sys.argv[1:3])
    m = Fixed(n4, n7)
    z, sol = m.fit([0] * 4, its=22, gridsize=12000, verbose=True)
    m.show(z, sol)
