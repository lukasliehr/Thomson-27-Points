from fixed import Fixed, np, sys


class Parity(Fixed):
    positivegamma = True

    def objective(self, weights):
        q, A, b = super().objective(weights)
        A[:, self.γ[0]] = -self.degree[3]
        A[:, self.γ[1]] = -self.degree[1]
        A[:, self.γ[2]] = -self.degree[3]
        A[:, self.γ[3]] = -self.degree[3]
        # The replay clips small negative pseudocosts to zero before testing.
        return q, A, b

    def extra(self, label, r):
        a, b, c = label

        def count(root, part):
            return sum(
                int(x == root and ((y in part) == (z in part)))
                for x, y, z in [(a, b, c), (b, c, a), (c, a, b)]
            )

        f = np.array(
            [count(3, {0, 1}), count(1, {2}), count(3, {1}), count(3, {2})], float
        )
        return np.broadcast_to(f, (len(r), 4))


def job(n4, n7):
    m = Parity(n4, n7)
    z, sol = m.fit([0] * 4, its=22, gridsize=12000, verbose=True)
    m.show(z, sol)
    print("parity", n4, n7, sol.obj_val, z[m.γ], flush=True)
    if -sol.obj_val / z[-1] > 1:
        m.save(z, "odd_" + str(n4) + str(n7) + ".json", [0] * 4)


if __name__ == "__main__":
    for w in sys.argv[1:]:
        job(int(w[0]), int(w[1]))
