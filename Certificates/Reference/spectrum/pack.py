"""Round experimental covariates to integer proof inputs."""

from frequencies import *


def pack(source, a, b, d=22, scheme=1, q=7):
    key = "_".join(str(x) for x in [a, b, q, d, scheme] if x is not None)
    model = Model(
        a,
        b,
        q,
        d,
        scheme,
        next((t for t in ("new", "start") if source.startswith(t)), None),
    )
    v = np.load(root / "tmp/v4" / (source + ".npy"))
    p = v[model.F][:, model.K]
    w, z = np.linalg.eigh(p[1:])
    p[1:] = (z * np.maximum(w[:, None, :], 1.0e-10)) @ z.transpose(0, 2, 1)
    S = 10**12

    def quantize(x):
        return np.rint(S * x).astype(np.int64)

    F = quantize(p)
    F[0] -= (
        np.ceil(
            S
            * np.maximum(
                0,
                (
                    kernel(np.linspace(0.9, 2, 12000), d) @ v[model.F]
                    + np.maximum(1.085 - np.linspace(0.9, 2, 12000) ** 2, 0.0)[:, None]
                    * v[model.ch]
                    - 1 / np.linspace(0.9, 2, 12000)[:, None]
                ).max(0),
            )
        )[model.K].astype(np.int64)
        + 180000
    )
    r = quantize(v[model.role])
    r[:, -1] = np.clip(r[:, -1], 0, S)
    for (col, u, g), j in model.keys.items():
        if g == 0:
            r[j, -1] = 0
    data = dict(
        fees=quantize(v[model.extra]).tolist(),
        a=a,
        b=b,
        q=q,
        c=model.group,
        p=F.tolist(),
        m=np.clip(quantize(v[model.mu]), 0, S // 5).tolist(),
        k=int(np.clip(quantize(v[model.ch]), 0, S * 3 // 100)),
        rows=[[int(i) for i in g] for g in r],
        label=[int(x[0]) for x in model.keys],
    )
    print(
        key,
        "M",
        data["m"],
        "k",
        data["k"],
        "sd",
        min(r[:, 3]),
        max(r[:, 3]),
        "psd",
        np.linalg.eigvalsh(F[1:]).min(),
        "free",
        max(abs(F[0].ravel())),
    )
    (root / "spectrum/data" / (source + ".json")).write_text(
        json.dumps(data, separators=(",", ":")) + "\n"
    )


if __name__ == "__main__":
    for s in sys.argv[1:]:
        pack(s, int(s[-2]), int(s[-1]))
