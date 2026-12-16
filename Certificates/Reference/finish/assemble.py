"""Pack fixed integer matrices. Discovery data do not determine the verifier's decisions."""

from pathlib import Path
import numpy as np
import json, sys, tempfile
from coverage import load, collect, HERE, G


def tree(source, name):
    todo = [name]
    cases = {}
    while todo:
        key = todo.pop()
        with np.load(source / (key + ".npz"), allow_pickle=False) as f:
            J = json.loads(str(f["J"]))
            J.pop("H", None)
            if "left" in f and int(f["score"]) <= 0:
                pending = [int(z) for z in f["left"]]
                J["branch"] = [int(f["cut"] if "cut" in f else 24) * G // 32, pending]
                todo.extend([key + "_low"] + [key + "_" + str(t) for t in pending])
            cases[key] = (J, f["M"])
    return cases


def bundle(dest, case, records):
    i, j = np.triu_indices(27)
    instructions = {}
    parts = []
    for name in sorted(records):
        J, M = records[name]
        assert (
            M.dtype == np.int64
            and M.shape == (34, 27, 27)
            and np.array_equal(M, M.transpose(0, 2, 1))
        )
        instructions[name] = J
        parts.append(M[:, i, j])
    np.savez_compressed(
        dest / (case + ".npz"),
        instructions=json.dumps(instructions, separators=(",", ":")),
        matrices=np.asarray(parts),
    )


def run(folder):
    with tempfile.TemporaryDirectory() as d:
        table = load(Path(d))
    targets = (HERE / "matrix-cases.txt").read_text().splitlines()
    dest = HERE / "matrices"
    dest.mkdir(exist_ok=True)
    total = leaves = single = 0
    pending = []
    for x, (code, ids, line) in table.items():
        if line not in targets:
            continue
        name = str(x)
        src = folder / ("ok" if (folder / "ok" / (name + ".npz")).exists() else "nodes")
        try:
            records = tree(src, name)
        except FileNotFoundError as e:
            pending.append((name, str(e.filename)))
            continue
        plan = {k: J for k, (J, M) in records.items()}
        collect(plan, code, ids, name)
        single += int(len(plan) == 1)
        total += len(plan)
        leaves += sum("branch" not in J for J in plan.values())
        print(name, len(plan))
        bundle(dest, name, records)
    print(total, "matrices", leaves, "leaves", single, "unbranched")
    if pending:
        print("Incomplete", len(pending), pending)


if __name__ == "__main__":
    run(Path(sys.argv[1]))
