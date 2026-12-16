"""Decode the indexed size-six matchings and apply further word inequalities."""

from pathlib import Path
import numpy as np
from pack import api, ROOT
from functools import lru_cache


@lru_cache(None)
def alphabet():
    words = {}
    for i, (w, *a) in enumerate(api.links(7)):
        for t in (w, w[::-1]):
            for j in range(len(t)):
                u = t[j:] + t[:j]
                assert u not in words or words[u] == i
                words[u] = i
    assert len(api.links(7)) < 255
    label = np.full((8, 4**7), 255, np.uint8)
    for h in range(4, 8):
        for v in range(4**h):
            bits = tuple((v >> (2 * j)) & 3 for j in range(h))
            if all((bits[i - 1] == 3) == (bits[i] == 2) for i in range(h)):
                w = tuple(x for x in bits if x != 3)
                label[h, v] = words.get(w, 255)
    return label


def parent(row):
    adj = []
    i = 0
    while i < len(row):
        h = row[i] - 65
        assert h in range(4, 8)
        adj.append([x - 97 for x in row[i + 1 : i + 1 + h]])
        i += h + 1
    assert i == len(row) == 177 and len(adj) == 27
    assert all(min(a) >= 0 and max(a) < 27 and len(a) == len(set(a)) for a in adj)
    E = [(i, j) for i, a in enumerate(adj) for j in sorted(a) if i < j]
    assert len(E) == 75
    codes = np.zeros((75, 27), np.int32)
    for e, (i, j) in enumerate(E):
        for a, b in [(i, j), (j, i)]:
            k = adj[a].index(b)
            codes[e, a] = (2 << (2 * k)) | (3 << (2 * ((k - 1) % len(adj[a]))))
        tips = set(adj[i]) & set(adj[j])
        assert len(tips) == 2
        for a in tips:
            k, l = adj[a].index(i), adj[a].index(j)
            h = len(adj[a])
            assert (k + 1) % h == l or (l + 1) % h == k
            codes[e, a] = 1 << (2 * (k if (k + 1) % h == l else l))
    return np.array([len(r) for r in adj]), codes


def decode(parents, records):
    assert records.dtype == np.uint64 and records.ndim == 1
    keys = records >> 44
    assert (keys[:-1] <= keys[1:]).all()
    rem = records & ((1 << 44) - 1)
    ids = np.empty((len(keys), 6), int)
    for j in reversed(range(6)):
        ids[:, j] = rem % 75
        rem //= 75
    assert np.all(ids[:, :-1] < ids[:, 1:])
    assert np.all(rem <= 4)
    words = np.empty((len(keys), 27), np.uint8)
    label = alphabet()
    idx = (
        np.r_[0, np.flatnonzero(keys[:-1] != keys[1:]) + 1, len(keys)]
        if len(keys)
        else [0]
    )
    for i, j in zip(idx, idx[1:]):
        h, code = parent(parents[int(keys[i])])
        cells = code[ids[i:j]]
        w = cells.sum(1)
        assert np.all(np.bitwise_or.reduce(cells, axis=1) == w)
        words[i:j] = label[h, w]
    assert (words != 255).all()
    degree = np.array([v[1] for v in api.links(7)])
    assert np.all((degree[words] == 4).sum(1) == rem)
    return words


def group(words):
    # Sorting the 27 word indices keeps multiplicities without any hash collisions.
    a = np.sort(words, axis=1).view("V27").ravel()
    tags, ix, cnt = np.unique(a, return_inverse=True, return_counts=True)
    U = tags.view(np.uint8).reshape(-1, 27)
    hist = np.zeros((len(U), len(api.links(7))), np.int64)
    for j in range(27):
        hist[np.arange(len(U)), U[:, j]] += 1
    return hist, ix.reshape(-1), cnt


def filter_words(H, counts, docs):
    keep = np.ones(len(H), bool)
    assert H.dtype == np.int64 and np.all(H >= 0) and np.all(H.sum(1) == 27)
    for name, b, prices in docs:
        v = [prices[w] for w, *_ in api.links(7)]
        assert all(type(x) is int and abs(x) < 2**55 for x in (b[6], *v))
        keep &= b[6] + H @ np.array(v, np.int64) <= 0
        print(
            name,
            "word distributions",
            keep.sum(),
            "matchings",
            counts[keep].sum(),
            flush=True,
        )
    return keep
