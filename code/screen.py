"""Screen every parsed conjecture with increasing search budgets and record what falls, when, and at what cost.

usage: python3 screen.py SURVIVORS_FILE [random_graphs] [mutation_rounds]
"""
import csv
import io
import json
import random
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

import networkx as nx
import numpy as np

import graphs as src
import statements as st

CLASSES = ["nontrivial", "connected", "tree", "bipartite", "cograph", "claw_free", "subcubic", "cubic", "eulerian",
           "regular", "triangle_free", "chordal", "K_4_free", "planar"]
HEADER = subprocess.run(["./inv"], input="", capture_output=True, text=True, check=True).stdout.strip().split(",")
NAMES = HEADER[: HEADER.index("connected")]
COLS = HEADER + ["planar", "nontrivial"]
seen = set()


def encode(G):
    return f"{len(G)} {G.number_of_edges()} " + " ".join(f"{u} {v}" for u, v in G.edges())


def run_chunk(chunk):
    """Returns (graph, row, cpu) triples. A chunk that times out is split so one slow graph only loses itself."""
    try:
        p = subprocess.run(["./inv"], input="\n".join(map(encode, chunk)) + "\n", capture_output=True, text=True,
                           timeout=20 + 2 * len(chunk))
        lines = p.stdout.split("\n")[1:-1]
        assert p.returncode == 0 and len(lines) == len(chunk), p.stderr
    except subprocess.TimeoutExpired:
        if len(chunk) == 1:
            return []
        h = len(chunk) // 2
        return run_chunk(chunk[:h]) + run_chunk(chunk[h:])
    return [(G, [float(x) for x in line.split(",")] + [float(nx.check_planarity(G)[0]), 1.0])
            for G, line in zip(chunk, lines)]


def compute(candidates):
    fresh = []
    for G in candidates:
        if G is None or not src.ok(G):
            continue
        G = src.tidy(G)
        L = np.round(np.linalg.eigvalsh(nx.laplacian_matrix(G).toarray()), 6)
        key = (len(G), nx.weisfeiler_lehman_graph_hash(G, iterations=4), tuple(L))
        if key not in seen:  # may merge rare distinct graphs with identical hash and spectrum; harmless for search
            seen.add(key)
            fresh.append(G)
    random.shuffle(fresh)
    chunks = [fresh[i:i + 40] for i in range(0, len(fresh), 40)]
    with ThreadPoolExecutor(8) as pool:
        out = [pair for part in pool.map(run_chunk, chunks) for pair in part]
    G = [g for g, _ in out]
    M = np.array([r for _, r in out]).reshape(len(G), len(COLS))
    return G, M, len(fresh) - len(G)


def main(path, n_random=60000, rounds=8):
    random.seed(2026)
    rng = random.Random(2026)
    S, skipped = st.load(path, set(NAMES), CLASSES)
    testable = [s for s in S if not (s["then"] and s["then"] == (False, ["connected"]))]
    print(f"parsed {len(S)} statements, unparsed {len(skipped)}, untestable on connected graphs {len(S) - len(testable)}")
    alive = {s["id"]: s for s in testable}
    found, pool_G, pool_M, log = {}, [], np.zeros((0, len(COLS))), []

    def stage(name, candidates):
        nonlocal pool_M
        t0 = time.time()
        G, M, lost = compute(candidates)
        env = {c: M[:, i] for i, c in enumerate(COLS)}
        before = len(found)
        for i, s in list(alive.items()):
            bad, _ = st.violations(s, env)
            if bad.any():
                j = min(np.flatnonzero(bad), key=lambda j: (len(G[j]), G[j].number_of_edges()))
                found[i] = dict(stage=name, n=len(G[j]), edges=sorted(G[j].edges()))
                del alive[i]
        pool_G.extend(G)
        pool_M = np.vstack([pool_M, M])
        log.append(dict(stage=name, graphs=len(G), timed_out=lost, seconds=round(time.time() - t0, 1),
                        new=len(found) - before, total=len(found)))
        print(log[-1], flush=True)

    stage("0 calibration: all connected n<=7", [G for G in nx.graph_atlas_g() if len(G) >= 2 and nx.is_connected(G)])
    for part in range(4):
        stage(f"1.{part + 1} random n=8..16", (src.random_graph(rng) for _ in range(n_random // 4)))
    stage("2 hand-picked families n<=19", src.families())
    for r in range(rounds):
        env = {c: pool_M[:, i] for i, c in enumerate(COLS)}
        parents = set()
        for s in alive.values():
            _, score = st.violations(s, env)
            fin = np.flatnonzero(np.isfinite(score))
            if not len(fin):
                continue
            order = fin[np.lexsort((np.random.RandomState(r * 100003 + s["id"]).rand(len(fin)), score[fin]))]
            parents.update(rng.sample(list(order[:40]), min(3, len(order))))
        parents = sorted(parents)
        per = max(2, 20000 // max(1, len(parents)))
        stage(f"3.{r + 1} mutate near-misses", [src.mutate(pool_G[j], rng) for j in parents for _ in range(per)])

    with open("results.json", "w") as f:
        json.dump(dict(log=log, skipped=skipped, parsed=len(S), testable=len(testable),
                       refuted=[dict(id=i, text=S[i]["text"], tag=S[i]["tag"], kind=S[i]["kind"], touch=S[i]["touch"],
                                     **w) for i, w in sorted(found.items())]), f)


if __name__ == "__main__":
    main(sys.argv[1], *map(int, sys.argv[2:]))
