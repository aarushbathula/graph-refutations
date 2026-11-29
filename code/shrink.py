"""Greedily shrink each counterexample (delete a vertex, delete or contract an edge) while it stays a counterexample.

Rewrites "n"/"edges" in results.json and keeps the first-found graph under "first".
usage: python3 shrink.py SURVIVORS_FILE
"""
import json
import sys
from concurrent.futures import ThreadPoolExecutor

import networkx as nx
import numpy as np

import graphs as src
import screen
import statements as st


def reductions(G):
    for v in G:
        H = G.copy()
        H.remove_node(v)
        yield H
    for e in G.edges():
        H = G.copy()
        H.remove_edge(*e)
        yield H
        yield nx.contracted_edge(G, e, self_loops=False)


def main(path):
    S, _ = st.load(path, set(screen.NAMES), screen.CLASSES)
    R = json.load(open("results.json"))
    current = {h["id"]: nx.Graph([tuple(e) for e in h["edges"]]) for h in R["refuted"]}
    cache = {}  # exact edge set -> invariant row
    key = lambda G: (len(G), tuple(sorted(tuple(sorted(e)) for e in G.edges())))
    active = set(current)
    step = 0
    while active:
        options = {}
        for i in active:
            options[i] = [src.tidy(H) for H in reductions(current[i]) if src.ok(H)]
        todo = {key(H): H for hs in options.values() for H in hs if key(H) not in cache}
        todo = list(todo.values())
        chunks = [todo[i:i + 40] for i in range(0, len(todo), 40)]
        with ThreadPoolExecutor(8) as pool:
            for part in pool.map(screen.run_chunk, chunks):
                for H, row in part:
                    cache[key(H)] = row
        nxt = set()
        for i, hs in options.items():
            hs = sorted((H for H in hs if key(H) in cache), key=lambda H: (len(H), H.number_of_edges()))
            if not hs:
                continue
            M = np.array([cache[key(H)] for H in hs])
            bad = st.violations(S[i], {c: M[:, j] for j, c in enumerate(screen.COLS)})[0]
            if bad.any():
                current[i] = hs[int(bad.argmax())]
                nxt.add(i)
        active = nxt
        step += 1
        print(f"step {step}: computed {len(todo)} graphs, {len(active)} witnesses still shrinking", flush=True)
    for h in R["refuted"]:
        G = current[h["id"]]
        h.setdefault("first", dict(n=h["n"], edges=h["edges"]))
        h["n"], h["edges"] = len(G), sorted(tuple(sorted(e)) for e in G.edges())
    json.dump(R, open("results.json", "w"))
    sizes = [h["n"] for h in R["refuted"]]
    print("witness sizes:", {n: sizes.count(n) for n in sorted(set(sizes))})


if __name__ == "__main__":
    main(sys.argv[1])
