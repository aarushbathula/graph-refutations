"""Cross-check inv.cpp against verify.py on every connected graph with 2..6 vertices and random 7..10 vertex graphs."""
import csv, io, random, subprocess, sys

import networkx as nx

from verify import Inv

random.seed(0)
graphs = [G for G in nx.graph_atlas_g() if 2 <= len(G) <= 6 and nx.is_connected(G)]
while len(graphs) < 142 + 250:
    G = nx.gnp_random_graph(random.randint(7, 10), random.uniform(0.15, 0.8), seed=random.randrange(10**9))
    if nx.is_connected(G):
        graphs.append(G)
for n in (8, 9, 10):  # sparse and structured cases
    graphs += [nx.path_graph(n), nx.cycle_graph(n), nx.star_graph(n - 1), nx.complete_graph(n),
               nx.random_regular_graph(3, n + n % 2, seed=n)]

stdin = "".join(f"{len(G)} {G.number_of_edges()} " + " ".join(f"{u} {v}" for u, v in
                nx.convert_node_labels_to_integers(G).edges()) + "\n" for G in graphs)
out = subprocess.run(["./inv"], input=stdin, capture_output=True, text=True, check=True).stdout
rows = list(csv.DictReader(io.StringIO(out)))
assert len(rows) == len(graphs)
bad = {}
for G, row in zip(graphs, rows):
    ref = Inv(G)
    for name, val in row.items():
        want = ref.in_class(name) if name in ("connected", "tree", "bipartite", "cograph", "claw_free", "subcubic",
                "cubic", "eulerian", "regular", "triangle_free", "chordal", "K_4_free") else ref[name]
        if abs(float(val) - float(want)) > 1e-7:
            bad.setdefault(name, []).append((sorted(G.edges()), val, want))
print(len(graphs), "graphs,", len(rows[0]), "columns, mismatching columns:", len(bad))
for name, cases in bad.items():
    print(name, len(cases), cases[0])
sys.exit(bool(bad))
