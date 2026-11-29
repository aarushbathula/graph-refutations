"""Check the two Eulerian families in PROOF.md, plus facts the corrected drafts rely on."""
import csv

import networkx as nx
import numpy as np

import screen
import statements as st
from matching_facts import matching_graph
from verify import Inv


def squares(c, k):
    G = nx.Graph((h, ("m", i)) for h in "uv" for i in range(k))
    joint = "u"
    for i in range(c):
        nx.add_cycle(G, [joint, ("a", i), ("j", i), ("b", i)])
        joint = ("j", i)
    return nx.convert_node_labels_to_integers(G)


def triangles(c, q):
    G = nx.complete_graph(q)
    joint = 0
    for i in range(c):
        nx.add_cycle(G, [joint, ("a", i), ("j", i)])
        joint = ("j", i)
    return nx.convert_node_labels_to_integers(G)


for name, G in [("squares c=4", squares(4, 12)), ("squares c=7", squares(7, 22)),
                ("triangles c=7", triangles(7, 15)), ("triangles c=8", triangles(8, 17)),
                ("triangles c=10", triangles(10, 21))]:
    I = Inv(G)
    classes = [c for c in ("eulerian", "bipartite", "planar", "claw_free", "chordal") if I.in_class(c)]
    print(f"{name}: n={len(G)} sl={I.slater()} st={I.sub_total_domination_number()} burning={I.burning_number()} {classes} diameter={nx.diameter(G)}")

# my 22-vertex graph against the one posted in issue #8
posted = nx.from_graph6_bytes(rb"U~]?OG@?WB_V?_??_?W?F@?[A????G??K??F@??w")
print("22-vertex graph isomorphic to the posted one:", nx.is_isomorphic(posted, matching_graph()))

# duplicate statements, also merging equalities written the other way round
S, _ = st.load("data/survivors_by_touch.txt", set(screen.NAMES), screen.CLASSES)
env = {n: np.random.RandomState(i).uniform(1, 50, 6) for i, n in enumerate(screen.NAMES)}


def signature(s):
    d = st.value(s["expr"].left, env) - st.value(s["expr"].comparators[0], env) + np.zeros(6)
    d = d / np.abs(d).max()
    if type(s["expr"].ops[0]).__name__ == "Eq" and d[0] < 0:
        d = -d
    return frozenset(s["need"]), str(s["then"]), type(s["expr"].ops[0]).__name__, tuple(np.round(d, 9))


testable = [s for s in S if s["then"] != (False, ["connected"])]
rows = list(csv.DictReader(open("refutations.csv")))
hit = {r["statement"] for r in rows}
print("distinct refuted / testable:", len({signature(s) for s in testable if s["text"] in hit}),
      "/", len({signature(s) for s in testable}))
print("rainbow-dependent refutations:", sum("rainbow" in r["statement"] for r in rows))
print("class-conclusion / inequality refutations:", sum(r["touch"] == "" for r in rows), "/", sum(r["touch"] != "" for r in rows))
