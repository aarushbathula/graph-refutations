"""Summarise results.json: what fell, by which method, how concentrated the kills are, and some readable examples.

usage: python3 report.py SURVIVORS_FILE   (writes refutations.csv and summary.json)
"""
import collections
import csv
import json
import sys

import networkx as nx
import numpy as np

import graphs
import screen
import statements as st


def main(path):
    S, _ = st.load(path, set(screen.NAMES), screen.CLASSES)
    R = json.load(open("results.json"))
    hits = R["refuted"]
    verified = [h for h in hits if h["check"] == "verified"]
    out = dict(parsed=R["parsed"], testable=R["testable"], candidates=len(hits),
               checks=dict(collections.Counter(h["check"] for h in hits)), verified=len(verified))

    # families on their own, against every testable statement (random stages ran first, so their count is standalone)
    G, M, _ = screen.compute(graphs.families())
    env = {c: M[:, i] for i, c in enumerate(screen.COLS)}
    alone = {s["id"] for s in S if s["then"] != (False, ["connected"]) and st.violations(s, env)[0].any()}
    rand = {h["id"] for h in hits if h["stage"].startswith("1.")}
    out["standalone"] = dict(random=len(rand), families=len(alone), both=len(rand & alone), family_graphs=len(G))

    for field, key in (("by_stage", lambda h: h["stage"][0]), ("by_kind", lambda h: h["kind"]),
                       ("by_tag", lambda h: h["tag"]), ("by_size", lambda h: h["n"])):
        out[field] = dict(sorted(collections.Counter(map(key, verified)).items()))
    totals = collections.Counter(s["tag"] for s in S if s["then"] != (False, ["connected"]))
    out["testable_by_tag"] = dict(totals)
    seconds = collections.Counter()
    for row in R["log"]:
        seconds[row["stage"][0]] += row["seconds"]
    out["seconds_by_stage"] = dict(seconds)

    # concentration: how many distinct witness graphs, and how much the busiest ones explain
    clusters = []
    for h in verified:
        W = nx.Graph(h["edges"])
        for c in clusters:
            if nx.is_isomorphic(W, c["graph"]):
                c["hits"].append(h)
                break
        else:
            clusters.append(dict(graph=W, hits=[h]))
    clusters.sort(key=lambda c: -len(c["hits"]))
    out["distinct_witnesses"] = len(clusters)
    out["top10_share"] = sum(len(c["hits"]) for c in clusters[:10])

    # greedy cover: fewest graphs that break the most statements, using every witness against every statement
    G = [c["graph"] for c in clusters]
    rows = [pair for i in range(0, len(G), 40) for pair in screen.run_chunk([graphs.tidy(g) for g in G[i:i + 40]])]
    M = np.array([r for _, r in rows])
    env = {c: M[:, i] for i, c in enumerate(screen.COLS)}
    ids = [h["id"] for h in verified]
    B = np.array([st.violations(S[i], env)[0] for i in ids])
    left, cover = np.ones(len(ids), bool), []
    for _ in range(10):
        j = int(B[left].sum(0).argmax())
        got = int(B[left, j].sum())
        cover.append(dict(kills=got, n=len(rows[j][0]), edges=sorted(rows[j][0].edges())))
        left &= ~B[:, j]
    out["greedy_cover"] = cover

    with open("refutations.csv", "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["statement", "tag", "touch", "stage", "vertices", "edges", "graph6", "check"])
        for h in sorted(hits, key=lambda h: (h["touch"] is None, -(h["touch"] or 0))):
            g6 = nx.to_graph6_bytes(nx.Graph(h["edges"]), header=False).decode().strip()
            w.writerow([h["text"], h["tag"], h["touch"], h["stage"], h["n"], len(h["edges"]), g6, h["check"]])
    json.dump(out, open("summary.json", "w"), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != "greedy_cover"}, indent=1))
    print("greedy cover (kills, n, m):", [(c["kills"], c["n"], len(c["edges"])) for c in cover])
    print("\nhighest-touch verified bounds:")
    for h in sorted((h for h in verified if h["kind"] == "bound"), key=lambda h: -h["touch"])[:15]:
        print(f"  [{h['touch']}] {h['text']} | n={h['n']} m={len(h['edges'])} | {h['tag']} | stage {h['stage'][0]}")
    print("\nannihilation = matching, eulerian regular:",
          [(h["n"], h["check"]) for h in hits if "eulerian" in h["text"] and "regular" in h["text"]
           and "annihilation_number = matching_number" in h["text"]])


if __name__ == "__main__":
    main(sys.argv[1])
