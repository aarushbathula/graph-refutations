import random, networkx as nx

def residue(d):
    d = sorted(d, reverse=True)
    while d and d[0] > 0:
        k = d.pop(0)
        for i in range(k): d[i] -= 1
        d.sort(reverse=True)
    return len(d)

def slater(d):
    d = sorted(d, reverse=True); n = len(d); s = 0
    for t in range(n + 1):
        if t + s >= n: return t
        s += d[t]

def annihilation(G):
    s = k = 0
    for x in sorted(v for _, v in G.degree()):
        if s + x > G.number_of_edges(): break
        s += x; k += 1
    return k

# 1) slater <= residue (degree sequence only): all graphical sequences n<=11
def seqs(n, hi):
    if n == 0: yield []; return
    for x in range(hi, -1, -1):
        for r in seqs(n - 1, x): yield [x] + r
bad, count = [], 0
for n in range(2, 12):
    for d in seqs(n, n - 1):
        if sum(d) % 2 == 0 and nx.is_graphical(d):
            count += 1
            if slater(d) > residue(d): bad.append(d)
print("slater<=residue: sequences", count, "violations", len(bad), bad[:3])
random.seed(1); tried = 0; bad = []
for _ in range(4000):
    n = random.randint(15, 60); p = random.random()
    hi = random.randint(1, n - 1)
    d = [random.randint(0 if p < .2 else int(p * hi), hi) for _ in range(n)]
    if sum(d) % 2 == 0 and nx.is_graphical(d):
        tried += 1
        if slater(d) > residue(d): bad.append(d); break
print("slater<=residue random n 15-60:", tried, "violations", len(bad), bad[:1])

# 2) regular => residue == slater
bad = [(n, r, residue([r]*n), slater([r]*n)) for n in range(2, 301) for r in range(n)
       if n * r % 2 == 0 and residue([r]*n) != slater([r]*n)]
print("regular residue==slater, n<=300: violations", len(bad), bad[:6])

# 3) eulerian + regular => annihilation == matching
G = nx.Graph(); S = ["s0", "s1"]
for c in range(4):
    H = nx.complete_graph([(c, i) for i in range(5)]); H.remove_edge((c, 0), (c, 1))
    G.update(H); G.add_edge((c, 0), "s0"); G.add_edge((c, 1), "s1")
H = G.subgraph(set(G) - set(S))
print("n", len(G), "degrees", {d for _, d in G.degree()}, "eulerian", nx.is_eulerian(G),
      "annihilation", annihilation(G), "matching", len(nx.max_weight_matching(G, maxcardinality=True)),
      "comps of G-S", [len(c) for c in nx.connected_components(H)])
