"""Graph sources for the three search budgets: random, hand-picked families ("theory"), and local mutation."""
import itertools as it
import random

import networkx as nx

LIMIT = 19


def ok(G):
    return 2 <= len(G) <= LIMIT and nx.is_connected(G)


def tidy(G):
    return nx.convert_node_labels_to_integers(nx.Graph(G))


def grow(n, rng, allowed):
    """Random spanning tree, then random extra edges kept only while `allowed` holds."""
    G = nx.empty_graph(n)
    for v in range(1, n):
        choices = [u for u in range(v) if allowed(G, u, v)]
        if not choices:
            return None
        G.add_edge(rng.choice(choices), v)
    extra = rng.randint(0, 2 * n)
    pairs = list(it.combinations(range(n), 2))
    rng.shuffle(pairs)
    for u, v in pairs:
        if extra and not G.has_edge(u, v) and allowed(G, u, v):
            G.add_edge(u, v)
            extra -= 1
    return G


def max3(G, u, v):
    return G.degree(u) < 3 and G.degree(v) < 3


def no_triangle(G, u, v):
    return not (set(G[u]) & set(G[v]))


def no_k4(G, u, v):
    return not any(G.has_edge(a, b) for a, b in it.combinations(set(G[u]) & set(G[v]), 2))


def planar(G, u, v):
    H = G.copy()
    H.add_edge(u, v)
    return nx.check_planarity(H)[0]


def cograph(n, rng, join=True):
    if n == 1:
        return nx.empty_graph(1)
    k = rng.choice([1, 1, rng.randint(1, n - 1)])
    A, B = cograph(k, rng, not join), cograph(n - k, rng, not join)
    G = nx.disjoint_union(A, B)
    if join:
        G.add_edges_from((u, k + v) for u in range(k) for v in range(n - k))
    return G


def chordal(n, rng):
    G, cliques = nx.empty_graph(1), [(0,)]
    for v in range(1, n):
        base = rng.choice(cliques)
        pick = rng.sample(base, rng.randint(1, min(len(base), rng.choice([1, 2, 2, 3, 4]))))
        G.add_edges_from((u, v) for u in pick)
        cliques.append(tuple(pick) + (v,))
    return G


def eulerian(n, rng):
    G = nx.gnp_random_graph(n, rng.uniform(0.1, 0.7), seed=rng.randrange(10**9))
    odd = [v for v in G if G.degree(v) % 2]
    rng.shuffle(odd)
    for u, v in zip(odd[::2], odd[1::2]):
        G.remove_edge(u, v) if G.has_edge(u, v) else G.add_edge(u, v)
    return G


def tree(n, rng):
    if rng.random() < 0.5:
        G = nx.empty_graph(1)
        hubs = rng.randint(1, 5)
        for v in range(1, n):
            G.add_edge(v, rng.randrange(min(v, hubs)) if rng.random() < 0.6 else rng.randrange(v))
        return G
    return nx.from_prufer_sequence([rng.randrange(n) for _ in range(n - 2)])


def random_graph(rng):
    n = rng.randint(8, 16)
    kind = rng.choice(["gnp", "tree", "subcubic", "cubic", "regular", "eulerian", "cograph", "line", "cotriangle",
                       "bipartite", "trianglefree", "k4free", "planar", "chordal", "subcubic_tf"])
    if kind == "gnp":
        G = nx.gnp_random_graph(n, rng.uniform(0.1, 0.85), seed=rng.randrange(10**9))
    elif kind == "tree":
        G = tree(n, rng)
    elif kind == "subcubic":
        G = grow(n, rng, max3)
    elif kind == "subcubic_tf":
        G = grow(n, rng, lambda G, u, v: max3(G, u, v) and no_triangle(G, u, v))
    elif kind in ("cubic", "regular"):
        d = 3 if kind == "cubic" else rng.choice([2, 4, 4, 5, 6, n - 3, n - 4])
        G = nx.random_regular_graph(d, n + (n * d) % 2, seed=rng.randrange(10**9))
    elif kind == "eulerian":
        G = eulerian(n, rng)
    elif kind == "cograph":
        G = cograph(n, rng)
    elif kind == "line":
        H = tree(rng.randint(5, 12), rng)
        while H.number_of_edges() < n:
            u, v = rng.sample(list(H), 2) if len(H) > 1 else (0, 1)
            if rng.random() < 0.3:
                H.add_edge(u, len(H))
            else:
                H.add_edge(u, v)
        G = nx.line_graph(H)
    elif kind == "cotriangle":
        G = nx.complement(grow(n, rng, no_triangle))
    elif kind == "bipartite":
        k = rng.randint(2, n - 2)
        G = nx.bipartite.random_graph(k, n - k, rng.uniform(0.15, 0.8), seed=rng.randrange(10**9))
    elif kind == "trianglefree":
        G = grow(n, rng, no_triangle)
    elif kind == "k4free":
        G = grow(n, rng, no_k4)
    elif kind == "planar":
        G = grow(n, rng, planar)
    else:
        G = chordal(n, rng)
    return G


def replace_by_triangles(H):
    """Truncate a cubic graph: every vertex becomes a triangle (gives cubic claw-free graphs)."""
    G, port = nx.Graph(), {}
    for v in H:
        ids = [(v, i) for i in range(3)]
        G.add_edges_from(it.combinations(ids, 2))
        for i, u in enumerate(H[v]):
            port[v, u] = ids[i]
    G.add_edges_from((port[u, v], port[v, u]) for u, v in H.edges())
    return G


def necklace(unit, a, b, k):
    G = nx.disjoint_union_all([unit] * k)
    s = len(unit)
    G.add_edges_from((i * s + b, ((i + 1) % k) * s + a) for i in range(k))
    return G


def families():
    """Constructions a graph theorist would try first."""
    small = [G for G in nx.graph_atlas_g() if 2 <= len(G) <= 6 and nx.is_connected(G)]
    for n in range(2, LIMIT + 1):
        yield from (nx.path_graph(n), nx.star_graph(n - 1))
        if n >= 3:
            yield nx.cycle_graph(n)
        if n >= 5:
            yield from (nx.wheel_graph(n), nx.complete_graph(min(n, 12)))
            for s in ([1, 2], [1, 3], [2, 3], [1, n // 2], [1, 2, 3]):
                yield nx.circulant_graph(n, s)
        for a in range(2, n // 2 + 1):
            yield nx.complete_bipartite_graph(a, n - a)
    for a in range(1, 9):
        for b in range(a, 17 - a):  # double stars
            G = nx.star_graph(a)
            G.add_edge(0, a + 1)
            G.add_edges_from((a + 1, a + 2 + i) for i in range(b))
            yield G
    for legs in range(3, 10):  # spiders / subdivided stars
        for lengths in it.combinations_with_replacement(range(1, 6), min(legs, 5)):
            lengths = list(lengths) + [lengths[-1]] * (legs - len(lengths))
            if sum(lengths) < LIMIT:
                G = nx.Graph()
                for i, length in enumerate(lengths):
                    nx.add_path(G, ["c"] + [(i, j) for j in range(length)])
                yield G
    for k in range(2, 7):  # friendship and windmills
        for q in (3, 4, 5):
            G = nx.Graph()
            for i in range(k):
                G.add_edges_from(it.combinations(["c"] + [(i, j) for j in range(q - 1)], 2))
            yield G
    for a in range(3, 9):
        for b in range(1, 12):
            yield nx.lollipop_graph(a, b)
        for b in range(0, 8):
            if 2 * a + b <= LIMIT:
                yield nx.barbell_graph(a, b)
        for c in range(3, 14):  # clique and cycle sharing one vertex
            G = nx.complete_graph(a)
            nx.add_cycle(G, [0] + list(range(a, a + c - 1)))
            yield G
    for k in range(3, 10):
        yield from (nx.circular_ladder_graph(k), nx.ladder_graph(k))
        if 2 * k >= 6:
            yield nx.circulant_graph(2 * k, [1, k])
        for step in range(2, (k + 1) // 2):
            G = nx.Graph()  # generalised Petersen graph
            for i in range(k):
                G.add_edges_from([(("o", i), ("o", (i + 1) % k)), (("o", i), ("i", i)), (("i", i), ("i", (i + step) % k))])
            yield G
    for a in range(2, 6):
        for b in range(a, LIMIT // a + 1):
            yield nx.grid_2d_graph(a, b)
    diamond = nx.Graph([(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)])
    k33e = nx.complete_bipartite_graph(3, 3)
    k33e.remove_edge(0, 3)
    k4e = nx.complete_graph(4)
    k4e.remove_edge(0, 1)
    for k in range(2, 5):
        yield necklace(diamond, 0, 3, k)
        yield necklace(k4e, 0, 1, k)
    for k in (2, 3):
        yield necklace(k33e, 0, 3, k)
    for H in (nx.complete_graph(4), nx.complete_bipartite_graph(3, 3), nx.circular_ladder_graph(3)):
        yield replace_by_triangles(H)
    yield from (nx.petersen_graph(), nx.heawood_graph(), nx.moebius_kantor_graph(), nx.pappus_graph(),
                nx.frucht_graph(), nx.balanced_tree(2, 3), nx.balanced_tree(3, 2), nx.hypercube_graph(4))
    for H in small:
        n = len(H)
        for pend in (1, 2):  # coronas
            if n * (pend + 1) <= LIMIT:
                G = H.copy()
                G.add_edges_from((v, (v, i)) for v in H for i in range(pend))
                yield G
        if n * 3 <= LIMIT:
            G = H.copy()
            for v in H:
                nx.add_cycle(G, [v, (v, 0), (v, 1)])
            yield G
        if H.number_of_edges() >= 2 and H.number_of_edges() <= LIMIT:
            yield nx.line_graph(H)
        if n + H.number_of_edges() <= LIMIT:  # full subdivision
            G = nx.Graph()
            for u, v in H.edges():
                nx.add_path(G, [u, ("e", u, v), v])
            yield G
        for c in (2, 3):
            if c * n + 1 <= LIMIT:  # copies glued at one vertex
                G = nx.Graph()
                for i in range(c):
                    G.add_edges_from((("c" if u == 0 else (i, u)), ("c" if v == 0 else (i, v))) for u, v in H.edges())
                yield G


def mutate(G, rng):
    H = G.copy()
    for _ in range(rng.choice([1, 1, 1, 2, 3])):
        V, E = list(H), list(H.edges())
        move = rng.choice(["add", "remove", "switch", "switch", "grow", "shrink", "subdivide", "contract",
                           "twin", "triangle", "pendant"])
        fresh = max(V) + 1
        if move == "add":
            H.add_edge(*rng.sample(V, 2))
        elif move == "remove" and E:
            H.remove_edge(*rng.choice(E))
        elif move == "switch" and len(E) >= 2:  # degree preserving
            (a, b), (c, d) = rng.sample(E, 2)
            if rng.random() < 0.5:
                c, d = d, c
            if len({a, b, c, d}) == 4 and not H.has_edge(a, c) and not H.has_edge(b, d):
                H.remove_edges_from([(a, b), (c, d)])
                H.add_edges_from([(a, c), (b, d)])
        elif move == "grow":
            H.add_edges_from((fresh, v) for v in rng.sample(V, rng.randint(1, min(4, len(V)))))
        elif move == "shrink" and len(V) > 2:
            H.remove_node(rng.choice(V))
        elif move == "subdivide" and E:
            u, v = rng.choice(E)
            H.remove_edge(u, v)
            H.add_edges_from([(u, fresh), (fresh, v)])
        elif move == "contract" and E:
            H = nx.contracted_edge(H, rng.choice(E), self_loops=False)
        elif move == "twin":
            v = rng.choice(V)
            H.add_edges_from((fresh, u) for u in list(H[v]))
            if rng.random() < 0.5:
                H.add_edge(fresh, v)
        elif move == "triangle" and len(V) >= 3:  # parity preserving
            a, b, c = rng.sample(V, 3)
            for u, v in ((a, b), (b, c), (a, c)):
                H.remove_edge(u, v) if H.has_edge(u, v) else H.add_edge(u, v)
        elif move == "pendant":
            H.add_edge(rng.choice(V), fresh)
        if len(H) < 2:
            return G
    return tidy(H)
