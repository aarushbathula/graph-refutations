"""Independent, deliberately naive reference implementation (networkx + itertools).

Used to cross-check inv.cpp on small graphs and to re-verify any counterexample.
Only practical up to about 12 vertices for the exponential invariants; each is computed on demand.
"""
import itertools as it
from fractions import Fraction as F

import networkx as nx
import numpy as np


class Inv:
    def __init__(self, G):
        self.G = nx.convert_node_labels_to_integers(G)
        self.V = list(self.G)
        self.n, self.m = len(self.V), self.G.number_of_edges()
        self.N = {v: set(self.G[v]) for v in self.V}
        self.deg = sorted(d for _, d in self.G.degree())
        self.cache = {}

    def __getitem__(self, name):
        if name not in self.cache:
            self.cache[name] = getattr(self, name)()
        return self.cache[name]

    def smallest(self, ok):
        for k in range(1, self.n + 1):
            for S in it.combinations(self.V, k):
                if ok(set(S)):
                    return k

    def closed(self, S):
        return S.union(*(self.N[v] for v in S))

    def conn(self, S):
        return not S or nx.is_connected(self.G.subgraph(S))

    def indep(self, S):
        return self.G.subgraph(S).number_of_edges() == 0

    # degree sequence
    def order(self): return self.n
    def size(self): return self.m
    def minimum_degree(self): return self.deg[0]
    def maximum_degree(self): return self.deg[-1]
    def average_degree(self): return F(2 * self.m, self.n)
    def slater(self): return next(t for t in range(self.n + 1) if t + sum(self.deg[::-1][:t]) >= self.n)
    def sub_total_domination_number(self): return next(t for t in range(self.n + 1) if sum(self.deg[::-1][:t]) >= self.n)
    def annihilation_number(self): return max(t for t in range(self.n + 1) if sum(self.deg[:t]) <= self.m)
    def harmonic_index(self): return sum(F(2, self.G.degree(u) + self.G.degree(v)) for u, v in self.G.edges())

    def residue(self):
        d = list(self.deg)
        while d and max(d) > 0:
            d.sort(reverse=True)
            k = d.pop(0)
            d = [x - 1 for x in d[:k]] + d[k:]
        return len(d)

    # distances
    def radius(self): return nx.radius(self.G)
    def diameter(self): return nx.diameter(self.G)

    def triameter(self):
        D = dict(nx.all_pairs_shortest_path_length(self.G))
        return max((D[a][b] + D[b][c] + D[a][c] for a, b, c in it.combinations(self.V, 3)), default=0)

    def average_shortest_path_length(self):
        D = dict(nx.all_pairs_shortest_path_length(self.G))
        return F(sum(sum(r.values()) for r in D.values()), self.n * (self.n - 1))

    # spectrum
    def _adj(self): return np.linalg.eigvalsh(nx.to_numpy_array(self.G, nodelist=self.V))
    def _lap(self):
        A = nx.to_numpy_array(self.G, nodelist=self.V)
        return np.linalg.eigvalsh(np.diag(A.sum(1)) - A)
    def spectral_radius(self): return float(max(abs(self._adj())))
    def smallest_adjacency_eigenvalue(self): return float(self._adj()[0])
    def second_largest_adjacency_eigenvalue(self): return float(self._adj()[-2])
    def zero_adjacency_eigenvalues_count(self): return int(sum(abs(self._adj()) < 1e-8))
    def largest_laplacian_eigenvalue(self): return float(self._lap()[-1])
    def algebraic_connectivity(self): return float(self._lap()[1])

    # independence, colouring, matching
    def independence_number(self): return max(len(c) for c in nx.find_cliques(nx.complement(self.G)))
    def clique_number(self): return max(len(c) for c in nx.find_cliques(self.G))
    def vertex_cover_number(self): return self.n - self["independence_number"]

    def _chromatic(self, G):
        order = sorted(G, key=G.degree, reverse=True)
        def go(i, col, k):
            if i == len(order):
                return True
            v = order[i]
            for c in range(min(k, 1 + max(col.values(), default=-1))
                           + (1 if 1 + max(col.values(), default=-1) < k else 0)):
                if all(col.get(u) != c for u in G[v]):
                    col[v] = c
                    if go(i + 1, col, k):
                        return True
                    del col[v]
            return False
        return next(k for k in range(1, len(order) + 1) if go(0, {}, k))

    def chromatic_number(self): return self._chromatic(self.G)
    def vertex_clique_cover_number(self): return self._chromatic(nx.complement(self.G))
    def matching_number(self): return len(nx.max_weight_matching(self.G, maxcardinality=True))
    def edge_cover_number(self): return len(nx.min_edge_cover(self.G))

    def min_maximal_matching_number(self):
        L = nx.line_graph(self.G)
        return min(len(c) for c in nx.find_cliques(nx.complement(L)))

    # domination
    def domination_number(self): return self.smallest(lambda S: len(self.closed(S)) == self.n)
    def independent_domination_number(self): return min(len(c) for c in nx.find_cliques(nx.complement(self.G)))
    def total_domination_number(self): return self.smallest(lambda S: set().union(*(self.N[v] for v in S)) == set(self.V))

    def restrained_domination_number(self):
        return self.smallest(lambda S: len(self.closed(S)) == self.n and all(self.N[v] - S for v in set(self.V) - S))

    def outer_connected_domination_number(self):
        return self.smallest(lambda S: len(self.closed(S)) == self.n and self.conn(set(self.V) - S))

    def roman_domination_number(self):
        return min(2 * k + self.n - len(self.closed(set(S)))
                   for k in range(self.n // 2 + 1) for S in it.combinations(self.V, k))

    def double_roman_domination_number(self):
        best = 2 * self.n
        def go(f, i, cost):
            nonlocal best
            if cost >= best:
                return
            for v in self.V[:i]:  # prune once a whole neighbourhood is decided
                if f[v] == 0 and max(self.N[v] | {v}) < i:
                    labs = [f[u] for u in self.N[v]]
                    if 3 not in labs and labs.count(2) < 2:
                        return
            if i == self.n:
                best = cost
                return
            for x in (0, 2, 3):
                f[i] = x
                go(f, i + 1, cost + x)
        go([0] * self.n, 0, 0)
        return best

    def _rainbow(self, k):
        def ok(S):
            out = set(self.V) - S
            if any(len(self.N[u] & S) < k for u in out):
                return False
            vs = sorted(S)
            return any(all(len({col[x] for x in self.N[u] & S}) == k for u in out)
                       for col in (dict(zip(vs, c)) for c in it.product(range(k), repeat=len(vs))))
        return self.smallest(ok)

    def two_rainbow_domination_number(self): return self._rainbow(2)
    def three_rainbow_domination_number(self): return self._rainbow(3)

    def well_splitting_number(self):
        def ok(S):
            lim = -(-(self.n - len(S)) // 2)
            return all(len(c) <= lim for c in nx.connected_components(self.G.subgraph(set(self.V) - S)))
        return self.smallest(ok)

    # forcing
    def _force(self, B, k=1):
        B = set(B)
        while True:
            for v in list(B):
                w = self.N[v] - B
                if 1 <= len(w) <= k:
                    B |= w
                    break
            else:
                return len(B) == self.n

    def _psd(self, B):
        B = set(B)
        while True:
            for comp in nx.connected_components(self.G.subgraph(set(self.V) - B)):
                hit = next((w for v in B if len(w := self.N[v] & comp) == 1), None)
                if hit:
                    B |= hit
                    break
            else:
                return len(B) == self.n

    def zero_forcing_number(self): return self.smallest(self._force)
    def connected_zero_forcing_number(self): return self.smallest(lambda S: self.conn(S) and self._force(S))
    def total_zero_forcing_number(self): return self.smallest(lambda S: all(self.N[v] & S for v in S) and self._force(S))
    def positive_semidefinite_zero_forcing_number(self): return self.smallest(self._psd)
    def two_forcing_number(self): return self.smallest(lambda S: self._force(S, 2))
    def power_domination_number(self): return self.smallest(lambda S: self._force(self.closed(S)))

    def burning_number(self):
        D = dict(nx.all_pairs_shortest_path_length(self.G))
        for T in range(1, self.n + 1):
            def go(r, left):
                if not left:
                    return True
                return r >= 0 and any(go(r - 1, {u for u in left if D[v][u] > r}) for v in self.V
                                      if any(D[v][u] <= r for u in left))
            if go(T - 1, set(self.V)):
                return T

    # classes
    def in_class(self, c):
        G, deg = self.G, self.deg
        four = lambda: (G.subgraph(S) for S in it.combinations(self.V, 4))
        shape = lambda H: sorted(d for _, d in H.degree())
        return {
            "nontrivial": lambda: self.n >= 2,
            "connected": lambda: nx.is_connected(G),
            "tree": lambda: nx.is_tree(G),
            "bipartite": lambda: nx.is_bipartite(G),
            "cograph": lambda: all(shape(H) != [1, 1, 2, 2] for H in four()),
            "claw_free": lambda: all(shape(H) != [1, 1, 1, 3] for H in four()),
            "subcubic": lambda: deg[-1] <= 3,
            "cubic": lambda: deg[0] == deg[-1] == 3,
            "eulerian": lambda: nx.is_eulerian(G),
            "regular": lambda: deg[0] == deg[-1],
            "triangle_free": lambda: self["clique_number"] < 3,
            "chordal": lambda: nx.is_chordal(G),
            "K_4_free": lambda: self["clique_number"] < 4,
            "planar": lambda: nx.check_planarity(G)[0],
        }[c]()
