"""Check the graphs reported in AutoGraphForge issues #9 and #10 from the definitions (needs verify.py only)."""
import networkx as nx

from verify import Inv


def graph(code):
    return Inv(nx.from_graph6_bytes(code.encode()))


def check(label, I, classes, refuted, values):
    ok = all(I.in_class(c) for c in classes) and refuted
    print(f"{'ok  ' if ok else 'FAIL'} {label}: n={I.n} {values}")
    assert ok


# issue 9
I = graph("ThCGGC@_K?O?_?_?O?C??_?A??C??C????N~")
b, st = I.burning_number(), I.sub_total_domination_number()
check("f660e92a", I, ["K_4_free", "eulerian"], 2 * b > 3 * st, f"burning={b} sub_total={st}")

# issue 10, family A (connected vs total zero forcing)
I = graph("IhEKCCOCG")
zc, zt = I.connected_zero_forcing_number(), I.total_zero_forcing_number()
check("3e2a11f8 ee828d76 656e5283", I, ["K_4_free", "eulerian", "planar"], zc > zt and zc > 1.25 * zt - 0.5,
      f"Zc={zc} Zt={zt}")

# the 28-vertex member: only the 5-vertex forcing set is checked; Zc >= 15 rests on the written twin-and-path argument
G = nx.from_graph6_bytes(rb"[hCGGC@?G?_@?@??_?G?@??C??G??G??C??@???G???o??@_???_???_?O???C?@")
hubs = [v for v in G if G.degree(v) == 4]
u, v = hubs
new = {h: [w for w in G[h] if G.degree(w) == 2 and set(G[w]) - {h} <= set(G[h])] for h in hubs}
assert len(hubs) == 2 and all(len(x) == 2 for x in new.values()) and nx.shortest_path_length(G, u, v) == 12


def forces(S):
    B = set(S)
    while True:
        for x in list(B):
            w = set(G[x]) - B
            if len(w) == 1:
                B |= w
                break
        else:
            return len(B) == len(G)


found = any(forces(S) and all(set(G[x]) & S for x in S)
            for a, b_ in ((u, v), (v, u))
            for c in G[a] if c not in new[a]
            for x in new[a]
            for S in [set(new[b_]) | {a, c, x}])
assert found and nx.is_eulerian(G) and nx.check_planarity(G)[0]
print(f"ok   ca1db8c6: n={len(G)} total forcing set of size 5 found; Zc >= 15 by argument, 15 > 4*5-6")

I = graph("M~~~{@?G?_@?@??_?")
td, b = I.total_domination_number(), I.burning_number()
check("522a38ec", I, ["chordal", "claw_free"], td > 4 * b - 6, f"total_domination={td} burning={b}")

I = graph("X~}CKA@OA?g?O@G?C?H??G?CO??_?G_??O?@A???O??`???A??@")
st, b = I.sub_total_domination_number(), I.burning_number()
check("6caea784", I, ["chordal", "eulerian"], st > b, f"sub_total={st} burning={b}")

I = graph("IsooOSC@G")
tri, rom = I.triameter(), I.roman_domination_number()
check("94b0d5a1", I, ["eulerian"], tri > 2 * rom + 2, f"triameter={tri} roman={rom}")
