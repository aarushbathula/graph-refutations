"""The 22-vertex 4-regular graph: four copies of K5 minus an edge, joined to two extra vertices."""
import networkx as nx


def matching_graph():
    G = nx.Graph()
    for c in range(4):
        H = nx.complete_graph([(c, i) for i in range(5)])
        H.remove_edge((c, 0), (c, 1))
        G.update(H)
        G.add_edge((c, 0), "s0")
        G.add_edge((c, 1), "s1")
    return G
