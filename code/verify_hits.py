"""Re-check every counterexample in results.json with the independent implementation in verify.py.

usage: python3 verify_hits.py SURVIVORS_FILE
"""
import json
import signal
import sys
from fractions import Fraction
from multiprocessing import Pool

import networkx as nx

import statements as st
from screen import CLASSES, NAMES
from verify import Inv


class Env(dict):
    def __init__(self, inv):
        self.inv = inv

    def __missing__(self, name):
        v = self.inv[name]
        return v if isinstance(v, float) else Fraction(v)


def alarm(*_):
    raise TimeoutError


def check(job):
    s, hit = job
    signal.signal(signal.SIGALRM, alarm)
    signal.alarm(180)
    try:
        G = nx.Graph([tuple(e) for e in hit["edges"]])
        inv = Inv(G)
        assert len(G) == hit["n"] and nx.is_connected(G)
        if not all(inv.in_class(c) for c in s["need"]):
            return hit["id"], "FAILED hypothesis"
        truth, _ = st.compare(s["expr"], Env(inv), exact=True)
        if s["then"] is None:
            good = not truth
        else:
            negated, then = s["then"]
            holds = all(inv.in_class(c) for c in then)
            good = bool(truth) and not (holds != negated)
        return hit["id"], "verified" if good else "FAILED inequality"
    except TimeoutError:
        return hit["id"], "timeout"
    finally:
        signal.alarm(0)


if __name__ == "__main__":
    S, _ = st.load(sys.argv[1], set(NAMES), CLASSES)
    R = json.load(open("results.json"))
    jobs = [(S[h["id"]], h) for h in R["refuted"]]
    with Pool(4) as pool:  # half the cores, leaving room for other work
        verdict = dict(pool.map(check, jobs, chunksize=4))
    for h in R["refuted"]:
        h["check"] = verdict[h["id"]]
    json.dump(R, open("results.json", "w"))
    from collections import Counter
    print(Counter(verdict.values()))
    for h in R["refuted"]:
        if h["check"].startswith("FAILED"):
            print(h["check"], h["text"], h["n"], h["edges"])
