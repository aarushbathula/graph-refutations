"""Parse the survivors file. The file is downloaded data, so expressions are whitelisted and interpreted, never eval'd."""
import ast
import re
from fractions import Fraction

import numpy as np

TOL = 1e-7
LINE = re.compile(r"^\[\s*(\d+|-)\]\s+(.*?)(?:\s+--\s+(\S+))?\s*$")
OPS = (ast.Add, ast.Sub, ast.Mult, ast.Div)


def expression(text, names):
    text = text.replace("·", "*").replace("=", "==").replace("≤", "<=")
    tree = ast.parse(text.strip(), mode="eval").body
    if not isinstance(tree, ast.Compare) or len(tree.ops) != 1 or not isinstance(tree.ops[0], (ast.LtE, ast.Lt, ast.Eq)):
        raise ValueError(text)

    def check(x):
        if isinstance(x, ast.Name) and x.id in names:
            return
        if isinstance(x, ast.Constant) and type(x.value) is int:
            return
        if isinstance(x, ast.BinOp) and isinstance(x.op, OPS):
            check(x.left), check(x.right)
            return
        if isinstance(x, ast.UnaryOp) and isinstance(x.op, ast.USub):
            check(x.operand)
            return
        raise ValueError(text)

    check(tree.left), check(tree.comparators[0])
    return tree


def value(x, env, exact=False):
    if isinstance(x, ast.Name):
        return env[x.id]
    if isinstance(x, ast.Constant):
        return x.value
    if isinstance(x, ast.UnaryOp):
        return -value(x.operand, env, exact)
    a, b = value(x.left, env, exact), value(x.right, env, exact)
    if isinstance(x.op, ast.Add):
        return a + b
    if isinstance(x.op, ast.Sub):
        return a - b
    if isinstance(x.op, ast.Mult):
        return a * b
    if exact and not isinstance(a, float) and not isinstance(b, float):
        return Fraction(a) / b
    return a / b


def compare(tree, env, exact=False):
    """Returns (truth, slack). slack >= 0 measures how far a true bound is from failing."""
    a, b = value(tree.left, env, exact), value(tree.comparators[0], env, exact)
    tol = 0 if exact and not (isinstance(a, float) or isinstance(b, float)) else TOL
    op = tree.ops[0]
    if isinstance(op, ast.Eq):
        return abs(a - b) <= tol, abs(a - b)
    if isinstance(op, ast.Lt):
        return a < b - tol, b - a
    return a <= b + tol, b - a


def load(path, names, classes):
    """Each statement: need (hypothesis classes), expr, and, for class-conclusions, then=(negated, [classes])."""
    out, skipped = [], []
    for raw in open(path, encoding="utf-8"):
        m = LINE.match(raw.rstrip("\n"))
        if not m or "⇒" not in m[2]:
            continue
        left, right = (s.strip() for s in m[2].split("⇒", 1))
        try:
            if m[1] != "-":
                need = re.findall(r"[A-Za-z_0-9]+", left)
                assert set(need) <= set(classes)
                s = dict(kind="bound", need=need, expr=expression(right, names), then=None, touch=int(m[1]))
            else:
                negated = right.startswith("¬")
                then = [c.strip() for c in right.lstrip("¬").split("&")]
                assert set(then) <= set(classes) and not (negated and len(then) > 1)
                s = dict(kind="class", need=["nontrivial"], expr=expression(left, names), then=(negated, then), touch=None)
        except (ValueError, SyntaxError, AssertionError):
            skipped.append(raw.strip())
            continue
        s.update(id=len(out), text=m[2], tag=m[3] or "unranked")
        out.append(s)
    return out, skipped


def violations(s, env):
    """Boolean array: which graphs are counterexamples. Also returns near-miss scores (smaller = closer)."""
    truth, slack = compare(s["expr"], env)
    applies = np.ones(len(env["order"]), bool)
    for c in s["need"]:
        applies &= env[c] > 0
    if s["then"] is None:
        score = np.where(applies, np.abs(slack), np.inf)
        return applies & ~truth, score
    negated, then = s["then"]
    holds = np.ones(len(applies), bool)
    for c in then:
        holds &= env[c] > 0
    if negated:
        holds = ~holds
    score = np.where(~holds, np.maximum(-slack, 0), np.inf)  # outside the class, nearly satisfying the inequality
    return applies & truth & ~holds, score
