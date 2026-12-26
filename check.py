#!/usr/bin/env python3
"""Checks for the paper. Needs Python 3.10 or later and nothing else.

1. The names in claims.md exist in the files given there.
2. The numbers in the proofs of Section 3.
3. The numbers of blocks in Section 4, Table 1, and the numbers of leaves in Section 7.
4. The formula (5.3) for the weights, with 50 decimal digits.
5. Theorem 1.1 on small halfspaces, in exact arithmetic.
The certificate itself is checked by global_630_check.py. These checks illustrate the paper; the proof is in Lean.
"""
import itertools, json, os, random, re
from collections import Counter
from decimal import Decimal as D, getcontext
from fractions import Fraction as Q
from math import ceil, isqrt, pi, sqrt

import global_630_check as certificate

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = json.load(open(os.path.join(HERE, "global_630.json")))
W0 = sqrt(0.63)


def names():
    count = 0
    for line in open(os.path.join(HERE, "claims.md"), encoding="utf-8"):
        cells = [c.strip() for c in re.split(r"(?<!\\)\|", line.strip())[1:-1]]
        if len(cells) != 3 or cells[1] == "Lean" or set(cells[1]) <= set("-"):
            continue
        ns, files = re.findall(r"`([^`]+)`", cells[1]), [f.strip() for f in cells[2].split(",")]
        assert ns and len(files) in (1, len(ns)), line
        for i, name in enumerate(ns):
            text = open(os.path.join(HERE, "lean", "Half", files[i if len(files) > 1 else 0] + ".lean"), encoding="utf-8").read()
            parts = name.split(".")
            ends = "|".join(re.escape(".".join(parts[j:])) for j in range(len(parts)))
            assert re.search(r"^(?:private |noncomputable )*(?:theorem|lemma|def|abbrev|structure) (?:" + ends + r")(?![\w'.])", text, re.M), (name, files)
            count += 1
    tex = open(os.path.join(HERE, "paper", "formal.tex")).read().replace(r"\_", "_")
    for cells in re.findall(r"^.*? & (\\texttt.*?) & \\texttt\{(\w+)\}\\\\$", tex, re.M):
        for name in re.findall(r"\\texttt\{([\w.]+)\}", cells[0]):
            text = open(os.path.join(HERE, "lean", "Half", cells[1] + ".lean"), encoding="utf-8").read()
            last = re.escape(name.split(".")[-1])
            assert re.search(r"^(?:theorem|lemma) (?:[\w.]+\.)?" + last + r"(?![\w'.])", text, re.M), (name, cells[1])
            count += 1
    print("names:", count)


def small_blocks():
    assert (1.25 + 0.0875) ** 2 / 2.75 > 0.65 and 1 / (4 * sqrt(2)) > 0.175
    R = lambda l: sqrt(2 / pi * (8 + 4 * l * l) / (8 + 8 * l * l + 3 * l ** 4))
    J = lambda x, y: (x + y) / 2 + sqrt(1 - 2 * x * y) / (2 * sqrt(2))
    assert R(0.5) > 0.74
    for l, h, m, a, b, c in ((.5, .64, .47, .7217, .7552, .741), (.64, .7, .27, .7082, .7834, .746), (.7, .74, .16, .6989, .7927, .741)):
        assert R(h) > a and R(m) > b and h * h * R(h) + (1 - h * h) * R(m) > c > 0.74 and J(l, m) > 0.74
    assert 0.59 + 0.37 * sqrt(1 - 1.18 ** 2 / 2) > 0.7939 > W0
    assert sqrt(2 * (2 * 0.74 ** 2 - 1)) < 0.44
    l = sqrt(1 - 1.18 ** 2 / 2)
    assert l < 0.56 and 2 * sqrt(0.02) < 0.3 and sqrt(2) * l < 0.8 and 1.18 - 0.8 >= 0.38 - 1e-12 and 0.38 > 0.3 * 0.56
    assert 0.69 + 3 / (8 * sqrt(2)) * sqrt(1 - 0.92 ** 2) > 0.7938 > W0
    l = sqrt(1 - 0.92 ** 2)
    assert l < 0.4 and (1.84 - 0.8) / 2 > 0.5
    roots = [(12 - s * sqrt(96)) / 24 for s in (1, -1)]
    assert roots[0] < 0.1 and roots[1] > sqrt(3) / 2
    for i in range(101):
        for j in range(101):
            b, s = i / 100, j / 100
            assert sqrt(s * s + b * b) + 1e-12 >= b + 3 * s * s / (4 * (1 + b))
    print("numbers of Section 3: ok")


def counts():
    scores = DATA["scores"]
    pairs = [(h, k) for h in range(17) for k in range(0, 65 - 4 * h, 2) if h + k]
    assert len(pairs) == 288 and len(scores) == 269
    given = {(h, k) for h, k, c, e in scores}
    assert given == {(h, k) for h, k in pairs if k} - {(0, 2), (0, 4), (2, 2)}
    kinds = Counter("flat" if h == 0 else e if e <= 0 else "E" for h, k, c, e in scores)
    assert kinds == {"flat": 30, 0: 14, "E": 186, -1: 28, -2: 11}
    caps = certificate.check_scores(scores)
    tex = open(os.path.join(HERE, "paper", "near.tex")).read()
    head = [tuple(map(int, x)) for x in re.findall(r"\((\d+),(\d+)\)\$", re.search(r"^\$\(h,k\)\$.*$", tex, re.M)[0])]
    row = [int(x.replace(".", "")) for x in re.findall(r"\$([\d.]+)\$", re.search(r"^\$C_\{h,k\}\$ & .*$", tex, re.M)[0])]
    assert len(head) == len(row) == 11
    for (h, k), c in zip(head, row):
        assert ceil(Q(caps[h, k], 100)) == c, (h, k, c)
    tree, leaves, pos = DATA["tree"], Counter(), 0
    stack = [0]
    while stack:  # number of exposed coefficients of the nodes, in preorder
        n = stack.pop()
        node, pos = tree[pos], pos + 1
        if node is None:
            leaves[n] += 1
        else:
            stack += [n + (node[0] == -1), n]
    assert pos == len(tree) == 4601 and sum(leaves.values()) == 2301 and max(leaves) == 8
    assert leaves[0] == 1 and leaves[3] + leaves[4] + leaves[5] == 1911
    first = 0
    while tree[first] is not None:
        first += 1
    assert tree[first - 1] == [-1, 113400]
    print("numbers of Sections 4 and 7: ok")


def weights():
    getcontext().prec = 50

    def arctan(n):
        s, t, k = D(0), D(1) / n, 0
        while t > D(10) ** -49:
            s += (-1) ** k * t / (2 * k + 1); t /= n * n; k += 1
        return s

    PI = 4 * (4 * arctan(5) - arctan(239))

    def sincos(x):
        s, c, t = D(0), D(0), D(1)
        for k in range(70):
            if k % 2: s += (-1) ** (k // 2) * t
            else: c += (-1) ** (k // 2) * t
            t = t * x / (k + 1)
        return s, c

    assert [len(r) for r in DATA["weights"]] == [24, 30, 36, 40]
    for row in DATA["weights"]:
        n = len(row) + 1
        for j, c in enumerate(row, 1):
            s, co = sincos(PI * j / n)
            v = D(10 ** 10) / (n * n) * (1 - D(j) / n - (-1) ** j * s / PI) / (1 + (-1) ** j * co)
            assert c + D(10) ** -30 < v < c + 1 - D(10) ** -30
    print("weights: ok")


def weight(a, s, b):
    n, total, coef = len(a), 0, [0] * len(a)
    for x in itertools.product((1, -1), repeat=n):
        y = sum(u * v for u, v in zip(a, x)) - s
        f = b if y == 0 else 1 if y > 0 else -1
        total += f
        for i in range(n): coef[i] += f * x[i]
    return Q(total ** 2 + sum(c * c for c in coef), 4 ** n)


def examples():
    random.seed(63)
    low = min(weight([random.randint(-4, 9) for _ in range(random.randint(0, 9))], random.randint(-6, 6), random.choice((1, -1))) for _ in range(1500))
    assert low >= Q(63, 100)
    print("Theorem 1.1 on 1500 random halfspaces: smallest weight", low)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    names(); small_blocks(); counts(); weights(); examples()
    print("all checks passed")
