"""Compare all three JSON fields with the data used in the Lean proof.

Lean adds a choice of row and bound to each leaf. These witnesses and
the auxiliary distance tables are checked in Lean. They are not in the
JSON, which contains only the cuts and a null marker for each leaf.
"""

import json
import re
import unittest
from math import isqrt
from pathlib import Path

import global_630_check as check

ROOT = Path(__file__).resolve().parent
HALF = ROOT / "lean" / "Half"
DATA = json.loads((ROOT / "global_630.json").read_text(encoding="utf-8"))


def source(name):
    return (HALF / (name + ".lean")).read_text(encoding="utf-8")


def unpack(name, base):
    """Columns start at k = 0 and run through even k with 4h + k ≤ 64."""
    text = source("ScoreData").split("def " + name + " ", 1)[1]
    rows = text.split("let rows : List ℕ := [", 1)[1].split("]", 1)[0]
    values = [int(x) for x in rows.split(",")]
    if len(values) != 17:
        raise ValueError("expected all 17 values of h")
    out = {}
    for h, value in enumerate(values):
        for k in range(0, 65 - 4*h, 2):
            value, out[h, k] = divmod(value, base)
        if value:
            raise ValueError(f"excess columns for h = {h}")
    return out


def lean_tree():
    """Reassemble the subtrees in the order specified by the root proof."""
    subtrees = {}
    for path in sorted(HALF.glob("TreeData*.lean")):
        text = path.read_text(encoding="utf-8")
        for name, body in re.findall(r"def (leaf630_\d+) : Tree := (.*?)\n\ntheorem", text, re.S):
            if name in subtrees:
                raise ValueError(f"duplicate subtree {name}")
            nodes = []
            for kind, i, value in re.findall(r"\.(cut|test|dead)(?: (\d+) (\d+))?", body):
                nodes.append([int(i)-1, int(value)] if kind == "cut" else None)
            subtrees[name] = nodes

    proof = source("TreeRoot")
    joins = re.findall(
        r"theorem (union630_\d+)_safe .*? :=\n  join_safe (\d+) (\d+) "
        r"\(by decide\) (\w+)_safe (\w+)_safe", proof)
    for name, i, value, left, right in joins:
        subtrees[name] = [[int(i)-1, int(value)]] + subtrees.pop(left) + subtrees.pop(right)
    name = re.search(r"theorem root630 .*? := (\w+)_safe", proof).group(1)
    result = subtrees.pop(name)
    if subtrees:
        raise ValueError(f"unreferenced subtrees: {list(subtrees)}")
    return result


class Certificate(unittest.TestCase):
    def test_weights(self):
        rows = re.findall(r"def row(\d+) : Row :=\s*\[(.*?)\]", source("CosineWeights"), re.S)
        self.assertEqual(len(rows), len(DATA["weights"]))
        for j, ((index, row), weights) in enumerate(zip(rows, DATA["weights"])):
            self.assertEqual(int(index), j)
            pairs = [(int(i), int(w)) for i, w in re.findall(r"\((\d+),(\d+)\)", row)]
            self.assertEqual(pairs, list(enumerate(weights, 1)))

    def test_scores(self):
        rows = DATA["scores"]
        self.assertEqual(len({(h, k) for h, k, _, _ in rows}), len(rows))
        caps = check.check_scores(rows)
        packed = unpack("caps630", 10**8)
        witnesses = unpack("witness630", 10**11)
        self.assertTrue(caps.keys() <= packed.keys())
        tags = {(h, k): abs(e) for h, k, _, e in rows}
        for h, k in packed:
            default = 1 + isqrt(check.Q**2 * (4*h+k))
            self.assertEqual(packed[h, k], caps.get((h, k), default), (h, k))
            self.assertEqual(witnesses[h, k], tags.get((h, k), 0), (h, k))

    def test_tree(self):
        nodes = lean_tree()
        self.assertEqual(len(nodes), len(DATA["tree"]))
        for i, (actual, expected) in enumerate(zip(nodes, DATA["tree"])):
            self.assertEqual(actual, expected, f"preorder node {i}")


if __name__ == "__main__":
    unittest.main()
