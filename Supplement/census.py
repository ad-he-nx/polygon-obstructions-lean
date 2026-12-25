"""Reproduce the table in Section 6 and compare the eleven polygon certificates.

Uses the Python standard library. The enumeration is independent of the Lean
census. The certificate check reads only the displayed edge and polygon lists
in the Lean source files.
"""

import ast
from collections import Counter
from itertools import permutations
from pathlib import Path
import re


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pair(u, v):
    return (u, v) if u < v else (v, u)


def bit(u, v):
    i, j = pair(u, v)
    return 1 << (j * (j - 1) // 2 + i)


def edges(n):
    return [(u, v) for v in range(n) for u in range(v)]


def induced(mask, vertices):
    """Induced graph with vertices relabelled in the supplied order."""
    return sum(bit(i, j) for i, j in edges(len(vertices))
               if mask & bit(vertices[i], vertices[j]))


def good_order(mask, n):
    """Test semi-transitivity with every edge oriented from low to high."""
    out = [set() for _ in range(n)]
    for u, v in edges(n):
        if mask & bit(u, v):
            out[u].add(v)
    reach = [s.copy() for s in out]
    for u in reversed(range(n)):
        for v in out[u]:
            reach[u].update(reach[v])
    # If u -> v closes a directed path, each intermediate x must be joined
    # to both endpoints. Applying the same test to the arcs u -> x and
    # x -> v gives every remaining edge of the clique by induction.
    for u in range(n):
        for v in out[u]:
            for x in reach[u]:
                if v in reach[x] and (x not in out[u] or v not in out[x]):
                    return False
    return True


def connected(mask, n):
    seen = {0}
    todo = [0]
    while todo:
        u = todo.pop()
        for v in range(n):
            if v not in seen and mask & bit(u, v):
                seen.add(v)
                todo.append(v)
    return len(seen) == n


def enumerate_graphs():
    """Classify each permutation orbit once. Its smallest mask is its key."""
    minimal = set()
    rows = []
    previous = bytearray([1])
    for n in range(1, 8):
        pairs = edges(n)
        relabel = [[bit(p[i], p[j]) for i, j in pairs]
                   for p in permutations(range(n))]
        # 0 = unseen, 1 = representable, 2 = excluded.
        status = bytearray(1 << len(pairs))
        classes = excluded = conn = count = 0
        for g in range(len(status)):
            if status[g]:
                continue
            classes += 1
            present = [k for k in range(len(pairs)) if g & (1 << k)]
            orbit = {sum(p[k] for k in present) for p in relabel}
            # Every acyclic orientation has a topological ordering.
            yes = any(good_order(h, n) for h in orbit)
            for h in orbit:
                status[h] = 1 if yes else 2
            if yes:
                continue
            excluded += 1
            conn += connected(g, n)
            deletions = ([i for i in range(n) if i != v] for v in range(n))
            if all(previous[induced(g, vs)] == 1 for vs in deletions):
                count += 1
                minimal.add((n, g))
        previous = status
        rows.append((n, classes, excluded, conn, count))
    return rows, minimal


ENTRY = re.compile(r'\(⟨(\d+), (\[[^\]]*\]), (\d+), (\[[^\]]*\])⟩, (-?\d+)\)')


def certificate(path):
    """Read the fixed notation used in Checks/Data01.lean to Data11.lean."""
    text = path.read_text(encoding="utf-8").split("set_option")[0]
    n = int(re.search(r'def graph : Graph \(Fin (\d+)\)', text)[1])
    raw = ast.literal_eval(re.search(r'Graph.ofEdges (\[[^]]+\])', text)[1])
    graph = {pair(i, j) for i, j in raw}
    require(len(graph) == len(raw) and all(0 <= i < j < n for i, j in graph),
            f"{path.name}: invalid edge list")
    entries = ENTRY.findall(text)
    require(len(entries) == text.count("⟨") > 0, f"{path.name}: unparsed polygon")
    used, boundary, weights = set(), Counter(), []
    for a, first, b, second, w in entries:
        x, y, w = int(a), int(b), int(w)
        vertices = [x, *ast.literal_eval(first), y, *ast.literal_eval(second)]
        k = len(vertices)
        require(k >= 3 and k == len(set(vertices)) and w != 0, "Invalid polygon")
        used.update(vertices)
        for u, v in zip(vertices, vertices[1:] + vertices[:1]):
            require(pair(u, v) in graph, "Missing side")
            boundary[pair(u, v)] += w if u < v else -w
        if k >= 4:
            require(pair(x, y) not in graph, "Designated nonedge is an edge")
        if k >= 5:
            require(sum(i in vertices and j in vertices for i, j in graph) == k,
                    "Unexpected chord")
        weights.extend([abs(w)] * (1 if k == 3 else k - 4))
    require(used == set(range(n)), "Incorrect vertex set")
    require(not any(boundary.values()), "Nonzero signed boundary")
    signed = {0}
    for w in weights:
        signed = {s + d for s in signed for d in (w, -w)}
    require(0 not in signed, "Equal partition found")
    key = min(sum(bit(p[i], p[j]) for i, j in graph) for p in permutations(range(n)))
    return n, key


def main():
    rows, minimal = enumerate_graphs()
    print("order  classes  excluded  connected_excluded  minimal")
    for row in rows:
        print("%5d  %7d  %8d  %18d  %7d" % row)
    expected = [(1, 1, 0, 0, 0), (2, 2, 0, 0, 0), (3, 4, 0, 0, 0),
                (4, 11, 0, 0, 0), (5, 34, 0, 0, 0), (6, 156, 1, 1, 1),
                (7, 1044, 26, 25, 10)]
    require(rows == expected, "The table differs from the paper")
    folder = Path(__file__).resolve().parents[1] / "Checks"
    files = sorted(folder.glob("Data??.lean"))
    keys = {certificate(f) for f in files}
    require(len(files) == len(keys) == 11 and keys == minimal,
            "The certificate graphs differ from the minimal obstructions")
    print("All 11 certificates agree with the enumeration.")


if __name__ == "__main__":
    main()
