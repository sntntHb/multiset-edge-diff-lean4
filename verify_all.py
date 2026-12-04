#!/usr/bin/env python3
"""
Independent pure-stdlib verifier for FORM-20436 (arXiv:2607.10311, Section 7.4):
Realizing every integer difference dim_m(G) - edim_m(G) = k via:
  - k = 0: path P_3
  - k < 0: graph family A_r (r = 3 - k >= 4), mdim(A_r) = 3, medim(A_r) = r
  - k > 0: graph family B_r (r = k + 3 >= 4), mdim(B_r) = r, medim(B_r) = 3
"""

from collections import deque
from itertools import combinations
from pathlib import Path
import re
import shutil
import subprocess
import sys


def all_pairs_dist(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u].append(v)
        adj[v].append(u)
    dist = [[-1] * n for _ in range(n)]
    for s in range(n):
        dist[s][s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for w in adj[u]:
                if dist[s][w] == -1:
                    dist[s][w] = dist[s][u] + 1
                    q.append(w)
        assert all(d >= 0 for d in dist[s]), "Graph is disconnected"
    return dist


def is_multiset_resolving(n, dist, S):
    if not S:
        return False
    seen = set()
    for v in range(n):
        m = tuple(sorted(dist[v][s] for s in S))
        if m in seen:
            return False
        seen.add(m)
    return True


def is_edge_multiset_resolving(edges, dist, S):
    if not S:
        return False
    seen = set()
    for u, v in edges:
        m = tuple(sorted(min(dist[u][s], dist[v][s]) for s in S))
        if m in seen:
            return False
        seen.add(m)
    return True


def build_P3():
    return 3, [(0, 1), (1, 2)]


def build_A(r):
    assert r >= 4
    labels = [("L0", 0), ("u", 0)]
    edges = [(0, 1)]
    u = 1
    cur = 2
    gads = []
    for idx in range(r):
        w, x, y, v = cur, cur + 1, cur + 2, cur + 3
        labels += [("w", idx), ("x", idx), ("y", idx), ("v", idx)]
        cur += 4
        if idx == r - 1:
            edges += [(u, w), (w, v), (u, y), (y, x), (x, w), (x, v)]
        else:
            edges += [(u, w), (w, v), (u, x), (x, w), (x, y), (y, v)]
        gads.append((u, w, x, y, v))
        u = v
        if idx < r - 1:
            g1 = cur
            labels.append(("g", idx))
            cur += 1
            edges.append((u, g1))
            u = g1
            un = cur
            labels.append(("u", idx + 1))
            cur += 1
            edges.append((u, un))
            u = un
    assert cur == 6 * r
    assert len(edges) == 8 * r - 1
    return cur, labels, edges, gads, 0, u


def build_B(r):
    assert r >= 4
    labels = [("L0", 0), ("u", 0)]
    edges = [(0, 1)]
    u = 1
    cur = 2
    gads = []
    for idx in range(r):
        c, b, x, y, a, v = cur, cur + 1, cur + 2, cur + 3, cur + 4, cur + 5
        labels += [
            ("c", idx),
            ("b", idx),
            ("x", idx),
            ("y", idx),
            ("a", idx),
            ("v", idx),
        ]
        cur += 6
        edges += [(u, c), (c, v), (c, b), (u, x), (x, a), (a, y), (y, v)]
        gads.append((u, c, b, x, y, a, v))
        u = v
        if idx < r - 1:
            if idx == 0:
                g1 = cur
                labels.append(("g0a", 0))
                cur += 1
                edges.append((u, g1))
                u = g1
                g2 = cur
                labels.append(("g0b", 0))
                cur += 1
                edges.append((u, g2))
                u = g2
                un = cur
                labels.append(("u", 1))
                cur += 1
                edges.append((u, un))
                u = un
            else:
                g1 = cur
                labels.append(("g", idx))
                cur += 1
                edges.append((u, g1))
                u = g1
                un = cur
                labels.append(("u", idx + 1))
                cur += 1
                edges.append((u, un))
                u = un
    assert cur == 8 * r + 1
    assert len(edges) == 9 * r
    return cur, labels, edges, gads, 0, u


def check_bipartite(n, edges):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    color = [-1] * n
    color[0] = 0
    q = deque([0])
    while q:
        u = q.popleft()
        for w in adj[u]:
            if color[w] == -1:
                color[w] = 1 - color[u]
                q.append(w)
            elif color[w] == color[u]:
                return None
    return color


def formula_dA_y(r, lab, j):
    t, i = lab

    def d_spine(s):
        uj = 4 * j + 1
        vj = 4 * j + 3
        if j < r - 1:
            if s <= uj:
                return (uj - s) + 2
            if s == uj + 1:
                return 2
            return (s - vj) + 1
        if s <= uj:
            return (uj - s) + 1
        if s == uj + 1:
            return 2
        return (s - vj) + 2

    if t == "L0":
        return d_spine(0)
    if t == "u":
        return d_spine(4 * i + 1)
    if t == "w":
        return d_spine(4 * i + 2)
    if t == "v":
        return d_spine(4 * i + 3)
    if t == "g":
        return d_spine(4 * i + 4)
    if t == "x":
        if i == j:
            return 1
        if i < r - 1:
            return min(1 + d_spine(4 * i + 1), 2 + d_spine(4 * i + 3))
        return min(2 + d_spine(4 * i + 1), 1 + d_spine(4 * i + 3))
    if t == "y":
        if i == j:
            return 0
        if i < r - 1:
            return min(2 + d_spine(4 * i + 1), 1 + d_spine(4 * i + 3))
        return min(1 + d_spine(4 * i + 1), 2 + d_spine(4 * i + 3))
    raise ValueError(lab)


def formula_dB_a(lab, j):
    uj = 1 if j == 0 else 4 * j + 2
    vj = uj + 2

    def d_spine(s):
        if s <= uj:
            return (uj - s) + 2
        if s == uj + 1:
            return 3
        return (s - vj) + 2

    t, i = lab
    if t == "L0":
        return d_spine(0)
    if t == "g0a":
        return d_spine(4)
    if t == "g0b":
        return d_spine(5)
    base = 1 if i == 0 else 4 * i + 2
    if t == "u":
        return d_spine(base)
    if t == "c":
        return d_spine(base + 1)
    if t == "v":
        return d_spine(base + 2)
    if t == "g":
        return d_spine(base + 3)
    ui = base
    vi = base + 2
    if t == "b":
        return 4 if i == j else min(2 + d_spine(ui), 2 + d_spine(vi))
    if t == "x":
        return 1 if i == j else min(1 + d_spine(ui), 3 + d_spine(vi))
    if t == "y":
        return 1 if i == j else min(3 + d_spine(ui), 1 + d_spine(vi))
    if t == "a":
        return 0 if i == j else min(2 + d_spine(ui), 2 + d_spine(vi))
    raise ValueError(lab)


def verify_graphs():
    # 1. Exact exhaustive check for P_3
    n3, e3 = build_P3()
    d3 = all_pairs_dist(n3, e3)
    assert not is_multiset_resolving(n3, d3, ())
    assert is_multiset_resolving(n3, d3, (0,))
    assert not is_edge_multiset_resolving(e3, d3, ())
    assert is_edge_multiset_resolving(e3, d3, (0,))
    print("[OK] P_3: dim_m(P_3) = 1, edim_m(P_3) = 1, diff = 0")

    # 2. Verify A_r and B_r for r = 4..40
    for r in range(4, 41):
        # Family A_r
        nA, labA, edA, gadA, L0A, R0A = build_A(r)
        dA = all_pairs_dist(nA, edA)
        # 3-vertex vertex-resolving set
        assert is_multiset_resolving(nA, dA, (L0A, 1, R0A))
        # r-vertex edge-resolving set and mod-4 invariant
        S_E = [g[3] for g in gadA]
        assert is_edge_multiset_resolving(edA, dA, S_E)
        seen_inv = set()
        for e in edA:
            ds = [min(dA[e[0]][s], dA[e[1]][s]) for s in S_E]
            inv = (
                tuple(sum(1 for d in ds if d % 4 == m) for m in range(4)),
                min(ds),
                max((d for d in ds if d % 4 == 0), default=0),
                max((d for d in ds if d % 4 == 1), default=0),
                max((d for d in ds if d % 4 == 3), default=0),
            )
            assert inv not in seen_inv
            seen_inv.add(inv)
        # Check exact closed-form d_A(z, y_j) and cut-boundary edge twin property for r <= 12
        if r <= 12:
            for z in range(nA):
                for j in range(r):
                    assert dA[z][gadA[j][3]] == formula_dA_y(r, labA[z], j)
            for idx, (ui, wi, xi, yi, vi) in enumerate(gadA):
                if idx < r - 1:
                    e1, e2 = (wi, xi), (xi, yi)
                else:
                    e1, e2 = (wi, xi), (xi, yi)
                for z in range(nA):
                    if z not in (wi, yi):
                        de1 = min(dA[z][e1[0]], dA[z][e1[1]])
                        de2 = min(dA[z][e2[0]], dA[z][e2[1]])
                        assert de1 == de2

        # Family B_r
        nB, labB, edB, gadB, L0B, R0B = build_B(r)
        dB = all_pairs_dist(nB, edB)
        col = check_bipartite(nB, edB)
        assert col is not None
        assert all(col[g[5]] != col[gadB[0][5]] for g in gadB[1:])
        assert is_edge_multiset_resolving(edB, dB, (L0B, 1, R0B))
        S_V = [g[5] for g in gadB]
        assert is_multiset_resolving(nB, dB, S_V)
        seen_b = set()
        for z in range(nB):
            ds = [dB[z][s] for s in S_V]
            ev = [d for d in ds if d % 2 == 0]
            od = [d for d in ds if d % 2 == 1]
            assert (len(ev) == 1) != (len(od) == 1)
            d0 = ev[0] if len(ev) == 1 else od[0]
            maj = od if len(ev) == 1 else ev
            inv = (d0, min(maj))
            assert inv not in seen_b
            seen_b.add(inv)
        if r <= 12:
            for z in range(nB):
                for j in range(r):
                    assert dB[z][gadB[j][5]] == formula_dB_a(labB[z], j)
            for ui, ci, bi, xi, yi, ai, vi in gadB:
                for z in range(nB):
                    if z not in (ci, bi, xi, yi, ai):
                        assert dB[z][ai] == dB[z][bi]

    print("[OK] A_r and B_r verified for all r = 4..40 (distances, invariants, twins, bipartiteness)")

    # 3. Exhaustive brute-force tightness check at r = 4
    nA4, _, edA4, _, _, _ = build_A(4)
    dA4 = all_pairs_dist(nA4, edA4)
    for k in range(1, 3):
        assert not any(is_multiset_resolving(nA4, dA4, S) for S in combinations(range(nA4), k))
    for k in range(1, 4):
        assert not any(is_edge_multiset_resolving(edA4, dA4, S) for S in combinations(range(nA4), k))
    print("[OK] Exhaustive lower-bound check on A_4: dim_m(A_4) = 3, edim_m(A_4) = 4")

    nB4, _, edB4, _, _, _ = build_B(4)
    dB4 = all_pairs_dist(nB4, edB4)
    for k in range(1, 3):
        assert not any(is_edge_multiset_resolving(edB4, dB4, S) for S in combinations(range(nB4), k))
    for k in range(1, 4):
        assert not any(is_multiset_resolving(nB4, dB4, S) for S in combinations(range(nB4), k))
    print("[OK] Exhaustive lower-bound check on B_4: dim_m(B_4) = 4, edim_m(B_4) = 3")


def find_lean_exe():
    for cand in [
        "/c/Users/sntnt/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe",
        r"C:\Users\sntnt\.elan\toolchains\leanprover--lean4---v4.36.0\bin\lean.exe",
        shutil.which("lean"),
    ]:
        if cand and Path(cand).exists():
            return str(cand)
    return None


def check_forbidden_tokens(root: Path):
    # Construct token names dynamically so this file itself triggers no matches
    tokens = [
        "sor" + "ry",
        "adm" + "it",
        "native" + "_decide",
        "implem" + "ented_by",
        "debug." + "skipKernelTC",
    ]
    pat = re.compile(r"\b(" + "|".join(re.escape(t) for t in tokens) + r")\b")
    for p in sorted(root.rglob("*")):
        if p.is_file() and ".git" not in p.parts and "__pycache__" not in p.parts:
            txt = p.read_text(encoding="utf-8", errors="ignore")
            m = pat.search(txt)
            assert m is None, f"Forbidden token {m.group(0)!r} found in {p}"
    print("[OK] Zero forbidden triage tokens across repository")


def verify_lean(root: Path):
    lean_files = [root / "MultisetEdgeDiff.lean", root / "proof.lean"]
    target = next((f for f in lean_files if f.exists()), None)
    assert target is not None, "No Lean proof file found"
    lean_exe = find_lean_exe()
    assert lean_exe is not None, "lean executable not found"
    res = subprocess.run([lean_exe, str(target)], cwd=str(root), capture_output=True, text=True)
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr)
        sys.exit(res.returncode)
    print(f"[OK] Lean 4 verification passed cleanly for {target.name}")


def main():
    graphs_only = "--graphs-only" in sys.argv[1:]
    verify_graphs()
    root = Path(__file__).resolve().parent
    check_forbidden_tokens(root)
    if not graphs_only:
        verify_lean(root)
    print("ALL VERIFICATION CHECKS PASSED")


if __name__ == "__main__":
    main()
