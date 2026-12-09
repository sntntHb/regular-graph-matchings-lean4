#!/usr/bin/env python3
"""
Independent computational verification for FORM-21220
(Friedland, arXiv:1112.5632, Section 6 non-bipartite k-matching conjecture
and Section 7 non-bipartite monomer-dimer entropy lower bounds).

Uses Python standard library only.
"""

import math
import random
from itertools import combinations


def phi_on(adj, k, verts):
    """Canonical recursive definition of weighted k-matching count (k-haffnian)."""
    if k == 0:
        return 1
    if not verts:
        return 0
    u = verts[0]
    rest = verts[1:]
    total = phi_on(adj, k, rest)
    for idx, v in enumerate(rest):
        w = adj[u][v]
        if w:
            rem = rest[:idx] + rest[idx + 1:]
            total += w * phi_on(adj, k - 1, rem)
    return total


def phi(adj, k):
    return phi_on(adj, k, list(range(len(adj))))


def phi_bruteforce(adj, k):
    """Independent brute-force enumeration over all k-subsets of edges."""
    n = len(adj)
    edges = [(i, j, adj[i][j]) for i in range(n) for j in range(i + 1, n) if adj[i][j] > 0]
    total = 0
    for comb in combinations(edges, k):
        used = set()
        ok = True
        prod = 1
        for u, v, w in comb:
            if u in used or v in used:
                ok = False
                break
            used.add(u)
            used.add(v)
            prod *= w
        if ok:
            total += prod
    return total


def is_loopless_regular(adj):
    n = len(adj)
    for i in range(n):
        if adj[i][i] != 0:
            return False, -1
        for j in range(n):
            if adj[i][j] != adj[j][i] or adj[i][j] < 0:
                return False, -1
    degs = [sum(row) for row in adj]
    if len(set(degs)) != 1:
        return False, -1
    return True, degs[0]


def cycle_poly(m):
    """Matching polynomial coefficients of cycle C_m (m >= 2)."""
    if m == 2:
        return [1, 2]
    # Path matching polynomials P_0, P_1, ...
    P = [[1], [1]]
    for t in range(2, m + 1):
        a = P[t - 1]
        b = [0] + P[t - 2]
        L = max(len(a), len(b))
        P.append([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(L)])
    a = P[m - 1]
    b = [0] + [2 * x for x in P[m - 2]]
    L = max(len(a), len(b))
    return [(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(L)]


def poly_mul(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res


def poly_ge(a, b):
    L = max(len(a), len(b))
    return all((a[i] if i < len(a) else 0) >= (b[i] if i < len(b) else 0) for i in range(L))


def partitions_min2(n, min_part=2):
    """All integer partitions of n into parts >= 2."""
    if n == 0:
        yield []
        return
    for p in range(min_part, n + 1):
        for rest in partitions_min2(n - p, p):
            yield [p] + rest


def verify_two_regular_all(max_n=16):
    """Verify exact FKM 2-regular multigraph lower bound and unified binomial bound."""
    count = 0
    for n in range(2, max_n + 1):
        q = n // 3
        binom_poly = [math.comb(q, k) * (3 ** k) for k in range(q + 1)]
        if n == 2:
            fkm_poly = cycle_poly(2)
        elif n % 3 == 0:
            fkm_poly = [1]
            for _ in range(n // 3):
                fkm_poly = poly_mul(fkm_poly, cycle_poly(3))
        elif n % 3 == 1:
            fkm_poly = cycle_poly(4)
            for _ in range((n - 4) // 3):
                fkm_poly = poly_mul(fkm_poly, cycle_poly(3))
        else:
            fkm_poly = cycle_poly(5)
            for _ in range((n - 5) // 3):
                fkm_poly = poly_mul(fkm_poly, cycle_poly(3))
        assert poly_ge(fkm_poly, binom_poly), f"FKM >= binom failed at n={n}"
        for part in partitions_min2(n):
            p = [1]
            for m in part:
                p = poly_mul(p, cycle_poly(m))
            assert poly_ge(p, fkm_poly), f"2-regular FKM bound failed for n={n}, part={part}"
            assert poly_ge(p, binom_poly), f"2-regular binom bound failed for n={n}, part={part}"
            count += 1
    print(f"[PASS] Verified FKM exact & unified binomial lower bounds on all {count} 2-regular multigraph types (N=2..{max_n}).")


def eulerian_orientation(adj):
    """Construct Eulerian orientation D of an even-degree loopless multigraph A."""
    n = len(adj)
    rem = [row[:] for row in adj]
    D = [[0] * n for _ in range(n)]
    while True:
        start = -1
        for i in range(n):
            if any(rem[i][j] > 0 for j in range(n)):
                start = i
                break
        if start == -1:
            break
        # Walk until revisiting a vertex
        path = [start]
        pos = {start: 0}
        cur = start
        while True:
            nxt = next(j for j in range(n) if rem[cur][j] > 0)
            rem[cur][nxt] -= 1
            rem[nxt][cur] -= 1
            if nxt in pos:
                idx = pos[nxt]
                cyc = path[idx:] + [nxt]
                for t in range(len(cyc) - 1):
                    D[cyc[t]][cyc[t + 1]] += 1
                # Put back prefix edges
                for t in range(idx):
                    u, v = path[t], path[t + 1]
                    rem[u][v] += 1
                    rem[v][u] += 1
                break
            pos[nxt] = len(path)
            path.append(nxt)
            cur = nxt
    return D


def bipartite_matching(D):
    """Find a perfect matching in an r-regular bipartite multigraph D (r >= 1)."""
    n = len(D)
    matchL = [-1] * n
    matchR = [-1] * n
    for u0 in range(n):
        if matchL[u0] != -1:
            continue
        parentR = [-1] * n
        visitedL = [False] * n
        queue = [u0]
        visitedL[u0] = True
        found_v = -1
        while queue and found_v == -1:
            u = queue.pop(0)
            for v in range(n):
                if D[u][v] > 0 and parentR[v] == -1:
                    parentR[v] = u
                    if matchR[v] == -1:
                        found_v = v
                        break
                    u2 = matchR[v]
                    if not visitedL[u2]:
                        visitedL[u2] = True
                        queue.append(u2)
        assert found_v != -1, "Hall's theorem failed!"
        v = found_v
        while v != -1:
            u = parentR[v]
            prev_v = matchL[u]
            matchL[u] = v
            matchR[v] = u
            v = prev_v
    return matchL


def petersen_two_factor(adj):
    """Extract a loopless 2-factor from a loopless 2r-regular multigraph."""
    D = eulerian_orientation(adj)
    n = len(adj)
    pi = bipartite_matching(D)
    B = [[0] * n for _ in range(n)]
    for i in range(n):
        j = pi[i]
        assert i != j and D[i][j] > 0
        B[i][j] += 1
        B[j][i] += 1
    ok, deg = is_loopless_regular(B)
    assert ok and deg == 2
    for i in range(n):
        for j in range(n):
            assert B[i][j] <= adj[i][j]
    return B


def make_kn(n):
    return [[0 if i == j else 1 for j in range(n)] for i in range(n)]


def make_krr(r):
    n = 2 * r
    return [[1 if (i < r) != (j < r) else 0 for j in range(n)] for i in range(n)]


def make_petersen():
    edges = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
        (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
        (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
    ]
    A = [[0] * 10 for _ in range(10)]
    for u, v in edges:
        A[u][v] = A[v][u] = 1
    return A


def make_bridged_cubic_10():
    """Cubic graph on 10 vertices with a bridge (two K4-minus-edge joined by a bridge via 2-vertex gadgets)."""
    # 10-vertex bridged cubic multigraph: two 3-vertex blocks + one 4-vertex block?
    # Simplest bridged cubic simple graph has 10 vertices:
    # Block A: vertices 0,1,2,3,4 (K_4 with edge (0,1) subdivided by 4)
    # Block B: vertices 5,6,7,8,9 (same), bridge (4, 9).
    edges = [
        (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (0, 4), (1, 4),
        (5, 7), (5, 8), (6, 7), (6, 8), (7, 8), (5, 9), (6, 9),
        (4, 9),
    ]
    A = [[0] * 10 for _ in range(10)]
    for u, v in edges:
        A[u][v] = A[v][u] = 1
    return A


def make_disjoint_union(graphs):
    total_n = sum(len(g) for g in graphs)
    A = [[0] * total_n for _ in range(total_n)]
    off = 0
    for g in graphs:
        m = len(g)
        for i in range(m):
            for j in range(m):
                A[off + i][off + j] = g[i][j]
        off += m
    return A


def make_multi_triangle(l):
    """2l-regular multigraph on 3 vertices."""
    return [[0 if i == j else l for j in range(3)] for i in range(3)]


def make_random_regular_multigraph(n, r, rng):
    """Construct a loopless r-regular multigraph on n vertices (nr even)."""
    assert (n * r) % 2 == 0
    while True:
        stubs = []
        for i in range(n):
            stubs.extend([i] * r)
        rng.shuffle(stubs)
        A = [[0] * n for _ in range(n)]
        ok = True
        for idx in range(0, len(stubs), 2):
            u, v = stubs[idx], stubs[idx + 1]
            if u == v:
                ok = False
                break
            A[u][v] += 1
            A[v][u] += 1
        if ok:
            return A


def verify_test_battery():
    rng = random.Random(20261209)
    graphs = [
        ("K_4 (r=3, N=4)", make_kn(4)),
        ("K_5 (r=4, N=5)", make_kn(5)),
        ("K_6 (r=5, N=6)", make_kn(6)),
        ("K_{3,3} (r=3, N=6)", make_krr(3)),
        ("K_{4,4} (r=4, N=8)", make_krr(4)),
        ("2 * T_1 (r=2, N=6)", make_disjoint_union([make_multi_triangle(1)] * 2)),
        ("2 * T_2 (r=4, N=6)", make_disjoint_union([make_multi_triangle(2)] * 2)),
        ("3 * T_1 (r=2, N=9)", make_disjoint_union([make_multi_triangle(1)] * 3)),
        ("Petersen (r=3, N=10)", make_petersen()),
        ("Bridged cubic (r=3, N=10)", make_bridged_cubic_10()),
    ]
    for idx in range(25):
        n = rng.choice([4, 6, 8, 9, 10])
        r = rng.choice([1, 2, 3, 4, 5])
        if (n * r) % 2 != 0:
            r += 1
        graphs.append((f"Random (r={r}, N={n}) #{idx}", make_random_regular_multigraph(n, r, rng)))

    for name, A in graphs:
        ok, r = is_loopless_regular(A)
        assert ok, f"{name} not loopless regular"
        N = len(A)
        # Check Petersen 2-factor on 2A (and on A if r even)
        twoA = [[2 * x for x in row] for row in A]
        H2 = petersen_two_factor(twoA)
        if r % 2 == 0:
            H1 = petersen_two_factor(A)

        max_k = N // 2
        for k in range(max_k + 1):
            val = phi(A, k)
            if N <= 8:
                assert val == phi_bruteforce(A, k), f"phi mismatch on {name}, k={k}"
            # Check scaling
            assert phi(twoA, k) == (2 ** k) * val
            # Check 2-factor monotonicity
            assert phi(twoA, k) >= phi(H2, k)
            # Check unified binomial lower bound
            rhs = math.comb(N // 3, k) * (3 ** k)
            assert (2 ** k) * val >= rhs, f"Main bound failed on {name}, k={k}"
            if r % 2 == 0:
                assert val >= phi(H1, k) >= rhs, f"Even bound failed on {name}, k={k}"
            # Check greedy r-dependent bound (when N = 2n even)
            if N % 2 == 0:
                n = N // 2
                prod = 1
                for i in range(k):
                    prod *= max(0, n * r - i * (2 * r - 1))
                assert math.factorial(k) * val >= prod, f"Greedy bound failed on {name}, k={k}"

    print(f"[PASS] Verified all theorems (scaling, Petersen 2-factor, main bound, even bound, greedy bound) on {len(graphs)} regular multigraphs.")


def print_entropy_bounds():
    print("\nNon-bipartite monomer-dimer entropy lower bounds h_G(p) for p in (0, 2/3]:")
    print(f"{'p':>6s} | {'All r>=2 (3/2 bound)':>22s} | {'Even r>=2 (3 bound)':>22s}")
    print("-" * 58)
    for p in [0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 2.0 / 3.0]:
        q = 2.0 / 3.0
        bin_ent = q * math.log(q) - p * math.log(p) - ((q - p) * math.log(q - p) if q - p > 1e-12 else 0.0)
        h_all = 0.5 * (bin_ent + p * math.log(1.5))
        h_even = 0.5 * (bin_ent + p * math.log(3.0))
        print(f"{p:6.4f} | {h_all:22.6f} | {h_even:22.6f}")


if __name__ == "__main__":
    verify_two_regular_all(max_n=16)
    verify_test_battery()
    print_entropy_bounds()
