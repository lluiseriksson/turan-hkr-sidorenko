"""Pure (5,6) 3-block S_5-Terwilliger N=7 exact integer certificate solver for pi(H_4^5) < 39/100 < 2/5.

Uses ONLY the (5,6) flag-algebra blocks (zero (4,5) and zero (3,5) terms), yielding a
single-term finite-n envelope B_{4,5}(n) = tau_{4,5} + C_{56} / (n - 6) for all n >= 7.
"""

import itertools
import json
import math
import pathlib
from fractions import Fraction
import numpy as np
import cvxpy as cp
import networkx as nx


def build_integer_terwilliger_bases():
    U0 = np.zeros((32, 6), dtype=np.int64)
    for w in range(6):
        for x in range(32):
            if x.bit_count() == w:
                U0[x, w] = 1
    U1 = np.zeros((32, 4), dtype=np.int64)
    for idx, w in enumerate(range(1, 5)):
        for x in range(32):
            if x.bit_count() == w:
                U1[x, idx] = ((x >> 0) & 1) - ((x >> 1) & 1)
    U2 = np.zeros((32, 2), dtype=np.int64)
    for idx, w in enumerate(range(2, 4)):
        for x in range(32):
            if x.bit_count() == w:
                b = [(x >> i) & 1 for i in range(5)]
                U2[x, idx] = (b[0] - b[1]) * (b[2] - b[3])
    return U0, U1, U2


def main():
    repo = pathlib.Path(__file__).resolve().parent.parent
    (repo / "certs").mkdir(parents=True, exist_ok=True)

    atlas7 = [G for G in nx.graph_atlas_g() if G.number_of_nodes() == 7]
    adjs = []
    for G in atlas7:
        adj = [0] * 7
        for u, v in G.edges():
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        if min(x.bit_count() for x in adj) >= 3:
            adjs.append(adj)
    assert len(adjs) == 150

    U0_i, U1_i, U2_i = build_integer_terwilliger_bases()
    U0, U1, U2 = U0_i.astype(np.float64), U1_i.astype(np.float64), U2_i.astype(np.float64)
    n0 = np.linalg.norm(U0, axis=0)
    n1 = np.linalg.norm(U1, axis=0)
    n2 = np.linalg.norm(U2, axis=0)
    U0n, U1n, U2n = U0 / n0, U1 / n1, U2 / n2

    perms5 = list(itertools.permutations(range(5)))
    E_abc = {}
    for x in range(32):
        a = x.bit_count()
        for y in range(32):
            b = y.bit_count()
            c = (x & y).bit_count()
            E_abc.setdefault((a, b, c), np.zeros((32, 32)))[x, y] += 1.0
    for k in E_abc:
        E_abc[k] /= E_abc[k].sum()
    B_abc = {k: (U0n.T @ E @ U0n, U1n.T @ E @ U1n, U2n.T @ E @ U2n) for k, E in E_abc.items()}

    F = []
    for adj in adjs:
        dens = 1.0 - (sum(x.bit_count() for x in adj) // 2) / 21.0
        B0_0 = np.zeros((6, 6)); B1_0 = np.zeros((4, 4)); B2_0 = np.zeros((2, 2))
        B0_1 = np.zeros((6, 6)); B1_1 = np.zeros((4, 4)); B2_1 = np.zeros((2, 2))
        for u in range(7):
            for v in range(u + 1, 7):
                inG = (adj[u] >> v) & 1
                mask_S = 127 ^ (1 << u) ^ (1 << v)
                xu = (~adj[v]) & mask_S
                xv = (~adj[u]) & mask_S
                a, b, c = xu.bit_count(), xv.bit_count(), (xu & xv).bit_count()
                m0, m1, m2 = B_abc[(a, b, c)]
                m0t, m1t, m2t = B_abc[(b, a, c)]
                if inG:
                    B0_0 += (m0 + m0t) / 42.0
                    B1_0 += (m1 + m1t) / 42.0
                    B2_0 += (m2 + m2t) / 42.0
                else:
                    B0_1 += (m0 + m0t) / 42.0
                    B1_1 += (m1 + m1t) / 42.0
                    B2_1 += (m2 + m2t) / 42.0
        F.append((dens, B0_0, B1_0, B2_0, B0_1, B1_1, B2_1))

    Q0_0 = cp.Variable((6, 6), PSD=True)
    Q1_0 = cp.Variable((4, 4), PSD=True)
    Q2_0 = cp.Variable((2, 2), PSD=True)
    Q0_1 = cp.Variable((6, 6), PSD=True)
    Q1_1 = cp.Variable((4, 4), PSD=True)
    Q2_1 = cp.Variable((2, 2), PSD=True)
    lam = cp.Variable()
    cons = [
        F[i][0]
        + cp.sum(cp.multiply(Q0_0, F[i][1]))
        + cp.sum(cp.multiply(Q1_0, F[i][2]))
        + cp.sum(cp.multiply(Q2_0, F[i][3]))
        + cp.sum(cp.multiply(Q0_1, F[i][4]))
        + cp.sum(cp.multiply(Q1_1, F[i][5]))
        + cp.sum(cp.multiply(Q2_1, F[i][6]))
        <= lam
        for i in range(len(F))
    ]
    reg = 2e-6 * (
        cp.trace(Q0_0) + cp.trace(Q1_0) + cp.trace(Q2_0)
        + cp.trace(Q0_1) + cp.trace(Q1_1) + cp.trace(Q2_1)
    )
    cp.Problem(cp.Minimize(lam + reg), cons).solve(solver=cp.CLARABEL, tol_gap_abs=1e-10, tol_gap_rel=1e-10)
    print(f"Pure (5,6) float SDP optimum: pi(H_4^5) <= {lam.value:.10f}")

    S = 5000
    DEN7 = 5040 * S * S

    def round_chol(M, inv_diag, tol=1e-7):
        Ms = 0.5 * (M + M.T)
        Ms = np.diag(inv_diag) @ Ms @ np.diag(inv_diag)
        vals, vecs = np.linalg.eigh(Ms)
        cols = [vec * math.sqrt(val) * S for val, vec in zip(vals, vecs.T) if val > tol]
        if not cols:
            return [[0] for _ in range(Ms.shape[0])]
        return np.rint(np.column_stack(cols)).astype(int).tolist()

    L0_0 = round_chol(Q0_0.value, 1.0 / n0)
    L1_0 = round_chol(Q1_0.value, 1.0 / n1)
    L2_0 = round_chol(Q2_0.value, 1.0 / n2)
    L0_1 = round_chol(Q0_1.value, 1.0 / n0)
    L1_1 = round_chol(Q1_1.value, 1.0 / n1)
    L2_1 = round_chol(Q2_1.value, 1.0 / n2)

    def build_Qfull_int(L0, L1, L2):
        M = [[0] * 32 for _ in range(32)]
        for U, L in [(U0_i, L0), (U1_i, L1), (U2_i, L2)]:
            r_c = len(L[0])
            UL = [[sum(int(U[x, j]) * L[j][k] for j in range(len(L))) for k in range(r_c)] for x in range(32)]
            for x in range(32):
                for y in range(32):
                    M[x][y] += sum(UL[x][k] * UL[y][k] for k in range(r_c))
        Qfull = [[0] * 32 for _ in range(32)]
        for p in perms5:
            mp = [sum((((x >> i) & 1) << p[i]) for i in range(5)) for x in range(32)]
            for x in range(32):
                mx = mp[x]
                row = Qfull[x]
                mrow = M[mx]
                for y in range(32):
                    row[y] += mrow[mp[y]]
        return Qfull

    Qf0 = build_Qfull_int(L0_0, L1_0, L2_0)
    Qf1 = build_Qfull_int(L0_1, L1_1, L2_1)

    max_num = -10**30
    worst_idx = -1
    for idx, adj in enumerate(adjs):
        e_cnt = sum(x.bit_count() for x in adj) // 2
        score = 240 * S * S * (21 - e_cnt)
        s56 = 0
        for u in range(7):
            for v in range(u + 1, 7):
                inG = (adj[u] >> v) & 1
                S_verts = [w for w in range(7) if w != u and w != v]
                xu = 0; xv = 0
                for bit, w in enumerate(S_verts):
                    if not ((adj[v] >> w) & 1): xu |= 1 << bit
                    if not ((adj[u] >> w) & 1): xv |= 1 << bit
                Q = Qf0 if inG else Qf1
                s56 += Q[xu][xv] + Q[xv][xu]
        score += s56
        if score > max_num:
            max_num = score
            worst_idx = idx

    pi_frac = Fraction(max_num, DEN7)
    d56_max = max(max(Qf0[x][x] for x in range(32)), max(Qf1[x][x] for x in range(32)))
    C_nm6 = Fraction(d56_max, 120 * S * S)

    def B45(n: int) -> Fraction:
        return pi_frac + C_nm6 * Fraction(1, n - 6)

    print(f"PURE (5,6) EXACT INTEGER AUDIT (S={S}, DEN7={DEN7:,}):")
    print(f"  max_num = {max_num:,}, gcd = {math.gcd(max_num, DEN7)}")
    print(f"  pi(H_4^5) <= {pi_frac} = {float(pi_frac):.12f} < 39/100 ({pi_frac < Fraction(39, 100)})")
    print(f"  d56_max = {d56_max:,} => C_56 = {C_nm6} = {float(C_nm6):.10f}")
    for label, targ_fn in [
        ("N=7 avg (10/21)", lambda n: Fraction(10, 21)),
        ("Sidorenko finite-n ((2n-5)/(5(n-4)))", lambda n: Fraction(2 * n - 5, 5 * (n - 4))),
        ("Sidorenko 1982 asymp (2/5)", lambda n: Fraction(2, 5)),
        ("39/100 (0.39)", lambda n: Fraction(39, 100)),
    ]:
        n0 = 7
        while B45(n0) >= targ_fn(n0) and n0 < 100000:
            n0 += 1
        print(f"  Crossover vs {label:38s}: n >= {n0} (B({n0-1})={float(B45(n0-1)):.6f}, B({n0})={float(B45(n0)):.6f})")

    # Triple covering design C_3(n, n-5, n-6) = C(n,5) - ex(n, H_4^5) >= ceil(C(n,5)*(1 - B45(n)))
    print("Sample triple covering design lower bounds C_3(n, n-5, n-6):")
    for n in [30, 50, 81, 100, 500]:
        c_n5 = math.comb(n, 5)
        sid_lb = math.ceil(c_n5 * Fraction(3 * (n - 5), 5 * (n - 4)))
        our_lb = math.ceil(c_n5 * (Fraction(1) - B45(n)))
        print(f"  n={n:3d}: Sidorenko >= {sid_lb:,} | Ours >= {our_lb:,} (+{our_lb - sid_lb:,})")

    cert = {
        "problem": "pi(H_4^5) = pi(5-uniform 4 edges on 6 vertices)",
        "scale_S": S,
        "DEN7": DEN7,
        "exact_numerator_DEN7": max_num,
        "exact_fraction_pi_H45": f"{pi_frac.numerator}/{pi_frac.denominator}",
        "num_graphs_min_deg_ge_3": len(adjs),
        "worst_graph_index": worst_idx,
        "L_56_t0": {"V0": L0_0, "V1": L1_0, "V2": L2_0},
        "L_56_t1": {"V0": L0_1, "V1": L1_1, "V2": L2_1},
        "finite_n_raw": {
            "d56_max": d56_max,
            "C_56_fraction": f"{C_nm6.numerator}/{C_nm6.denominator}",
        },
        "graphs_adj7": adjs,
    }
    out_p = repo / "certs" / "cert_h45.json"
    out_p.write_text(json.dumps(cert, separators=(",", ":")), encoding="utf-8")
    print(f"Wrote {out_p} ({out_p.stat().st_size:,} bytes)")


if __name__ == "__main__":
    main()
