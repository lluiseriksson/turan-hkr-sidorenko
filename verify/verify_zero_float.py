"""Primary AST-audited, pure-stdlib, zero-float verifier for:
  - Theorem 1.1: Infinite 2-parameter Handshaking-Sidorenko breakthrough on pi(H_k^r)
                 for all odd r >= 7 and even k in (r/2 + 2, r - 1]
  - Theorem 1.2: Exact S_5-Terwilliger N=7 certification of pi(H_4^5) <= 146,145,983/375,000,000 < 39/100 < 2/5
                 and explicit one-term all-n envelope B_{4,5}(n) (n >= 7).

Verifies 6 independent checks in exact arbitrary-precision integer and Fraction arithmetic:
  [1] Strict self-AST audit (zero float/complex, zero arithmetic '/', strict stdlib whitelist, JSON int guard).
  [2] Independent from-scratch enumeration of all 150 non-isomorphic 7-vertex 2-graphs with min_deg >= 3.
  [3] Exact pure-integer 3-block S_5-Terwilliger PSD Gram reconstruction Qf0, Qf1 (32x32, 120 S_5 perms).
  [4] Exhaustive exact integer audit of all 150 graphs => pi(H_4^5) <= 146,145,983/375,000,000 < 39/100 < 2/5.
  [5] Exact one-term finite-n residual constant C_56, all 4 sharp crossovers (15, 27, 80, 2745), and C_3 bounds.
  [6] Exact rational audit of Theorem 1.1 (finite-n & asymptotic Handshaking-Sidorenko) for all odd r in [7..51].
"""

import ast
import itertools
import json
import math
import pathlib
import time
from fractions import Fraction

ALLOWED_IMPORTS = {"ast", "itertools", "json", "math", "pathlib", "time", "fractions"}
FORBIDDEN_NAMES = {"float", "complex", "eval", "exec", "compile", "__import__"}


def ast_audit(path: pathlib.Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            raise AssertionError(f"Float/complex literal in {path.name}:{node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                top = alias.name.split(".")[0]
                if top not in ALLOWED_IMPORTS:
                    raise AssertionError(f"Non-whitelisted import {alias.name} in {path.name}")
        if isinstance(node, ast.ImportFrom):
            top = (node.module or "").split(".")[0]
            if top not in ALLOWED_IMPORTS:
                raise AssertionError(f"Non-whitelisted from-import {node.module} in {path.name}")
        if isinstance(node, ast.Name) and node.id in FORBIDDEN_NAMES:
            raise AssertionError(f"Forbidden builtin {node.id} in {path.name}:{node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            is_path_join = (
                isinstance(node.right, ast.Constant) and isinstance(node.right.value, str)
            )
            if not is_path_join:
                raise AssertionError(f"Disallowed '/' operator in {path.name}:{node.lineno}")


def assert_no_json_floats(obj) -> None:
    if isinstance(obj, dict):
        for k, v in obj.items():
            assert_no_json_floats(k)
            assert_no_json_floats(v)
    elif isinstance(obj, list):
        for v in obj:
            assert_no_json_floats(v)
    elif isinstance(obj, (bool, int, str)) or obj is None:
        return
    else:
        raise AssertionError(f"Non-integer/string JSON value of type {type(obj).__name__}")


def canon_graph7(adj) -> int:
    """Exact canonical 21-bit edge code of a 7-vertex graph under S_7 (pruned by degree order)."""
    degs = [x.bit_count() for x in adj]
    # Partition vertices by degree to prune S_7 dramatically while remaining 100% exact
    by_deg = {}
    for v, d in enumerate(degs):
        by_deg.setdefault(d, []).append(v)
    groups = [by_deg[d] for d in sorted(by_deg)]
    best = 1 << 22
    # Cartesian product of permutations within each degree class
    for grp_perms in itertools.product(*(itertools.permutations(g) for g in groups)):
        perm = []
        for gp in grp_perms:
            perm.extend(gp)
        code = 0
        bit = 0
        for i in range(7):
            ai = adj[perm[i]]
            for j in range(i + 1, 7):
                if (ai >> perm[j]) & 1:
                    code |= 1 << bit
                bit += 1
        if code < best:
            best = code
    return best


def enumerate_all_150_graphs_min_deg_3():
    """Independently enumerate ALL non-isomorphic 7-vertex graphs with min_deg >= 3 via exact backtracking.

    Every 7-vertex graph with min_deg >= 3 has 11 <= e <= 21 edges and degree sequence
    3 <= d_0 <= d_1 <= ... <= d_6 <= 6 with sum(d_i) even. We enumerate all graphical
    degree sequences, generate all non-isomorphic realizations by exact backtracking with
    vertex-symmetry breaking, and canonicalize under S_7.
    """
    # Enumerate by extending all non-isomorphic 6-vertex graphs with min_deg >= 2!
    # First enumerate all non-isomorphic 6-vertex graphs with min_deg >= 2 (2^15 = 32,768 masks -> <0.15s!)
    edges6 = [(u, v) for u in range(6) for v in range(u + 1, 6)]
    perms6 = list(itertools.permutations(range(6)))
    # Precompute bit-position map for S_6 on 15 edges
    e6_idx = {e: i for i, e in enumerate(edges6)}
    seen6 = set()
    g6_d2 = []
    # Every 6-vertex graph with min_deg >= 2 has >= 6 edges
    for mask in range(1 << 15):
        if mask.bit_count() < 6:
            continue
        adj6 = [0] * 6
        for bi, (u, v) in enumerate(edges6):
            if (mask >> bi) & 1:
                adj6[u] |= 1 << v
                adj6[v] |= 1 << u
        if min(x.bit_count() for x in adj6) < 2:
            continue
        # Canonicalize on 6 vertices using degree-pruned S_6
        degs = [x.bit_count() for x in adj6]
        by_d = {}
        for v, d in enumerate(degs):
            by_d.setdefault(d, []).append(v)
        groups = [by_d[d] for d in sorted(by_d)]
        best6 = 1 << 16
        for grp_perms in itertools.product(*(itertools.permutations(g) for g in groups)):
            perm = []
            for gp in grp_perms:
                perm.extend(gp)
            c = 0
            bit = 0
            for i in range(6):
                ai = adj6[perm[i]]
                for j in range(i + 1, 6):
                    if (ai >> perm[j]) & 1:
                        c |= 1 << bit
                    bit += 1
            if c < best6:
                best6 = c
        if best6 not in seen6:
            seen6.add(best6)
            g6_d2.append(adj6)

    # Now every 7-vertex graph with min_deg >= 3 has deleting vertex 6 leaving a 6-vertex graph
    # with min_deg >= 2, and vertex 6 connects to all degree-2 vertices of G-v6 plus enough others for deg >= 3!
    seen7 = {}
    for adj6 in g6_d2:
        need = 0
        for v in range(6):
            if adj6[v].bit_count() == 2:
                need |= 1 << v
        for s in range(64):
            if (s & need) != need or s.bit_count() < 3:
                continue
            adj7 = [adj6[v] | (64 if ((s >> v) & 1) else 0) for v in range(6)] + [s]
            c7 = canon_graph7(adj7)
            if c7 not in seen7:
                seen7[c7] = adj7
    return seen7


def build_pure_int_terwilliger_bases():
    U0 = [[1 if x.bit_count() == w else 0 for w in range(6)] for x in range(32)]
    U1 = [
        [(((x >> 0) & 1) - ((x >> 1) & 1)) if x.bit_count() == w else 0 for w in range(1, 5)]
        for x in range(32)
    ]
    U2 = [
        [
            ((((x >> 0) & 1) - ((x >> 1) & 1)) * (((x >> 2) & 1) - ((x >> 3) & 1)))
            if x.bit_count() == w
            else 0
            for w in range(2, 4)
        ]
        for x in range(32)
    ]
    return U0, U1, U2


def build_Qfull_int(U0, U1, U2, block_dict, perms5):
    M = [[0] * 32 for _ in range(32)]
    for U, L in [(U0, block_dict["V0"]), (U1, block_dict["V1"]), (U2, block_dict["V2"])]:
        rc = len(L[0])
        UL = [[sum(U[x][j] * L[j][k] for j in range(len(L))) for k in range(rc)] for x in range(32)]
        for x in range(32):
            for y in range(32):
                M[x][y] += sum(UL[x][k] * UL[y][k] for k in range(rc))
    Qf = [[0] * 32 for _ in range(32)]
    for p in perms5:
        mp = [sum((((x >> i) & 1) << p[i]) for i in range(5)) for x in range(32)]
        for x in range(32):
            mx = mp[x]
            row = Qf[x]
            mrow = M[mx]
            for y in range(32):
                row[y] += mrow[mp[y]]
    return Qf


def main() -> None:
    start_ns = time.monotonic_ns()
    here = pathlib.Path(__file__).resolve()
    repo = here.parent.parent

    # [1] Strict self-AST audit + JSON int audit
    ast_audit(here)
    cert = json.loads((repo / "certs" / "cert_h45.json").read_text(encoding="utf-8"))
    assert_no_json_floats(cert)
    S = cert["scale_S"]
    DEN7 = cert["DEN7"]
    assert DEN7 == 5040 * S * S
    print("[1/6] PASS: Self-AST & JSON audit (zero float/complex, zero arithmetic '/', pure stdlib)")

    # [2] Independent from-scratch enumeration of ALL 150 7-vertex graphs with min_deg >= 3
    seen7 = enumerate_all_150_graphs_min_deg_3()
    assert len(seen7) == 150, f"Expected 150 graphs, got {len(seen7)}"
    cert_canons = {canon_graph7(adj) for adj in cert["graphs_adj7"]}
    assert cert_canons == set(seen7.keys()), "Certificate graph list does not match exact all-150 set!"
    print(f"[2/6] PASS: Independently enumerated all {len(seen7)} non-isomorphic 7-vertex graphs with min_deg >= 3")

    # [3] Exact pure-integer 3-block S_5-Terwilliger PSD Gram reconstruction
    U0, U1, U2 = build_pure_int_terwilliger_bases()
    perms5 = list(itertools.permutations(range(5)))
    Qf0 = build_Qfull_int(U0, U1, U2, cert["L_56_t0"], perms5)
    Qf1 = build_Qfull_int(U0, U1, U2, cert["L_56_t1"], perms5)
    d56_max = max(max(Qf0[x][x] for x in range(32)), max(Qf1[x][x] for x in range(32)))
    assert d56_max == cert["finite_n_raw"]["d56_max"]
    print(f"[3/6] PASS: Reconstructed exact integer S_5-Terwilliger 32x32 PSD blocks (d56_max={d56_max:,})")

    # [4] Exhaustive exact integer evaluation across ALL 150 graphs
    max_num = -(1 << 100)
    for adj in seen7.values():
        e_cnt = sum(x.bit_count() for x in adj) // 2
        score = 240 * S * S * (21 - e_cnt)
        for u in range(7):
            for v in range(u + 1, 7):
                inG = (adj[u] >> v) & 1
                S_verts = [w for w in range(7) if w != u and w != v]
                xu = 0
                xv = 0
                for bit, w in enumerate(S_verts):
                    if not ((adj[v] >> w) & 1):
                        xu |= 1 << bit
                    if not ((adj[u] >> w) & 1):
                        xv |= 1 << bit
                Q = Qf0 if inG else Qf1
                score += Q[xu][xv] + Q[xv][xu]
        if score > max_num:
            max_num = score

    assert max_num == cert["exact_numerator_DEN7"]
    pi_frac = Fraction(max_num, DEN7)
    assert f"{pi_frac.numerator}/{pi_frac.denominator}" == cert["exact_fraction_pi_H45"]
    assert pi_frac < Fraction(39, 100) < Fraction(2, 5)
    print(f"[4/6] PASS: All 150 graphs audited => pi(H_4^5) <= {pi_frac} < 39/100 < 2/5")

    # [5] Exact one-term finite-n envelope B_{4,5}(n), 4 sharp crossovers, and C_3 covering bounds
    C56 = Fraction(d56_max, 120 * S * S)
    assert f"{C56.numerator}/{C56.denominator}" == cert["finite_n_raw"]["C_56_fraction"]

    def B45(n: int) -> Fraction:
        return pi_frac + C56 * Fraction(1, n - 6)

    crossovers = [
        ("N=7 avg (10/21)", lambda n: Fraction(10, 21), 15),
        ("Finite-n Sidorenko ((2n-5)/(5(n-4)))", lambda n: Fraction(2 * n - 5, 5 * (n - 4)), 27),
        ("Asymptotic Sidorenko (2/5)", lambda n: Fraction(2, 5), 80),
        ("39/100 (0.39)", lambda n: Fraction(39, 100), 2745),
    ]
    for name, targ_fn, n0 in crossovers:
        assert B45(n0 - 1) >= targ_fn(n0 - 1) and B45(n0) < targ_fn(n0), f"Crossover failed for {name}"
    # Check sample triple covering design C_3(n, n-5, n-6) integer lower bounds
    for n, exp_ours, exp_sid in [
        (30, 82459, 82215),
        (50, 1256456, 1243620),
        (100, 45337905, 44701965),
        (500, 155377595033, 152838048825),
    ]:
        cn5 = math.comb(n, 5)
        ours = math.ceil(cn5 * (Fraction(1) - B45(n)))
        sid = math.ceil(cn5 * Fraction(3 * (n - 5), 5 * (n - 4)))
        assert ours == exp_ours and sid == exp_sid and ours > sid
    print("[5/6] PASS: One-term envelope B_{4,5}(n), all 4 sharp crossovers (15, 27, 80, 2745), and C_3 bounds verified")

    # [6] Theorem 1.1: Infinite 2-parameter Handshaking-Sidorenko rational strict beat for all odd r in [7..51]
    cnt_pairs = 0
    for r in range(7, 52, 2):
        for d in range(3, r // 2 + 1, 2):
            if 2 * d >= r:
                continue
            k = r + 2 - d
            # Rational lower bound on bar_rho: x0 = d/r + (r - 2d)/(r*(r+2)*(r - d + 1))
            x0 = Fraction(d, r) + Fraction(r - 2 * d, r * (r + 2) * (r - d + 1))
            # Check quadratic Q(x) = r*x^2 - (r+d+1)*x + d + (d+1)/(r+2) is STRICTLY positive at x0!
            q_val = r * x0 * x0 - (r + d + 1) * x0 + d + Fraction(d + 1, r + 2)
            assert q_val > 0, f"Theorem 1.1 failed at r={r}, d={d}"
            # Also check derivative Q'(x0) < 0 (so x0 lies strictly left of the smaller root!)
            qp_val = 2 * r * x0 - (r + d + 1)
            assert qp_val < 0, f"Derivative check failed at r={r}, d={d}"
            # Check exact finite-n quadratic dominates finite-n Sidorenko bar_rho_sid(n) = d(n-r)/(r(n-r+1)) for large n
            n_test = r * r + 10
            x_sid_n = Fraction(d * (n_test - r), r * (n_test - r + 1))
            q_n = (
                Fraction(r * (n_test - r + 1), n_test - r) * x_sid_n * x_sid_n
                - (r + d + 1 + Fraction(r, n_test - r)) * x_sid_n
                + d
                + Fraction(d + 1, r + 2)
            )
            assert q_n > 0
            cnt_pairs += 1

    elapsed_ms = (time.monotonic_ns() - start_ns) // 1_000_000
    print(f"[6/6] PASS: Theorem 1.1 verified across all {cnt_pairs} pairs (odd r in [7..51], odd 3 <= d < r/2) ({elapsed_ms} ms total)")


if __name__ == "__main__":
    main()
