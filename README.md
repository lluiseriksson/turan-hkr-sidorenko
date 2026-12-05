> **Note (Superseded / Archived):** The core results in this scratch repository overlap with two previously published AIRR.SCIENCE records by the same author:
> - `ARR-2026-3B5569H22A8N791S` (*Breaking Sidorenko's 44-Year 2/5 Barrier for $\pi(H_4^5)$*, repo `lluiseriksson/turan-h4-5uniform`)
> - `ARR-2026-6MPJ184EQF95YV6W` (*Breaking Sidorenko's 1982 Barrier Across an Infinite Two-Parameter Cone*, repo `lluiseriksson/turan-parity-cone`)
>
> Accordingly, this repository is retained solely as an archived computational note (not submitted as a separate preprint).
# Breaking Sidorenko's 44-Year Barrier for $H_k^r$ Across an Infinite Two-Parameter Family and Certifying $\pi(H_4^5) < 39/100$

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)

Complete exact certificate, dual AST-audited zero-float Python verification suite, zero-dependency Lean 4.31.0 formalization, and publication manuscript for our twin breakthroughs on the Turán density $\pi(H_k^r)$ of the $r$-uniform hypergraph $H_k^r$ ($r+1$ vertices, $k$ edges):

## Main Theorems

1. **Theorem 1.1 (Infinite Two-Parameter Handshaking–Sidorenko Breakthrough):**
   For **every odd $r \ge 7$** and **every even $k$ with $\frac{r}{2} + 2 < k \le r - 1$** (setting $d := r+2-k$ odd, $3 \le d < r/2$), every $H_k^r$-free $r$-graph on $n \ge r+2$ vertices satisfies the exact finite-$n$ quadratic
   $$\frac{r(n-r+1)}{n-r}\bar{\rho}^2 - \left(r + d + 1 + \frac{r}{n-r}\right)\bar{\rho} + d + \frac{d+1}{r+2} \le 0,$$
   which strictly improves Sidorenko's 1982 finite-$n$ bound $\bar{\rho}_{\mathrm{Sid}}(n) = \frac{d(n-r)}{r(n-r+1)}$ for **every single finite $n \ge r+2$** (zero asymptotic threshold), giving strictly stronger integer lower bounds for all $d$-fold covering designs $C_d(n, n-r, n-r-1)$, and asymptotically yields
   $$\pi(H_k^r) \le 1 - \frac{(r+d+1) - \sqrt{(r+d+1)^2 - 4r\left(d+\frac{d+1}{r+2}\right)}}{2r} < \frac{k-2}{r} - \frac{r - 2d}{r(r+2)(r-d+1)} < \frac{k-2}{r}.$$

2. **Theorem 1.2 (Phase-Transition Sharpness & Exact $S_5$-Terwilliger Certification for $H_4^5$):**
   At the exact boundary $H_4^5$ ($r=5, k=4, d=3, 2d > r$), both the Handshaking–Sidorenko inequality and the entire trivial-irrep $N=7$ flag algebra plateau at $2/5$ (sharp witness: $\frac{14}{15}(K_1 \vee C_6) + \frac{1}{15} K_7$). Using pure-integer unnormalized 3-block $S_5$-Terwilliger $(5,6)$ flag matrices audited over all $150$ non-isomorphic $7$-vertex $2$-graphs with $\delta(G) \ge 3$, we certify
   $$\frac{38}{225} \le \pi(H_4^5) \le \frac{146{,}145{,}983}{375{,}000{,}000} = 0.389722621\overline{3} < \frac{39}{100} < \frac{2}{5},$$
   where $38/225$ is our exact evaluation of Sidorenko's (2024) circular polytope integral $\mathbb{E}[\xi_{5,3}]$, together with the explicit one-term all-$n$ envelope ($n \ge 7$)
   $$\frac{\operatorname{ex}(n, H_4^5)}{\binom{n}{5}} \le B_{4,5}(n) := \frac{146{,}145{,}983}{375{,}000{,}000} + \frac{5{,}934{,}169}{7{,}812{,}500\,(n-6)},$$
   strictly dominating $N=7$ averaging ($10/21$) for $n \ge 15$, exact finite-$n$ Sidorenko for $n \ge 27$, asymptotic $2/5$ for $n \ge 80$, and $39/100$ for $n \ge 2{,}745$ (all four sharp).

## Quick Verification

```bash
# 1. Primary zero-float AST-audited verifier (all 150 graphs + 144 pairs of Thm 1.1, ~1.2s)
python3 verify/verify_zero_float.py

# 2. Independent cross-verifier (S_5-invariance + verbatim Fraction SOS identity on n=7,8,9, ~0.06s)
python3 verify/verify_cross_and_invariance.py

# 3. Zero-dependency Lean 4.31.0 formalization (0 sorry, 0 admit, 0 native_decide, standard axioms only)
cd lean && lake build && lake exe turan-hkr-sidorenko
```

## Repository Structure

- `certs/cert_h45.json` — $4{,}499$-byte exact pure-integer $S_5$-Terwilliger Cholesky certificate ($S = 5{,}000$, $\mathrm{DEN}_7 = 126{,}000{,}000{,}000$).
- `verify/verify_zero_float.py` — Primary AST-audited pure-stdlib zero-float verifier (6/6 checks).
- `verify/verify_cross_and_invariance.py` — Independent cross-verifier (5/5 checks).
- `lean/` — Zero-dependency Lean 4.31.0 formalization (`HandshakingSidorenko.lean`, `TerwilligerH45.lean`, `Main.lean`).
- `scripts/` — SDP solver (`solve_cert_h45.py`) and figure generator (`make_figures.py`).
- `paper/` — Complete LaTeX source (`paper.tex`, `references.bib`, `figures/hkr_sidorenko_bounds.pdf`) and compiled `paper.pdf`.

## License

MIT License (see `LICENSE`).

