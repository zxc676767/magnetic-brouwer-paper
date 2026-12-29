# Chromatic, Magnetic, and Third-Order Sharp Brouwer-Type Eigenvalue Sum Bounds for Graph Laplacians

This repository contains the complete LaTeX manuscript, numerical verification script, and **full end-to-end Lean 4 formal verification** (5,269 lines, zero `sorry`s, zero custom axioms) for the paper:

> **Chromatic, Magnetic, and Third-Order Sharp Brouwer-Type Eigenvalue Sum Bounds for Graph Laplacians**

## Context and Relation to Concurrent Work

In concurrent independent work, Lluis Eriksson (*The Exact $k^{4/3}$ Signed Brouwer Excess: Universal Projection Bounds and Sharp Taylor Unitary Two-Graph Constructions*, AIRR preprint `ARR-2026-3HT44ESVZY95ABR7`, December 2026) established the global unweighted real-signed $k^{4/3}$ Brouwer excess law with exact constant $c_\star := 3 \cdot 2^{-7/3} \approx 0.595275$ via universal projection bounds and the $2$-blow-up of Taylor's unitary regular two-graph.

This paper focuses on four primary advances beyond the global unweighted real-signed law, together with full Lean 4 formalization:

## Main Results

Let $G = (V, E)$ be a graph on $n$ vertices with edge weights $w_{uv} \in [0, 1]$, total edge weight $m = \frac{1}{2}\sum_{u,v} w_{uv}$, and Hermitian contraction-gain (magnetic) Laplacian $L_\Phi$. Denote by $S_k(L_\Phi) = \sum_{i=1}^k \lambda_i(L_\Phi)$ the sum of the $k$ largest eigenvalues, and set
$$c_\star := \frac{3}{2^{7/3}} \approx 0.595275.$$

1. **Chromatic & $r$-Partite Sharp Law via the Lorentzian Off-Diagonal Trace Lemma (Theorem 1.3 & Lemmas 5.1–5.2):**
   - **Lorentzian off-diagonal trace inequality (Lemma 5.1)** & **exact $r$-colorable constant $(1-\frac{1}{r})c_\star$ (Theorem 1.3(a)–(b)):** for every $r$-colorable $[0,1]$-weighted magnetic graph ($r \ge 2$) and $k \ge 64$,
     $$S_k(L_\Phi) \le m + \left(1 - \frac{1}{r}\right)\left(\frac{k^2}{2} + c_\star\, k^{4/3}\right) + O(k^{7/6}),$$
     matched asymptotically for every $r \ge 2$ via random $r$-partition averaging of the Taylor $2$-blow-up, and via an **explicit unbalanced Paley–Hadamard bipartite blow-up** achieving $O(k)$ error for $r = 2$.
   - **Hermitian $r$-partite positive square-energy pinching (Lemma 5.2) & Turán graphs $T(n,r)$ (Theorem 1.3(c)):** sharper $O(k)$ second-order error bound on balanced complete $r$-partite graphs.
   - **General $K_{r+1}$-free magnetic graphs (Theorem 1.3(d)):** universal bound via Motzkin–Straus.

2. **Universal $[0,1]$-Weighted Complex Magnetic Extension & Sharpened $-\frac{1}{4}k$ Third-Order Bound (Theorem 1.1):**
   - **Weighted complex magnetic universality (Theorem 1.1(a)):** for every $[0,1]$-weighted complex Hermitian contraction-gain graph $\Phi$ and every $1 \le k \le n$,
     $$S_k(L_\Phi) < m + \binom{k+1}{2} + c_\star\, k^{4/3}.$$
   - **Sharpened third-order bound matching ideal ETFs (Theorem 1.1(b)):** via a shifted pointwise decoupling lemma retaining the diagonal energy $-\frac{1}{2}\sum_u p_u^2$, for all $k \ge 16$,
     $$S_k(L_\Phi) \le m + \frac{k^2}{2} + c_\star\, k^{4/3} - \frac{k}{4} + O(k^{2/3}),$$
     matching the exact third-order $-\frac{1}{4}k$ expansion of an ideal equiangular tight frame on $K_{k+t}$ and narrowing the global linear gap to $[-\frac{1}{2}k, -\frac{1}{4}k]$.

3. **Complete-Graph ETF Extremals & Strict Real-vs-Complex Separation on $K_4$ (Theorem 1.4):**
   - Exact complete-graph bound via equiangular tight frames (**Theorem 1.4(a)**) and universal $k=1$ bound (**Theorem 1.4(b)**).
   - **Strict real-versus-complex separation already at $(n, k) = (4, 2)$:** $\max_\sigma S_2(L_\sigma(K_4)) = 7 + \sqrt{5} < 6 + 2\sqrt{3} = \max_\varphi S_2(L_\varphi(K_4))$ (**Theorem 1.4(c)**), plus the $K_6$ icosahedral conference-matrix realization $15 + 3\sqrt{5} > 21$ at $k = 3$.

4. **Self-Contained Global Sharpness via Taylor's Unitary Two-Graph (Theorem 1.2 & Proposition 4.1):**
   Using the $2$-blow-up of Taylor's unitary regular two-graph over $\mathbb{F}_{q^2}^3$ (concurrent with Eriksson, Dec 2026), the $k^{4/3}$ law is asymptotically sharp for both unweighted real signed and complex magnetic graphs, with exact constant $c_\star = 3 \cdot 2^{-7/3}$ and linear window $[-\frac{1}{2}k, -\frac{1}{4}k]$.

---

## Repository Structure

```text
.
├── paper.tex                                        # Complete AMS-LaTeX manuscript
├── verify.ps1                                       # Numerical verification script
└── lean-formalization/                              # Complete Lean 4 + Mathlib v4.16.0 formalization
    ├── lean-toolchain                               # leanprover/lean4:v4.16.0
    ├── lakefile.toml
    ├── lake-manifest.json
    ├── MagneticBrouwer.lean                         # Top-level entry point & #print axioms audit
    └── MagneticBrouwer/
        ├── Pointwise.lean                           # Lemmas 2.1–2.2, 4-term AM-GM, parameter optimization
        ├── UniversalUpper.lean                      # Theorems 1.1(a)–(b), Motzkin–Straus, Theorem 1.3(d)
        ├── LorentzianPartite.lean                   # Lemmas 5.1–5.2, Theorems 1.3(a) & 1.3(c)
        └── ExtremalConstructions.lean               # Prop. 4.1, Theorems 1.3(b), 1.4(a)–(c), Remark 6.1
```

---

## Formal Verification Status (Lean 4 `v4.16.0` + Mathlib `v4.16.0`)

All **31 core lemmas and theorems** in `MagneticBrouwer.lean` have been kernel-checked by Lean 4 (`v4.16.0`) with **zero `sorry`s, zero `admit`s, zero warnings, and zero custom axioms**. Running `#print axioms` on every formalized result confirms dependence solely on Lean's standard classical axioms:

```text
[propext, Classical.choice, Quot.sound]
```

| Module | Lines | Formalized Results |
| :--- | ---: | :--- |
| `MagneticBrouwer/Pointwise.lean` | 657 | `pointwise_basic` (Lem. 2.1), `pointwise_shifted` (Lem. 2.2), `am_gm_four_term`, `param_opt_clean`, `param_opt_shifted` |
| `MagneticBrouwer/UniversalUpper.lean` | 998 | `theorem_1_1_a_eigenvalues` (Thm. 1.1(a)), `theorem_1_1_b_eigenvalues` (Thm. 1.1(b)), `motzkin_straus`, `theorem_1_3_d_kr1_free` (Thm. 1.3(d)) |
| `MagneticBrouwer/LorentzianPartite.lean` | 2,021 | `lorentzian_reverse_cs`, `lorentzian_offdiag_trace` (Lem. 5.1), `hermitian_r_partite_pinching` (Lem. 5.2), `theorem_1_3_a_r_colorable` (Thm. 1.3(a)), `theorem_1_3_c_turan_bound` (Thm. 1.3(c)) |
| `MagneticBrouwer/ExtremalConstructions.lean` | 1,541 | `prop_4_1_taylor_blowup` (Prop. 4.1), `hadamard_blowup_gram_ge` (Thm. 1.3(b)), `theorem_1_4_a_complete_graph` (Thm. 1.4(a)), `theorem_1_4_b_k1_bound` (Thm. 1.4(b)), `theorem_1_4_c_k4_complex`, `theorem_1_4_c_k4_real_upper`, `theorem_1_4_c_separation`, `theorem_1_4_c_k6_icosahedral` (Thm. 1.4(c)), `remark_6_1_etf_identity` (Rem. 6.1) |
| `MagneticBrouwer.lean` | 52 | Top-level import and `#print axioms` verification for all 31 theorems |

### Reproducing the Formal Verification

```bash
cd lean-formalization
lake exe cache get
lake build
```

To verify all `#print axioms` outputs directly:

```bash
lake env lean MagneticBrouwer.lean
```

### Compiling the Manuscript

```bash
pdflatex paper.tex
pdflatex paper.tex
```
