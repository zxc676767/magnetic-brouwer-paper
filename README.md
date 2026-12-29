# Chromatic Lorentzian Bounds, Third-Order Asymptotics, and End-to-End Lean 4 Formalization of Magnetic Brouwer Inequalities

This repository contains the complete AMS-LaTeX manuscript, compiled PDF, numerical verification script, and **full end-to-end Lean 4 + Mathlib formal verification** (6,998 lines across 5 modules, 40 kernel-verified theorems, zero `sorry`s, zero warnings, zero custom axioms) for the paper:

> **Chromatic Lorentzian Bounds, Third-Order Asymptotics, and End-to-End Lean 4 Formalization of Magnetic Brouwer Inequalities**

---

## Context & Original Contributions

For unweighted signed, complex magnetic, and quaternionic unit-gain Laplacians, L. Eriksson (December 1, 2026; AIRR preprints `ARR-2026-3HT44ESVZY95ABR7`, `ARR-2026-5KKKR2GY2E9MZT2S`, `ARR-2026-7QWGVECCR7953SDG`, Zenodo DOI `10.5281/zenodo.24731535`) established the global asymptotic breakdown law with leading constant $c_\star := 3 \cdot 2^{-7/3} \approx 0.595275$ via projection bounds (with $+4k^{7/6} + \frac{77}{2}k + 6912$ or $+\frac{9}{4}k + 224$ lower-order remainders) and $2$-blow-ups of Taylor's unitary regular two-graph, along with the $(n, k) = (4, 2)$ real-vs-complex separation on $K_4$ and standalone Mathlib-free integer algebraic Lean 4 kernels.

Building on this context, this repository contributes **three genuinely new advances** for arbitrary $[0,1]$-weighted Hermitian contraction-gain (magnetic) Laplacians $L_\Phi$ ($w_{uv} \in [0, 1]$, $|\varphi(u,v)| \le 1$, total weight $m = \frac{1}{2}\sum_{u,v} w_{uv}$):

1. **Exact Chromatic, $r$-Partite, and $K_{r+1}$-Free Theory (Theorem 1.3, Lemmas 5.1–5.2):**
   - **Lorentzian Off-Diagonal Trace Lemma (Lemma 5.1):** A new trace inequality for PSD partitions $\sum_{a=1}^r M_a \preceq I$ controlling cross-block Frobenius norms via a Lorentzian bilinear form.
   - **Exact $r$-Colorable Asymptotic Law (Theorem 1.3(a)–(b)):** For every $r \ge 2$, every $[0,1]$-weighted $r$-colorable magnetic graph ($\chi(G) \le r$), and all $k \ge 64$,
     $$S_k(L_\Phi) \le m + \left(1 - \frac{1}{r}\right)\left(\frac{k^2}{2} + c_\star\, k^{4/3}\right) + O(k^{7/6}),$$
     matched asymptotically by random $r$-partition averaging of Taylor $2$-blow-ups (and an explicit unbalanced Paley–Hadamard bipartite blow-up with $O(k)$ error for $r = 2$), proving that the exact asymptotic $k^{4/3}$ constant over all $r$-colorable signed and magnetic graphs is $(1 - \frac{1}{r})c_\star$.
   - **Hermitian $r$-Partite Pinching & Turán $O(k)$ Bound (Lemma 5.2, Theorem 1.3(c)):** A positive square-energy pinching inequality for zero-diagonal-block Hermitian matrices yielding an $O(k)$-error bound on balanced complete $r$-partite graphs $T(n, r)$.
   - **General $K_{r+1}$-Free Magnetic Graphs (Theorem 1.3(d)):** Universal clique-number bound via Motzkin–Straus.

2. **Clean Weighted Universal Bound & Exact $-\frac{1}{4}k$ Third-Order Asymptotics (Theorem 1.1, Lemmas 2.1–2.2):**
   - **Zero-Overhead Weighted Contraction-Gain Bound (Theorem 1.1(a)):** Via an elementary perfect-square **Basic Pointwise Decoupling Lemma (Lemma 2.1)**, for every $[0,1]$-weighted Hermitian contraction-gain graph and every $1 \le k \le n$:
     $$S_k(L_\Phi) < m + \binom{k+1}{2} + c_\star\, k^{4/3}$$
     with **no** $O(k^{7/6})$, $O(k)$, or additive constant overhead.
   - **Exact $-\frac{1}{4}k$ Third-Order Bound (Theorem 1.1(b)):** Via a sharpened **Shifted Pointwise Decoupling Lemma (Lemma 2.2)** retaining the diagonal energy $-\frac{1}{2}\sum_u p_u^2$, for every $k \ge 16$:
     $$S_k(L_\Phi) \le m + \frac{k^2}{2} + c_\star\, k^{4/3} - \frac{k}{4} + O(k^{2/3}),$$
     eliminating the $O(k^{7/6})$ remainder, matching the exact third-order $-\frac{1}{4}k$ expansion of an ideal equiangular tight frame on $K_{k+t}$ (Remark 6.1), and narrowing the global linear gap to $[-\frac{1}{2}k, -\frac{1}{4}k]$.

3. **First End-to-End Spectral Graph Theory Lean 4 + Mathlib Formalization (6,998 lines, 40 Theorems, 0 `sorry`s):**
   - Rather than certifying only scalar integer polynomial identities, our Lean 4 (`v4.16.0`) + Mathlib (`v4.16.0`) development formally defines `[0,1]`-weighted Hermitian contraction-gain magnetic graphs (`MagneticGraph`), proves `laplacian_isHermitian`, formalizes orthogonal projections (`OrthoProj`), full contraction Ky Fan bounds ($0 \preceq Q \preceq I$), Motzkin–Straus from scratch, finite $S_n$-averaging for Theorems 1.2 & 1.3(b), full bipartite Hadamard blow-up Laplacian spectra, exact $1 \le k < n$ equality characterizations, and explicit eigenvalue attainments for $K_4$ and $K_6$ end to end. Only the three external classical existence/prime-distribution theorems cited in asymptotic passages (Taylor 1977, Baker–Harman–Pintz 2001, Paley 1933 / Huxley–Iwaniec 1975) remain external citations.

---

## Repository Structure

```text
.
├── paper.tex                                        # Complete AMS-LaTeX manuscript
├── paper.pdf                                        # Compiled manuscript PDF
├── verify.ps1                                       # Numerical verification script
└── lean-formalization/                              # Complete Lean 4 + Mathlib v4.16.0 formalization
    ├── lean-toolchain                               # leanprover/lean4:v4.16.0
    ├── lakefile.toml
    ├── lake-manifest.json
    ├── MagneticBrouwer.lean                         # Top-level entry point & #print axioms audit (40 theorems)
    └── MagneticBrouwer/
        ├── Pointwise.lean                           # Lemmas 2.1–2.2, 4-term AM-GM, parameter optimization
        ├── UniversalUpper.lean                      # Theorems 1.1(a)–(b), Motzkin–Straus, Theorem 1.3(d)
        ├── LorentzianPartite.lean                   # Lemmas 5.1–5.2, Theorems 1.3(a) & 1.3(c)
        ├── ExtremalConstructions.lean               # Prop. 4.1, Theorems 1.3(b), 1.4(a)–(c), Remark 6.1
        └── CompleteAudit.lean                       # Contraction Ky Fan, S_n averaging, bipartite Hadamard L_Σ, Thm 1.4(a),(c)
```

---

## Formal Verification Status (Lean 4 `v4.16.0` + Mathlib `v4.16.0`)

All **40 core lemmas and theorems** in `MagneticBrouwer.lean` have been kernel-checked by Lean 4 (`v4.16.0`) with **zero `sorry`s, zero `admit`s, zero warnings, and zero custom axioms**. Running `#print axioms` on every formalized result confirms dependence solely on Lean's standard classical axioms:

```text
[propext, Classical.choice, Quot.sound]
```

| Module | Lines | Formalized Results |
| :--- | ---: | :--- |
| `MagneticBrouwer/Pointwise.lean` | 672 | `pointwise_basic` (Lem. 2.1), `pointwise_shifted` (Lem. 2.2), `am_gm_four_term`, `param_opt_clean`, `param_opt_shifted` |
| `MagneticBrouwer/UniversalUpper.lean` | 1,036 | `theorem_1_1_a_eigenvalues` (Thm. 1.1(a)), `theorem_1_1_b_eigenvalues` (Thm. 1.1(b)), `motzkin_straus`, `theorem_1_3_d_kr1_free` (Thm. 1.3(d)) |
| `MagneticBrouwer/LorentzianPartite.lean` | 2,070 | `lorentzian_reverse_cs`, `lorentzian_offdiag_trace` (Lem. 5.1), `hermitian_r_partite_pinching` (Lem. 5.2), `theorem_1_3_a_r_colorable` (Thm. 1.3(a)), `theorem_1_3_c_turan_bound` (Thm. 1.3(c)) |
| `MagneticBrouwer/ExtremalConstructions.lean` | 1,572 | `prop_4_1_taylor_blowup` (Prop. 4.1), `hadamard_blowup_gram_ge` (Thm. 1.3(b)), `theorem_1_4_a_complete_graph` (Thm. 1.4(a)), `theorem_1_4_b_k1_bound` (Thm. 1.4(b)), `theorem_1_4_c_k4_complex`, `theorem_1_4_c_k4_real_upper`, `theorem_1_4_c_separation`, `theorem_1_4_c_k6_icosahedral` (Thm. 1.4(c)), `remark_6_1_etf_identity` (Rem. 6.1) |
| `MagneticBrouwer/CompleteAudit.lean` | 1,583 | `scalar_ky_fan`, `ky_fan_trace_le_eigenvalue_sum` (contraction Ky Fan $0 \preceq Q \preceq I$), `theorem_1_4_a_equality_iff`, `theorem_1_4_c_k4_real_attained`, `theorem_1_4_c_k4_complex_eigenvalues`, `theorem_1_4_c_k6_icosahedral_eigenvalues`, `ky_fan_subset_averaging` (Thm. 1.2), `ky_fan_r_partite_averaging` (Thm. 1.3(b)), `theorem_1_3_b_bipartite_hadamard_laplacian` (Thm. 1.3(b) full $L_\Sigma$) |
| `MagneticBrouwer.lean` | 65 | Top-level import and `#print axioms` verification for all 40 theorems |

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
