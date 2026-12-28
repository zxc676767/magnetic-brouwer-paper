import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import MagneticBrouwer.Pointwise
import MagneticBrouwer.UniversalUpper

/-!
# Extremal Constructions, Taylor 2-Blow-Up, Hadamard Blow-Up, and Small-$k$ Dichotomy

This module formalizes Sections 4, 5.3 (Hadamard blow-up), and 6 of the paper:
* `prop_4_1_taylor_blowup`: Exact orthogonal projection `P_t`, constant diagonal `t / n`,
  eigenspace identity `P_t * A = (2q^2 + 1) • P_t`, and exact excess polynomial
  `(3/2) q^4 - 2 q^3 + (5/2) q^2 - q + 1/2` for Taylor's unitary regular two-graph 2-blow-up.
* `hadamard_blowup_gram_ge`: Unbalanced Hadamard blow-up Gram matrix bound
  `d^2 t ‖x‖^2 ≤ ‖(D H_t D) x‖^2` (key step of Theorem 1.3(b)).
* `theorem_1_4_a_eigenvalues` & `theorem_1_4_a_complete_graph`: Sharp complete-graph
  Cauchy-Schwarz upper bound `S_k(L_φ(K_n)) ≤ k(n - 1) + √((n - 1) k (n - k))`.
* `theorem_1_4_b_k1_bound`: Sharp `k = 1` bound `λ_i(L_Φ) ≤ m + 1` for all unweighted
  Hermitian contraction-gain graphs.
* `theorem_1_4_c_k4_complex`, `theorem_1_4_c_k4_real_upper`, `theorem_1_4_c_k4_real_attained`,
  `theorem_1_4_c_separation`, `theorem_1_4_c_k6_icosahedral`:
  Exact `K_4` real-vs.-complex separation `7 + √5 < 6 + 2√3` (with exhaustive proof over all
  real signings of `K_4`) and the `K_6` icosahedral conference matrix `S_3 = 15 + 3√5 > 21`.
* `remark_6_1_etf_identity`: Exact algebraic identity for the ideal ETF excess.
-/

namespace MagneticBrouwer

open Matrix BigOperators Complex
open scoped ComplexOrder

/-! ### Section 4: Proposition 4.1 (Taylor's Unitary Regular Two-Graph 2-Blow-Up) -/

/-- The `2`-blow-up adjacency matrix `A_{Σ_q} = I_N ⊗ (J_2 - I_2) + S̃ ⊗ J_2` on `Fin N × Fin 2`. -/
noncomputable def taylorBlowup {N : ℕ} (S : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  Matrix.of fun u v =>
    if u.1 = v.1 then (if u.2 = v.2 then 0 else 1) else ((S u.1 v.1 : ℝ) : ℂ)

/-- The spectral projection `P_t = ((S̃ + q I_N) / (q^2 + q)) ⊗ ((1/2) J_2)` onto the
`(2q^2 + 1)`-eigenspace of `A_{Σ_q}`. -/
noncomputable def taylorProj {N : ℕ} (q : ℕ) (S : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  Matrix.of fun u v =>
    ((1 / (2 * ((q : ℝ) ^ 2 + (q : ℝ))) : ℝ) : ℂ) *
      (((S u.1 v.1 : ℝ) : ℂ) + if u.1 = v.1 then ((q : ℝ) : ℂ) else 0)

/-- **Proposition 4.1 (Taylor 2-Blow-Up Exact Spectrum, Constant Diagonal, and Excess).**
For any `q ≥ 1`, `N = q^3 + 1`, and real symmetric Seidel matrix `S` with zero diagonal
satisfying `(S - q^2 I_N)(S + q I_N) = 0`:
1. `P_t` is a Hermitian orthogonal projection (`P_tᴴ = P_t`, `P_t * P_t = P_t`);
2. Every diagonal entry of `P_t` equals `t / n = (q^2 - q + 1) / (2(q^3 + 1))`;
3. `P_t * A_{Σ_q} = (2q^2 + 1) • P_t`;
4. The complementary rank-`k` projection `Q_k = I_n - P_t` (`k = 2q^3 - q^2 + q + 1`)
   achieves the exact Brouwer excess polynomial
   `Re(tr(Q_k * L_{Σ_q})) - n(n - 1)/2 - k^2/2 = (3/2) q^4 - 2 q^3 + (5/2) q^2 - q + 1/2`. -/
theorem prop_4_1_taylor_blowup {q N : ℕ} (hq : 1 ≤ q) (hN : N = q ^ 3 + 1)
    (S : Matrix (Fin N) (Fin N) ℝ)
    (hS_symm : Sᵀ = S)
    (hS_diag : ∀ i : Fin N, S i i = 0)
    (hS_poly : (S - ((q : ℝ) ^ 2) • (1 : Matrix (Fin N) (Fin N) ℝ)) *
               (S + (q : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) = 0) :
    let A := taylorBlowup S
    let P := taylorProj q S
    let n : ℝ := 2 * ((q : ℝ) ^ 3 + 1)
    let t : ℝ := (q : ℝ) ^ 2 - (q : ℝ) + 1
    let k : ℝ := n - t
    let L : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ := ((n - 1 : ℝ) : ℂ) • 1 - A
    let Q := 1 - P
    P.IsHermitian ∧
    P * P = P ∧
    (∀ u : Fin N × Fin 2, P u u = ((t / n : ℝ) : ℂ)) ∧
    P * A = ((2 * (q : ℝ) ^ 2 + 1 : ℝ) : ℂ) • P ∧
    (Q.trace).re = k ∧
    ((Q * L).trace).re - n * (n - 1) / 2 - k ^ 2 / 2 =
      3 / 2 * (q : ℝ) ^ 4 - 2 * (q : ℝ) ^ 3 + 5 / 2 * (q : ℝ) ^ 2 - (q : ℝ) + 1 / 2 := by
  intro A P n t k L Q
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hden_pos : (0 : ℝ) < (q : ℝ) ^ 2 + (q : ℝ) := by nlinarith
  have hden_ne : ((q : ℝ) ^ 2 + (q : ℝ)) ≠ 0 := ne_of_gt hden_pos
  have hS_entry_symm : ∀ i j : Fin N, S j i = S i j := fun i j => by
    have := congr_fun (congr_fun hS_symm i) j
    simpa [Matrix.transpose_apply] using this
  -- Extract S^2 = (q^2 - q) S + q^3 I_N from (S - q^2 I)(S + q I) = 0.
  have hS_sq : ∀ i j : Fin N,
      ∑ l : Fin N, S i l * S l j =
        ((q : ℝ) ^ 2 - (q : ℝ)) * S i j + if i = j then (q : ℝ) ^ 3 else 0 := by
    intro i j
    have h0 := congr_fun (congr_fun hS_poly i) j
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.zero_apply] at h0
    have hexp : ∑ l : Fin N,
        (S i l - (q : ℝ) ^ 2 * if i = l then 1 else 0) *
        (S l j + (q : ℝ) * if l = j then 1 else 0) =
        (∑ l : Fin N, S i l * S l j) - ((q : ℝ) ^ 2 - (q : ℝ)) * S i j -
        (if i = j then (q : ℝ) ^ 3 else 0) := by
      have hterm : ∀ l : Fin N,
          (S i l - (q : ℝ) ^ 2 * if i = l then 1 else 0) *
          (S l j + (q : ℝ) * if l = j then 1 else 0) =
          S i l * S l j +
          (q : ℝ) * (if l = j then S i l else 0) -
          (q : ℝ) ^ 2 * (if i = l then S l j else 0) -
          (q : ℝ) ^ 3 * (if i = l ∧ l = j then 1 else 0) := by
        intro l
        by_cases h1 : i = l <;> by_cases h2 : l = j
        · simp only [if_pos h1, if_pos h2, if_pos (And.intro h1 h2)]; ring
        · simp only [if_pos h1, if_neg h2, if_neg (fun h : i = l ∧ l = j => h2 h.2)]; ring
        · simp only [if_neg h1, if_pos h2, if_neg (fun h : i = l ∧ l = j => h1 h.1)]; ring
        · simp only [if_neg h1, if_neg h2, if_neg (fun h : i = l ∧ l = j => h1 h.1)]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs1 : ∑ l : Fin N, (if l = j then S i l else 0) = S i j := by simp
      have hs2 : ∑ l : Fin N, (if i = l then S l j else 0) = S i j := by
        simp [eq_comm]
      have hs3 : ∑ l : Fin N, (if i = l ∧ l = j then (1 : ℝ) else 0) = if i = j then 1 else 0 := by
        by_cases hij : i = j
        · rw [if_pos hij, hij]
          have : ∀ l : Fin N, (if j = l ∧ l = j then (1 : ℝ) else 0) = if l = j then 1 else 0 :=
            fun l => by by_cases h : l = j <;> simp [h, eq_comm]
          simp_rw [this]; simp
        · rw [if_neg hij]
          exact Finset.sum_eq_zero fun l _ => if_neg fun ⟨h1, h2⟩ => hij (h1.trans h2)
      rw [hs1, hs2, hs3]
      by_cases hij : i = j <;> simp [hij] <;> ring
    linarith
  -- 1. P is Hermitian.
  have hP_herm : P.IsHermitian := by
    ext u v
    simp only [P, taylorProj, conjTranspose_apply, Matrix.of_apply, star_mul', star_add,
      Complex.star_def, Complex.conj_ofReal]
    rw [hS_entry_symm u.1 v.1]
    by_cases h : v.1 = u.1
    · simp only [if_pos h, if_pos h.symm, Complex.conj_ofReal]
    · simp only [if_neg h, if_neg (Ne.symm h), map_zero]
  -- 2. P * P = P.
  have hP_idem : P * P = P := by
    ext u v
    simp only [P, taylorProj, Matrix.mul_apply, Matrix.of_apply]
    have hsum_prod :
        ∑ x : Fin N × Fin 2,
          (((1 / (2 * ((q : ℝ) ^ 2 + (q : ℝ))) : ℝ) : ℂ) *
            (((S u.1 x.1 : ℝ) : ℂ) + if u.1 = x.1 then ((q : ℝ) : ℂ) else 0)) *
          (((1 / (2 * ((q : ℝ) ^ 2 + (q : ℝ))) : ℝ) : ℂ) *
            (((S x.1 v.1 : ℝ) : ℂ) + if x.1 = v.1 then ((q : ℝ) : ℂ) else 0)) =
        (((1 / (2 * ((q : ℝ) ^ 2 + (q : ℝ))) : ℝ) : ℂ) ^ 2 * 2) *
          ∑ l : Fin N,
            (((S u.1 l : ℝ) : ℂ) + if u.1 = l then ((q : ℝ) : ℂ) else 0) *
            (((S l v.1 : ℝ) : ℂ) + if l = v.1 then ((q : ℝ) : ℂ) else 0) := by
      rw [Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hsum_prod]
    have hinner :
        ∑ l : Fin N,
          (((S u.1 l : ℝ) : ℂ) + if u.1 = l then ((q : ℝ) : ℂ) else 0) *
          (((S l v.1 : ℝ) : ℂ) + if l = v.1 then ((q : ℝ) : ℂ) else 0) =
        (((q : ℝ) ^ 2 + (q : ℝ) : ℝ) : ℂ) *
          (((S u.1 v.1 : ℝ) : ℂ) + if u.1 = v.1 then ((q : ℝ) : ℂ) else 0) := by
      have hterm : ∀ l : Fin N,
          (((S u.1 l : ℝ) : ℂ) + if u.1 = l then ((q : ℝ) : ℂ) else 0) *
          (((S l v.1 : ℝ) : ℂ) + if l = v.1 then ((q : ℝ) : ℂ) else 0) =
          (((S u.1 l * S l v.1 : ℝ) : ℂ)) +
          ((q : ℝ) : ℂ) * (if l = v.1 then ((S u.1 l : ℝ) : ℂ) else 0) +
          ((q : ℝ) : ℂ) * (if u.1 = l then ((S l v.1 : ℝ) : ℂ) else 0) +
          (((q : ℝ) ^ 2 : ℝ) : ℂ) * (if u.1 = l ∧ l = v.1 then 1 else 0) := by
        intro l
        by_cases h1 : u.1 = l <;> by_cases h2 : l = v.1
        · simp only [if_pos h1, if_pos h2, if_pos (And.intro h1 h2)]; push_cast; ring
        · simp only [if_pos h1, if_neg h2, if_neg (fun h : u.1 = l ∧ l = v.1 => h2 h.2)]; push_cast; ring
        · simp only [if_neg h1, if_pos h2, if_neg (fun h : u.1 = l ∧ l = v.1 => h1 h.1)]; push_cast; ring
        · simp only [if_neg h1, if_neg h2, if_neg (fun h : u.1 = l ∧ l = v.1 => h1 h.1)]; push_cast; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs0 : ∑ l : Fin N, ((S u.1 l * S l v.1 : ℝ) : ℂ) =
          (((∑ l : Fin N, S u.1 l * S l v.1 : ℝ)) : ℂ) := by simp
      have hs1 : ∑ l : Fin N, (if l = v.1 then ((S u.1 l : ℝ) : ℂ) else 0) = ((S u.1 v.1 : ℝ) : ℂ) := by
        simp
      have hs2 : ∑ l : Fin N, (if u.1 = l then ((S l v.1 : ℝ) : ℂ) else 0) = ((S u.1 v.1 : ℝ) : ℂ) := by
        simp [eq_comm]
      have hs3 : ∑ l : Fin N, (if u.1 = l ∧ l = v.1 then (1 : ℂ) else 0) =
          if u.1 = v.1 then 1 else 0 := by
        by_cases huv : u.1 = v.1
        · rw [if_pos huv, huv]
          have : ∀ l : Fin N, (if v.1 = l ∧ l = v.1 then (1 : ℂ) else 0) = if l = v.1 then 1 else 0 :=
            fun l => by by_cases h : l = v.1 <;> simp [h, eq_comm]
          simp_rw [this]; simp
        · rw [if_neg huv]
          exact Finset.sum_eq_zero fun l _ => if_neg fun ⟨h1, h2⟩ => huv (h1.trans h2)
      rw [hs0, hS_sq u.1 v.1, hs1, hs2, hs3]
      by_cases huv : u.1 = v.1 <;> simp [huv] <;> ring
    rw [hinner]
    have hcoef_real : (1 / (2 * ((q : ℝ) ^ 2 + (q : ℝ)))) ^ 2 * 2 * ((q : ℝ) ^ 2 + (q : ℝ)) =
        1 / (2 * ((q : ℝ) ^ 2 + (q : ℝ))) := by
      field_simp [hden_ne]; ring
    have hcoef :
        (((1 / (2 * ((q : ℝ) ^ 2 + (q : ℝ))) : ℝ) : ℂ) ^ 2 * 2) *
          (((q : ℝ) ^ 2 + (q : ℝ) : ℝ) : ℂ) =
        (((1 / (2 * ((q : ℝ) ^ 2 + (q : ℝ))) : ℝ) : ℂ)) := by
      exact_mod_cast hcoef_real
    rw [← mul_assoc, hcoef]
  -- 3. Constant diagonal P u u = t / n.
  have hP_diag : ∀ u : Fin N × Fin 2, P u u = ((t / n : ℝ) : ℂ) := by
    intro u
    simp only [P, taylorProj, Matrix.of_apply, ↓reduceIte, hS_diag u.1, Complex.ofReal_zero, zero_add]
    have hreal : 1 / (2 * ((q : ℝ) ^ 2 + (q : ℝ))) * (q : ℝ) = t / n := by
      dsimp only [t, n]
      have hq3 : (0 : ℝ) < (q : ℝ) ^ 3 + 1 := by positivity
      field_simp
      ring
    exact_mod_cast hreal
  -- 4. Eigenspace identity P * A = (2q^2 + 1) • P.
  have hPA : P * A = ((2 * (q : ℝ) ^ 2 + 1 : ℝ) : ℂ) • P := by
    ext u v
    simp only [P, A, taylorProj, taylorBlowup, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    rw [Fintype.sum_prod_type]
    have hsum2 : ∀ l : Fin N,
        ∑ b : Fin 2,
          (((1 / (2 * ((q : ℝ) ^ 2 + (q : ℝ))) : ℝ) : ℂ) *
            (((S u.1 l : ℝ) : ℂ) + if u.1 = l then ((q : ℝ) : ℂ) else 0)) *
          (if l = v.1 then (if b = v.2 then 0 else 1) else ((S l v.1 : ℝ) : ℂ)) =
        (((1 / (2 * ((q : ℝ) ^ 2 + (q : ℝ))) : ℝ) : ℂ)) *
          ((((S u.1 l : ℝ) : ℂ) + if u.1 = l then ((q : ℝ) : ℂ) else 0) *
            (if l = v.1 then 1 else 2 * ((S l v.1 : ℝ) : ℂ))) := by
      intro l
      rcases v with ⟨v1, v2⟩
      fin_cases v2 <;> simp [Fin.sum_univ_two] <;> by_cases hlv : l = v1 <;> simp [hlv] <;> ring
    simp_rw [hsum2, ← Finset.mul_sum]
    have hinner :
        ∑ l : Fin N,
          (((S u.1 l : ℝ) : ℂ) + if u.1 = l then ((q : ℝ) : ℂ) else 0) *
          (if l = v.1 then 1 else 2 * ((S l v.1 : ℝ) : ℂ)) =
        ((2 * (q : ℝ) ^ 2 + 1 : ℝ) : ℂ) *
          (((S u.1 v.1 : ℝ) : ℂ) + if u.1 = v.1 then ((q : ℝ) : ℂ) else 0) := by
      have hterm : ∀ l : Fin N,
          (((S u.1 l : ℝ) : ℂ) + if u.1 = l then ((q : ℝ) : ℂ) else 0) *
          (if l = v.1 then 1 else 2 * ((S l v.1 : ℝ) : ℂ)) =
          2 * (((S u.1 l * S l v.1 : ℝ) : ℂ)) +
          2 * ((q : ℝ) : ℂ) * (if u.1 = l then ((S l v.1 : ℝ) : ℂ) else 0) +
          (if l = v.1 then (((S u.1 l : ℝ) : ℂ) + if u.1 = l then ((q : ℝ) : ℂ) else 0) else 0) := by
        intro l
        by_cases h1 : u.1 = l <;> by_cases h2 : l = v.1
        · simp only [if_pos h1, if_pos h2, ← h1, ← h2, hS_diag]; simp
        · simp only [if_pos h1, if_neg h2]; push_cast; ring
        · simp only [if_neg h1, if_pos h2, h2, hS_diag]; simp
        · simp only [if_neg h1, if_neg h2]; push_cast; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs0 : ∑ l : Fin N, ((S u.1 l * S l v.1 : ℝ) : ℂ) =
          (((∑ l : Fin N, S u.1 l * S l v.1 : ℝ)) : ℂ) := by simp
      have hs1 : ∑ l : Fin N, (if u.1 = l then ((S l v.1 : ℝ) : ℂ) else 0) =
          ((S u.1 v.1 : ℝ) : ℂ) := by simp [eq_comm]
      have hs2 : ∑ l : Fin N,
          (if l = v.1 then (((S u.1 l : ℝ) : ℂ) + if u.1 = l then ((q : ℝ) : ℂ) else 0) else 0) =
          (((S u.1 v.1 : ℝ) : ℂ) + if u.1 = v.1 then ((q : ℝ) : ℂ) else 0) := by simp
      rw [hs0, hS_sq u.1 v.1, hs1, hs2]
      by_cases huv : u.1 = v.1 <;> simp [huv] <;> ring
    rw [hinner]
    ring
  -- 5. Trace of P, A, Q, and Q * L.
  have hcard : (Fintype.card (Fin N × Fin 2) : ℝ) = n := by
    simp only [Fintype.card_prod, Fintype.card_fin, hN, n]
    push_cast
    ring
  have hP_tr : P.trace = (t : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, hP_diag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcardC : (Fintype.card (Fin N × Fin 2) : ℂ) = (n : ℂ) := by exact_mod_cast hcard
    rw [hcardC]
    have hn_ne : n ≠ 0 := by dsimp only [n]; positivity
    have hreal : n * (t / n) = t := by field_simp
    exact_mod_cast hreal
  have hA_tr : A.trace = 0 := by
    simp [Matrix.trace, Matrix.diag, A, taylorBlowup]
  have hQ_tr : (Q.trace).re = k := by
    simp only [Q, Matrix.trace_sub, Matrix.trace_one, hP_tr, Complex.sub_re, Complex.ofReal_re]
    have : ((Fintype.card (Fin N × Fin 2) : ℂ)).re = n := by
      simpa using hcard
    rw [this]
  have hQL_tr : ((Q * L).trace).re = k * (n - 1) + t * (2 * (q : ℝ) ^ 2 + 1) := by
    have hmul : Q * L = ((n - 1 : ℝ) : ℂ) • Q - A + P * A := by
      dsimp only [Q, L]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
        smul_sub]
      abel
    rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, hA_tr, hPA,
      Matrix.trace_smul, hP_tr]
    simp only [Q, Matrix.trace_sub, Matrix.trace_one, hP_tr, smul_eq_mul, sub_zero,
      Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    have hcardC : ((Fintype.card (Fin N × Fin 2) : ℂ)).re = n := by simpa using hcard
    rw [hcardC]
    dsimp only [k]
    ring
  refine ⟨hP_herm, hP_idem, hP_diag, hPA, hQ_tr, ?_⟩
  rw [hQL_tr]
  dsimp only [k, n, t]
  ring

/-! ### Section 5.3: Theorem 1.3(b) Unbalanced Hadamard Blow-Up Gram Bound -/

/-- **Theorem 1.3(b) (Unbalanced Hadamard Blow-Up Singular Value Lower Bound).**
For any real `t × t` Hadamard matrix `H` (`Hᵀ * H = t • I_t`) and diagonal scaling
`D = diag(√d_1, ..., √d_t)` with `d_a ≥ d ≥ 0`, the scaled matrix `M = D * H * D` satisfies
`Mᵀ M ⪰ d^2 t I_t`, i.e., `d^2 t ‖x‖^2 ≤ ‖M x‖^2` for all `x ∈ ℝ^t`. -/
theorem hadamard_blowup_gram_ge {t : ℕ} (H : Matrix (Fin t) (Fin t) ℝ)
    (hH : Hᵀ * H = (t : ℝ) • (1 : Matrix (Fin t) (Fin t) ℝ))
    {d : ℝ} (hd : 0 ≤ d) (dd : Fin t → ℝ) (hdd : ∀ a : Fin t, d ≤ dd a)
    (x : Fin t → ℝ) :
    let D : Matrix (Fin t) (Fin t) ℝ := Matrix.diagonal fun a => Real.sqrt (dd a)
    let M : Matrix (Fin t) (Fin t) ℝ := D * H * D
    d ^ 2 * (t : ℝ) * (x ⬝ᵥ x) ≤ (M.mulVec x) ⬝ᵥ (M.mulVec x) := by
  intro D M
  set y : Fin t → ℝ := D.mulVec x
  set z : Fin t → ℝ := H.mulVec y
  have hMz : M.mulVec x = D.mulVec z := by
    simp only [M, y, z, Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [hMz]
  have hDz : d * (z ⬝ᵥ z) ≤ (D.mulVec z) ⬝ᵥ (D.mulVec z) := by
    simp only [dotProduct, D, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hnn : 0 ≤ dd a := le_trans hd (hdd a)
    have hsq : Real.sqrt (dd a) * z a * (Real.sqrt (dd a) * z a) = dd a * (z a * z a) := by
      calc Real.sqrt (dd a) * z a * (Real.sqrt (dd a) * z a)
          = (Real.sqrt (dd a) * Real.sqrt (dd a)) * (z a * z a) := by ring
        _ = dd a * (z a * z a) := by rw [Real.mul_self_sqrt hnn]
    rw [hsq]
    exact mul_le_mul_of_nonneg_right (hdd a) (mul_self_nonneg (z a))
  have hHy : (z ⬝ᵥ z) = (t : ℝ) * (y ⬝ᵥ y) := by
    have h1 : y ⬝ᵥ ((Hᵀ * H).mulVec y) = (H.mulVec y) ⬝ᵥ (H.mulVec y) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [show z = H.mulVec y from rfl, ← h1, hH, Matrix.smul_mulVec_assoc, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
  have hDx : d * (x ⬝ᵥ x) ≤ (y ⬝ᵥ y) := by
    simp only [dotProduct, y, D, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have hnn : 0 ≤ dd a := le_trans hd (hdd a)
    have hsq : Real.sqrt (dd a) * x a * (Real.sqrt (dd a) * x a) = dd a * (x a * x a) := by
      calc Real.sqrt (dd a) * x a * (Real.sqrt (dd a) * x a)
          = (Real.sqrt (dd a) * Real.sqrt (dd a)) * (x a * x a) := by ring
        _ = dd a * (x a * x a) := by rw [Real.mul_self_sqrt hnn]
    rw [hsq]
    exact mul_le_mul_of_nonneg_right (hdd a) (mul_self_nonneg (x a))
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  calc d ^ 2 * (t : ℝ) * (x ⬝ᵥ x)
      = d * ((t : ℝ) * (d * (x ⬝ᵥ x))) := by ring
    _ ≤ d * ((t : ℝ) * (y ⬝ᵥ y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDx ht_nn) hd
    _ = d * (z ⬝ᵥ z) := by rw [hHy]
    _ ≤ (D.mulVec z) ⬝ᵥ (D.mulVec z) := hDz

/-! ### Section 6: Theorem 1.4(a) Complete-Graph Cauchy-Schwarz Bound -/

/-- **Theorem 1.4(a) (Eigenvalue Form).**
If `μ_1, ..., μ_n ∈ ℝ` satisfy `∑ μ_i = 0` and `∑ μ_i^2 ≤ n(n - 1)`, then for any
`k`-element subset `I ⊆ Fin n` (`1 ≤ k ≤ n - 1`),
`∑ i ∈ I, ((n - 1) + μ_i) ≤ k(n - 1) + √((n - 1) k (n - k))`. -/
theorem theorem_1_4_a_eigenvalues {n : ℕ} (μ : Fin n → ℝ)
    (htr : ∑ i : Fin n, μ i = 0)
    (hfrob : ∑ i : Fin n, (μ i) ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1))
    (I : Finset (Fin n)) (hk1 : 1 ≤ I.card) (hkn : I.card < n) :
    ∑ i ∈ I, (((n : ℝ) - 1) + μ i) ≤
      (I.card : ℝ) * ((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) * (I.card : ℝ) * ((n : ℝ) - (I.card : ℝ))) := by
  set k : ℝ := (I.card : ℝ)
  set J : Finset (Fin n) := Finset.univ \ I
  have hJ_card : (J.card : ℝ) = (n : ℝ) - k := by
    have hsub : I ⊆ Finset.univ := Finset.subset_univ I
    have hc : J.card = n - I.card := by
      simp [J, Finset.card_sdiff hsub, Finset.card_univ, Fintype.card_fin]
    have hle : I.card ≤ n := le_of_lt hkn
    rw [hc, Nat.cast_sub hle]
  have hk_pos : 0 < k := by
    dsimp only [k]
    have : 0 < I.card := by omega
    exact_mod_cast this
  have hnk_pos : 0 < (n : ℝ) - k := by
    have : (I.card : ℝ) < (n : ℝ) := by exact_mod_cast hkn
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set X : ℝ := ∑ i ∈ I, μ i
  have hXJ : ∑ i ∈ J, μ i = -X := by
    have hsplit : ∑ i ∈ I, μ i + ∑ i ∈ J, μ i = ∑ i : Fin n, μ i := by
      simp [J]
    linarith
  have hcsI : X ^ 2 ≤ k * ∑ i ∈ I, (μ i) ^ 2 := by
    simpa [X, k] using sq_sum_le_card_mul_sum_sq I μ
  have hcsJ : (-X) ^ 2 ≤ ((n : ℝ) - k) * ∑ i ∈ J, (μ i) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq J μ
    rw [hXJ, hJ_card] at h
    exact h
  have hsplit_sq : ∑ i ∈ I, (μ i) ^ 2 + ∑ i ∈ J, (μ i) ^ 2 = ∑ i : Fin n, (μ i) ^ 2 := by
    simp [J]
  have hXsq : X ^ 2 ≤ ((n : ℝ) - 1) * k * ((n : ℝ) - k) := by
    have hI_div : X ^ 2 / k ≤ ∑ i ∈ I, (μ i) ^ 2 := by
      rw [div_le_iff₀ hk_pos]; linarith
    have hJ_div : X ^ 2 / ((n : ℝ) - k) ≤ ∑ i ∈ J, (μ i) ^ 2 := by
      rw [div_le_iff₀ hnk_pos]; nlinarith
    have hsum_div : X ^ 2 * (n : ℝ) / (k * ((n : ℝ) - k)) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
      have hid : X ^ 2 / k + X ^ 2 / ((n : ℝ) - k) = X ^ 2 * (n : ℝ) / (k * ((n : ℝ) - k)) := by
        field_simp; ring
      linarith
    rw [div_le_iff₀ (mul_pos hk_pos hnk_pos)] at hsum_div
    nlinarith
  have hX_le : X ≤ Real.sqrt (((n : ℝ) - 1) * k * ((n : ℝ) - k)) := by
    have h1 : Real.sqrt (X ^ 2) ≤ Real.sqrt (((n : ℝ) - 1) * k * ((n : ℝ) - k)) :=
      Real.sqrt_le_sqrt hXsq
    have h2 : X ≤ Real.sqrt (X ^ 2) := by
      rw [Real.sqrt_sq_eq_abs]; exact le_abs_self X
    linarith
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  linarith

/-- **Theorem 1.4(a) (Graph-Level Form for Contraction-Gain `K_n`).**
For any Hermitian contraction-gain complete graph `(K_n, φ)` and any `k`-subset `I ⊆ Fin n`
(`1 ≤ k < n`), `∑ i ∈ I, λ_i(L_φ(K_n)) ≤ k(n - 1) + √((n - 1) k (n - k))`. -/
theorem theorem_1_4_a_complete_graph {n : ℕ} (Φ : MagneticGraph n)
    (hKn : ∀ u v : Fin n, Φ.w u v = if u = v then 0 else 1)
    (I : Finset (Fin n)) (hk1 : 1 ≤ I.card) (hkn : I.card < n) :
    ∑ i ∈ I, Φ.laplacian_isHermitian.eigenvalues i ≤
      (I.card : ℝ) * ((n : ℝ) - 1) +
      Real.sqrt (((n : ℝ) - 1) * (I.card : ℝ) * ((n : ℝ) - (I.card : ℝ))) := by
  let μ : Fin n → ℝ := fun i => Φ.laplacian_isHermitian.eigenvalues i - ((n : ℝ) - 1)
  have hdeg : ∀ u : Fin n, Φ.deg u = (n : ℝ) - 1 := by
    intro u
    simp only [MagneticGraph.deg, hKn]
    have hsum : ∑ v : Fin n, (if u = v then (0 : ℝ) else 1) =
        (∑ v : Fin n, (1 : ℝ)) - 1 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun v => if u = v then (0 : ℝ) else (1 : ℝ))
        (Finset.mem_univ u)
      dsimp only at h1
      simp only [↓reduceIte, zero_add] at h1
      have h2 : ∑ v ∈ Finset.univ.erase u, (if u = v then (0 : ℝ) else (1 : ℝ)) =
          ∑ v ∈ Finset.univ.erase u, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvu : u ≠ v := Ne.symm (Finset.mem_erase.mp hv).1
        simp [hvu]
      rw [← h1, h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hn1 : 1 ≤ n := by omega
      rw [Nat.cast_sub hn1, Nat.cast_one]
    rw [hsum]
    simp
  -- Trace of L_Φ is n(n - 1), and Re(tr(L_Φ^2)) = ∑ λ_i^2.
  have hL_tr : ∑ i : Fin n, Φ.laplacian_isHermitian.eigenvalues i = (n : ℝ) * ((n : ℝ) - 1) := by
    have h1 := spectralProj_trace_mul Φ.laplacian_isHermitian Finset.univ
    have hP_univ : (spectralProj Φ.laplacian_isHermitian Finset.univ).P = 1 := by
      let Qmat : Matrix (Fin n) (Fin n) ℂ :=
        Matrix.of fun u i => (Φ.laplacian_isHermitian.eigenvectorBasis i : Fin n → ℂ) u
      have hU : Qmatᴴ * Qmat = 1 := by
        ext i j
        simp only [Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply, Matrix.one_apply]
        have ho := Φ.laplacian_isHermitian.eigenvectorBasis.orthonormal
        rw [orthonormal_iff_ite] at ho
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using ho i j
      have hU' : Qmat * Qmatᴴ = 1 := Matrix.mul_eq_one_comm.mp hU
      ext u v
      have := congr_fun (congr_fun hU' u) v
      simpa [spectralProj, Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply] using this
    rw [hP_univ, Matrix.one_mul] at h1
    rw [← h1]
    simp only [Matrix.trace, Matrix.diag, MagneticGraph.laplacian, Matrix.of_apply, ↓reduceIte,
      hdeg, Complex.re_sum, Complex.ofReal_re, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp [Complex.mul_re]
  have hμ_tr : ∑ i : Fin n, μ i = 0 := by
    simp only [μ, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hL_tr]
    ring
  -- Frobenius norm of L_Φ - (n - 1) I_n is at most n(n - 1).
  have hL_sq : ∑ i : Fin n, (Φ.laplacian_isHermitian.eigenvalues i) ^ 2 =
      ((Φ.laplacian * Φ.laplacian).trace).re := by
    let U := Φ.laplacian_isHermitian.eigenvectorBasis
    let Qmat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun u j => (U j : Fin n → ℂ) u
    have hU : Qmatᴴ * Qmat = 1 := by
      ext i j
      simp only [Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply, Matrix.one_apply]
      have ho := U.orthonormal
      rw [orthonormal_iff_ite] at ho
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using ho i j
    have hU' : Qmat * Qmatᴴ = 1 := Matrix.mul_eq_one_comm.mp hU
    set D := Qmatᴴ * Φ.laplacian * Qmat with hD_def
    have hD_diag : ∀ i j : Fin n,
        D i j = if i = j then (Φ.laplacian_isHermitian.eigenvalues j : ℂ) else 0 := by
      intro i j
      have hcol : Φ.laplacian * Qmat =
          Matrix.of fun u l => (Φ.laplacian_isHermitian.eigenvalues l : ℂ) * (U l : Fin n → ℂ) u := by
        ext u l
        simp only [Matrix.mul_apply, Qmat, Matrix.of_apply]
        have heig := congr_fun (Φ.laplacian_isHermitian.mulVec_eigenvectorBasis l) u
        simpa [Matrix.mulVec, dotProduct, Complex.real_smul] using heig
      rw [hD_def, Matrix.mul_assoc, hcol]
      simp only [Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply]
      have ho := U.orthonormal
      rw [orthonormal_iff_ite] at ho
      have hij := ho i j
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hij
      have hij' : ∑ u : Fin n, star ((U i : Fin n → ℂ) u) * (U j : Fin n → ℂ) u =
          if i = j then 1 else 0 := hij
      calc ∑ u : Fin n, star ((U i : Fin n → ℂ) u) *
              ((Φ.laplacian_isHermitian.eigenvalues j : ℂ) * (U j : Fin n → ℂ) u)
          = (Φ.laplacian_isHermitian.eigenvalues j : ℂ) *
              ∑ u : Fin n, star ((U i : Fin n → ℂ) u) * (U j : Fin n → ℂ) u := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
        _ = (Φ.laplacian_isHermitian.eigenvalues j : ℂ) * (if i = j then 1 else 0) := by
            rw [hij']
        _ = if i = j then (Φ.laplacian_isHermitian.eigenvalues j : ℂ) else 0 := by
            by_cases h : i = j <;> simp [h]
    have htr_sq : (D * D).trace = (Φ.laplacian * Φ.laplacian).trace := by
      calc (D * D).trace
          = (Qmatᴴ * Φ.laplacian * (Qmat * Qmatᴴ) * Φ.laplacian * Qmat).trace := by
            simp only [hD_def, Matrix.mul_assoc]
        _ = (Qmatᴴ * (Φ.laplacian * Φ.laplacian) * Qmat).trace := by
            rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = ((Qmat * Qmatᴴ) * (Φ.laplacian * Φ.laplacian)).trace := by
            rw [Matrix.trace_mul_cycle]
        _ = (Φ.laplacian * Φ.laplacian).trace := by rw [hU', Matrix.one_mul]
    rw [← htr_sq]
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.mul_apply, hD_diag, sq]
  have hL_frob : ((Φ.laplacian * Φ.laplacian).trace).re ≤
      (n : ℝ) * ((n : ℝ) - 1) ^ 2 + (n : ℝ) * ((n : ℝ) - 1) := by
    have hterm : ((Φ.laplacian * Φ.laplacian).trace).re =
        ∑ u : Fin n, ∑ v : Fin n, ‖Φ.laplacian u v‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hconj : Φ.laplacian v u = star (Φ.laplacian u v) := by
        have := congr_fun (congr_fun Φ.laplacian_isHermitian v) u
        simpa [conjTranspose_apply] using this.symm
      rw [hconj, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hterm]
    have hrow : ∀ u : Fin n,
        ∑ v : Fin n, ‖Φ.laplacian u v‖ ^ 2 ≤ ((n : ℝ) - 1) ^ 2 + ((n : ℝ) - 1) := by
      intro u
      have hsplit := Finset.add_sum_erase Finset.univ (fun v => ‖Φ.laplacian u v‖ ^ 2)
        (Finset.mem_univ u)
      dsimp only at hsplit
      rw [← hsplit]
      have hdiag : ‖Φ.laplacian u u‖ ^ 2 = ((n : ℝ) - 1) ^ 2 := by
        simp only [MagneticGraph.laplacian, Matrix.of_apply, ↓reduceIte, hdeg u,
          Complex.norm_real, Real.norm_eq_abs, _root_.sq_abs]
      have hoff : ∑ v ∈ Finset.univ.erase u, ‖Φ.laplacian u v‖ ^ 2 ≤ (n : ℝ) - 1 := by
        have hle : ∑ v ∈ Finset.univ.erase u, ‖Φ.laplacian u v‖ ^ 2 ≤
            ∑ v ∈ Finset.univ.erase u, (1 : ℝ) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have huv : u ≠ v := Ne.symm (Finset.mem_erase.mp hv).1
          simp only [MagneticGraph.laplacian, Matrix.of_apply, huv, ↓reduceIte, hKn u v,
            Complex.ofReal_one, neg_mul, one_mul, norm_neg]
          have h1 : ‖Φ.φ u v‖ ≤ 1 := Φ.φ_contr u v
          have h0 : 0 ≤ ‖Φ.φ u v‖ := norm_nonneg _
          nlinarith
        have hcard : ∑ v ∈ Finset.univ.erase u, (1 : ℝ) = (n : ℝ) - 1 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          have hn1 : 1 ≤ n := by omega
          rw [Nat.cast_sub hn1, Nat.cast_one]
        linarith
      linarith
    calc ∑ u : Fin n, ∑ v : Fin n, ‖Φ.laplacian u v‖ ^ 2
        ≤ ∑ _u : Fin n, (((n : ℝ) - 1) ^ 2 + ((n : ℝ) - 1)) :=
          Finset.sum_le_sum fun u _ => hrow u
      _ = (n : ℝ) * ((n : ℝ) - 1) ^ 2 + (n : ℝ) * ((n : ℝ) - 1) := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_add]
  have hμ_frob : ∑ i : Fin n, (μ i) ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    have hexp : ∑ i : Fin n, (μ i) ^ 2 =
        (∑ i : Fin n, (Φ.laplacian_isHermitian.eigenvalues i) ^ 2) -
        2 * ((n : ℝ) - 1) * (∑ i : Fin n, Φ.laplacian_isHermitian.eigenvalues i) +
        (n : ℝ) * ((n : ℝ) - 1) ^ 2 := by
      have hterm : ∀ i : Fin n, (μ i) ^ 2 =
          (Φ.laplacian_isHermitian.eigenvalues i) ^ 2 -
          2 * ((n : ℝ) - 1) * Φ.laplacian_isHermitian.eigenvalues i + ((n : ℝ) - 1) ^ 2 := by
        intro i; dsimp only [μ]; ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hexp, hL_sq, hL_tr]
    linarith
  have hmain := theorem_1_4_a_eigenvalues μ hμ_tr hμ_frob I hk1 hkn
  have heq : ∑ i ∈ I, Φ.laplacian_isHermitian.eigenvalues i = ∑ i ∈ I, (((n : ℝ) - 1) + μ i) := by
    refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [μ]; ring
  rw [heq]
  exact hmain

/-! ### Section 6: Theorem 1.4(b) Sharp `k = 1` Bound for Unweighted Magnetic Graphs -/

/-- **Theorem 1.4(b) (`k = 1` Sharp Bound).**
For every unweighted Hermitian contraction-gain graph `Φ` (`w_{uv} ∈ {0, 1}`) and every
eigenvalue `λ_i(L_Φ)`, we have `λ_i(L_Φ) ≤ m + 1`. -/
theorem theorem_1_4_b_k1_bound {n : ℕ} (Φ : MagneticGraph n)
    (hunw : ∀ u v : Fin n, Φ.w u v = 0 ∨ Φ.w u v = 1) (i : Fin n) :
    Φ.laplacian_isHermitian.eigenvalues i ≤ Φ.totalWeight + 1 := by
  let x : Fin n → ℂ := (Φ.laplacian_isHermitian.eigenvectorBasis i : Fin n → ℂ)
  let a : Fin n → ℝ := fun u => ‖x u‖
  have hunit : ∑ u : Fin n, (a u) ^ 2 = 1 := by
    have ho := Φ.laplacian_isHermitian.eigenvectorBasis.orthonormal
    rw [orthonormal_iff_ite] at ho
    have hii := ho i i
    simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct] at hii
    change star x ⬝ᵥ x = 1 at hii
    simp only [dotProduct, Pi.star_apply] at hii
    have hre := congr_arg Complex.re hii
    rw [Complex.re_sum] at hre
    have hterm : ∀ u : Fin n, (star (x u) * x u).re = (a u) ^ 2 := by
      intro u
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hterm] at hre
    exact hre
  -- Rayleigh quotient equals λ_i and is bounded by (1/2) ∑_{u,v} w_{uv} (a_u + a_v)^2.
  have hray : Φ.laplacian_isHermitian.eigenvalues i =
      (star x ⬝ᵥ Φ.laplacian.mulVec x).re := by
    have heig : Φ.laplacian.mulVec x = (Φ.laplacian_isHermitian.eigenvalues i : ℂ) • x := by
      ext u
      have h := congr_fun (Φ.laplacian_isHermitian.mulVec_eigenvectorBasis i) u
      simpa [x, Complex.real_smul] using h
    rw [heig, dotProduct_smul, smul_eq_mul]
    have ho := Φ.laplacian_isHermitian.eigenvectorBasis.orthonormal
    rw [orthonormal_iff_ite] at ho
    have hii := ho i i
    simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct] at hii
    have hii' : star x ⬝ᵥ x = 1 := hii
    rw [hii', mul_one, Complex.ofReal_re]
  have hquad_le : (star x ⬝ᵥ Φ.laplacian.mulVec x).re ≤
      (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (a u + a v) ^ 2 := by
    have hexp : (star x ⬝ᵥ Φ.laplacian.mulVec x).re =
        (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          Φ.w u v * ((a u) ^ 2 + (a v) ^ 2 - 2 * (star (x u) * (Φ.φ u v * x v)).re) := by
      have hdot : (star x ⬝ᵥ Φ.laplacian.mulVec x).re =
          ∑ u : Fin n, ∑ v : Fin n, (star (x u) * (Φ.laplacian u v * x v)).re := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, Pi.star_apply]
      have hlhs : ∑ u : Fin n, ∑ v : Fin n, (star (x u) * (Φ.laplacian u v * x v)).re =
          (∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (a u) ^ 2) -
          (∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (star (x u) * (Φ.φ u v * x v)).re) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        have h1 := Finset.add_sum_erase Finset.univ
          (fun v => (star (x u) * (Φ.laplacian u v * x v)).re) (Finset.mem_univ u)
        dsimp only at h1
        rw [← h1]
        have hdiag : (star (x u) * (Φ.laplacian u u * x u)).re = Φ.deg u * (a u) ^ 2 := by
          simp only [MagneticGraph.laplacian, Matrix.of_apply, ↓reduceIte]
          have : star (x u) * (((Φ.deg u : ℝ) : ℂ) * x u) =
              ((Φ.deg u : ℝ) : ℂ) * (x u * star (x u)) := by ring
          rw [this, Complex.star_def, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_eq_norm_sq]
          dsimp only [a]; ring
        rw [hdiag, MagneticGraph.deg, Finset.sum_mul]
        have hdeg_e := Finset.add_sum_erase Finset.univ (fun v => Φ.w u v * (a u) ^ 2)
          (Finset.mem_univ u)
        have hoff_e := Finset.add_sum_erase Finset.univ
          (fun v => Φ.w u v * (star (x u) * (Φ.φ u v * x v)).re) (Finset.mem_univ u)
        dsimp only at hdeg_e hoff_e
        rw [← hdeg_e, ← hoff_e, Φ.w_diag u, zero_mul, zero_add, zero_mul, zero_add, sub_eq_add_neg,
          ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun v hv => ?_
        have huv : u ≠ v := Ne.symm (Finset.mem_erase.mp hv).1
        simp only [MagneticGraph.laplacian, Matrix.of_apply, huv, ↓reduceIte]
        have : star (x u) * (-((Φ.w u v : ℝ) : ℂ) * Φ.φ u v * x v) =
            -((Φ.w u v : ℝ) : ℂ) * (star (x u) * (Φ.φ u v * x v)) := by ring
        rw [this, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hsym : ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (a v) ^ 2 =
          ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (a u) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [Φ.w_symm v u]
      have hrhs : (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
            Φ.w u v * ((a u) ^ 2 + (a v) ^ 2 - 2 * (star (x u) * (Φ.φ u v * x v)).re) =
          (1 / 2 : ℝ) * (∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (a u) ^ 2) +
          (1 / 2 : ℝ) * (∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (a v) ^ 2) -
          (∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (star (x u) * (Φ.φ u v * x v)).re) := by
        have hterm : ∀ u v : Fin n,
            Φ.w u v * ((a u) ^ 2 + (a v) ^ 2 - 2 * (star (x u) * (Φ.φ u v * x v)).re) =
            Φ.w u v * (a u) ^ 2 + Φ.w u v * (a v) ^ 2 -
            2 * (Φ.w u v * (star (x u) * (Φ.φ u v * x v)).re) := by intro u v; ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        ring
      rw [hdot]
      linarith
    rw [hexp]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (Φ.w_nonneg u v)
    have hre : -(star (x u) * (Φ.φ u v * x v)).re ≤ a u * a v := by
      have h1 : -(star (x u) * (Φ.φ u v * x v)).re ≤ ‖star (x u) * (Φ.φ u v * x v)‖ := by
        set z := star (x u) * (Φ.φ u v * x v)
        have hsq : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          nlinarith [sq_nonneg z.im]
        nlinarith [sq_nonneg (z.re + ‖z‖), norm_nonneg z]
      have h2 : ‖star (x u) * (Φ.φ u v * x v)‖ ≤ a u * a v := by
        rw [norm_mul, norm_mul, norm_star]
        have hφ := Φ.φ_contr u v
        have ha1 : 0 ≤ a u := norm_nonneg _
        have ha2 : 0 ≤ a v := norm_nonneg _
        calc a u * (‖Φ.φ u v‖ * a v) ≤ a u * (1 * a v) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hφ ha2) ha1
          _ = a u * a v := by ring
      linarith
    linarith [show (a u + a v) ^ 2 = (a u) ^ 2 + (a v) ^ 2 + 2 * (a u * a v) by ring]
  -- Key unweighted bound: for every edge (w u v = 1), d_u + d_v ≤ m + 1.
  have hdeg_sum : ∀ u v : Fin n, Φ.w u v = 1 → Φ.deg u + Φ.deg v ≤ Φ.totalWeight + 1 := by
    intro u v hwuv
    have huv : u ≠ v := by
      intro h; subst h; rw [Φ.w_diag u] at hwuv; norm_num at hwuv
    have htotal : 2 * Φ.totalWeight = ∑ x : Fin n, ∑ y : Fin n, Φ.w x y := by
      unfold MagneticGraph.totalWeight; ring
    -- Count each edge incident to u or v twice in ∑_{x,y} w_{xy}:
    -- edges at u (excluding uv) contribute 2*(d_u - 1), at v (excluding uv) contribute 2*(d_v - 1),
    -- and edge uv contributes 2, with possible overlap only for common neighbors? Wait:
    -- edges (u, z) and (v, z) are DISTINCT edges since u ≠ v!
    have hdu_e : Φ.deg u - 1 = ∑ z ∈ (Finset.univ.erase u).erase v, Φ.w u z := by
      unfold MagneticGraph.deg
      have h1 := Finset.add_sum_erase Finset.univ (fun z => Φ.w u z) (Finset.mem_univ u)
      have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
      have h2 := Finset.add_sum_erase (Finset.univ.erase u) (fun z => Φ.w u z) hv_mem
      dsimp only at h1 h2
      rw [← h1, Φ.w_diag u, zero_add, ← h2, hwuv]
      ring
    have hdv_e : Φ.deg v - 1 = ∑ z ∈ (Finset.univ.erase u).erase v, Φ.w v z := by
      unfold MagneticGraph.deg
      have h1 := Finset.add_sum_erase Finset.univ (fun z => Φ.w v z) (Finset.mem_univ v)
      have hu_mem : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
      have h2 := Finset.add_sum_erase (Finset.univ.erase v) (fun z => Φ.w v z) hu_mem
      dsimp only at h1 h2
      rw [← h1, Φ.w_diag v, zero_add, ← h2, Φ.w_symm v u, hwuv]
      have hset : (Finset.univ.erase v).erase u = (Finset.univ.erase u).erase v := by
        ext z; simp [and_comm]
      rw [hset]
      ring
    -- Lower bound 2m = ∑_{x,y} w_{xy} by restricting to x ∈ {u, v} OR y ∈ {u, v}!
    have hpair : 2 * (Φ.deg u - 1) + 2 * (Φ.deg v - 1) + 2 ≤ ∑ x : Fin n, ∑ y : Fin n, Φ.w x y := by
      let S := (Finset.univ.erase u).erase v
      have hu_not_S : u ∉ S := by simp [S]
      have hv_not_S : v ∉ S := by simp [S]
      have hsplit_x : ∑ x : Fin n, ∑ y : Fin n, Φ.w x y =
          (∑ y : Fin n, Φ.w u y) + (∑ y : Fin n, Φ.w v y) +
          ∑ x ∈ S, ∑ y : Fin n, Φ.w x y := by
        have h1 := Finset.add_sum_erase Finset.univ (fun x => ∑ y : Fin n, Φ.w x y) (Finset.mem_univ u)
        have hv_m : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
        have h2 := Finset.add_sum_erase (Finset.univ.erase u) (fun x => ∑ y : Fin n, Φ.w x y) hv_m
        dsimp only at h1 h2
        rw [← h1, ← h2]; ring
      have hinner_S : ∀ x ∈ S, Φ.w x u + Φ.w x v ≤ ∑ y : Fin n, Φ.w x y := by
        intro x _
        have h1 := Finset.add_sum_erase Finset.univ (fun y => Φ.w x y) (Finset.mem_univ u)
        have hv_m : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
        have h2 := Finset.add_sum_erase (Finset.univ.erase u) (fun y => Φ.w x y) hv_m
        dsimp only at h1 h2
        have hnn : 0 ≤ ∑ y ∈ S, Φ.w x y := Finset.sum_nonneg fun y _ => Φ.w_nonneg x y
        linarith
      have hS_sum : (Φ.deg u - 1) + (Φ.deg v - 1) ≤ ∑ x ∈ S, ∑ y : Fin n, Φ.w x y := by
        have hsym1 : ∑ x ∈ S, Φ.w x u = Φ.deg u - 1 := by
          rw [hdu_e]; exact Finset.sum_congr rfl fun x _ => Φ.w_symm x u
        have hsym2 : ∑ x ∈ S, Φ.w x v = Φ.deg v - 1 := by
          rw [hdv_e]; exact Finset.sum_congr rfl fun x _ => Φ.w_symm x v
        calc (Φ.deg u - 1) + (Φ.deg v - 1)
            = ∑ x ∈ S, (Φ.w x u + Φ.w x v) := by rw [Finset.sum_add_distrib, hsym1, hsym2]
          _ ≤ ∑ x ∈ S, ∑ y : Fin n, Φ.w x y := Finset.sum_le_sum hinner_S
      have hdu_eq : ∑ y : Fin n, Φ.w u y = Φ.deg u := rfl
      have hdv_eq : ∑ y : Fin n, Φ.w v y = Φ.deg v := rfl
      linarith
    linarith
  -- Elementary 5-line Cauchy-Schwarz proof that (1/2) ∑ w_{uv} (a_u + a_v)^2 ≤ (m + 1) ∑ a_u^2.
  set S_quad : ℝ := ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (a u + a v) ^ 2
  have hS_nn : 0 ≤ S_quad :=
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
      mul_nonneg (Φ.w_nonneg u v) (sq_nonneg _)
  let qv : Fin n → ℝ := fun u => ∑ v : Fin n, Φ.w u v * (a u + a v)
  have hS_eq : S_quad = 2 * ∑ u : Fin n, a u * qv u := by
    have h1 : ∑ u : Fin n, a u * qv u =
        ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (a u * (a u + a v)) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    have h2 : ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (a v * (a u + a v)) =
        ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (a u * (a u + a v)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [Φ.w_symm v u]; ring
    have hadd : S_quad =
        (∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (a u * (a u + a v))) +
        (∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (a v * (a u + a v))) := by
      simp only [S_quad, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    linarith
  have hqv_sq : ∑ u : Fin n, (qv u) ^ 2 ≤ (Φ.totalWeight + 1) / 2 * S_quad := by
    have hrow_cs : ∀ u : Fin n,
        (qv u) ^ 2 ≤ Φ.deg u * ∑ v : Fin n, Φ.w u v * (a u + a v) ^ 2 := by
      intro u
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun v => Φ.w u v) (g := fun v => Φ.w u v * (a u + a v))
      have hw2 : ∀ v : Fin n, Φ.w u v ^ 2 = Φ.w u v := fun v => by
        rcases hunw u v with h | h <;> simp [h]
      have h1 : ∑ v : Fin n, Φ.w u v * (Φ.w u v * (a u + a v)) = qv u := by
        refine Finset.sum_congr rfl fun v _ => ?_
        calc Φ.w u v * (Φ.w u v * (a u + a v)) = Φ.w u v ^ 2 * (a u + a v) := by ring
          _ = Φ.w u v * (a u + a v) := by rw [hw2 v]
      have h2 : ∑ v : Fin n, (Φ.w u v * (a u + a v)) ^ 2 =
          ∑ v : Fin n, Φ.w u v * (a u + a v) ^ 2 := by
        refine Finset.sum_congr rfl fun v _ => by rw [mul_pow, hw2 v]
      have h3 : ∑ v : Fin n, Φ.w u v ^ 2 = Φ.deg u := by
        simp_rw [hw2]; rfl
      rw [h1, h2, h3] at hcs
      exact hcs
    have hsum1 : ∑ u : Fin n, (qv u) ^ 2 ≤
        ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * Φ.deg u * (a u + a v) ^ 2 := by
      calc ∑ u : Fin n, (qv u) ^ 2
          ≤ ∑ u : Fin n, Φ.deg u * ∑ v : Fin n, Φ.w u v * (a u + a v) ^ 2 :=
            Finset.sum_le_sum fun u _ => hrow_cs u
        _ = ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * Φ.deg u * (a u + a v) ^ 2 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    have hsym_deg : ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * Φ.deg v * (a u + a v) ^ 2 =
        ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * Φ.deg u * (a u + a v) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [Φ.w_symm v u]; ring
    have havg : ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * Φ.deg u * (a u + a v) ^ 2 =
        (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (Φ.deg u + Φ.deg v) * (a u + a v) ^ 2 := by
      have : ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (Φ.deg u + Φ.deg v) * (a u + a v) ^ 2 =
          (∑ u : Fin n, ∑ v : Fin n, Φ.w u v * Φ.deg u * (a u + a v) ^ 2) +
          (∑ u : Fin n, ∑ v : Fin n, Φ.w u v * Φ.deg v * (a u + a v) ^ 2) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      linarith
    have hbound : ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (Φ.deg u + Φ.deg v) * (a u + a v) ^ 2 ≤
        (Φ.totalWeight + 1) * S_quad := by
      simp only [S_quad, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      rcases hunw u v with hw0 | hw1
      · simp [hw0]
      · have hd := hdeg_sum u v hw1
        rw [hw1]
        have hsq : 0 ≤ (a u + a v) ^ 2 := sq_nonneg _
        nlinarith
    linarith
  have hcs_outer : (∑ u : Fin n, a u * qv u) ^ 2 ≤
      (∑ u : Fin n, (a u) ^ 2) * (∑ u : Fin n, (qv u) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a qv
  rw [hunit, one_mul] at hcs_outer
  have hS_final : (1 / 2 : ℝ) * S_quad ≤ Φ.totalWeight + 1 := by
    by_cases hS0 : S_quad = 0
    · rw [hS0, mul_zero]
      have hm : 0 ≤ Φ.totalWeight := by
        unfold MagneticGraph.totalWeight
        exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Φ.w_nonneg u v)
      linarith
    · have hS_pos : 0 < S_quad := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      nlinarith
  linarith

/-! ### Section 6: Theorem 1.4(c) Explicit `K_4` Complex-vs.-Real Separation and `K_6` Conference Matrix -/

/-- The `4 × 4` Hermitian conference matrix `A_{φ_⋆}` on `K_4`. -/
noncomputable def k4ComplexAdj : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 1, 1;
     1, 0, I, -I;
     1, -I, 0, I;
     1, I, -I, 0]

lemma k4ComplexAdj_isHermitian : k4ComplexAdj.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [k4ComplexAdj, conjTranspose_apply, Complex.star_def]

lemma k4ComplexAdj_sq : k4ComplexAdj * k4ComplexAdj = (3 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [k4ComplexAdj, Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf

/-- **Theorem 1.4(c) (Complex `K_4` Attainment).**
There exists a rank-`2` orthogonal projection `P` on `ℂ^4` achieving
`Re(tr(P * L_{φ_⋆}(K_4))) = 6 + 2√3 > 9` for the Hermitian unit-gain complete graph `(K_4, φ_⋆)`. -/
theorem theorem_1_4_c_k4_complex :
    let L : Matrix (Fin 4) (Fin 4) ℂ := (3 : ℂ) • 1 - k4ComplexAdj
    ∃ Q : OrthoProj 4,
      Q.trRe = 2 ∧
      ((Q.P * L).trace).re = 6 + 2 * Real.sqrt 3 ∧
      (9 : ℝ) < 6 + 2 * Real.sqrt 3 := by
  intro L
  let s : ℂ := ((Real.sqrt 3 : ℝ) : ℂ)
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hs_sq : s ^ 2 = 3 := by
    dsimp only [s]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let P : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • (1 - s⁻¹ • k4ComplexAdj)
  have hP_herm : P.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.conjTranspose_smul, k4ComplexAdj_isHermitian]
    simp [P, s, Complex.star_def]
  have hP_idem : P * P = P := by
    dsimp only [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, k4ComplexAdj_sq, smul_smul, smul_smul]
    have hcoef : s⁻¹ * s⁻¹ * 3 = 1 := by
      have hss : s * s = 3 := by simpa [sq] using hs_sq
      rw [← mul_inv, hss, inv_mul_cancel₀ (by norm_num)]
    rw [smul_smul, hcoef, one_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  let Q : OrthoProj 4 := ⟨P, hP_herm, hP_idem⟩
  have hAtr : k4ComplexAdj.trace = 0 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, k4ComplexAdj]
  have hQ_tr : Q.trRe = 2 := by
    rw [OrthoProj.trRe_eq_trace_re]
    simp [Q, P, hAtr]
    norm_num
  have hQL : ((Q.P * L).trace).re = 6 + 2 * Real.sqrt 3 := by
    have hmul : P * L = (3 : ℂ) • P - (1 / 2 : ℂ) • k4ComplexAdj +
        ((1 / 2 : ℂ) * s⁻¹ * 3) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
      dsimp only [P, L]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.sub_mul,
        Matrix.one_mul, Matrix.smul_mul, k4ComplexAdj_sq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      ring
    have hPtr : P.trace = 2 := by
      simp [P, hAtr]; norm_num
    have htr_calc : (P * L).trace = 6 + 2 * s := by
      rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, hPtr, Matrix.trace_smul,
        hAtr, Matrix.trace_smul, Matrix.trace_one]
      have h3s : (1 / 2 : ℂ) * s⁻¹ * 3 * (4 : ℂ) = 2 * s := by
        have hss : s * s = 3 := by simpa [sq] using hs_sq
        apply mul_right_cancel₀ hs_ne
        calc (1 / 2 : ℂ) * s⁻¹ * 3 * (4 : ℂ) * s
            = 6 * (s⁻¹ * s) := by ring
          _ = 6 * 1 := by rw [inv_mul_cancel₀ hs_ne]
          _ = 2 * (s * s) := by rw [hss]; ring
          _ = 2 * s * s := by ring
      simp only [Fintype.card_fin, smul_eq_mul, mul_zero, sub_zero, Nat.cast_ofNat]
      rw [h3s]
      ring
    rw [show Q.P = P from rfl, htr_calc]
    simp [s]
  have hgt9 : (9 : ℝ) < 6 + 2 * Real.sqrt 3 := by
    have hsq : (3 : ℝ) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 3]
  exact ⟨Q, hQ_tr, hQL, hgt9⟩

/-- Strict separation `7 + √5 < 6 + 2√3` between real signed `K_4` and complex magnetic `K_4`. -/
theorem theorem_1_4_c_separation : 7 + Real.sqrt 5 < 6 + 2 * Real.sqrt 3 := by
  have h5 : (0 : ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h3 : (0 : ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h1 : (1 + Real.sqrt 5) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hlt : Real.sqrt 5 < 3 := by nlinarith
    nlinarith
  nlinarith

/-- Helper: If `L` is Hermitian and `v` is a unit vector such that
`λ₂ I + (λ₁ - λ₂) v v^* - L` is PSD (with `λ₁ ≥ λ₂`), then every rank-`2` orthogonal
projection `Q` satisfies `Re(tr(Q * L)) ≤ λ₁ + λ₂`. -/
lemma trace_rank2_le_of_psd_cap {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ}
    {l₁ l₂ : ℝ} (hl : l₂ ≤ l₁) (v : Fin n → ℂ) (hv : ∑ u : Fin n, ‖v u‖ ^ 2 = 1)
    (hcap : (((l₂ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
             (((l₁ - l₂ : ℝ) : ℂ) • Matrix.of fun i j => v i * star (v j)) - L).PosSemidef)
    (Q : OrthoProj n) (hQ : Q.trRe = 2) :
    ((Q.P * L).trace).re ≤ l₁ + l₂ := by
  set M := ((l₂ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) +
           (((l₁ - l₂ : ℝ) : ℂ) • Matrix.of fun i j => v i * star (v j)) - L
  -- Since Q.P = Q.Pᴴ * Q.P is PSD and M is PSD, Re(tr(Q.P * M)) ≥ 0.
  have hQM_nn : 0 ≤ ((Q.P * M).trace).re := by
    have h2 : (Q.P * M).trace =
        ∑ u : Fin n, star (fun i => Q.P i u) ⬝ᵥ M.mulVec (fun i => Q.P i u) := by
      have hcyc : (Q.P * M).trace = (Q.P * (M * Q.P)).trace := by
        calc (Q.P * M).trace = (Q.P * (Q.P * M)).trace := by rw [← Matrix.mul_assoc, Q.idem]
          _ = ((Q.P * M) * Q.P).trace := Matrix.trace_mul_comm _ _
          _ = (Q.P * (M * Q.P)).trace := by rw [Matrix.mul_assoc]
      rw [hcyc]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Pi.star_apply]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Q.conj_entry i u]
    rw [h2, Complex.re_sum]
    refine Finset.sum_nonneg fun u _ => ?_
    exact (RCLike.nonneg_iff.mp (hcap.2 (fun i => Q.P i u))).1
  -- Compute Re(tr(Q.P * (v v^*))) = v^* Q.P v ≤ ‖v‖^2 = 1.
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => v i * star (v j)
  have hQV_le : ((Q.P * V).trace).re ≤ 1 := by
    have htr : (Q.P * V).trace = star v ⬝ᵥ Q.P.mulVec v := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, V, Matrix.of_apply, dotProduct,
        Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hI_minus_Q : 0 ≤ (star v ⬝ᵥ ((1 - Q.P).mulVec v)).re := by
      have hid : star v ⬝ᵥ ((1 - Q.P).mulVec v) =
          star ((1 - Q.P).mulVec v) ⬝ᵥ ((1 - Q.P).mulVec v) := by
        have h1 : (1 - Q.P)ᴴ * (1 - Q.P) = 1 - Q.P := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Q.herm,
            Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Q.idem]
          abel
        have hstar : star ((1 - Q.P).mulVec v) = (star v) ᵥ* (1 - Q.P)ᴴ := by
          ext i
          simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, conjTranspose_apply,
            star_sum, star_mul']
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        calc star v ⬝ᵥ ((1 - Q.P).mulVec v)
            = star v ⬝ᵥ (((1 - Q.P)ᴴ * (1 - Q.P)).mulVec v) := by rw [h1]
          _ = star v ⬝ᵥ ((1 - Q.P)ᴴ.mulVec ((1 - Q.P).mulVec v)) := by rw [← Matrix.mulVec_mulVec]
          _ = ((star v) ᵥ* (1 - Q.P)ᴴ) ⬝ᵥ ((1 - Q.P).mulVec v) := by rw [Matrix.dotProduct_mulVec]
          _ = star ((1 - Q.P).mulVec v) ⬝ᵥ ((1 - Q.P).mulVec v) := by rw [hstar]
      rw [hid, dotProduct, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
      simp [Complex.normSq_nonneg]
    have hnorm : (star v ⬝ᵥ v).re = 1 := by
      rw [dotProduct, Complex.re_sum]
      have : ∀ i : Fin n, (star v i * v i).re = ‖v i‖ ^ 2 := fun i => by
        rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      simp_rw [this]
      exact hv
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re, hnorm] at hI_minus_Q
    rw [htr]
    linarith
  have hQ_expand : ((Q.P * M).trace).re =
      l₂ * Q.trRe + (l₁ - l₂) * ((Q.P * V).trace).re - ((Q.P * L).trace).re := by
    dsimp only [M, V]
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
    simp only [smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, OrthoProj.trRe_eq_trace_re]
  rw [hQ] at hQ_expand
  nlinarith

private lemma psd_of_sos4 (M : Matrix (Fin 4) (Fin 4) ℂ)
    (c1 c2 : ℝ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (w1 w2 : Fin 4 → ℂ)
    (hM : ∀ i j, M i j = ((c1 : ℝ) : ℂ) * (w1 i * star (w1 j)) +
                         ((c2 : ℝ) : ℂ) * (w2 i * star (w2 j))) :
    M.PosSemidef := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [conjTranspose_apply, hM, star_add, star_mul', star_star, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_conj]
    ring
  · intro x
    have hquad : star x ⬝ᵥ M.mulVec x =
        ((c1 : ℝ) : ℂ) * ((∑ i, w1 i * star (x i)) * star (∑ i, w1 i * star (x i))) +
        ((c2 : ℝ) : ℂ) * ((∑ i, w2 i * star (x i)) * star (∑ i, w2 i * star (x i))) := by
      simp only [dotProduct, Matrix.mulVec, hM, Finset.mul_sum, Finset.sum_mul, star_sum,
        star_mul', star_star, Pi.star_apply, add_mul, mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hquad, RCLike.nonneg_iff]
    simp only [Complex.star_def, Complex.mul_conj, RCLike.re_to_complex, RCLike.im_to_complex,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact ⟨add_nonneg (mul_nonneg hc1 (Complex.normSq_nonneg _))
                      (mul_nonneg hc2 (Complex.normSq_nonneg _)), trivial⟩

private lemma k4_can_entry (a b : Fin 4) :
    let r5 := Real.sqrt 5
    let α1 : ℝ := (-1 - r5) / 2
    let α4 : ℝ := (-1 + r5) / 2
    let f1 : Fin 4 → ℝ := fun x => if x = 0 ∨ x = 1 then 1 else α1
    let fw1 : Fin 4 → ℝ := fun x => if x = 2 then 1 else if x = 3 then -1 else 0
    let fw2 : Fin 4 → ℝ := fun x => if x = 0 ∨ x = 1 then 1 else α4
    (if a = b then (1 : ℝ) else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then -1 else 1) +
    (r5 - 1) * (f1 a * f1 b / (5 + r5)) =
    fw1 a * fw1 b + (1 + r5) / (5 - r5) * (fw2 a * fw2 b) := by
  intro r5 α1 α4 f1 fw1 fw2
  have hr5_sq : r5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr5_pos : 0 < r5 := by positivity
  have h5p_pos : 0 < 5 + r5 := by linarith
  have h5m_pos : 0 < 5 - r5 := by nlinarith
  have hden_ne : (5 + r5) * (5 - r5) ≠ 0 := ne_of_gt (mul_pos h5p_pos h5m_pos)
  have h5p_ne : 5 + r5 ≠ 0 := ne_of_gt h5p_pos
  have h5m_ne : 5 - r5 ≠ 0 := ne_of_gt h5m_pos
  have hbase_id : ∀ (L0 F1 W1 W2 : ℝ),
      L0 * 20 + (r5 - 1) * (5 - r5) * F1 = W1 * 20 + (1 + r5) * (5 + r5) * W2 →
      L0 + (r5 - 1) * (F1 / (5 + r5)) = W1 + (1 + r5) / (5 - r5) * W2 := by
    intro L0 F1 W1 W2 h20
    have h20eq : (5 + r5) * (5 - r5) = 20 := by nlinarith [hr5_sq]
    apply mul_right_cancel₀ hden_ne
    calc (L0 + (r5 - 1) * (F1 / (5 + r5))) * ((5 + r5) * (5 - r5))
        = L0 * ((5 + r5) * (5 - r5)) + (r5 - 1) * (5 - r5) * (F1 / (5 + r5) * (5 + r5)) := by ring
      _ = L0 * 20 + (r5 - 1) * (5 - r5) * F1 := by rw [h20eq, div_mul_cancel₀ _ h5p_ne]
      _ = W1 * 20 + (1 + r5) * (5 + r5) * W2 := h20
      _ = W1 * ((5 + r5) * (5 - r5)) + ((1 + r5) / (5 - r5) * (5 - r5)) * (5 + r5) * W2 := by
            rw [h20eq, div_mul_cancel₀ _ h5m_ne]
      _ = (W1 + (1 + r5) / (5 - r5) * W2) * ((5 + r5) * (5 - r5)) := by ring
  have h00 : (1 : ℝ) * 20 + (r5 - 1) * (5 - r5) * (1 * 1) =
      (0 * 0) * 20 + (1 + r5) * (5 + r5) * (1 * 1) := by nlinarith [hr5_sq]
  have h02 : (1 : ℝ) * 20 + (r5 - 1) * (5 - r5) * (1 * α1) =
      (0 * 1) * 20 + (1 + r5) * (5 + r5) * (1 * α4) := by dsimp only [α1, α4]; nlinarith [hr5_sq]
  have h03 : (1 : ℝ) * 20 + (r5 - 1) * (5 - r5) * (1 * α1) =
      (0 * -1) * 20 + (1 + r5) * (5 + r5) * (1 * α4) := by linarith [h02]
  have h20 : (1 : ℝ) * 20 + (r5 - 1) * (5 - r5) * (α1 * 1) =
      (1 * 0) * 20 + (1 + r5) * (5 + r5) * (α4 * 1) := by linarith [h02]
  have h30 : (1 : ℝ) * 20 + (r5 - 1) * (5 - r5) * (α1 * 1) =
      (-1 * 0) * 20 + (1 + r5) * (5 + r5) * (α4 * 1) := by linarith [h02]
  have h22 : (1 : ℝ) * 20 + (r5 - 1) * (5 - r5) * (α1 * α1) =
      (1 * 1) * 20 + (1 + r5) * (5 + r5) * (α4 * α4) := by dsimp only [α1, α4]; nlinarith [hr5_sq]
  have h33 : (1 : ℝ) * 20 + (r5 - 1) * (5 - r5) * (α1 * α1) =
      (-1 * -1) * 20 + (1 + r5) * (5 + r5) * (α4 * α4) := by linarith [h22]
  have h23 : (-1 : ℝ) * 20 + (r5 - 1) * (5 - r5) * (α1 * α1) =
      (1 * -1) * 20 + (1 + r5) * (5 + r5) * (α4 * α4) := by dsimp only [α1, α4]; nlinarith [hr5_sq]
  have h32 : (-1 : ℝ) * 20 + (r5 - 1) * (5 - r5) * (α1 * α1) =
      (-1 * 1) * 20 + (1 + r5) * (5 + r5) * (α4 * α4) := by linarith [h23]
  have ha : (a = 0 ∨ a = 1) ∨ a = 2 ∨ a = 3 := by omega
  have hb : (b = 0 ∨ b = 1) ∨ b = 2 ∨ b = 3 := by omega
  apply hbase_id
  rcases ha with ha01 | rfl | rfl
  · have ha2 : a ≠ 2 := by rcases ha01 with rfl | rfl <;> decide
    have ha3 : a ≠ 3 := by rcases ha01 with rfl | rfl <;> decide
    have hf1a : f1 a = 1 := if_pos ha01
    have hfw1a : fw1 a = 0 := by simp [fw1, ha2, ha3]
    have hfw2a : fw2 a = 1 := if_pos ha01
    rcases hb with hb01 | rfl | rfl
    · have hb2 : b ≠ 2 := by rcases hb01 with rfl | rfl <;> decide
      have hb3 : b ≠ 3 := by rcases hb01 with rfl | rfl <;> decide
      have hL : (if a = b then (1 : ℝ) else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then -1 else 1) = 1 := by
        by_cases hab : a = b <;> simp [hab, ha2, ha3]
      rw [hL, hf1a, show f1 b = 1 from if_pos hb01, hfw1a, show fw1 b = 0 by simp [fw1, hb2, hb3],
        hfw2a, show fw2 b = 1 from if_pos hb01]
      exact h00
    · have hL : (if a = 2 then (1 : ℝ) else if (a = 2 ∧ (2 : Fin 4) = 3) ∨ (a = 3 ∧ (2 : Fin 4) = 2) then -1 else 1) = 1 := by
        simp [ha2, ha3]
      have h201 : ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1) := by decide
      rw [hL, hf1a, show f1 2 = α1 from if_neg h201, hfw1a, show fw1 2 = 1 by simp [fw1],
        hfw2a, show fw2 2 = α4 from if_neg h201]
      exact h02
    · have hL : (if a = 3 then (1 : ℝ) else if (a = 2 ∧ (3 : Fin 4) = 3) ∨ (a = 3 ∧ (3 : Fin 4) = 2) then -1 else 1) = 1 := by
        simp [ha2, ha3]
      have h301 : ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1) := by decide
      rw [hL, hf1a, show f1 3 = α1 from if_neg h301, hfw1a, show fw1 3 = -1 by simp [fw1],
        hfw2a, show fw2 3 = α4 from if_neg h301]
      exact h03
  · have h201 : ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1) := by decide
    have hf1a : f1 2 = α1 := if_neg h201
    have hfw1a : fw1 2 = 1 := by simp [fw1]
    have hfw2a : fw2 2 = α4 := if_neg h201
    rcases hb with hb01 | rfl | rfl
    · have hb2 : b ≠ 2 := by rcases hb01 with rfl | rfl <;> decide
      have hb3 : b ≠ 3 := by rcases hb01 with rfl | rfl <;> decide
      have hL : (if (2 : Fin 4) = b then (1 : ℝ) else if ((2 : Fin 4) = 2 ∧ b = 3) ∨ ((2 : Fin 4) = 3 ∧ b = 2) then -1 else 1) = 1 := by
        simp [Ne.symm hb2, hb3]
      rw [hL, hf1a, show f1 b = 1 from if_pos hb01, hfw1a, show fw1 b = 0 by simp [fw1, hb2, hb3],
        hfw2a, show fw2 b = 1 from if_pos hb01]
      exact h20
    · simp only [↓reduceIte, hf1a, hfw1a, hfw2a]; exact h22
    · have h23_ne : (2 : Fin 4) ≠ 3 := by decide
      have hL : (if (2 : Fin 4) = 3 then (1 : ℝ) else if ((2 : Fin 4) = 2 ∧ (3 : Fin 4) = 3) ∨ ((2 : Fin 4) = 3 ∧ (3 : Fin 4) = 2) then -1 else 1) = -1 := by
        simp [h23_ne]
      have h301 : ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1) := by decide
      rw [hL, hf1a, show f1 3 = α1 from if_neg h301, hfw1a, show fw1 3 = -1 by simp [fw1],
        hfw2a, show fw2 3 = α4 from if_neg h301]
      exact h23
  · have h301 : ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1) := by decide
    have hf1a : f1 3 = α1 := if_neg h301
    have hfw1a : fw1 3 = -1 := by simp [fw1]
    have hfw2a : fw2 3 = α4 := if_neg h301
    rcases hb with hb01 | rfl | rfl
    · have hb2 : b ≠ 2 := by rcases hb01 with rfl | rfl <;> decide
      have hb3 : b ≠ 3 := by rcases hb01 with rfl | rfl <;> decide
      have hL : (if (3 : Fin 4) = b then (1 : ℝ) else if ((3 : Fin 4) = 2 ∧ b = 3) ∨ ((3 : Fin 4) = 3 ∧ b = 2) then -1 else 1) = 1 := by
        simp [Ne.symm hb3, hb2]
      rw [hL, hf1a, show f1 b = 1 from if_pos hb01, hfw1a, show fw1 b = 0 by simp [fw1, hb2, hb3],
        hfw2a, show fw2 b = 1 from if_pos hb01]
      exact h30
    · have h32_ne : (3 : Fin 4) ≠ 2 := by decide
      have hL : (if (3 : Fin 4) = 2 then (1 : ℝ) else if ((3 : Fin 4) = 2 ∧ (2 : Fin 4) = 3) ∨ ((3 : Fin 4) = 3 ∧ (2 : Fin 4) = 2) then -1 else 1) = -1 := by
        simp [h32_ne]
      have h201 : ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1) := by decide
      rw [hL, hf1a, show f1 2 = α1 from if_neg h201, hfw1a, show fw1 2 = 1 by simp [fw1],
        hfw2a, show fw2 2 = α4 from if_neg h201]
      exact h32
    · simp only [↓reduceIte, hf1a, hfw1a, hfw2a]; exact h33

private lemma k4_can_bound (σ' : Fin 4 → Fin 4 → ℝ) (Q' : OrthoProj 4) (hQ'_tr : Q'.trRe = 2)
    (e : Equiv.Perm (Fin 4)) (t : Fin 4 → ℝ)
    (ht : ∀ u, t u = 1 ∨ t u = -1)
    (hσ_eq : ∀ u v, u ≠ v → σ' u v = t u * t v *
      (if (e u = 2 ∧ e v = 3) ∨ (e u = 3 ∧ e v = 2) then -1 else 1)) :
    let L' : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of fun u v => if u = v then 3 else -((σ' u v : ℝ) : ℂ)
    ((Q'.P * L').trace).re ≤ 7 + Real.sqrt 5 := by
  intro L'
  set r5 := Real.sqrt 5
  have hr5_sq : r5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr5_pos : 0 < r5 := by positivity
  have h5p_pos : 0 < 5 + r5 := by linarith
  have h5m_pos : 0 < 5 - r5 := by nlinarith
  let α1 : ℝ := (-1 - r5) / 2
  let α4 : ℝ := (-1 + r5) / 2
  let f1 : Fin 4 → ℝ := fun a => if a = 0 ∨ a = 1 then 1 else α1
  let fw1 : Fin 4 → ℝ := fun a => if a = 2 then 1 else if a = 3 then -1 else 0
  let fw2 : Fin 4 → ℝ := fun a => if a = 0 ∨ a = 1 then 1 else α4
  let v1_raw : Fin 4 → ℝ := fun u => t u * f1 (e u)
  let v1 : Fin 4 → ℂ := fun u => ((v1_raw u / Real.sqrt (5 + r5) : ℝ) : ℂ)
  let w1 : Fin 4 → ℂ := fun u => ((t u * fw1 (e u) : ℝ) : ℂ)
  let w2 : Fin 4 → ℂ := fun u => ((t u * fw2 (e u) : ℝ) : ℂ)
  have ht_sq : ∀ u, t u * t u = 1 := fun u => by rcases ht u with h | h <;> simp [h]
  have hv1_norm : ∑ u : Fin 4, ‖v1 u‖ ^ 2 = 1 := by
    have hsum : ∑ u : Fin 4, ‖v1 u‖ ^ 2 =
        (∑ u : Fin 4, (v1_raw u) ^ 2) / (5 + r5) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [v1, Complex.norm_real, Real.norm_eq_abs, _root_.sq_abs, div_pow,
        Real.sq_sqrt (le_of_lt h5p_pos)]
    rw [hsum]
    have hraw : ∑ u : Fin 4, (v1_raw u) ^ 2 = 5 + r5 := by
      have h1 : ∀ u : Fin 4, (v1_raw u) ^ 2 = (f1 (e u)) ^ 2 := fun u => by
        dsimp only [v1_raw]
        have hts : t u ^ 2 = 1 := by simpa [sq] using ht_sq u
        rw [mul_pow, hts, one_mul]
      simp_rw [h1]
      rw [Equiv.sum_comp e (fun x : Fin 4 => (f1 x) ^ 2)]
      have h4 : ∑ x : Fin 4, (f1 x) ^ 2 = 2 + 2 * α1 ^ 2 := by
        simp only [Fin.sum_univ_four, f1]
        have h20 : ¬((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1) := by decide
        have h30 : ¬((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1) := by decide
        simp only [true_or, or_true, h20, h30, ↓reduceIte]
        ring
      rw [h4]
      dsimp only [α1]
      nlinarith [hr5_sq]
    rw [hraw, div_self (ne_of_gt h5p_pos)]
  have hcap := psd_of_sos4
    (((4 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
     ((((3 + r5) - 4 : ℝ) : ℂ) • Matrix.of fun i j => v1 i * star (v1 j)) - L')
    (1 : ℝ) ((1 + r5) / (5 - r5)) (by norm_num) (div_nonneg (by linarith) (le_of_lt h5m_pos)) w1 w2
    (by
      intro i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.of_apply, L', v1, w1, w2, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
      have hprod_v1 : ((v1_raw i / Real.sqrt (5 + r5) : ℝ) : ℂ) *
          ((v1_raw j / Real.sqrt (5 + r5) : ℝ) : ℂ) =
          ((v1_raw i * v1_raw j / (5 + r5) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul]
        congr 1
        rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_lt h5p_pos)]
      rw [hprod_v1]
      have hreal : (if i = j then (4 : ℝ) else 0) +
          ((3 + r5) - 4) * (v1_raw i * v1_raw j / (5 + r5)) -
          (if i = j then 3 else -σ' i j) =
          1 * ((t i * fw1 (e i)) * (t j * fw1 (e j))) +
          (1 + r5) / (5 - r5) * ((t i * fw2 (e i)) * (t j * fw2 (e j))) := by
        have he_ent : (if e i = e j then (1 : ℝ) else
              if (e i = 2 ∧ e j = 3) ∨ (e i = 3 ∧ e j = 2) then -1 else 1) +
            (r5 - 1) * (f1 (e i) * f1 (e j) / (5 + r5)) =
            fw1 (e i) * fw1 (e j) + (1 + r5) / (5 - r5) * (fw2 (e i) * fw2 (e j)) :=
          k4_can_entry (e i) (e j)
        have hL_match : (if i = j then (4 : ℝ) else 0) - (if i = j then 3 else -σ' i j) =
            (t i * t j) * (if e i = e j then (1 : ℝ) else
              if (e i = 2 ∧ e j = 3) ∨ (e i = 3 ∧ e j = 2) then -1 else 1) := by
          by_cases hij : i = j
          · subst hij; simp [ht_sq]; norm_num
          · have he_ne : e i ≠ e j := fun h => hij (e.injective h)
            simp only [hij, he_ne, ↓reduceIte, zero_sub, neg_neg, hσ_eq i j hij]
        have hv1_eq : v1_raw i * v1_raw j = (t i * t j) * (f1 (e i) * f1 (e j)) := by
          dsimp only [v1_raw]; ring
        calc (if i = j then (4 : ℝ) else 0) + ((3 + r5) - 4) * (v1_raw i * v1_raw j / (5 + r5)) -
              (if i = j then 3 else -σ' i j)
            = ((if i = j then (4 : ℝ) else 0) - (if i = j then 3 else -σ' i j)) +
              (r5 - 1) * ((t i * t j) * (f1 (e i) * f1 (e j)) / (5 + r5)) := by rw [hv1_eq]; ring
          _ = (t i * t j) * ((if e i = e j then (1 : ℝ) else
                if (e i = 2 ∧ e j = 3) ∨ (e i = 3 ∧ e j = 2) then -1 else 1) +
                (r5 - 1) * (f1 (e i) * f1 (e j) / (5 + r5))) := by rw [hL_match]; ring
          _ = (t i * t j) * (fw1 (e i) * fw1 (e j) + (1 + r5) / (5 - r5) * (fw2 (e i) * fw2 (e j))) := by
                rw [he_ent]
          _ = 1 * ((t i * fw1 (e i)) * (t j * fw1 (e j))) +
              (1 + r5) / (5 - r5) * ((t i * fw2 (e i)) * (t j * fw2 (e j))) := by ring
      have hC := congr_arg Complex.ofReal hreal
      by_cases hij : i = j <;> simp only [hij, ↓reduceIte, mul_one, mul_zero] at hC ⊢ <;>
        push_cast at hC ⊢ <;> exact hC)
  have h4le : (4 : ℝ) ≤ 3 + r5 := by nlinarith [hr5_sq]
  have hres := trace_rank2_le_of_psd_cap h4le v1 hv1_norm hcap Q' hQ'_tr
  linarith

private lemma k4_all_pos_bound (σ' : Fin 4 → Fin 4 → ℝ) (Q' : OrthoProj 4) (hQ'_tr : Q'.trRe = 2)
    (hall : ∀ u v, u ≠ v → σ' u v = 1) :
    let L' : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of fun u v => if u = v then 3 else -((σ' u v : ℝ) : ℂ)
    ((Q'.P * L').trace).re ≤ 8 := by
  intro L'
  have hcap := psd_of_sos4
    (((4 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
     (((4 - 4 : ℝ) : ℂ) • Matrix.of fun i j => ((1/2 : ℝ) : ℂ) * star ((1/2 : ℝ) : ℂ)) - L')
    1 0 (by norm_num) (by norm_num) (fun _ => 1) (fun _ => 0)
    (by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [L']; norm_num
      · simp [L', hij, hall i j hij])
  have hv : ∑ _u : Fin 4, ‖((1 / 2 : ℝ) : ℂ)‖ ^ 2 = 1 := by
    simp [Fin.sum_univ_four]; norm_num
  have hres := trace_rank2_le_of_psd_cap (le_refl (4 : ℝ)) (fun _ => ((1 / 2 : ℝ) : ℂ)) hv hcap Q' hQ'_tr
  linarith

private lemma k4_all_neg_bound (σ' : Fin 4 → Fin 4 → ℝ) (Q' : OrthoProj 4) (hQ'_tr : Q'.trRe = 2)
    (h01 : σ' 0 1 = 1) (h02 : σ' 0 2 = 1) (h03 : σ' 0 3 = 1)
    (h10 : σ' 1 0 = 1) (h20 : σ' 2 0 = 1) (h30 : σ' 3 0 = 1)
    (h12 : σ' 1 2 = -1) (h13 : σ' 1 3 = -1) (h23 : σ' 2 3 = -1)
    (h21 : σ' 2 1 = -1) (h31 : σ' 3 1 = -1) (h32 : σ' 3 2 = -1) :
    let L' : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of fun u v => if u = v then 3 else -((σ' u v : ℝ) : ℂ)
    ((Q'.P * L').trace).re ≤ 8 := by
  intro L'
  let v : Fin 4 → ℂ := ![-((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)]
  have hv : ∑ u : Fin 4, ‖v u‖ ^ 2 = 1 := by
    simp [v, Fin.sum_univ_four]; norm_num
  have hcap := psd_of_sos4
    (((2 : ℝ) : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) +
     (((6 - 2 : ℝ) : ℂ) • Matrix.of fun i j => v i * star (v j)) - L')
    0 0 (le_refl 0) (le_refl 0) (fun _ => 0) (fun _ => 0)
    (by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [L', v, h01, h02, h03, h10, h20, h30, h12, h13, h23, h21, h31, h32, Complex.star_def,
          map_ofNat] <;> norm_num)
  have hres := trace_rank2_le_of_psd_cap (by norm_num : (2 : ℝ) ≤ 6) v hv hcap Q' hQ'_tr
  linarith

/-- **Theorem 1.4(c) (Exhaustive Upper Bound Over ALL Real Signings of `K_4`).**
For EVERY real signing `σ` of `K_4` and EVERY rank-`2` orthogonal projection `Q`,
`Re(tr(Q * L_σ(K_4))) ≤ 7 + √5`. -/
theorem theorem_1_4_c_k4_real_upper
    (σ : Fin 4 → Fin 4 → ℝ)
    (hσ_symm : ∀ u v, σ u v = σ v u)
    (_hσ_diag : ∀ u, σ u u = 0)
    (hσ_pm : ∀ u v, u ≠ v → σ u v = 1 ∨ σ u v = -1)
    (Q : OrthoProj 4) (hQ : Q.trRe = 2) :
    let L : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of fun u v => if u = v then 3 else -((σ u v : ℝ) : ℂ)
    ((Q.P * L).trace).re ≤ 7 + Real.sqrt 5 := by
  intro L
  -- Switch by diagonal sign matrix D with D_0 = 1, D_j = σ(0, j) for j = 1, 2, 3,
  -- normalizing σ'(0, j) = +1 for all j ≠ 0 while preserving tr(Q * L).
  let s : Fin 4 → ℝ := fun u => if u = 0 then 1 else σ 0 u
  have hs_pm : ∀ u : Fin 4, s u = 1 ∨ s u = -1 := fun u => by
    by_cases h : u = 0
    · left; simp [s, h]
    · simp only [s, if_neg h]; exact hσ_pm 0 u (Ne.symm h)
  have hs_sq : ∀ u : Fin 4, s u * s u = 1 := fun u => by
    rcases hs_pm u with h | h <;> simp [h]
  let D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal fun u => ((s u : ℝ) : ℂ)
  have hD_herm : Dᴴ = D := by
    ext i j; by_cases h : i = j <;> simp [D, conjTranspose_apply, h, Ne.symm, Complex.star_def]
  have hD_sq : D * D = 1 := by
    ext i j
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp [← Complex.ofReal_mul, hs_sq]
    · simp [h]
  let Q' : OrthoProj 4 :=
    { P := D * Q.P * D
      herm := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hD_herm,
          Q.herm, Matrix.mul_assoc]
      idem := by
        calc D * Q.P * D * (D * Q.P * D)
            = D * Q.P * (D * D) * Q.P * D := by simp only [Matrix.mul_assoc]
          _ = D * (Q.P * Q.P) * D := by rw [hD_sq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = D * Q.P * D := by rw [Q.idem] }
  have hQ'_tr : Q'.trRe = 2 := by
    rw [OrthoProj.trRe_eq_trace_re, show Q'.P = D * Q.P * D from rfl, Matrix.trace_mul_cycle,
      hD_sq, Matrix.one_mul, ← OrthoProj.trRe_eq_trace_re, hQ]
  let σ' : Fin 4 → Fin 4 → ℝ := fun u v => s u * σ u v * s v
  let L' : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun u v => if u = v then 3 else -((σ' u v : ℝ) : ℂ)
  have htr_eq : (Q.P * L).trace = (Q'.P * L').trace := by
    have hL' : L' = D * L * D := by
      ext i j
      simp only [L', L, D, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, σ']
      by_cases h : i = j
      · subst h
        simp only [↓reduceIte]
        have : ((s i : ℝ) : ℂ) * 3 * ((s i : ℝ) : ℂ) = 3 * (((s i * s i : ℝ) : ℂ)) := by
          push_cast; ring
        rw [this, hs_sq i]; norm_num
      · simp only [h, ↓reduceIte]; push_cast; ring
    rw [hL', show Q'.P = D * Q.P * D from rfl]
    calc (Q.P * L).trace
        = (Q.P * L * (D * D)).trace := by rw [hD_sq, Matrix.mul_one]
      _ = (D * Q.P * L * D).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]; simp only [Matrix.mul_assoc]
      _ = (D * Q.P * (D * D) * L * D).trace := by rw [hD_sq, Matrix.mul_one]
      _ = (D * Q.P * D * (D * L * D)).trace := by simp only [Matrix.mul_assoc]
  rw [htr_eq]
  have hσ'_symm : ∀ u v, σ' u v = σ' v u := fun u v => by
    dsimp only [σ']; rw [hσ_symm u v]; ring
  have hσ'_01 : σ' 0 1 = 1 := by
    have h := hs_sq 1; simp only [s, Fin.reduceEq, ↓reduceIte] at h
    simp [σ', s, h]
  have hσ'_02 : σ' 0 2 = 1 := by
    have h := hs_sq 2; simp only [s, Fin.reduceEq, ↓reduceIte] at h
    simp [σ', s, h]
  have hσ'_03 : σ' 0 3 = 1 := by
    have h := hs_sq 3; simp only [s, Fin.reduceEq, ↓reduceIte] at h
    simp [σ', s, h]
  have h12 : σ' 1 2 = 1 ∨ σ' 1 2 = -1 := by
    rcases hs_pm 1 with h1 | h1 <;> rcases hs_pm 2 with h2 | h2 <;>
    rcases hσ_pm 1 2 (by decide) with h3 | h3 <;> simp [σ', h1, h2, h3]
  have h13 : σ' 1 3 = 1 ∨ σ' 1 3 = -1 := by
    rcases hs_pm 1 with h1 | h1 <;> rcases hs_pm 3 with h2 | h2 <;>
    rcases hσ_pm 1 3 (by decide) with h3 | h3 <;> simp [σ', h1, h2, h3]
  have h23 : σ' 2 3 = 1 ∨ σ' 2 3 = -1 := by
    rcases hs_pm 2 with h1 | h1 <;> rcases hs_pm 3 with h2 | h2 <;>
    rcases hσ_pm 2 3 (by decide) with h3 | h3 <;> simp [σ', h1, h2, h3]
  have hσ'_10 : σ' 1 0 = 1 := by rw [hσ'_symm, hσ'_01]
  have hσ'_20 : σ' 2 0 = 1 := by rw [hσ'_symm, hσ'_02]
  have hσ'_30 : σ' 3 0 = 1 := by rw [hσ'_symm, hσ'_03]
  have h21_eq : σ' 2 1 = σ' 1 2 := hσ'_symm 2 1
  have h31_eq : σ' 3 1 = σ' 1 3 := hσ'_symm 3 1
  have h32_eq : σ' 3 2 = σ' 2 3 := hσ'_symm 3 2
  have h8_lt : (8 : ℝ) ≤ 7 + Real.sqrt 5 := by
    have : (1 : ℝ) ≤ Real.sqrt 5 := by
      have : (1 : ℝ) ^ 2 ≤ Real.sqrt 5 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 5]
    linarith
  -- Now dispatch all 8 sign configurations of (σ'(1,2), σ'(1,3), σ'(2,3)) ∈ {±1}^3!
  rcases h12 with h12 | h12 <;> rcases h13 with h13 | h13 <;> rcases h23 with h23 | h23
  · -- (1, 1, 1): 0 negative edges! 4 I - L' = J_4 ⪰ 0.
    have h8 := k4_all_pos_bound σ' Q' hQ'_tr (by
      intro u v huv; fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv |
        simp [hσ'_01, hσ'_02, hσ'_03, hσ'_10, hσ'_20, hσ'_30, h21_eq, h31_eq, h32_eq,
          h12, h13, h23])
    linarith
  · -- (1, 1, -1): single negative edge (2, 3)! e = id, t = 1.
    exact k4_can_bound σ' Q' hQ'_tr (Equiv.refl _) (fun _ => 1) (fun _ => Or.inl rfl)
      (by intro u v huv; fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv |
          simp [hσ'_01, hσ'_02, hσ'_03, hσ'_10, hσ'_20, hσ'_30, h21_eq, h31_eq, h32_eq,
            h12, h13, h23])
  · -- (1, -1, 1): single negative edge (1, 3)! e = swap 1 2, t = 1.
    exact k4_can_bound σ' Q' hQ'_tr (Equiv.swap 1 2) (fun _ => 1) (fun _ => Or.inl rfl)
      (by intro u v huv; fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv |
          simp [Equiv.swap_apply_def, hσ'_01, hσ'_02, hσ'_03, hσ'_10, hσ'_20, hσ'_30,
            h21_eq, h31_eq, h32_eq, h12, h13, h23])
  · -- (1, -1, -1): two negative edges (1, 3), (2, 3) => switch at 3 gives single negative edge (0, 3)!
    exact k4_can_bound σ' Q' hQ'_tr (Equiv.swap 0 2) ![1, 1, 1, -1]
      (fun u => by fin_cases u <;> simp)
      (by intro u v huv; fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv |
          simp [Equiv.swap_apply_def, hσ'_01, hσ'_02, hσ'_03, hσ'_10, hσ'_20, hσ'_30,
            h21_eq, h31_eq, h32_eq, h12, h13, h23])
  · -- (-1, 1, 1): single negative edge (1, 2)! e = swap 1 3, t = 1.
    exact k4_can_bound σ' Q' hQ'_tr (Equiv.swap 1 3) (fun _ => 1) (fun _ => Or.inl rfl)
      (by intro u v huv; fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv |
          simp [Equiv.swap_apply_def, hσ'_01, hσ'_02, hσ'_03, hσ'_10, hσ'_20, hσ'_30,
            h21_eq, h31_eq, h32_eq, h12, h13, h23])
  · -- (-1, 1, -1): two negative edges (1, 2), (2, 3) => switch at 2 gives single negative edge (0, 2)!
    exact k4_can_bound σ' Q' hQ'_tr (Equiv.swap 0 3) ![1, 1, -1, 1]
      (fun u => by fin_cases u <;> simp)
      (by intro u v huv; fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv |
          simp [Equiv.swap_apply_def, hσ'_01, hσ'_02, hσ'_03, hσ'_10, hσ'_20, hσ'_30,
            h21_eq, h31_eq, h32_eq, h12, h13, h23])
  · -- (-1, -1, 1): two negative edges (1, 2), (1, 3) => switch at 1 gives single negative edge (0, 1)!
    exact k4_can_bound σ' Q' hQ'_tr ((Equiv.swap 0 2).trans (Equiv.swap 1 3)) ![1, -1, 1, 1]
      (fun u => by fin_cases u <;> simp)
      (by intro u v huv; fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv |
          simp [Equiv.swap_apply_def, hσ'_01, hσ'_02, hσ'_03, hσ'_10, hσ'_20, hσ'_30,
            h21_eq, h31_eq, h32_eq, h12, h13, h23])
  · -- (-1, -1, -1): 3 negative edges! L' = 2 I + 4 v v^* where v = (-1/2, 1/2, 1/2, 1/2).
    have h8 := k4_all_neg_bound σ' Q' hQ'_tr hσ'_01 hσ'_02 hσ'_03 hσ'_10 hσ'_20 hσ'_30
      h12 h13 h23 (by rw [h21_eq, h12]) (by rw [h31_eq, h13]) (by rw [h32_eq, h23])
    linarith

/-- The `6 × 6` icosahedral real symmetric conference matrix `C_6` (integer entries). -/
def k6IcosInt (i j : Fin 6) : ℤ :=
  if i = j then 0
  else if i = 0 ∨ j = 0 then 1
  else if (i.val + 5 - j.val) % 5 = 1 ∨ (j.val + 5 - i.val) % 5 = 1 then 1
  else -1

lemma k6IcosInt_symm (i j : Fin 6) : k6IcosInt j i = k6IcosInt i j := by
  revert i j; decide

lemma k6IcosInt_sq (i j : Fin 6) :
    ∑ l : Fin 6, k6IcosInt i l * k6IcosInt l j = if i = j then 5 else 0 := by
  revert i j; decide

lemma k6IcosInt_diag (i : Fin 6) : k6IcosInt i i = 0 := by
  revert i; decide

/-- The `6 × 6` icosahedral real symmetric conference matrix `C_6` over `ℂ`. -/
noncomputable def k6IcosAdj : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun i j => (k6IcosInt i j : ℂ)

lemma k6IcosAdj_isHermitian : k6IcosAdj.IsHermitian := by
  ext i j
  simp only [k6IcosAdj, conjTranspose_apply, Matrix.of_apply, Complex.star_def, map_intCast]
  exact congr_arg Int.cast (k6IcosInt_symm i j)

lemma k6IcosAdj_sq : k6IcosAdj * k6IcosAdj = (5 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
  ext i j
  simp only [k6IcosAdj, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    smul_eq_mul]
  have hcast : ∑ l : Fin 6, (k6IcosInt i l : ℂ) * (k6IcosInt l j : ℂ) =
      ((∑ l : Fin 6, k6IcosInt i l * k6IcosInt l j : ℤ) : ℂ) := by push_cast; rfl
  rw [hcast, k6IcosInt_sq i j]
  by_cases h : i = j <;> simp [h]

/-- **Theorem 1.4(c) (`K_6` Icosahedral Conference Matrix at `k = 3`).**
There exists a rank-`3` orthogonal projection `P` on `ℂ^6` achieving
`Re(tr(P * L_σ(K_6))) = 15 + 3√5 > 21` for the real signed complete graph `(K_6, σ)`
defined by `C_6`. -/
theorem theorem_1_4_c_k6_icosahedral :
    let L : Matrix (Fin 6) (Fin 6) ℂ := (5 : ℂ) • 1 - k6IcosAdj
    ∃ Q : OrthoProj 6,
      Q.trRe = 3 ∧
      ((Q.P * L).trace).re = 15 + 3 * Real.sqrt 5 ∧
      (21 : ℝ) < 15 + 3 * Real.sqrt 5 := by
  intro L
  let s : ℂ := ((Real.sqrt 5 : ℝ) : ℂ)
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hs_sq : s ^ 2 = 5 := by
    dsimp only [s]; rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  let P : Matrix (Fin 6) (Fin 6) ℂ := (1 / 2 : ℂ) • (1 - s⁻¹ • k6IcosAdj)
  have hP_herm : P.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.conjTranspose_smul, k6IcosAdj_isHermitian]
    simp [P, s, Complex.star_def]
  have hP_idem : P * P = P := by
    dsimp only [P]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, k6IcosAdj_sq, smul_smul, smul_smul]
    have hcoef : s⁻¹ * s⁻¹ * 5 = 1 := by
      have hss : s * s = 5 := by simpa [sq] using hs_sq
      rw [← mul_inv, hss, inv_mul_cancel₀ (by norm_num)]
    rw [smul_smul, hcoef, one_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    ring
  let Q : OrthoProj 6 := ⟨P, hP_herm, hP_idem⟩
  have hAtr : k6IcosAdj.trace = 0 := by
    simp [Matrix.trace, Matrix.diag, k6IcosAdj, k6IcosInt_diag]
  have hQ_tr : Q.trRe = 3 := by
    rw [OrthoProj.trRe_eq_trace_re]
    simp [Q, P, hAtr]
    norm_num
  have hQL : ((Q.P * L).trace).re = 15 + 3 * Real.sqrt 5 := by
    have hmul : P * L = (5 : ℂ) • P - (1 / 2 : ℂ) • k6IcosAdj +
        ((1 / 2 : ℂ) * s⁻¹ * 5) • (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
      dsimp only [P, L]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.sub_mul,
        Matrix.one_mul, Matrix.smul_mul, k6IcosAdj_sq]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      ring
    have hPtr : P.trace = 3 := by
      simp [P, hAtr]; norm_num
    have htr_calc : (P * L).trace = 15 + 3 * s := by
      rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, hPtr, Matrix.trace_smul,
        hAtr, Matrix.trace_smul, Matrix.trace_one]
      have h5s : (1 / 2 : ℂ) * s⁻¹ * 5 * (6 : ℂ) = 3 * s := by
        have hss : s * s = 5 := by simpa [sq] using hs_sq
        apply mul_right_cancel₀ hs_ne
        calc (1 / 2 : ℂ) * s⁻¹ * 5 * (6 : ℂ) * s
            = 15 * (s⁻¹ * s) := by ring
          _ = 15 * 1 := by rw [inv_mul_cancel₀ hs_ne]
          _ = 3 * (s * s) := by rw [hss]; ring
          _ = 3 * s * s := by ring
      simp only [Fintype.card_fin, smul_eq_mul, mul_zero, sub_zero, Nat.cast_ofNat]
      rw [h5s]
      ring
    rw [show Q.P = P from rfl, htr_calc]
    simp [s]
  have hgt21 : (21 : ℝ) < 15 + 3 * Real.sqrt 5 := by
    have : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 5]
  exact ⟨Q, hQ_tr, hQL, hgt21⟩

/-- **Remark 6.1 (Ideal ETF Third-Order Excess Algebraic Identity).** -/
theorem remark_6_1_etf_identity (k t : ℝ) :
    k * (k + t - 1) + Real.sqrt ((k + t - 1) * k * t) - (k + t) * (k + t - 1) / 2 - k ^ 2 / 2 =
      Real.sqrt ((k + t - 1) * k * t) - t ^ 2 / 2 - k / 2 + t / 2 := by
  ring

end MagneticBrouwer
