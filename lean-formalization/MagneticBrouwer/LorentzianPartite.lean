import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2
import MagneticBrouwer.Pointwise
import MagneticBrouwer.UniversalUpper

/-!
# Lorentzian Off-Diagonal Trace Lemma, $r$-Colorable Upper Bound, and Hermitian Pinching

This module formalizes Section 5 of the paper:
* `lorentzian_reverse_cs`: reverse Cauchy-Schwarz for `Q(x, y) = ∑_{a ≠ b} x_a y_b` on `ℝ_{≥ 0}^r`.
* `lorentzian_offdiag_trace` (Lemma 5.1): for PSD matrices `M_1, ..., M_r` with `∑ M_a ⪯ I`,
  `∑_{a ≠ b} Re(tr(M_a M_b)) ≤ √((1 - 1/r) ∑_{a ≠ b} tr(M_a) tr(M_b))`.
* `hermitian_r_partite_pinching` (Lemma 5.2): `‖M_+‖_F^2 ≤ (1 - 1/r) ‖M‖_F^2` for any
  `r`-partite Hermitian matrix `M = M_+ - M_-`.
* `theorem_1_3_a_r_colorable` (Theorem 1.3(a)): universal sharp upper bound for all
  `[0,1]`-weighted `r`-colorable magnetic graphs (`k ≥ 64`).
* `theorem_1_3_c_turan_bound` (Theorem 1.3(c)): sharper `O(k)` bound on balanced
  complete `r`-partite graphs `T(n, r)`.
-/

namespace MagneticBrouwer

open Matrix BigOperators Complex
open scoped ComplexOrder

lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := by
  have h1 : Real.sqrt (a ^ 2) ≤ Real.sqrt (b ^ 2) := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq hb] at h1
  exact le_trans (le_abs_self a) h1

lemma neg_re_le_norm (z : ℂ) : -z.re ≤ ‖z‖ := by
  have hsq : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith [sq_nonneg z.im]
  nlinarith [sq_nonneg (z.re + ‖z‖), norm_nonneg z]

/-- The Lorentzian symmetric bilinear form `Q(x, y) = ∑_{a ≠ b} x_a y_b`. -/
noncomputable def lorentzQ {r : ℕ} (x y : Fin r → ℝ) : ℝ :=
  (∑ a : Fin r, x a) * (∑ b : Fin r, y b) - ∑ a : Fin r, x a * y a

lemma lorentzQ_eq_offdiag {r : ℕ} (x y : Fin r → ℝ) :
    lorentzQ x y = ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, x a * y b := by
  unfold lorentzQ
  have h1 : (∑ a : Fin r, x a) * (∑ b : Fin r, y b) =
      ∑ a : Fin r, ∑ b : Fin r, x a * y b := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  rw [h1]
  have h2 : ∑ a : Fin r, ∑ b : Fin r, x a * y b =
      (∑ a : Fin r, x a * y a) + ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, x a * y b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (Finset.add_sum_erase Finset.univ (fun b => x a * y b) (Finset.mem_univ a)).symm
  linarith

lemma lorentzQ_nonneg {r : ℕ} {x y : Fin r → ℝ}
    (hx : ∀ a, 0 ≤ x a) (hy : ∀ a, 0 ≤ y a) : 0 ≤ lorentzQ x y := by
  rw [lorentzQ_eq_offdiag]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (hx a) (hy b)

lemma lorentzQ_diag_le {r : ℕ} (hr : 1 ≤ r) (x : Fin r → ℝ) :
    lorentzQ x x ≤ (1 - 1 / (r : ℝ)) * (∑ a : Fin r, x a) ^ 2 := by
  unfold lorentzQ
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hcs : (∑ a : Fin r, x a) ^ 2 ≤ (r : ℝ) * ∑ a : Fin r, (x a) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin r)) x
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hsq : ∑ a : Fin r, x a * x a = ∑ a : Fin r, (x a) ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => (sq (x a)).symm
  rw [hsq]
  have hdiv : (∑ a : Fin r, x a) ^ 2 / (r : ℝ) ≤ ∑ a : Fin r, (x a) ^ 2 := by
    rw [div_le_iff₀ hr_pos]; linarith
  have hrew : (1 - 1 / (r : ℝ)) * (∑ a : Fin r, x a) ^ 2 =
      (∑ a : Fin r, x a) ^ 2 - (∑ a : Fin r, x a) ^ 2 / (r : ℝ) := by
    ring
  rw [hrew]
  linarith [sq (∑ a : Fin r, x a)]

/-- Reverse Cauchy-Schwarz for the Lorentzian bilinear form `Q` on `ℝ_{≥ 0}^r`. -/
theorem lorentzian_reverse_cs {r : ℕ} (hr : 1 ≤ r) {x y : Fin r → ℝ}
    (hx : ∀ a, 0 ≤ x a) (hy : ∀ a, 0 ≤ y a) :
    Real.sqrt (lorentzQ x x * lorentzQ y y) ≤ lorentzQ x y := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  have hQxx : 0 ≤ lorentzQ x x := lorentzQ_nonneg hx hx
  have hQyy : 0 ≤ lorentzQ y y := lorentzQ_nonneg hy hy
  have hQxy : 0 ≤ lorentzQ x y := lorentzQ_nonneg hx hy
  rw [Real.sqrt_le_left hQxy]
  set X := ∑ a : Fin r, x a with hX_def
  set Y := ∑ a : Fin r, y a with hY_def
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun a _ => hx a
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun a _ => hy a
  let xp : Fin r → ℝ := fun a => x a - X / (r : ℝ)
  let yp : Fin r → ℝ := fun a => y a - Y / (r : ℝ)
  have hxp_sum : ∑ a : Fin r, xp a = 0 := by
    simp only [xp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    linarith
  have hyp_sum : ∑ a : Fin r, yp a = 0 := by
    simp only [yp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    linarith
  have hdot : ∀ u v : Fin r → ℝ, (∑ a : Fin r, (u a - (∑ b, u b) / (r : ℝ)) = 0) →
      lorentzQ u v = ((r : ℝ) - 1) / (r : ℝ) * (∑ a, u a) * (∑ a, v a) -
        ∑ a : Fin r, (u a - (∑ b, u b) / (r : ℝ)) * (v a - (∑ b, v b) / (r : ℝ)) := by
    intro u v hu0
    unfold lorentzQ
    set U := ∑ a : Fin r, u a
    set V := ∑ a : Fin r, v a
    have hexp : ∑ a : Fin r, (u a - U / (r : ℝ)) * (v a - V / (r : ℝ)) =
        (∑ a : Fin r, u a * v a) - U * V / (r : ℝ) := by
      have h1 : ∀ a : Fin r, (u a - U / (r : ℝ)) * (v a - V / (r : ℝ)) =
          u a * v a - (V / (r : ℝ)) * u a - (U / (r : ℝ)) * v a + (U / (r : ℝ)) * (V / (r : ℝ)) := by
        intro a; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    rw [hexp]
    field_simp
    ring
  have hQxx_eq : lorentzQ x x = ((r : ℝ) - 1) / (r : ℝ) * X ^ 2 - ∑ a : Fin r, (xp a) ^ 2 := by
    have := hdot x x hxp_sum
    simp only [← hX_def] at this
    have hsq : ∑ a : Fin r, xp a * xp a = ∑ a : Fin r, (xp a) ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => (sq _).symm
    rw [this]; dsimp only [xp] at hsq; rw [hsq]; ring
  have hQyy_eq : lorentzQ y y = ((r : ℝ) - 1) / (r : ℝ) * Y ^ 2 - ∑ a : Fin r, (yp a) ^ 2 := by
    have := hdot y y hyp_sum
    simp only [← hY_def] at this
    have hsq : ∑ a : Fin r, yp a * yp a = ∑ a : Fin r, (yp a) ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => (sq _).symm
    rw [this]; dsimp only [yp] at hsq; rw [hsq]; ring
  have hQxy_eq : lorentzQ x y = ((r : ℝ) - 1) / (r : ℝ) * X * Y - ∑ a : Fin r, xp a * yp a := by
    have := hdot x y hxp_sum
    simpa only [← hX_def, ← hY_def] using this
  -- Apply Cauchy-Schwarz to ∑ xp_a * yp_a.
  set B2 := ∑ a : Fin r, (xp a) ^ 2 with hB2_def
  set D2 := ∑ a : Fin r, (yp a) ^ 2 with hD2_def
  have hB2_nn : 0 ≤ B2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hD2_nn : 0 ≤ D2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hcs : (∑ a : Fin r, xp a * yp a) ^ 2 ≤ B2 * D2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ xp yp
  set A := Real.sqrt (((r : ℝ) - 1) / (r : ℝ)) * X
  set C := Real.sqrt (((r : ℝ) - 1) / (r : ℝ)) * Y
  set B := Real.sqrt B2
  set D := Real.sqrt D2
  have hr1 : 0 ≤ ((r : ℝ) - 1) / (r : ℝ) := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    exact div_nonneg (by linarith) (le_of_lt hr_pos)
  have hA2 : A ^ 2 = ((r : ℝ) - 1) / (r : ℝ) * X ^ 2 := by
    simp only [A, mul_pow, Real.sq_sqrt hr1]
  have hC2 : C ^ 2 = ((r : ℝ) - 1) / (r : ℝ) * Y ^ 2 := by
    simp only [C, mul_pow, Real.sq_sqrt hr1]
  have hAC : A * C = ((r : ℝ) - 1) / (r : ℝ) * X * Y := by
    calc A * C = (Real.sqrt (((r : ℝ) - 1) / (r : ℝ)) ^ 2) * X * Y := by ring
      _ = ((r : ℝ) - 1) / (r : ℝ) * X * Y := by rw [Real.sq_sqrt hr1]
  have hB2_eq : B ^ 2 = B2 := Real.sq_sqrt hB2_nn
  have hD2_eq : D ^ 2 = D2 := Real.sq_sqrt hD2_nn
  have hBD_ge : ∑ a : Fin r, xp a * yp a ≤ B * D := by
    have h1 : (∑ a : Fin r, xp a * yp a) ^ 2 ≤ (B * D) ^ 2 := by
      rw [mul_pow, hB2_eq, hD2_eq]; exact hcs
    exact le_of_sq_le_sq_of_nonneg h1 (by positivity)
  have hA_ge_B : B ≤ A := by
    have hA0 : 0 ≤ A := by positivity
    have h1 : B ^ 2 ≤ A ^ 2 := by linarith [hQxx, hQxx_eq, hA2, hB2_eq]
    exact le_of_sq_le_sq_of_nonneg h1 hA0
  have hC_ge_D : D ≤ C := by
    have hC0 : 0 ≤ C := by positivity
    have h1 : D ^ 2 ≤ C ^ 2 := by linarith [hQyy, hQyy_eq, hC2, hD2_eq]
    exact le_of_sq_le_sq_of_nonneg h1 hC0
  have hQxy_ge : A * C - B * D ≤ lorentzQ x y := by linarith [hQxy_eq, hAC, hBD_ge]
  have hAC_ge_BD : 0 ≤ A * C - B * D := by
    have h1 : B * D ≤ A * C :=
      mul_le_mul hA_ge_B hC_ge_D (Real.sqrt_nonneg D2) (by positivity)
    linarith
  have hsq_id : (A * C - B * D) ^ 2 - (A ^ 2 - B ^ 2) * (C ^ 2 - D ^ 2) = (A * D - B * C) ^ 2 := by
    ring
  have hfinal : (A ^ 2 - B ^ 2) * (C ^ 2 - D ^ 2) ≤ (A * C - B * D) ^ 2 := by
    linarith [hsq_id, sq_nonneg (A * D - B * C)]
  have hsq_le : (A * C - B * D) ^ 2 ≤ lorentzQ x y ^ 2 :=
    pow_le_pow_left₀ hAC_ge_BD hQxy_ge 2
  rw [hQxx_eq, hQyy_eq, ← hA2, ← hC2, ← hB2_eq, ← hD2_eq]
  exact le_trans hfinal hsq_le

/-- **Lemma 5.1 (Lorentzian Off-Diagonal Trace Lemma).**
Let `r ≥ 1` and let `M_1, ..., M_r ∈ M_d(ℂ)` be positive semidefinite Hermitian matrices
satisfying `∑_a M_a ⪯ I_d`. Setting `s_a = (tr M_a).re`, we have
`∑_{a ≠ b} Re(tr(M_a M_b)) ≤ √((1 - 1/r) * ∑_{a ≠ b} s_a s_b)`. -/
theorem lorentzian_offdiag_trace {r d : ℕ} (hr : 1 ≤ r)
    (M : Fin r → Matrix (Fin d) (Fin d) ℂ)
    (hPos : ∀ a, (M a).PosSemidef)
    (hSum : ((1 : Matrix (Fin d) (Fin d) ℂ) - ∑ a : Fin r, M a).PosSemidef) :
    ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, ((M a * M b).trace).re ≤
      Real.sqrt ((1 - 1 / (r : ℝ)) *
        ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, ((M a).trace).re * ((M b).trace).re) := by
  set S : Matrix (Fin d) (Fin d) ℂ := ∑ a : Fin r, M a with hS_def
  have hS_herm : S.IsHermitian := by
    rw [hS_def, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun a _ => (hPos a).isHermitian
  -- Orthonormal eigenbasis of S.
  let U : Fin d → Fin d → ℂ := fun j => (hS_herm.eigenvectorBasis j : Fin d → ℂ)
  let x : Fin r → Fin d → ℝ := fun a j =>
    (star (U j) ⬝ᵥ (M a).mulVec (U j)).re
  -- Step 1: Nonnegativity x_{a,j} ≥ 0.
  have hx_nn : ∀ a j, 0 ≤ x a j := fun a j => by
    have h := (hPos a).2 (U j)
    exact (RCLike.nonneg_iff.mp h).1
  -- Step 2: Column sums ∑_a x_{a,j} = λ_j ∈ [0, 1].
  have hcol : ∀ j : Fin d, ∑ a : Fin r, x a j = hS_herm.eigenvalues j := by
    intro j
    have h1 : (∑ a : Fin r, x a j) = (star (U j) ⬝ᵥ S.mulVec (U j)).re := by
      have hC : (∑ a : Fin r, star (U j) ⬝ᵥ (M a).mulVec (U j)) = star (U j) ⬝ᵥ S.mulVec (U j) := by
        simp only [hS_def, dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
      rw [← hC, Complex.re_sum]
    rw [h1]
    have heig : S.mulVec (U j) = (hS_herm.eigenvalues j : ℂ) • (U j) := by
      ext u
      have h := congr_fun (hS_herm.mulVec_eigenvectorBasis j) u
      simpa [U, Complex.real_smul] using h
    rw [heig, dotProduct_smul, smul_eq_mul]
    have hunit : star (U j) ⬝ᵥ (U j) = 1 := by
      have h := hS_herm.eigenvectorBasis.orthonormal
      rw [orthonormal_iff_ite] at h
      have hjj := h j j
      simpa [U, EuclideanSpace.inner_eq_star_dotProduct] using hjj
    rw [hunit, mul_one, Complex.ofReal_re]
  have hlam_le1 : ∀ j : Fin d, hS_herm.eigenvalues j ≤ 1 := by
    intro j
    have h := hSum.2 (U j)
    have hre : 0 ≤ (star (U j) ⬝ᵥ ((1 - S).mulVec (U j))).re :=
      (RCLike.nonneg_iff.mp h).1
    have hunit : star (U j) ⬝ᵥ (U j) = 1 := by
      have ho := hS_herm.eigenvectorBasis.orthonormal
      rw [orthonormal_iff_ite] at ho
      simpa [U, EuclideanSpace.inner_eq_star_dotProduct] using ho j j
    have heig : S.mulVec (U j) = (hS_herm.eigenvalues j : ℂ) • (U j) := by
      ext u
      have h := congr_fun (hS_herm.mulVec_eigenvectorBasis j) u
      simpa [U, Complex.real_smul] using h
    have hcalc : star (U j) ⬝ᵥ ((1 - S).mulVec (U j)) =
        1 - (hS_herm.eigenvalues j : ℂ) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, heig, dotProduct_smul,
        smul_eq_mul, hunit, mul_one]
    rw [hcalc, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at hre
    linarith
  have hlam_nn : ∀ j : Fin d, 0 ≤ hS_herm.eigenvalues j := by
    intro j
    rw [← hcol j]
    exact Finset.sum_nonneg fun a _ => hx_nn a j
  -- Unitary matrix Q whose columns are U j, so Q * Qᴴ = 1 and Qᴴ * Q = 1.
  let Qmat : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun u j => U j u
  have hQ_unitary : Qmatᴴ * Qmat = 1 := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply, Matrix.one_apply]
    have ho := hS_herm.eigenvectorBasis.orthonormal
    rw [orthonormal_iff_ite] at ho
    simpa [U, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using ho i j
  have hQ_unitary' : Qmat * Qmatᴴ = 1 := Matrix.mul_eq_one_comm.mp hQ_unitary
  -- Step 3: Row sums ∑_j x_{a,j} = (tr (M a)).re.
  have hrow : ∀ a : Fin r, ∑ j : Fin d, x a j = ((M a).trace).re := by
    intro a
    have htr_eq : (Qmatᴴ * M a * Qmat).trace = (M a).trace := by
      rw [Matrix.trace_mul_cycle, hQ_unitary', Matrix.one_mul]
    rw [← htr_eq]
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [x, Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  -- Step 4: Schur lower bound Re(tr((M a)^2)) ≥ ∑_j x_{a,j}^2, and exact Re(tr(S^2)) = ∑_j λ_j^2.
  have hMa_sq : ∀ a : Fin r, ∑ j : Fin d, (x a j) ^ 2 ≤ ((M a * M a).trace).re := by
    intro a
    set B := Qmatᴴ * M a * Qmat with hB_def
    have hB_herm : B.IsHermitian := by
      rw [hB_def, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        conjTranspose_conjTranspose, (hPos a).isHermitian, Matrix.mul_assoc]
    have htr_sq : (B * B).trace = (M a * M a).trace := by
      calc (B * B).trace
          = (Qmatᴴ * M a * (Qmat * Qmatᴴ) * M a * Qmat).trace := by
            simp only [hB_def, Matrix.mul_assoc]
        _ = (Qmatᴴ * (M a * M a) * Qmat).trace := by
            rw [hQ_unitary', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Qmat * Qmatᴴ * (M a * M a)).trace := by
            rw [Matrix.trace_mul_cycle]
        _ = (M a * M a).trace := by rw [hQ_unitary', Matrix.one_mul]
    rw [← htr_sq]
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [Matrix.mul_apply, Complex.re_sum]
    have hBjj : (B j j).re = x a j := by
      simp only [hB_def, x, Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply,
        dotProduct, Matrix.mulVec, Pi.star_apply]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have hterm_nn : ∀ l : Fin d, 0 ≤ (B j l * B l j).re := by
      intro l
      have hconj : B l j = star (B j l) := by
        have := congr_fun (congr_fun hB_herm l) j
        simpa [conjTranspose_apply] using this.symm
      rw [hconj, Complex.star_def, Complex.mul_conj]
      simp [Complex.normSq_nonneg]
    have hsingle : (B j j * B j j).re ≤ ∑ l : Fin d, (B j l * B l j).re :=
      Finset.single_le_sum (fun l _ => hterm_nn l) (Finset.mem_univ j)
    have hdiag_im : (B j j).im = 0 := by
      have := congr_fun (congr_fun hB_herm j) j
      simp only [conjTranspose_apply, Complex.star_def] at this
      have him := congr_arg Complex.im this
      simp only [Complex.conj_im] at him
      linarith
    have hdiag_sq : (B j j * B j j).re = (x a j) ^ 2 := by
      rw [Complex.mul_re, hdiag_im, hBjj]; ring
    linarith
  have hS_sq : ((S * S).trace).re = ∑ j : Fin d, (hS_herm.eigenvalues j) ^ 2 := by
    set D := Qmatᴴ * S * Qmat with hD_def
    have hD_diag : ∀ i j : Fin d, D i j = if i = j then (hS_herm.eigenvalues j : ℂ) else 0 := by
      intro i j
      have hcol_S : (S * Qmat) = Matrix.of fun u j => (hS_herm.eigenvalues j : ℂ) * U j u := by
        ext u l
        simp only [Matrix.mul_apply, Qmat, Matrix.of_apply]
        have heig := congr_fun (hS_herm.mulVec_eigenvectorBasis l) u
        simpa [Matrix.mulVec, dotProduct, U, Complex.real_smul] using heig
      rw [hD_def, Matrix.mul_assoc, hcol_S]
      simp only [Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply]
      have ho := hS_herm.eigenvectorBasis.orthonormal
      rw [orthonormal_iff_ite] at ho
      have hij := ho i j
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hij
      calc ∑ u : Fin d, star (U i u) * ((hS_herm.eigenvalues j : ℂ) * U j u)
          = (hS_herm.eigenvalues j : ℂ) * ∑ u : Fin d, star (U i u) * U j u := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
        _ = (hS_herm.eigenvalues j : ℂ) * (if i = j then 1 else 0) := by
            have : ∑ u : Fin d, star (U i u) * U j u = if i = j then 1 else 0 := by
              simpa [U] using hij
            rw [this]
        _ = if i = j then (hS_herm.eigenvalues j : ℂ) else 0 := by
            by_cases h : i = j <;> simp [h]
    have htr_sq : (D * D).trace = (S * S).trace := by
      calc (D * D).trace
          = (Qmatᴴ * S * (Qmat * Qmatᴴ) * S * Qmat).trace := by
            simp only [hD_def, Matrix.mul_assoc]
        _ = (Qmatᴴ * (S * S) * Qmat).trace := by
            rw [hQ_unitary', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (Qmat * Qmatᴴ * (S * S)).trace := by
            rw [Matrix.trace_mul_cycle]
        _ = (S * S).trace := by rw [hQ_unitary', Matrix.one_mul]
    rw [← htr_sq]
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_apply, hD_diag]
    simp [sq]
  -- Step 5: Combine with reverse Cauchy-Schwarz!
  have hoff_eq : ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, ((M a * M b).trace).re =
      ((S * S).trace).re - ∑ a : Fin r, ((M a * M a).trace).re := by
    have hSS : ((S * S).trace).re = ∑ a : Fin r, ∑ b : Fin r, ((M a * M b).trace).re := by
      rw [hS_def, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rw [hSS]
    have hsplit : ∑ a : Fin r, ∑ b : Fin r, ((M a * M b).trace).re =
        (∑ a : Fin r, ((M a * M a).trace).re) +
        ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, ((M a * M b).trace).re := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ =>
        (Finset.add_sum_erase Finset.univ (fun b => ((M a * M b).trace).re) (Finset.mem_univ a)).symm
    linarith
  let w : Fin d → ℝ := fun j => lorentzQ (fun a => x a j) (fun a => x a j)
  have hw_nn : ∀ j, 0 ≤ w j := fun j => lorentzQ_nonneg (fun a => hx_nn a j) (fun a => hx_nn a j)
  have hw_le : ∀ j, w j ≤ 1 - 1 / (r : ℝ) := by
    intro j
    have h1 := lorentzQ_diag_le hr (fun a => x a j)
    rw [hcol j] at h1
    have hlam_sq : (hS_herm.eigenvalues j) ^ 2 ≤ 1 := by
      have := hlam_nn j; have := hlam_le1 j; nlinarith
    have hr1 : 0 ≤ 1 - 1 / (r : ℝ) := by
      have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hpos : (0 : ℝ) < (r : ℝ) := by linarith
      rw [sub_nonneg, div_le_one hpos]; exact this
    nlinarith
  have hoff_le_w : ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, ((M a * M b).trace).re ≤
      ∑ j : Fin d, w j := by
    rw [hoff_eq, hS_sq]
    have hsum_Ma : ∑ a : Fin r, ∑ j : Fin d, (x a j) ^ 2 ≤
        ∑ a : Fin r, ((M a * M a).trace).re :=
      Finset.sum_le_sum fun a _ => hMa_sq a
    have hrew : ∑ j : Fin d, w j =
        (∑ j : Fin d, (hS_herm.eigenvalues j) ^ 2) - ∑ a : Fin r, ∑ j : Fin d, (x a j) ^ 2 := by
      rw [Finset.sum_comm (f := fun a j => (x a j) ^ 2), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [w, lorentzQ, hcol j]
      have hsq : ∑ a : Fin r, x a j * x a j = ∑ a : Fin r, (x a j) ^ 2 :=
        Finset.sum_congr rfl fun a _ => (sq _).symm
      rw [hsq, sq]
    linarith
  -- Bound ∑ w_j ≤ √(1 - 1/r) * ∑ √(w_j) and (∑ √(w_j))^2 ≤ W.
  have h1mr_nn : 0 ≤ 1 - 1 / (r : ℝ) := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hpos : (0 : ℝ) < (r : ℝ) := by linarith
    rw [sub_nonneg, div_le_one hpos]; exact this
  have hw_sqrt : ∑ j : Fin d, w j ≤
      Real.sqrt (1 - 1 / (r : ℝ)) * ∑ j : Fin d, Real.sqrt (w j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 : Real.sqrt (w j) ≤ Real.sqrt (1 - 1 / (r : ℝ)) := Real.sqrt_le_sqrt (hw_le j)
    calc w j = Real.sqrt (w j) * Real.sqrt (w j) := (Real.mul_self_sqrt (hw_nn j)).symm
      _ ≤ Real.sqrt (1 - 1 / (r : ℝ)) * Real.sqrt (w j) :=
        mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  set W := ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, ((M a).trace).re * ((M b).trace).re with hW_def
  have hW_ge : (∑ j : Fin d, Real.sqrt (w j)) ^ 2 ≤ W := by
    have hW_Q : W = lorentzQ (fun a => ((M a).trace).re) (fun a => ((M a).trace).re) :=
      (lorentzQ_eq_offdiag _ _).symm
    rw [hW_Q]
    have hbilin : lorentzQ (fun a => ((M a).trace).re) (fun a => ((M a).trace).re) =
        ∑ j : Fin d, ∑ l : Fin d, lorentzQ (fun a => x a j) (fun a => x a l) := by
      simp_rw [lorentzQ_eq_offdiag, ← hrow]
      trans ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a,
          ∑ j : Fin d, ∑ l : Fin d, x a j * x b l
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
      · trans ∑ a : Fin r, ∑ j : Fin d, ∑ b ∈ Finset.univ.erase a, ∑ l : Fin d, x a j * x b l
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          trans ∑ a : Fin r, ∑ l : Fin d, ∑ b ∈ Finset.univ.erase a, x a j * x b l
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
          · exact Finset.sum_comm
    rw [hbilin, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← Real.sqrt_mul (hw_nn j)]
    exact lorentzian_reverse_cs hr (fun a => hx_nn a j) (fun a => hx_nn a l)
  have hW_nn : 0 ≤ W := le_trans (sq_nonneg _) hW_ge
  have hsqrt_W : ∑ j : Fin d, Real.sqrt (w j) ≤ Real.sqrt W := by
    rw [Real.le_sqrt (Finset.sum_nonneg fun j _ => Real.sqrt_nonneg _) hW_nn]
    exact hW_ge
  calc ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, ((M a * M b).trace).re
      ≤ ∑ j : Fin d, w j := hoff_le_w
    _ ≤ Real.sqrt (1 - 1 / (r : ℝ)) * ∑ j : Fin d, Real.sqrt (w j) := hw_sqrt
    _ ≤ Real.sqrt (1 - 1 / (r : ℝ)) * Real.sqrt W :=
      mul_le_mul_of_nonneg_left hsqrt_W (Real.sqrt_nonneg _)
    _ = Real.sqrt ((1 - 1 / (r : ℝ)) * W) := (Real.sqrt_mul h1mr_nn W).symm

/-- **Theorem 1.3(c) (Algebraic Four-Term Bound on `T(n, r)`).**
For all `k ≥ 2` and `t ≥ 0`,
`(k + t) √t - t^2 / 2 ≤ cOpt * k^(4/3) + k / 2 + (7 / 2^(8/3)) k^(2/3) + 1 / 2`. -/
theorem turan_algebraic_bound {k t : ℝ} (hk : 2 ≤ k) (ht : 0 ≤ t) :
    (k + t) * Real.sqrt t - t ^ 2 / 2 ≤
      cOpt * k ^ ((4 : ℝ) / 3) + k / 2 + 7 / (2 : ℝ) ^ ((8 : ℝ) / 3) * k ^ ((2 : ℝ) / 3) + 1 / 2 := by
  have hk_pos : 0 < k := by linarith
  set u0 := (k / 2) ^ ((1 : ℝ) / 3) with hu0_def
  have hu0_ge1 : 1 ≤ u0 := by
    have h1 : (1 : ℝ) ≤ k / 2 := by linarith
    have h2 := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [Real.one_rpow] at h2
  have hu0_pos : 0 < u0 := by linarith
  have hu0_3 : 2 * u0 ^ 3 = k := by
    rw [hu0_def, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ k / 2)]
    norm_num
    ring
  set u := Real.sqrt t with hu_def
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg t
  have hu2 : u ^ 2 = t := Real.sq_sqrt ht
  set v := u - 1 / 2 with hv_def
  have hshift : (k + t) * u - t ^ 2 / 2 =
      2 * u0 ^ 3 * v - v ^ 4 / 2 + u0 ^ 3 + 3 / 4 * v ^ 2 + 1 / 2 * v + 3 / 32 := by
    rw [← hu0_3, ← hu2, show u = v + 1 / 2 by rw [hv_def]; ring]
    ring
  have hquad : 3 / 4 * v ^ 2 + 1 / 2 * v + 3 / 32 ≤ v ^ 2 + 1 / 2 := by
    have hid : (v ^ 2 + 1 / 2) - (3 / 4 * v ^ 2 + 1 / 2 * v + 3 / 32) =
        (v - 1) ^ 2 / 4 + 5 / 32 := by ring
    exact sub_nonneg.mp (hid ▸ add_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (by norm_num))
  have hv2 : v ^ 2 ≤ 1 / (4 * u0 ^ 2) * v ^ 4 + u0 ^ 2 := by
    have hsq : 0 ≤ (v ^ 2 / (2 * u0) - u0) ^ 2 := sq_nonneg _
    have hid : 1 / (4 * u0 ^ 2) * v ^ 4 + u0 ^ 2 - v ^ 2 = (v ^ 2 / (2 * u0) - u0) ^ 2 := by
      field_simp; ring
    linarith
  set x := 1 / (2 * u0 ^ 2) with hx_def
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    rw [hx_def, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set c := 1 - x with hc_def
  have hc_pos : 0 < c := by linarith
  have hstep1 : (k + t) * u - t ^ 2 / 2 ≤
      (2 * u0 ^ 3 * v - c / 2 * v ^ 4) + u0 ^ 3 + u0 ^ 2 + 1 / 2 := by
    have hcx : c / 2 * v ^ 4 = v ^ 4 / 2 - 1 / (4 * u0 ^ 2) * v ^ 4 := by
      rw [hc_def, hx_def]; ring
    linarith [hshift, hquad, hv2, hcx]
  have hstep2 := am_gm_four_term_c hc_pos (le_of_lt hu0_pos) (v := v)
  have hc_inv : 3 / (2 * c ^ ((1 : ℝ) / 3)) ≤ 3 / 2 * (1 + x) := by
    have hneg := rpow_inv_neg_third_le hx0 hx1
    have hrew : 3 / (2 * c ^ ((1 : ℝ) / 3)) = 3 / 2 * (1 - x) ^ (-(1 : ℝ) / 3) := by
      rw [hc_def, show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (by linarith)]
      ring
    rw [hrew]
    linarith
  have hstep3 : 3 / (2 * c ^ ((1 : ℝ) / 3)) * u0 ^ 4 ≤ 3 / 2 * u0 ^ 4 + 3 / 4 * u0 ^ 2 := by
    have h1 : 3 / (2 * c ^ ((1 : ℝ) / 3)) * u0 ^ 4 ≤ 3 / 2 * (1 + x) * u0 ^ 4 :=
      mul_le_mul_of_nonneg_right hc_inv (by positivity)
    have h2 : 3 / 2 * (1 + x) * u0 ^ 4 = 3 / 2 * u0 ^ 4 + 3 / 4 * u0 ^ 2 := by
      rw [hx_def]; field_simp; ring
    linarith
  have hu0_4 : 3 / 2 * u0 ^ 4 = cOpt * k ^ ((4 : ℝ) / 3) := by
    unfold cOpt
    rw [hu0_def, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ k / 2)]
    norm_num
    rw [Real.div_rpow (le_of_lt hk_pos) (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (2 : ℝ) * (2 : ℝ) ^ ((4 : ℝ) / 3) = (2 : ℝ) ^ ((7 : ℝ) / 3) := by
      have : (7 : ℝ) / 3 = 1 + 4 / 3 := by norm_num
      rw [this, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    have h27ne : (2 : ℝ) ^ ((7 : ℝ) / 3) ≠ 0 := by positivity
    have h24ne : (2 : ℝ) ^ ((4 : ℝ) / 3) ≠ 0 := by positivity
    field_simp
    simp [← h2]
  have hu0_2 : 7 / 4 * u0 ^ 2 = 7 / (2 : ℝ) ^ ((8 : ℝ) / 3) * k ^ ((2 : ℝ) / 3) := by
    rw [hu0_def, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ k / 2)]
    norm_num
    rw [Real.div_rpow (le_of_lt hk_pos) (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (4 : ℝ) * (2 : ℝ) ^ ((2 : ℝ) / 3) = (2 : ℝ) ^ ((8 : ℝ) / 3) := by
      have : (8 : ℝ) / 3 = 2 + 2 / 3 := by norm_num
      rw [this, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have h28ne : (2 : ℝ) ^ ((8 : ℝ) / 3) ≠ 0 := by positivity
    have h22ne : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := by positivity
    field_simp
    simp [← h2]
  linarith

/-- **Lemma 5.2 (Hermitian `r`-Partite Positive Square-Energy Bound).**
Let `r ≥ 2`, `c : Fin n → Fin r`, and let `M ∈ M_n(ℂ)` be a Hermitian matrix whose
diagonal blocks vanish (`c u = c v → M u v = 0`). Then the positive-part squared
Frobenius energy `∑ i, (max (λ_i(M)) 0)^2` satisfies
`∑ i, (max (λ_i(M)) 0)^2 ≤ (1 - 1/r) * ∑ i, (λ_i(M))^2`. -/
theorem hermitian_r_partite_pinching {n r : ℕ} (hr : 2 ≤ r) (c : Fin n → Fin r)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (hPart : ∀ u v : Fin n, c u = c v → M u v = 0) :
    ∑ i : Fin n, (max (hM.eigenvalues i) 0) ^ 2 ≤
      (1 - 1 / (r : ℝ)) * ∑ i : Fin n, (hM.eigenvalues i) ^ 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  let U : Fin n → Fin n → ℂ := fun i u => (hM.eigenvectorBasis i : Fin n → ℂ) u
  let lp : Fin n → ℝ := fun i => max (hM.eigenvalues i) 0
  let ln : Fin n → ℝ := fun i => max (-hM.eigenvalues i) 0
  have hlp_nn : ∀ i, 0 ≤ lp i := fun i => le_max_right _ _
  have hln_nn : ∀ i, 0 ≤ ln i := fun i => le_max_right _ _
  have hlam_split : ∀ i, hM.eigenvalues i = lp i - ln i := fun i => by
    dsimp only [lp, ln]
    rcases le_total 0 (hM.eigenvalues i) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hlam_mul : ∀ i, lp i * ln i = 0 := fun i => by
    dsimp only [lp, ln]
    rcases le_total 0 (hM.eigenvalues i) with h | h
    · rw [max_eq_right (show -hM.eigenvalues i ≤ 0 by linarith), mul_zero]
    · rw [max_eq_right h, zero_mul]
  have hlam_sq : ∀ i, (hM.eigenvalues i) ^ 2 = (lp i) ^ 2 + (ln i) ^ 2 := fun i => by
    rw [hlam_split i]
    have h2 := hlam_mul i
    linarith [show (lp i - ln i) ^ 2 = (lp i) ^ 2 + (ln i) ^ 2 - 2 * (lp i * ln i) by ring]
  -- Construct M_+ and M_- via spectral expansion.
  let Mpos : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun u v => ∑ i : Fin n, ((lp i : ℝ) : ℂ) * (U i u * star (U i v))
  let Mneg : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun u v => ∑ i : Fin n, ((ln i : ℝ) : ℂ) * (U i u * star (U i v))
  have horth : ∀ i j : Fin n, ∑ u : Fin n, star (U i u) * U j u = if i = j then 1 else 0 := by
    intro i j
    have ho := hM.eigenvectorBasis.orthonormal
    rw [orthonormal_iff_ite] at ho
    simpa [U, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using ho i j
  have hcomp : ∀ u v : Fin n, ∑ i : Fin n, U i u * star (U i v) = if u = v then 1 else 0 := by
    let Qmat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun u i => U i u
    have hU : Qmatᴴ * Qmat = 1 := by
      ext i j
      simp only [Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply, Matrix.one_apply]
      simpa [eq_comm] using horth i j
    have hU' : Qmat * Qmatᴴ = 1 := Matrix.mul_eq_one_comm.mp hU
    intro u v
    have := congr_fun (congr_fun hU' u) v
    simpa [Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply, Matrix.one_apply] using this
  -- Spectral reconstruction M = Mpos - Mneg.
  have hM_eq : M = Mpos - Mneg := by
    let Qmat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun u i => U i u
    have hU : Qmatᴴ * Qmat = 1 := by
      ext i j
      simp only [Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply, Matrix.one_apply]
      simpa [eq_comm] using horth i j
    have hU' : Qmat * Qmatᴴ = 1 := Matrix.mul_eq_one_comm.mp hU
    have hMQ : M * Qmat = Matrix.of fun u i => ((hM.eigenvalues i : ℝ) : ℂ) * U i u := by
      ext u i
      simp only [Matrix.mul_apply, Qmat, Matrix.of_apply]
      have heig := congr_fun (hM.mulVec_eigenvectorBasis i) u
      simpa [Matrix.mulVec, dotProduct, U, Complex.real_smul] using heig
    have hM_rec : M = (M * Qmat) * Qmatᴴ := by
      rw [Matrix.mul_assoc, hU', Matrix.mul_one]
    ext u v
    have hent := congr_fun (congr_fun hM_rec u) v
    rw [hMQ] at hent
    simp only [Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply, Matrix.sub_apply,
      Mpos, Mneg] at hent ⊢
    rw [hent, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsp : ((hM.eigenvalues i : ℝ) : ℂ) = ((lp i : ℝ) : ℂ) - ((ln i : ℝ) : ℂ) := by
      exact_mod_cast hlam_split i
    rw [hsp]; ring
  -- Helper: Hermitian and Frobenius norm squared of a spectral matrix ∑ μ_i U_i U_i^*.
  have hspec_herm : ∀ (μ : Fin n → ℝ),
      (Matrix.of fun u v => ∑ i : Fin n, ((μ i : ℝ) : ℂ) * (U i u * star (U i v))).IsHermitian := by
    intro μ
    ext u v
    simp only [conjTranspose_apply, Matrix.of_apply, star_sum, star_mul', star_star, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_conj]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hspec_mul : ∀ (μ ν : Fin n → ℝ),
      (Matrix.of fun u v => ∑ i : Fin n, ((μ i : ℝ) : ℂ) * (U i u * star (U i v))) *
      (Matrix.of fun u v => ∑ i : Fin n, ((ν i : ℝ) : ℂ) * (U i u * star (U i v))) =
      Matrix.of fun u v => ∑ i : Fin n, (((μ i * ν i : ℝ) : ℂ)) * (U i u * star (U i v)) := by
    intro μ ν
    ext u v
    simp only [Matrix.mul_apply, Matrix.of_apply]
    trans ∑ i : Fin n, ∑ j : Fin n,
        (((μ i : ℝ) : ℂ) * ((ν j : ℝ) : ℂ) * (U i u * star (U j v))) *
        (∑ x : Fin n, star (U i x) * U j x)
    · simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun x _ => by ring
    · simp_rw [horth]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Complex.ofReal_mul]
  have hspec_tr : ∀ (μ : Fin n → ℝ),
      ((Matrix.of fun u v => ∑ i : Fin n, ((μ i : ℝ) : ℂ) * (U i u * star (U i v))).trace).re =
      ∑ i : Fin n, μ i := by
    intro μ
    have htr : (Matrix.of fun u v => ∑ i : Fin n, ((μ i : ℝ) : ℂ) * (U i u * star (U i v))).trace =
        ∑ i : Fin n, ((μ i : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.mul_sum]
      have h1 : ∑ u : Fin n, U i u * star (U i u) = 1 := by
        simpa [mul_comm] using horth i i
      rw [h1, mul_one]
    rw [htr, Complex.re_sum]; simp
  have hMpos_herm : Mpos.IsHermitian := hspec_herm lp
  have hMneg_herm : Mneg.IsHermitian := hspec_herm ln
  have hMpos_Mneg : Mpos * Mneg = 0 := by
    rw [hspec_mul]
    ext u v
    simp [hlam_mul]
  have hFrob_eq : ∀ {A : Matrix (Fin n) (Fin n) ℂ}, A.IsHermitian →
      ((A * A).trace).re = ∑ u : Fin n, ∑ v : Fin n, ‖A u v‖ ^ 2 := by
    intro A hA
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    have hconj : A v u = star (A u v) := by
      have := congr_fun (congr_fun hA v) u
      simpa [conjTranspose_apply] using this.symm
    rw [hconj, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hMpos_frob : ∑ u : Fin n, ∑ v : Fin n, ‖Mpos u v‖ ^ 2 = ∑ i : Fin n, (lp i) ^ 2 := by
    rw [← hFrob_eq hMpos_herm, hspec_mul, hspec_tr]
    exact Finset.sum_congr rfl fun i _ => (sq (lp i)).symm
  have hMneg_frob : ∑ u : Fin n, ∑ v : Fin n, ‖Mneg u v‖ ^ 2 = ∑ i : Fin n, (ln i) ^ 2 := by
    rw [← hFrob_eq hMneg_herm, hspec_mul, hspec_tr]
    exact Finset.sum_congr rfl fun i _ => (sq (ln i)).symm
  -- Block-diagonal pinching C and off-block parts X_off, Y_off.
  let C : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun u v => if c u = c v then Mpos u v else 0
  have hC_eq_neg : ∀ u v : Fin n, c u = c v → Mpos u v = Mneg u v := by
    intro u v hcv
    have h0 := hPart u v hcv
    rw [hM_eq, Matrix.sub_apply] at h0
    exact sub_eq_zero.mp h0
  -- Key pinching inequality: ‖M_+‖_F^2 ≤ r * ‖C‖_F^2.
  -- Prove directly via ∑_i lp_i * (U_i^* (r C - M_+) U_i) ≥ 0, or even simpler:
  -- For EVERY vector v : Fin n → ℂ, Re(v^* M_+ v) ≤ r * Re(v^* C v)!
  have hpinch_quad : ∀ v : Fin n → ℂ,
      (star v ⬝ᵥ Mpos.mulVec v).re ≤ (r : ℝ) * (star v ⬝ᵥ C.mulVec v).re := by
    intro v
    let z : Fin n → Fin r → ℂ := fun i a =>
      ∑ u ∈ Finset.univ.filter (fun u => c u = a), star (U i u) * v u
    have hMpos_v : (star v ⬝ᵥ Mpos.mulVec v).re =
        ∑ i : Fin n, lp i * ‖∑ a : Fin r, z i a‖ ^ 2 := by
      have h1 : star v ⬝ᵥ Mpos.mulVec v =
          ∑ i : Fin n, ((lp i : ℝ) : ℂ) * ((∑ u, star (U i u) * v u) * star (∑ u, star (U i u) * v u)) := by
        simp only [dotProduct, Matrix.mulVec, Mpos, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul,
          star_sum, star_mul', star_star, Pi.star_apply]
        trans ∑ u : Fin n, ∑ i : Fin n, ∑ x : Fin n,
            star (v u) * (((lp i : ℝ) : ℂ) * (U i u * star (U i x)) * v x)
        · refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => by ring
      rw [h1, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpart : ∑ u : Fin n, star (U i u) * v u = ∑ a : Fin r, z i a := by
        dsimp only [z]
        rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
      rw [hpart, Complex.star_def, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_eq_norm_sq]
      ring
    have hC_v : (star v ⬝ᵥ C.mulVec v).re =
        ∑ i : Fin n, lp i * ∑ a : Fin r, ‖z i a‖ ^ 2 := by
      have h1 : star v ⬝ᵥ C.mulVec v =
          ∑ i : Fin n, ((lp i : ℝ) : ℂ) * ∑ a : Fin r, (z i a * star (z i a)) := by
        have hfib : star v ⬝ᵥ C.mulVec v =
            ∑ a : Fin r, ∑ u ∈ Finset.univ.filter (fun u => c u = a),
              ∑ x ∈ Finset.univ.filter (fun x => c x = a),
                star (v u) * Mpos u x * v x := by
          simp only [dotProduct, Matrix.mulVec, C, Matrix.of_apply, Finset.mul_sum, Pi.star_apply]
          rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u hu => ?_
          have hcu : c u = a := (Finset.mem_filter.mp hu).2
          trans ∑ x : Fin n, if c u = c x then star (v u) * Mpos u x * v x else 0
          · refine Finset.sum_congr rfl fun x _ => ?_
            by_cases h : c u = c x <;> simp [h, mul_assoc]
          · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext x; simp [hcu, eq_comm]
        rw [hfib]
        simp only [Mpos, Matrix.of_apply, z, Finset.mul_sum, Finset.sum_mul, star_sum, star_mul',
          star_star]
        -- Swap ∑ a and ∑ i.
        trans ∑ a : Fin r, ∑ i : Fin n, ((lp i : ℝ) : ℂ) *
            ∑ u ∈ Finset.univ.filter (fun u => c u = a),
            ∑ x ∈ Finset.univ.filter (fun x => c x = a),
              (star (U i x) * v x) * (U i u * star (v u))
        · refine Finset.sum_congr rfl fun a _ => ?_
          trans ∑ u ∈ Finset.univ.filter (fun u => c u = a),
              ∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => c x = a),
                ((lp i : ℝ) : ℂ) * ((star (U i x) * v x) * (U i u * star (v u)))
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
      rw [h1, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_eq_norm_sq]
      ring
    rw [hMpos_v, hC_v, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_assoc, mul_comm (r : ℝ) (lp i), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hlp_nn i)
    -- Triangle inequality + Cauchy-Schwarz on Fin r: ‖∑_a z_{i,a}‖^2 ≤ (∑_a ‖z_{i,a}‖)^2 ≤ r ∑_a ‖z_{i,a}‖^2.
    have htri : ‖∑ a : Fin r, z i a‖ ≤ ∑ a : Fin r, ‖z i a‖ := norm_sum_le _ _
    have hsq : ‖∑ a : Fin r, z i a‖ ^ 2 ≤ (∑ a : Fin r, ‖z i a‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hcs := sq_sum_le_card_mul_sum_sq (Finset.univ : Finset (Fin r))
      (fun a => ‖z i a‖)
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    linarith
  -- Apply hpinch_quad to each eigenvector U_i weighted by lp_i!
  set Fpos : ℝ := ∑ u : Fin n, ∑ v : Fin n, ‖Mpos u v‖ ^ 2
  set Fneg : ℝ := ∑ u : Fin n, ∑ v : Fin n, ‖Mneg u v‖ ^ 2
  set FC : ℝ := ∑ u : Fin n, ∑ v : Fin n, if c u = c v then ‖Mpos u v‖ ^ 2 else 0
  set FX : ℝ := ∑ u : Fin n, ∑ v : Fin n, if c u = c v then 0 else ‖Mpos u v‖ ^ 2
  set FY : ℝ := ∑ u : Fin n, ∑ v : Fin n, if c u = c v then 0 else ‖Mneg u v‖ ^ 2
  have hFpos_split : Fpos = FC + FX := by
    simp only [Fpos, FC, FX, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : c u = c v <;> simp [h]
  have hFneg_split : Fneg = FC + FY := by
    simp only [Fneg, FC, FY, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : c u = c v
    · simp [h, hC_eq_neg u v h]
    · simp [h]
  have hFC_nn : 0 ≤ FC := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
    by_cases h : c u = c v <;> simp [h, sq_nonneg]
  have hFX_nn : 0 ≤ FX := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
    by_cases h : c u = c v <;> simp [h, sq_nonneg]
  have hFY_nn : 0 ≤ FY := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
    by_cases h : c u = c v <;> simp [h, sq_nonneg]
  -- Fpos ≤ r * FC!
  have hFpos_le_rFC : Fpos ≤ (r : ℝ) * FC := by
    have htr_MposC : ∀ (A : Matrix (Fin n) (Fin n) ℂ),
        ∑ i : Fin n, lp i * (star (U i) ⬝ᵥ A.mulVec (U i)).re = ((Mpos * A).trace).re := by
      intro A
      have h1 : (Mpos * A).trace = ∑ i : Fin n, ((lp i : ℝ) : ℂ) * (star (U i) ⬝ᵥ A.mulVec (U i)) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Mpos, Matrix.of_apply, dotProduct,
          Matrix.mulVec, Finset.sum_mul, Finset.mul_sum, Pi.star_apply]
        trans ∑ u : Fin n, ∑ i : Fin n, ∑ x : Fin n,
            ((lp i : ℝ) : ℂ) * (U i u * star (U i x)) * A x u
        · refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => by ring
      rw [h1, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hsum_le : ((Mpos * Mpos).trace).re ≤ (r : ℝ) * ((Mpos * C).trace).re := by
      rw [← htr_MposC Mpos, ← htr_MposC C, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc, mul_comm (r : ℝ) (lp i), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hpinch_quad (U i)) (hlp_nn i)
    have htr_C : ((Mpos * C).trace).re = FC := by
      have h1 : (Mpos * C).trace = ∑ u : Fin n, ∑ v : Fin n, Mpos u v * C v u := rfl
      rw [h1, Complex.re_sum]
      dsimp only [FC]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      change (Mpos u v * (if c v = c u then Mpos v u else 0)).re =
        if c u = c v then ‖Mpos u v‖ ^ 2 else 0
      by_cases h : c u = c v
      · rw [if_pos h.symm, if_pos h]
        have hconj : Mpos v u = star (Mpos u v) := by
          have := congr_fun (congr_fun hMpos_herm v) u
          simpa [conjTranspose_apply] using this.symm
        rw [hconj, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      · rw [if_neg (Ne.symm h), if_neg h, mul_zero, Complex.zero_re]
    rw [hFrob_eq hMpos_herm, htr_C] at hsum_le
    exact hsum_le
  -- Orthogonality: 0 = Re(tr(Mpos * Mneg)) = FC + ∑_{c u ≠ c v} Re(Mpos u v * Mneg v u).
  have htr_zero : FC = -∑ u : Fin n, ∑ v : Fin n,
      if c u = c v then 0 else (Mpos u v * Mneg v u).re := by
    have h0 : ((Mpos * Mneg).trace).re = 0 := by rw [hMpos_Mneg]; simp
    have hexp : ((Mpos * Mneg).trace).re =
        FC + ∑ u : Fin n, ∑ v : Fin n, if c u = c v then 0 else (Mpos u v * Mneg v u).re := by
      have h1 : (Mpos * Mneg).trace = ∑ u : Fin n, ∑ v : Fin n, Mpos u v * Mneg v u := rfl
      rw [h1, Complex.re_sum]
      dsimp only [FC]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Complex.re_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases h : c u = c v
      · rw [if_pos h, if_pos h, add_zero, ← hC_eq_neg v u h.symm]
        have hconj : Mpos v u = star (Mpos u v) := by
          have := congr_fun (congr_fun hMpos_herm v) u
          simpa [conjTranspose_apply] using this.symm
        rw [hconj, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      · rw [if_neg h, if_neg h, zero_add]
    linarith
  -- Cauchy-Schwarz: FC^2 ≤ FX * FY.
  have hFC_sq : FC ^ 2 ≤ FX * FY := by
    have habs : FC ≤ ∑ u : Fin n, ∑ v : Fin n,
        (if c u = c v then (0 : ℝ) else ‖Mpos u v‖) * (if c u = c v then (0 : ℝ) else ‖Mneg v u‖) := by
      rw [htr_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases h : c u = c v
      · simp [h]
      · simp only [h, ↓reduceIte]
        calc -(Mpos u v * Mneg v u).re
            ≤ ‖Mpos u v * Mneg v u‖ := neg_re_le_norm _
          _ = ‖Mpos u v‖ * ‖Mneg v u‖ := norm_mul _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n × Fin n)))
      (f := fun p : Fin n × Fin n => if c p.1 = c p.2 then (0 : ℝ) else ‖Mpos p.1 p.2‖)
      (g := fun p : Fin n × Fin n => if c p.1 = c p.2 then (0 : ℝ) else ‖Mneg p.2 p.1‖)
    have h1 : ∑ p : Fin n × Fin n,
        (if c p.1 = c p.2 then (0 : ℝ) else ‖Mpos p.1 p.2‖) *
        (if c p.1 = c p.2 then (0 : ℝ) else ‖Mneg p.2 p.1‖) =
        ∑ u : Fin n, ∑ v : Fin n,
          (if c u = c v then (0 : ℝ) else ‖Mpos u v‖) *
          (if c u = c v then (0 : ℝ) else ‖Mneg v u‖) := Fintype.sum_prod_type _
    have h2 : ∑ p : Fin n × Fin n,
        (if c p.1 = c p.2 then (0 : ℝ) else ‖Mpos p.1 p.2‖) ^ 2 = FX := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h : c u = c v <;> simp [h]
    have h3 : ∑ p : Fin n × Fin n,
        (if c p.1 = c p.2 then (0 : ℝ) else ‖Mneg p.2 p.1‖) ^ 2 = FY := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hconj : Mneg v u = star (Mneg u v) := by
        have := congr_fun (congr_fun hMneg_herm v) u
        simpa [conjTranspose_apply] using this.symm
      rw [hconj, norm_star]
      by_cases h : c u = c v <;> simp [h]
    rw [h1, h2, h3] at hcs
    have hsq_le : FC ^ 2 ≤
        (∑ u : Fin n, ∑ v : Fin n,
          (if c u = c v then (0 : ℝ) else ‖Mpos u v‖) *
          (if c u = c v then (0 : ℝ) else ‖Mneg v u‖)) ^ 2 :=
      pow_le_pow_left₀ hFC_nn habs 2
    linarith
  -- Deduce Fpos ≤ (r - 1) * Fneg, hence Fpos ≤ (1 - 1/r) * (Fpos + Fneg).
  have hFpos_le_Fneg : Fpos ≤ ((r : ℝ) - 1) * Fneg := by
    by_cases hFC0 : FC = 0
    · have hFp0 : Fpos ≤ 0 := by rw [hFC0, mul_zero] at hFpos_le_rFC; exact hFpos_le_rFC
      have hFn0 : 0 ≤ Fneg := by linarith [hFneg_split, hFC_nn, hFY_nn]
      nlinarith
    · have hFC_pos : 0 < FC := lt_of_le_of_ne hFC_nn (Ne.symm hFC0)
      have hFX_le : FX ≤ ((r : ℝ) - 1) * FC := by linarith
      have hFC_le_FY : FC ≤ ((r : ℝ) - 1) * FY := by
        have h1 : FC * FC ≤ ((r : ℝ) - 1) * FC * FY := by nlinarith
        nlinarith
      nlinarith
  have hsum_all : ∑ i : Fin n, (hM.eigenvalues i) ^ 2 = Fpos + Fneg := by
    rw [hMpos_frob, hMneg_frob, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hlam_sq i
  rw [hsum_all, ← hMpos_frob]
  have hdiv : (1 - 1 / (r : ℝ)) * (Fpos + Fneg) = (((r : ℝ) - 1) * (Fpos + Fneg)) / (r : ℝ) := by
    field_simp
  rw [hdiv, le_div_iff₀ hr_pos]
  linarith

private lemma r_colorable_HH_off {n r : ℕ} (hr1 : 1 ≤ r) (Φ : MagneticGraph n)
    (c : Fin n → Fin r) (hColor : ∀ u v : Fin n, c u = c v → Φ.w u v = 0)
    (Q : OrthoProj n) (H : Finset (Fin n)) :
    let Ha : Fin r → Finset (Fin n) := fun a => H.filter (fun u => c u = a)
    let sa : Fin r → ℝ := fun a => ∑ u ∈ Ha a, Q.q u
    let W : ℝ := lorentzQ sa sa
    (1 / 2 : ℝ) * ∑ u ∈ H, ∑ v ∈ H, Φ.w u v * (2 * ‖Q.P u v‖) ≤
      (1 - 1 / (r : ℝ)) ^ ((3 : ℝ) / 4) * (H.card : ℝ) * W ^ ((1 : ℝ) / 4) := by
  intro Ha sa W
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr1)
  have h1mr_nn : 0 ≤ 1 - 1 / (r : ℝ) := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    rw [sub_nonneg, div_le_one hr_pos]; exact this
  have hW_nn : 0 ≤ W := lorentzQ_nonneg
    (fun a => Finset.sum_nonneg fun u _ => Q.q_nonneg u)
    (fun a => Finset.sum_nonneg fun u _ => Q.q_nonneg u)
  let ha : Fin r → ℝ := fun a => ((Ha a).card : ℝ)
  have hH_card_sum : (H.card : ℝ) = ∑ a : Fin r, ha a := by
    have hnat : H.card = ∑ a : Fin r, (Ha a).card := by
      simpa [Ha] using
        (Finset.card_eq_sum_card_fiberwise (f := c) (s := H) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _))
    dsimp only [ha]
    exact_mod_cast hnat
  let Qcomp : Matrix (Fin n) (Fin n) ℂ := 1 - Q.P
  have hQc_herm : Qcomp.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Q.herm]
  have hQc_idem : Qcomp * Qcomp = Qcomp := by
    dsimp only [Qcomp]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Q.idem]; abel
  let Ea : Fin r → Matrix (Fin n) (Fin n) ℂ := fun a =>
    Matrix.diagonal fun u => if u ∈ Ha a then 1 else 0
  let Ma : Fin r → Matrix (Fin n) (Fin n) ℂ := fun a => Qcomp * Ea a * Qcomp
  have hMa_pos : ∀ a : Fin r, (Ma a).PosSemidef := by
    intro a
    refine ⟨?_, ?_⟩
    · have hEa_h : (Ea a)ᴴ = Ea a := by
        ext u v; by_cases h : u = v <;> simp [Ea, conjTranspose_apply, h, Ne.symm]
      dsimp only [Ma]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQc_herm,
        hEa_h, Matrix.mul_assoc]
    · intro x
      set y := Qcomp.mulVec x
      have hquad : star x ⬝ᵥ (Ma a).mulVec x =
          ∑ u ∈ Ha a, (y u * star (y u)) := by
        have hstar : star y = (star x) ᵥ* Qcomp := by
          ext u
          simp only [y, Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul']
          refine Finset.sum_congr rfl fun v _ => ?_
          have hconj : star (Qcomp u v) = Qcomp v u := by
            have := congr_fun (congr_fun hQc_herm v) u
            simpa [conjTranspose_apply] using this
          rw [hconj, mul_comm]
        have h1 : star x ⬝ᵥ (Ma a).mulVec x = star y ⬝ᵥ (Ea a).mulVec y := by
          dsimp only [Ma]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hstar]
        rw [h1, dotProduct]
        simp only [Ea, Matrix.mulVec_diagonal, Pi.star_apply]
        trans ∑ u : Fin n, if u ∈ Ha a then y u * star (y u) else 0
        · refine Finset.sum_congr rfl fun u _ => ?_
          by_cases h : u ∈ Ha a <;> simp [h, mul_comm]
        · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext u; simp
      rw [hquad, RCLike.nonneg_iff]
      simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.re_sum, Complex.im_sum]
      have hre : 0 ≤ ∑ u ∈ Ha a, (y u * star (y u)).re :=
        Finset.sum_nonneg fun u _ => by rw [Complex.star_def, Complex.mul_conj]; simp [Complex.normSq_nonneg]
      have him : ∑ u ∈ Ha a, (y u * star (y u)).im = 0 :=
        Finset.sum_eq_zero fun u _ => by rw [Complex.star_def, Complex.mul_conj]; simp
      exact ⟨hre, him⟩
  have hMa_sum : ((1 : Matrix (Fin n) (Fin n) ℂ) - ∑ a : Fin r, Ma a).PosSemidef := by
    let EH : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun u => if u ∈ H then 1 else 0
    have hEa_sum : ∑ a : Fin r, Ea a = EH := by
      ext u v
      simp only [Matrix.sum_apply, Ea, EH, Matrix.diagonal_apply]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte]
        by_cases hu : u ∈ H
        · simp only [hu, ↓reduceIte]
          have huniq : ∀ a : Fin r, (if u ∈ Ha a then (1 : ℂ) else 0) = if a = c u then 1 else 0 := by
            intro a; by_cases hca : a = c u <;> simp [Ha, hu, hca, eq_comm]
          simp_rw [huniq]
          simp
        · simp [Ha, hu]
      · simp [huv]
    have hS_eq : ∑ a : Fin r, Ma a = Qcomp * EH * Qcomp := by
      simp only [Ma, ← Finset.sum_mul, ← Finset.mul_sum, hEa_sum]
    have hdiff : (1 : Matrix (Fin n) (Fin n) ℂ) - ∑ a : Fin r, Ma a =
        Q.P + Qcomp * (1 - EH) * Qcomp := by
      have h1 : Qcomp * (1 - EH) * Qcomp = Qcomp - Qcomp * EH * Qcomp := by
        rw [Matrix.mul_sub Qcomp, Matrix.mul_one, Matrix.sub_mul Qcomp, hQc_idem]
      rw [hS_eq, h1]
      dsimp only [Qcomp]
      abel
    rw [hdiff]
    refine ⟨?_, ?_⟩
    · have hEH_h : (1 - EH)ᴴ = 1 - EH := by
        ext u v; by_cases h : u = v <;> simp [EH, conjTranspose_apply, h, Ne.symm]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Q.herm, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hQc_herm, hEH_h, Matrix.mul_assoc]
    · intro x
      set y := Qcomp.mulVec x
      set z := Q.P.mulVec x
      have hquad : star x ⬝ᵥ (Q.P + Qcomp * (1 - EH) * Qcomp).mulVec x =
          (∑ u : Fin n, z u * star (z u)) +
          ∑ u ∈ Finset.univ.filter (fun u => u ∉ H), y u * star (y u) := by
        rw [Matrix.add_mulVec, dotProduct_add]
        congr 1
        · have hstar_z : star z = (star x) ᵥ* Q.P := by
            ext u
            simp only [z, Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul']
            refine Finset.sum_congr rfl fun v _ => ?_
            have hconj : star (Q.P u v) = Q.P v u := by
              have := congr_fun (congr_fun Q.herm v) u
              simpa [conjTranspose_apply] using this
            rw [hconj, mul_comm]
          have h1 : star x ⬝ᵥ Q.P.mulVec x = star z ⬝ᵥ z := by
            rw [← Q.idem, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hstar_z]
          rw [h1, dotProduct]
          exact Finset.sum_congr rfl fun u _ => by simp only [Pi.star_apply]; ring
        · have hstar_y : star y = (star x) ᵥ* Qcomp := by
            ext u
            simp only [y, Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul']
            refine Finset.sum_congr rfl fun v _ => ?_
            have hconj : star (Qcomp u v) = Qcomp v u := by
              have := congr_fun (congr_fun hQc_herm v) u
              simpa [conjTranspose_apply] using this
            rw [hconj, mul_comm]
          have h1 : star x ⬝ᵥ (Qcomp * (1 - EH) * Qcomp).mulVec x =
              star y ⬝ᵥ ((1 - EH).mulVec y) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hstar_y]
          rw [h1, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct]
          simp only [EH, Matrix.mulVec_diagonal, Pi.sub_apply, Pi.star_apply]
          trans ∑ u : Fin n, if u ∉ H then y u * star (y u) else 0
          · refine Finset.sum_congr rfl fun u _ => ?_
            by_cases h : u ∈ H <;> simp [h, mul_comm]
          · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      rw [hquad, RCLike.nonneg_iff]
      simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.add_re, Complex.add_im,
        Complex.re_sum, Complex.im_sum]
      have hre1 : 0 ≤ ∑ u : Fin n, (z u * star (z u)).re :=
        Finset.sum_nonneg fun u _ => by rw [Complex.star_def, Complex.mul_conj]; simp [Complex.normSq_nonneg]
      have hre2 : 0 ≤ ∑ u ∈ Finset.univ.filter (fun u => u ∉ H), (y u * star (y u)).re :=
        Finset.sum_nonneg fun u _ => by rw [Complex.star_def, Complex.mul_conj]; simp [Complex.normSq_nonneg]
      have him1 : ∑ u : Fin n, (z u * star (z u)).im = 0 :=
        Finset.sum_eq_zero fun u _ => by rw [Complex.star_def, Complex.mul_conj]; simp
      have him2 : ∑ u ∈ Finset.univ.filter (fun u => u ∉ H), (y u * star (y u)).im = 0 :=
        Finset.sum_eq_zero fun u _ => by rw [Complex.star_def, Complex.mul_conj]; simp
      exact ⟨add_nonneg hre1 hre2, by rw [him1, him2, add_zero]⟩
  have hMa_tr : ∀ a : Fin r, ((Ma a).trace).re = sa a := by
    intro a
    have h1 : (Ma a).trace = (Ea a * Qcomp).trace := by
      dsimp only [Ma]
      rw [Matrix.trace_mul_cycle, hQc_idem, Matrix.trace_mul_comm]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Ea, Matrix.diagonal_mul, sa]
    trans ∑ u : Fin n, if u ∈ Ha a then Q.q u else 0
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : u ∈ Ha a
      · simp [h, Qcomp, OrthoProj.q, OrthoProj.p]
      · simp [h]
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u; simp
  have hMaMb_tr : ∀ a : Fin r, ∀ b ∈ Finset.univ.erase a,
      ((Ma a * Ma b).trace).re = ∑ u ∈ Ha a, ∑ v ∈ Ha b, ‖Q.P u v‖ ^ 2 := by
    intro a b hb
    have hab : b ≠ a := (Finset.mem_erase.mp hb).1
    have h1 : (Ma a * Ma b).trace = (Ea a * Qcomp * Ea b * Qcomp).trace := by
      dsimp only [Ma]
      calc (Qcomp * Ea a * Qcomp * (Qcomp * Ea b * Qcomp)).trace
          = (Qcomp * Ea a * (Qcomp * Qcomp) * Ea b * Qcomp).trace := by simp only [Matrix.mul_assoc]
        _ = (Qcomp * (Ea a * Qcomp * Ea b) * Qcomp).trace := by rw [hQc_idem]; simp only [Matrix.mul_assoc]
        _ = (Qcomp * Qcomp * (Ea a * Qcomp * Ea b)).trace := by rw [Matrix.trace_mul_cycle]
        _ = (Qcomp * (Ea a * Qcomp * Ea b)).trace := by rw [hQc_idem]
        _ = (Ea a * Qcomp * Ea b * Qcomp).trace := by rw [Matrix.trace_mul_comm]
    have hM1 : Ea a * Qcomp * Ea b =
        Matrix.of fun u v => (if u ∈ Ha a then (1 : ℂ) else 0) * Qcomp u v *
          (if v ∈ Ha b then 1 else 0) := by
      ext u v; simp only [Ea, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
    rw [h1, hM1]
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum, Matrix.mul_apply, Matrix.of_apply]
    trans ∑ u : Fin n, if u ∈ Ha a then ∑ v : Fin n, if v ∈ Ha b then ‖Q.P u v‖ ^ 2 else 0 else 0
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u ∈ Ha a
      · simp only [hu, ↓reduceIte, one_mul]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : v ∈ Ha b
        · simp only [hv, ↓reduceIte, mul_one]
          have huv : u ≠ v := by
            intro h; subst h
            have h1 := (Finset.mem_filter.mp hu).2
            have h2 := (Finset.mem_filter.mp hv).2
            exact hab (h2.symm.trans h1)
          have hQc_uv : Qcomp u v = -Q.P u v := by simp [Qcomp, huv]
          have hQc_vu : Qcomp v u = -Q.P v u := by simp [Qcomp, Ne.symm huv]
          rw [hQc_uv, hQc_vu, neg_mul_neg, Q.conj_entry u v, Complex.star_def, Complex.mul_conj,
            Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        · simp [hv]
      · simp [hu]
    · simp_rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr (by ext u; simp) fun u _ =>
        Finset.sum_congr (by ext v; simp) fun v _ => rfl
  have hlor := lorentzian_offdiag_trace hr1 Ma hMa_pos hMa_sum
  simp_rw [hMa_tr] at hlor
  have hlor' : ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a,
        ∑ u ∈ Ha a, ∑ v ∈ Ha b, ‖Q.P u v‖ ^ 2 ≤
      Real.sqrt ((1 - 1 / (r : ℝ)) * W) := by
    have hlhs : ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a,
          ∑ u ∈ Ha a, ∑ v ∈ Ha b, ‖Q.P u v‖ ^ 2 =
        ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, ((Ma a * Ma b).trace).re :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => (hMaMb_tr a b hb).symm
    rw [hlhs, show W = lorentzQ sa sa from rfl, lorentzQ_eq_offdiag]
    exact hlor
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := H ×ˢ H)
    (f := fun p : Fin n × Fin n => Real.sqrt (Φ.w p.1 p.2))
    (g := fun p : Fin n × Fin n => Real.sqrt (Φ.w p.1 p.2) * ‖Q.P p.1 p.2‖)
  have hlhs_cs : ∑ p ∈ H ×ˢ H,
      Real.sqrt (Φ.w p.1 p.2) * (Real.sqrt (Φ.w p.1 p.2) * ‖Q.P p.1 p.2‖) =
      ∑ u ∈ H, ∑ v ∈ H, Φ.w u v * ‖Q.P u v‖ := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [← mul_assoc, Real.mul_self_sqrt (Φ.w_nonneg u v)]
  have hwt_cs : ∑ p ∈ H ×ˢ H, Real.sqrt (Φ.w p.1 p.2) ^ 2 ≤
      (1 - 1 / (r : ℝ)) * (H.card : ℝ) ^ 2 := by
    rw [Finset.sum_product]
    have hsq : ∑ u ∈ H, ∑ v ∈ H, Real.sqrt (Φ.w u v) ^ 2 = ∑ u ∈ H, ∑ v ∈ H, Φ.w u v :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Real.sq_sqrt (Φ.w_nonneg u v)
    rw [hsq]
    have hle_Q : ∑ u ∈ H, ∑ v ∈ H, Φ.w u v ≤ lorentzQ ha ha := by
      rw [lorentzQ_eq_offdiag]
      rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ) (s := H) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_le_sum fun a _ => ?_
      have h1 : ∑ u ∈ Ha a, ∑ v ∈ H, Φ.w u v =
          ∑ b : Fin r, ∑ u ∈ Ha a, ∑ v ∈ Ha b, Φ.w u v := by
        trans ∑ u ∈ Ha a, ∑ b : Fin r, ∑ v ∈ Ha b, Φ.w u v
        · refine Finset.sum_congr rfl fun u _ =>
            (Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ) (s := H)
              (f := fun v => Φ.w u v) (fun _ _ => Finset.mem_univ _)).symm
        · rw [Finset.sum_comm]
      rw [h1]
      have hdiag := Finset.add_sum_erase Finset.univ
        (fun b => ∑ u ∈ Ha a, ∑ v ∈ Ha b, Φ.w u v) (Finset.mem_univ a)
      dsimp only at hdiag
      rw [← hdiag]
      have hzero : ∑ u ∈ Ha a, ∑ v ∈ Ha a, Φ.w u v = 0 :=
        Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv =>
          hColor u v ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
      rw [hzero, zero_add]
      refine Finset.sum_le_sum fun b _ => ?_
      calc ∑ u ∈ Ha a, ∑ v ∈ Ha b, Φ.w u v
          ≤ ∑ _u ∈ Ha a, ∑ _v ∈ Ha b, (1 : ℝ) :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => Φ.w_le_one u v
        _ = ha a * ha b := by simp [ha]
    have hQ_le := lorentzQ_diag_le hr1 ha
    rw [← hH_card_sum] at hQ_le
    linarith
  have hnorm_cs : ∑ p ∈ H ×ˢ H, (Real.sqrt (Φ.w p.1 p.2) * ‖Q.P p.1 p.2‖) ^ 2 ≤
      Real.sqrt ((1 - 1 / (r : ℝ)) * W) := by
    rw [Finset.sum_product]
    have hsq : ∑ u ∈ H, ∑ v ∈ H, (Real.sqrt (Φ.w u v) * ‖Q.P u v‖) ^ 2 =
        ∑ u ∈ H, ∑ v ∈ H, Φ.w u v * ‖Q.P u v‖ ^ 2 :=
      Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
        rw [mul_pow, Real.sq_sqrt (Φ.w_nonneg u v)]
    rw [hsq]
    have hle_off : ∑ u ∈ H, ∑ v ∈ H, Φ.w u v * ‖Q.P u v‖ ^ 2 ≤
        ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, ∑ u ∈ Ha a, ∑ v ∈ Ha b, ‖Q.P u v‖ ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ) (s := H) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_le_sum fun a _ => ?_
      have h1 : ∑ u ∈ Ha a, ∑ v ∈ H, Φ.w u v * ‖Q.P u v‖ ^ 2 =
          ∑ b : Fin r, ∑ u ∈ Ha a, ∑ v ∈ Ha b, Φ.w u v * ‖Q.P u v‖ ^ 2 := by
        trans ∑ u ∈ Ha a, ∑ b : Fin r, ∑ v ∈ Ha b, Φ.w u v * ‖Q.P u v‖ ^ 2
        · refine Finset.sum_congr rfl fun u _ =>
            (Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ) (s := H)
              (f := fun v => Φ.w u v * ‖Q.P u v‖ ^ 2) (fun _ _ => Finset.mem_univ _)).symm
        · rw [Finset.sum_comm]
      rw [h1]
      have hdiag := Finset.add_sum_erase Finset.univ
        (fun b => ∑ u ∈ Ha a, ∑ v ∈ Ha b, Φ.w u v * ‖Q.P u v‖ ^ 2) (Finset.mem_univ a)
      dsimp only at hdiag
      rw [← hdiag]
      have hzero : ∑ u ∈ Ha a, ∑ v ∈ Ha a, Φ.w u v * ‖Q.P u v‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
          rw [hColor u v ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm), zero_mul]
      rw [hzero, zero_add]
      refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      calc Φ.w u v * ‖Q.P u v‖ ^ 2 ≤ 1 * ‖Q.P u v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (Φ.w_le_one u v) (sq_nonneg _)
        _ = ‖Q.P u v‖ ^ 2 := one_mul _
    linarith
  rw [hlhs_cs] at hcs
  have hprod_le : (∑ u ∈ H, ∑ v ∈ H, Φ.w u v * ‖Q.P u v‖) ^ 2 ≤
      ((1 - 1 / (r : ℝ)) * (H.card : ℝ) ^ 2) * Real.sqrt ((1 - 1 / (r : ℝ)) * W) := by
    have hnn1 : 0 ≤ ∑ p ∈ H ×ˢ H, Real.sqrt (Φ.w p.1 p.2) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn2 : 0 ≤ ∑ p ∈ H ×ˢ H, (Real.sqrt (Φ.w p.1 p.2) * ‖Q.P p.1 p.2‖) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ u ∈ H, ∑ v ∈ H, Φ.w u v * ‖Q.P u v‖) ^ 2
        ≤ (∑ p ∈ H ×ˢ H, Real.sqrt (Φ.w p.1 p.2) ^ 2) *
          (∑ p ∈ H ×ˢ H, (Real.sqrt (Φ.w p.1 p.2) * ‖Q.P p.1 p.2‖) ^ 2) := hcs
      _ ≤ ((1 - 1 / (r : ℝ)) * (H.card : ℝ) ^ 2) *
          (∑ p ∈ H ×ˢ H, (Real.sqrt (Φ.w p.1 p.2) * ‖Q.P p.1 p.2‖) ^ 2) :=
          mul_le_mul_of_nonneg_right hwt_cs hnn2
      _ ≤ ((1 - 1 / (r : ℝ)) * (H.card : ℝ) ^ 2) * Real.sqrt ((1 - 1 / (r : ℝ)) * W) :=
          mul_le_mul_of_nonneg_left hnorm_cs (by positivity)
  have hrhs_sq : ((1 - 1 / (r : ℝ)) ^ ((3 : ℝ) / 4) * (H.card : ℝ) * W ^ ((1 : ℝ) / 4)) ^ 2 =
      ((1 - 1 / (r : ℝ)) * (H.card : ℝ) ^ 2) * Real.sqrt ((1 - 1 / (r : ℝ)) * W) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow h1mr_nn hW_nn, mul_pow, mul_pow]
    have h1 : ((1 - 1 / (r : ℝ)) ^ ((3 : ℝ) / 4)) ^ (2 : ℕ) =
        (1 - 1 / (r : ℝ)) * (1 - 1 / (r : ℝ)) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1mr_nn]
      have he : (3 : ℝ) / 4 * (2 : ℕ) = 1 + 1 / 2 := by norm_num
      rw [he]
      rcases eq_or_lt_of_le h1mr_nn with h0 | hpos
      · rw [← h0]; norm_num
      · rw [Real.rpow_add hpos, Real.rpow_one]
    have h2 : (W ^ ((1 : ℝ) / 4)) ^ (2 : ℕ) = W ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hW_nn]; norm_num
    rw [h1, h2]; ring
  have hrhs_nn : 0 ≤ (1 - 1 / (r : ℝ)) ^ ((3 : ℝ) / 4) * (H.card : ℝ) * W ^ ((1 : ℝ) / 4) := by
    positivity
  have hcancel : (1 / 2 : ℝ) * ∑ u ∈ H, ∑ v ∈ H, Φ.w u v * (2 * ‖Q.P u v‖) =
      ∑ u ∈ H, ∑ v ∈ H, Φ.w u v * ‖Q.P u v‖ := by
    have : ∀ u v : Fin n, Φ.w u v * (2 * ‖Q.P u v‖) = 2 * (Φ.w u v * ‖Q.P u v‖) := fun u v => by ring
    simp_rw [this, ← Finset.mul_sum]; ring
  rw [hcancel]
  exact le_of_sq_le_sq_of_nonneg (hrhs_sq ▸ hprod_le) hrhs_nn

private lemma r_colorable_rem_off {n : ℕ} (Φ : MagneticGraph n) (Q : OrthoProj n)
    {k τ : ℝ} (htr : Q.trRe = k) (hτ_pos : 0 < τ) :
    let H : Finset (Fin n) := Finset.univ.filter (fun u => Q.q u < τ)
    let L : Finset (Fin n) := Finset.univ.filter (fun u => τ ≤ Q.q u)
    (1 / 2 : ℝ) * (∑ u ∈ H, ∑ v ∈ L, Φ.w u v * (2 * ‖Q.P u v‖ - Q.q u * Q.q v) +
                   ∑ u ∈ L, ∑ v ∈ H, Φ.w u v * (2 * ‖Q.P u v‖ - Q.q u * Q.q v) +
                   ∑ u ∈ L, ∑ v ∈ L, Φ.w u v * (2 * ‖Q.P u v‖ - Q.q u * Q.q v)) ≤
      k / τ := by
  intro H L
  have hHL_pw : ∀ u ∈ H, ∀ v ∈ L,
      Φ.w u v * (2 * ‖Q.P u v‖ - Q.q u * Q.q v) ≤ ‖Q.P u v‖ ^ 2 * (Q.q u)⁻¹ / τ := by
    intro u hu v hv
    have hqv : τ ≤ Q.q v := (Finset.mem_filter.mp hv).2
    have hqu : Q.q u < τ := (Finset.mem_filter.mp hu).2
    have huv : v ≠ u := by intro h; subst h; linarith
    have hqv_pos : 0 < Q.q v := lt_of_lt_of_le hτ_pos hqv
    have hterm : 2 * ‖Q.P u v‖ - Q.q u * Q.q v ≤ ‖Q.P u v‖ ^ 2 * (Q.q u)⁻¹ / τ := by
      by_cases hqu0 : Q.q u = 0
      · have hp0 : ‖Q.P u v‖ = 0 := Q.offdiag_eq_zero_of_either_q_zero huv (Or.inl hqu0)
        simp [hqu0, hp0]
      · have hqu_pos : 0 < Q.q u := lt_of_le_of_ne (Q.q_nonneg u) (Ne.symm hqu0)
        have h1 : 2 * ‖Q.P u v‖ - Q.q u * Q.q v ≤ ‖Q.P u v‖ ^ 2 / (Q.q u * Q.q v) := by
          have hqq_pos : 0 < Q.q u * Q.q v := mul_pos hqu_pos hqv_pos
          have hsq2 : 0 ≤ (‖Q.P u v‖ - Q.q u * Q.q v) ^ 2 / (Q.q u * Q.q v) :=
            div_nonneg (sq_nonneg _) (le_of_lt hqq_pos)
          have hid : ‖Q.P u v‖ ^ 2 / (Q.q u * Q.q v) - (2 * ‖Q.P u v‖ - Q.q u * Q.q v) =
              (‖Q.P u v‖ - Q.q u * Q.q v) ^ 2 / (Q.q u * Q.q v) := by
            field_simp; ring
          linarith
        have h2 : ‖Q.P u v‖ ^ 2 / (Q.q u * Q.q v) ≤ ‖Q.P u v‖ ^ 2 * (Q.q u)⁻¹ / τ := by
          have hrew : ‖Q.P u v‖ ^ 2 * (Q.q u)⁻¹ / τ = ‖Q.P u v‖ ^ 2 / (Q.q u * τ) := by
            field_simp
          rw [hrew]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hqu_pos hτ_pos)
            (mul_le_mul_of_nonneg_left hqv (le_of_lt hqu_pos))
        linarith
    have hrhs_nn : 0 ≤ ‖Q.P u v‖ ^ 2 * (Q.q u)⁻¹ / τ :=
      div_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (Q.q_nonneg u))) (le_of_lt hτ_pos)
    calc Φ.w u v * (2 * ‖Q.P u v‖ - Q.q u * Q.q v)
        ≤ Φ.w u v * (‖Q.P u v‖ ^ 2 * (Q.q u)⁻¹ / τ) :=
          mul_le_mul_of_nonneg_left hterm (Φ.w_nonneg u v)
      _ ≤ 1 * (‖Q.P u v‖ ^ 2 * (Q.q u)⁻¹ / τ) :=
          mul_le_mul_of_nonneg_right (Φ.w_le_one u v) hrhs_nn
      _ = _ := one_mul _
  have hLH_pw : ∀ u ∈ L, ∀ v ∈ H,
      Φ.w u v * (2 * ‖Q.P u v‖ - Q.q u * Q.q v) ≤ ‖Q.P v u‖ ^ 2 * (Q.q v)⁻¹ / τ := by
    intro u hu v hv
    rw [Φ.w_symm u v, Q.norm_symm v u, mul_comm (Q.q u) (Q.q v)]
    exact hHL_pw v hv u hu
  have hLL_pw : ∀ u ∈ L, ∀ v ∈ L,
      Φ.w u v * (2 * ‖Q.P u v‖ - Q.q u * Q.q v) ≤
      if u = v then 0 else ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹) / (2 * τ) := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv; simp [Φ.w_diag]
    · simp only [huv, ↓reduceIte]
      have hqu : τ ≤ Q.q u := (Finset.mem_filter.mp hu).2
      have hqv : τ ≤ Q.q v := (Finset.mem_filter.mp hv).2
      have hqu_pos : 0 < Q.q u := lt_of_lt_of_le hτ_pos hqu
      have hqv_pos : 0 < Q.q v := lt_of_lt_of_le hτ_pos hqv
      have h1 : 2 * ‖Q.P u v‖ - Q.q u * Q.q v ≤ ‖Q.P u v‖ ^ 2 / (Q.q u * Q.q v) := by
        have hsq : 0 ≤ (‖Q.P u v‖ - Q.q u * Q.q v) ^ 2 / (Q.q u * Q.q v) :=
          div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hqu_pos hqv_pos))
        have hid : ‖Q.P u v‖ ^ 2 / (Q.q u * Q.q v) - (2 * ‖Q.P u v‖ - Q.q u * Q.q v) =
            (‖Q.P u v‖ - Q.q u * Q.q v) ^ 2 / (Q.q u * Q.q v) := by field_simp; ring
        linarith
      have h2 : ‖Q.P u v‖ ^ 2 / (Q.q u * Q.q v) ≤
          ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹) / (2 * τ) := by
        have hid : ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹) / (2 * τ) =
            ‖Q.P u v‖ ^ 2 * (Q.q u + Q.q v) / (2 * τ * Q.q u * Q.q v) := by field_simp; ring
        rw [hid]
        have hden : 0 < 2 * τ * Q.q u * Q.q v :=
          mul_pos (mul_pos (mul_pos (by norm_num) hτ_pos) hqu_pos) hqv_pos
        rw [div_le_div_iff₀ (mul_pos hqu_pos hqv_pos) hden]
        have hsum_ge : 2 * τ ≤ Q.q u + Q.q v := by linarith
        have hq_nn : 0 ≤ ‖Q.P u v‖ ^ 2 * (Q.q u * Q.q v) :=
          mul_nonneg (sq_nonneg _) (le_of_lt (mul_pos hqu_pos hqv_pos))
        calc ‖Q.P u v‖ ^ 2 * (2 * τ * Q.q u * Q.q v)
            = (2 * τ) * (‖Q.P u v‖ ^ 2 * (Q.q u * Q.q v)) := by ring
          _ ≤ (Q.q u + Q.q v) * (‖Q.P u v‖ ^ 2 * (Q.q u * Q.q v)) :=
              mul_le_mul_of_nonneg_right hsum_ge hq_nn
          _ = ‖Q.P u v‖ ^ 2 * (Q.q u + Q.q v) * (Q.q u * Q.q v) := by ring
      have hrhs_nn : 0 ≤ ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹) / (2 * τ) :=
        div_nonneg (mul_nonneg (sq_nonneg _)
          (add_nonneg (inv_nonneg.mpr (Q.q_nonneg u)) (inv_nonneg.mpr (Q.q_nonneg v))))
          (by linarith)
      calc Φ.w u v * (2 * ‖Q.P u v‖ - Q.q u * Q.q v)
          ≤ Φ.w u v * (‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹) / (2 * τ)) :=
            mul_le_mul_of_nonneg_left (le_trans h1 h2) (Φ.w_nonneg u v)
        _ ≤ 1 * (‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹) / (2 * τ)) :=
            mul_le_mul_of_nonneg_right (Φ.w_le_one u v) hrhs_nn
        _ = _ := one_mul _
  have hS_HL : ∑ u ∈ H, ∑ v ∈ L, Φ.w u v * (2 * ‖Q.P u v‖ - Q.q u * Q.q v) ≤
      (∑ u ∈ H, Q.p u) / τ := by
    calc ∑ u ∈ H, ∑ v ∈ L, Φ.w u v * (2 * ‖Q.P u v‖ - Q.q u * Q.q v)
        ≤ ∑ u ∈ H, ∑ v ∈ L, ‖Q.P u v‖ ^ 2 * (Q.q u)⁻¹ / τ :=
          Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hHL_pw u hu v hv
      _ = (∑ u ∈ H, (∑ v ∈ L, ‖Q.P u v‖ ^ 2) * (Q.q u)⁻¹) / τ := by
          simp_rw [← Finset.sum_div, ← Finset.sum_mul]
      _ ≤ (∑ u ∈ H, Q.p u) / τ := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u hu => ?_) (le_of_lt hτ_pos)
          have hL_sub : L ⊆ Finset.univ.erase u := by
            intro v hv
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩
            intro heq; subst heq
            have h1 := (Finset.mem_filter.mp hu).2
            have h2 := (Finset.mem_filter.mp hv).2
            linarith
          have hle1 : ∑ v ∈ L, ‖Q.P u v‖ ^ 2 ≤ Q.p u * Q.q u := by
            rw [← Q.offdiag_norm_sq u]
            exact Finset.sum_le_sum_of_subset_of_nonneg hL_sub fun _ _ _ => sq_nonneg _
          by_cases hqu0 : Q.q u = 0
          · simp [hqu0, Q.p_nonneg u]
          · calc (∑ v ∈ L, ‖Q.P u v‖ ^ 2) * (Q.q u)⁻¹
                ≤ (Q.p u * Q.q u) * (Q.q u)⁻¹ :=
                  mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr (Q.q_nonneg u))
              _ = Q.p u := by rw [mul_assoc, mul_inv_cancel₀ hqu0, mul_one]
  have hS_LH : ∑ u ∈ L, ∑ v ∈ H, Φ.w u v * (2 * ‖Q.P u v‖ - Q.q u * Q.q v) ≤
      (∑ u ∈ H, Q.p u) / τ := by
    have hswap : ∑ u ∈ L, ∑ v ∈ H, ‖Q.P v u‖ ^ 2 * (Q.q v)⁻¹ / τ =
        ∑ v ∈ H, ∑ u ∈ L, ‖Q.P v u‖ ^ 2 * (Q.q v)⁻¹ / τ := Finset.sum_comm
    calc ∑ u ∈ L, ∑ v ∈ H, Φ.w u v * (2 * ‖Q.P u v‖ - Q.q u * Q.q v)
        ≤ ∑ u ∈ L, ∑ v ∈ H, ‖Q.P v u‖ ^ 2 * (Q.q v)⁻¹ / τ :=
          Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hLH_pw u hu v hv
      _ = (∑ u ∈ H, (∑ v ∈ L, ‖Q.P u v‖ ^ 2) * (Q.q u)⁻¹) / τ := by
          rw [hswap]; simp_rw [← Finset.sum_div, ← Finset.sum_mul]
      _ ≤ (∑ u ∈ H, Q.p u) / τ := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u hu => ?_) (le_of_lt hτ_pos)
          have hL_sub : L ⊆ Finset.univ.erase u := by
            intro v hv
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩
            intro heq; subst heq
            have h1 := (Finset.mem_filter.mp hu).2
            have h2 := (Finset.mem_filter.mp hv).2
            linarith
          have hle1 : ∑ v ∈ L, ‖Q.P u v‖ ^ 2 ≤ Q.p u * Q.q u := by
            rw [← Q.offdiag_norm_sq u]
            exact Finset.sum_le_sum_of_subset_of_nonneg hL_sub fun _ _ _ => sq_nonneg _
          by_cases hqu0 : Q.q u = 0
          · simp [hqu0, Q.p_nonneg u]
          · calc (∑ v ∈ L, ‖Q.P u v‖ ^ 2) * (Q.q u)⁻¹
                ≤ (Q.p u * Q.q u) * (Q.q u)⁻¹ :=
                  mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr (Q.q_nonneg u))
              _ = Q.p u := by rw [mul_assoc, mul_inv_cancel₀ hqu0, mul_one]
  have hS_LL : ∑ u ∈ L, ∑ v ∈ L, Φ.w u v * (2 * ‖Q.P u v‖ - Q.q u * Q.q v) ≤
      (∑ u ∈ L, Q.p u) / τ := by
    have hsym : ∑ u ∈ L, ∑ v ∈ L, (if u = v then (0 : ℝ) else ‖Q.P u v‖ ^ 2 * (Q.q v)⁻¹) =
        ∑ u ∈ L, ∑ v ∈ L, (if u = v then (0 : ℝ) else ‖Q.P u v‖ ^ 2 * (Q.q u)⁻¹) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : v = u
      · subst huv; simp
      · simp [huv, Ne.symm huv, Q.norm_symm u v]
    calc ∑ u ∈ L, ∑ v ∈ L, Φ.w u v * (2 * ‖Q.P u v‖ - Q.q u * Q.q v)
        ≤ ∑ u ∈ L, ∑ v ∈ L,
            if u = v then (0 : ℝ) else ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹) / (2 * τ) :=
          Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hLL_pw u hu v hv
      _ = (∑ u ∈ L, ∑ v ∈ L, if u = v then (0 : ℝ) else ‖Q.P u v‖ ^ 2 * (Q.q u)⁻¹) / τ := by
          have h1 : ∀ u v : Fin n,
              (if u = v then (0 : ℝ) else ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹) / (2 * τ)) =
              ((if u = v then (0 : ℝ) else ‖Q.P u v‖ ^ 2 * (Q.q u)⁻¹) +
               (if u = v then (0 : ℝ) else ‖Q.P u v‖ ^ 2 * (Q.q v)⁻¹)) / (2 * τ) := by
            intro u v; by_cases huv : u = v <;> simp [huv]; ring
          simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, hsym]
          ring
      _ ≤ (∑ u ∈ L, Q.p u) / τ := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u hu => ?_) (le_of_lt hτ_pos)
          have hqu : τ ≤ Q.q u := (Finset.mem_filter.mp hu).2
          have hqu_pos : 0 < Q.q u := lt_of_lt_of_le hτ_pos hqu
          have hsub : L.erase u ⊆ Finset.univ.erase u :=
            Finset.erase_subset_erase u (Finset.subset_univ L)
          have h1 : ∑ v ∈ L, (if u = v then (0 : ℝ) else ‖Q.P u v‖ ^ 2 * (Q.q u)⁻¹) =
              (∑ v ∈ L.erase u, ‖Q.P u v‖ ^ 2) * (Q.q u)⁻¹ := by
            have her := Finset.add_sum_erase L
              (fun v => if u = v then (0 : ℝ) else ‖Q.P u v‖ ^ 2 * (Q.q u)⁻¹) hu
            dsimp only at her
            rw [← her, if_pos rfl, zero_add, Finset.sum_mul]
            refine Finset.sum_congr rfl fun v hv => ?_
            have hvu : u ≠ v := Ne.symm (Finset.mem_erase.mp hv).1
            simp [hvu]
          rw [h1]
          have hle1 : ∑ v ∈ L.erase u, ‖Q.P u v‖ ^ 2 ≤ Q.p u * Q.q u := by
            rw [← Q.offdiag_norm_sq u]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
          calc (∑ v ∈ L.erase u, ‖Q.P u v‖ ^ 2) * (Q.q u)⁻¹
              ≤ (Q.p u * Q.q u) * (Q.q u)⁻¹ :=
                mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr (Q.q_nonneg u))
            _ = Q.p u := by rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hqu_pos), mul_one]
  have hdisj : Disjoint H L := by
    rw [Finset.disjoint_filter]; intro u _ h1 h2; linarith
  have hunion : H ∪ L = Finset.univ := by
    ext u; simp only [H, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_ge (Q.q u) τ
  have hp_tot : (∑ u ∈ H, Q.p u) + (∑ u ∈ L, Q.p u) = k := by
    rw [← Finset.sum_union hdisj, hunion, ← htr]; rfl
  have hL_nn : 0 ≤ (∑ u ∈ L, Q.p u) / τ :=
    div_nonneg (Finset.sum_nonneg fun u _ => Q.p_nonneg u) (le_of_lt hτ_pos)
  have hsum_add : (∑ u ∈ H, Q.p u) / τ + (∑ u ∈ L, Q.p u) / τ = k / τ := by
    rw [← add_div, hp_tot]
  linarith

/-- **Theorem 1.3(a) (Universal Sharp Upper Bound for `r`-Colorable Magnetic Graphs).**
For every `r ≥ 2`, every `[0,1]`-weighted Hermitian contraction-gain graph `Φ` with a
proper `r`-coloring `c : Fin n → Fin r`, and every subset `I ⊆ Fin n` of size `k = I.card ≥ 64`,
`∑ i ∈ I, λ_i(L_Φ) ≤ m + (1 - 1/r) * (k^2 / 2 + cOpt * k^(4/3)) + (1 + 4 * cOpt * (1 - 1/r)) * k^(7/6)`. -/
theorem theorem_1_3_a_r_colorable {n r : ℕ} (hr : 2 ≤ r) (Φ : MagneticGraph n)
    (c : Fin n → Fin r) (hColor : ∀ u v : Fin n, c u = c v → Φ.w u v = 0)
    (I : Finset (Fin n)) (hk : 64 ≤ I.card) :
    let k : ℝ := (I.card : ℝ)
    ∑ i ∈ I, Φ.laplacian_isHermitian.eigenvalues i ≤
      Φ.totalWeight +
      (1 - 1 / (r : ℝ)) * (k ^ 2 / 2 + cOpt * k ^ ((4 : ℝ) / 3)) +
      (1 + 4 * cOpt * (1 - 1 / (r : ℝ))) * k ^ ((7 : ℝ) / 6) := by
  intro k
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have h1mr_nn : 0 ≤ 1 - 1 / (r : ℝ) := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    rw [sub_nonneg, div_le_one hr_pos]; exact this
  have hk64 : (64 : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast hk
  have hk_pos : 0 < k := by linarith
  set Q := spectralProj Φ.laplacian_isHermitian I
  have htr : Q.trRe = k := spectralProj_trRe Φ.laplacian_isHermitian I
  have hsum : ((Q.P * Φ.laplacian).trace).re = ∑ i ∈ I, Φ.laplacian_isHermitian.eigenvalues i :=
    spectralProj_trace_mul Φ.laplacian_isHermitian I
  rw [← hsum]
  set τ : ℝ := k ^ (-(1 : ℝ) / 6) with hτ_def
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos hk_pos _
  have hτ_le_half : τ ≤ 1 / 2 := by
    have h64 : (64 : ℝ) ^ (-(1 : ℝ) / 6) = 1 / 2 := by
      have : (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← h64]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hk64 (by norm_num)
  have h1mτ_pos : 0 < 1 - τ := by linarith
  -- Partition Fin n into H = {u | q_u < τ} and L = {u | τ ≤ q_u}.
  let H : Finset (Fin n) := Finset.univ.filter (fun u => Q.q u < τ)
  let L : Finset (Fin n) := Finset.univ.filter (fun u => τ ≤ Q.q u)
  let Ha : Fin r → Finset (Fin n) := fun a => H.filter (fun u => c u = a)
  let La : Fin r → Finset (Fin n) := fun a => L.filter (fun u => c u = a)
  let ha : Fin r → ℝ := fun a => ((Ha a).card : ℝ)
  let sa : Fin r → ℝ := fun a => ∑ u ∈ Ha a, Q.q u
  let ka : Fin r → ℝ := fun a => ∑ u ∈ Ha a, Q.p u
  let kLa : Fin r → ℝ := fun a => ∑ u ∈ La a, Q.p u
  have hha_eq : ∀ a, ha a = ka a + sa a := fun a => by
    simp only [ha, ka, sa, ← Finset.sum_add_distrib]
    have h1 : ∀ u : Fin n, Q.p u + Q.q u = 1 := fun u => by unfold OrthoProj.q; ring
    simp_rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hH_card_sum : (H.card : ℝ) = ∑ a : Fin r, ha a := by
    have h1 : ∑ u ∈ H, (1 : ℝ) = ∑ a : Fin r, ∑ u ∈ Ha a, (1 : ℝ) := by
      simpa [Ha] using
        (Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ) (s := H)
          (f := fun _ => (1 : ℝ)) (fun _ _ => Finset.mem_univ _)).symm
    simpa [ha] using h1
  have hH_le : (H.card : ℝ) ≤ k / (1 - τ) := by
    rw [le_div_iff₀ h1mτ_pos]
    have h1 : (H.card : ℝ) * (1 - τ) ≤ ∑ u ∈ H, Q.p u := by
      have : (H.card : ℝ) * (1 - τ) = ∑ _u ∈ H, (1 - τ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [this]
      refine Finset.sum_le_sum fun u hu => ?_
      have hq : Q.q u < τ := (Finset.mem_filter.mp hu).2
      unfold OrthoProj.q at hq; linarith
    have h2 : ∑ u ∈ H, Q.p u ≤ k := by
      rw [← htr, OrthoProj.trRe]
      exact Finset.sum_le_univ_sum_of_nonneg fun u => Q.p_nonneg u
    linarith
  have hk_sum : ∑ a : Fin r, (ka a + kLa a) = k := by
    rw [← htr, OrthoProj.trRe, Finset.sum_add_distrib]
    have hH_p : ∑ a : Fin r, ka a = ∑ u ∈ H, Q.p u :=
      Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ) (s := H)
        (f := Q.p) (fun _ _ => Finset.mem_univ _)
    have hL_p : ∑ a : Fin r, kLa a = ∑ u ∈ L, Q.p u :=
      Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ) (s := L)
        (f := Q.p) (fun _ _ => Finset.mem_univ _)
    rw [hH_p, hL_p]
    have hdisj : Disjoint H L := by
      rw [Finset.disjoint_filter]; intro u _ h1 h2; linarith
    have hunion : H ∪ L = Finset.univ := by
      ext u; simp only [H, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge (Q.q u) τ
    rw [← Finset.sum_union hdisj, hunion]
  -- Start from trace_proj_laplacian_sub_weight Φ Q and split into H × H vs complement!
  have hdecomp := trace_proj_laplacian_sub_weight Φ Q
  -- Step 1a: Diagonal part on H × H:
  -- (1/2) ∑_{u ∈ H, v ∈ H} w_{uv} (p_u p_v - q_u q_v) ≤ (1/2) lorentzQ ka ka - (1/2) lorentzQ sa sa.
  set W : ℝ := lorentzQ sa sa with hW_def
  have hW_nn : 0 ≤ W := lorentzQ_nonneg
    (fun a => Finset.sum_nonneg fun u _ => Q.q_nonneg u)
    (fun a => Finset.sum_nonneg fun u _ => Q.q_nonneg u)
  have hHH_diag :
      (1 / 2 : ℝ) * ∑ u ∈ H, ∑ v ∈ H, Φ.w u v * (Q.p u * Q.p v - Q.q u * Q.q v) ≤
        (1 / 2 : ℝ) * lorentzQ ka ka - (1 / 2 : ℝ) * W := by
    have hstep1 : ∑ u ∈ H, ∑ v ∈ H, Φ.w u v * (Q.p u * Q.p v - Q.q u * Q.q v) ≤
        ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a,
          ∑ u ∈ Ha a, ∑ v ∈ Ha b, (1 - Q.q u - Q.q v) := by
      -- Partition H × H by color classes (a, b); diagonal blocks a = b vanish since Φ.w u v = 0!
      have hfib : ∑ u ∈ H, ∑ v ∈ H, Φ.w u v * (Q.p u * Q.p v - Q.q u * Q.q v) =
          ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a,
            ∑ u ∈ Ha a, ∑ v ∈ Ha b, Φ.w u v * (1 - Q.q u - Q.q v) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ) (s := H) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hinner : ∑ u ∈ Ha a, ∑ v ∈ H, Φ.w u v * (Q.p u * Q.p v - Q.q u * Q.q v) =
            ∑ b : Fin r, ∑ u ∈ Ha a, ∑ v ∈ Ha b, Φ.w u v * (1 - Q.q u - Q.q v) := by
          trans ∑ u ∈ Ha a, ∑ b : Fin r, ∑ v ∈ Ha b, Φ.w u v * (1 - Q.q u - Q.q v)
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ) (s := H) (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => ?_
            unfold OrthoProj.q; ring
          · rw [Finset.sum_comm]
        rw [hinner]
        have hdiag := Finset.add_sum_erase Finset.univ
          (fun b => ∑ u ∈ Ha a, ∑ v ∈ Ha b, Φ.w u v * (1 - Q.q u - Q.q v)) (Finset.mem_univ a)
        dsimp only at hdiag
        rw [← hdiag]
        have hzero : ∑ u ∈ Ha a, ∑ v ∈ Ha a, Φ.w u v * (1 - Q.q u - Q.q v) = 0 := by
          refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => ?_
          have hcu : c u = a := (Finset.mem_filter.mp hu).2
          have hcv : c v = a := (Finset.mem_filter.mp hv).2
          rw [hColor u v (hcu.trans hcv.symm), zero_mul]
        rw [hzero, zero_add]
      rw [hfib]
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
      have hqu : Q.q u < τ := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      have hqv : Q.q v < τ := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      have hpos : 0 ≤ 1 - Q.q u - Q.q v := by linarith
      calc Φ.w u v * (1 - Q.q u - Q.q v) ≤ 1 * (1 - Q.q u - Q.q v) :=
            mul_le_mul_of_nonneg_right (Φ.w_le_one u v) hpos
        _ = 1 - Q.q u - Q.q v := one_mul _
    have hexact : ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a,
          ∑ u ∈ Ha a, ∑ v ∈ Ha b, (1 - Q.q u - Q.q v) =
        lorentzQ ka ka - W := by
      have h1 : ∀ a b : Fin r,
          ∑ u ∈ Ha a, ∑ v ∈ Ha b, (1 - Q.q u - Q.q v) =
          ha a * ha b - sa a * ha b - ha a * sa b := by
        intro a b
        have hsub : ∀ u : Fin n, ∑ v ∈ Ha b, (1 - Q.q u - Q.q v) =
            (1 - Q.q u) * ha b - sa b := by
          intro u
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
        simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul]
        dsimp only [ha, sa]
        ring
      simp_rw [h1, hha_eq]
      rw [hW_def, lorentzQ_eq_offdiag, lorentzQ_eq_offdiag, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    linarith
  -- Step 1b: Off-diagonal part on H × H via helper `r_colorable_HH_off` (using Lemma 5.1).
  have hHH_off :
      (1 / 2 : ℝ) * ∑ u ∈ H, ∑ v ∈ H, Φ.w u v * (2 * ‖Q.P u v‖) ≤
        (1 - 1 / (r : ℝ)) ^ ((3 : ℝ) / 4) * (H.card : ℝ) * W ^ ((1 : ℝ) / 4) :=
    r_colorable_HH_off hr1 Φ c hColor Q H
  -- Combine Step 1a + 1b via four-term AM-GM!
  have hHH_total :
      (1 / 2 : ℝ) * ∑ u ∈ H, ∑ v ∈ H, Φ.w u v * (Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v) ≤
        (1 / 2 : ℝ) * lorentzQ ka ka + cOpt * (1 - 1 / (r : ℝ)) * (H.card : ℝ) ^ ((4 : ℝ) / 3) := by
    have hsplit : (1 / 2 : ℝ) * ∑ u ∈ H, ∑ v ∈ H,
          Φ.w u v * (Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v) =
        (1 / 2 : ℝ) * (∑ u ∈ H, ∑ v ∈ H, Φ.w u v * (Q.p u * Q.p v - Q.q u * Q.q v)) +
        (1 / 2 : ℝ) * (∑ u ∈ H, ∑ v ∈ H, Φ.w u v * (2 * ‖Q.P u v‖)) := by
      have : ∀ u v : Fin n,
          Φ.w u v * (Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v) =
          Φ.w u v * (Q.p u * Q.p v - Q.q u * Q.q v) + Φ.w u v * (2 * ‖Q.P u v‖) := fun u v => by ring
      simp_rw [this, Finset.sum_add_distrib]; ring
    rw [hsplit]
    set A := (1 - 1 / (r : ℝ)) ^ ((3 : ℝ) / 4) * (H.card : ℝ)
    set u := W ^ ((1 : ℝ) / 4)
    have hA_nn : 0 ≤ A := by positivity
    have hu_nn : 0 ≤ u := by positivity
    have ham := am_gm_four_term hA_nn hu_nn
    have hu4 : u ^ 4 = W := by
      dsimp only [u]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hW_nn]; norm_num
    have hA43 : A ^ ((4 : ℝ) / 3) = (1 - 1 / (r : ℝ)) * (H.card : ℝ) ^ ((4 : ℝ) / 3) := by
      dsimp only [A]
      rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), ← Real.rpow_mul h1mr_nn]
      norm_num
    rw [hu4, hA43] at ham
    linarith
  -- Step 2: Remaining pairs (u, v) ∉ H × H (i.e., H × L, L × H, L × L).
  have hrem_pp :
      (1 / 2 : ℝ) * lorentzQ ka ka +
      (1 / 2 : ℝ) * (∑ u ∈ H, ∑ v ∈ L, Φ.w u v * (Q.p u * Q.p v) +
                     ∑ u ∈ L, ∑ v ∈ H, Φ.w u v * (Q.p u * Q.p v) +
                     ∑ u ∈ L, ∑ v ∈ L, Φ.w u v * (Q.p u * Q.p v)) ≤
        (1 - 1 / (r : ℝ)) * (k ^ 2 / 2) := by
    have hle_sum : ∀ (S T : Finset (Fin n)),
        ∑ u ∈ S, ∑ v ∈ T, Φ.w u v * (Q.p u * Q.p v) ≤
        lorentzQ (fun a => ∑ u ∈ S.filter (fun u => c u = a), Q.p u)
                 (fun a => ∑ v ∈ T.filter (fun v => c v = a), Q.p v) := by
      intro S T
      rw [lorentzQ_eq_offdiag]
      rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ) (s := S) (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_le_sum fun a _ => ?_
      have h1 : ∑ u ∈ S.filter (fun u => c u = a), ∑ v ∈ T, Φ.w u v * (Q.p u * Q.p v) =
          ∑ b : Fin r, ∑ u ∈ S.filter (fun u => c u = a), ∑ v ∈ T.filter (fun v => c v = b),
            Φ.w u v * (Q.p u * Q.p v) := by
        trans ∑ u ∈ S.filter (fun u => c u = a), ∑ b : Fin r,
            ∑ v ∈ T.filter (fun v => c v = b), Φ.w u v * (Q.p u * Q.p v)
        · refine Finset.sum_congr rfl fun u _ =>
            (Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ) (s := T)
              (f := fun v => Φ.w u v * (Q.p u * Q.p v)) (fun _ _ => Finset.mem_univ _)).symm
        · rw [Finset.sum_comm]
      rw [h1]
      have hdiag := Finset.add_sum_erase Finset.univ
        (fun b => ∑ u ∈ S.filter (fun u => c u = a), ∑ v ∈ T.filter (fun v => c v = b),
          Φ.w u v * (Q.p u * Q.p v)) (Finset.mem_univ a)
      dsimp only at hdiag
      rw [← hdiag]
      have hzero : ∑ u ∈ S.filter (fun u => c u = a), ∑ v ∈ T.filter (fun v => c v = a),
          Φ.w u v * (Q.p u * Q.p v) = 0 :=
        Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by
          rw [hColor u v ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm), zero_mul]
      rw [hzero, zero_add]
      refine Finset.sum_le_sum fun b _ => ?_
      calc ∑ u ∈ S.filter (fun u => c u = a), ∑ v ∈ T.filter (fun v => c v = b),
              Φ.w u v * (Q.p u * Q.p v)
          ≤ ∑ u ∈ S.filter (fun u => c u = a), ∑ v ∈ T.filter (fun v => c v = b),
              Q.p u * Q.p v :=
            Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => by
              calc Φ.w u v * (Q.p u * Q.p v) ≤ 1 * (Q.p u * Q.p v) :=
                    mul_le_mul_of_nonneg_right (Φ.w_le_one u v) (mul_nonneg (Q.p_nonneg u) (Q.p_nonneg v))
                _ = Q.p u * Q.p v := one_mul _
        _ = (∑ u ∈ S.filter (fun u => c u = a), Q.p u) *
            (∑ v ∈ T.filter (fun v => c v = b), Q.p v) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
    have hHL := hle_sum H L
    have hLH := hle_sum L H
    have hLL := hle_sum L L
    have hbilin : lorentzQ ka ka + lorentzQ ka kLa + lorentzQ kLa ka + lorentzQ kLa kLa =
        lorentzQ (fun a => ka a + kLa a) (fun a => ka a + kLa a) := by
      simp only [lorentzQ_eq_offdiag, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hQ_tot := lorentzQ_diag_le hr1 (fun a => ka a + kLa a)
    rw [hk_sum] at hQ_tot
    dsimp only [ka, kLa, Ha, La] at hHL hLH hLL hbilin hQ_tot ⊢
    linarith
  have hrem_off :
      (1 / 2 : ℝ) * (∑ u ∈ H, ∑ v ∈ L, Φ.w u v * (2 * ‖Q.P u v‖ - Q.q u * Q.q v) +
                     ∑ u ∈ L, ∑ v ∈ H, Φ.w u v * (2 * ‖Q.P u v‖ - Q.q u * Q.q v) +
                     ∑ u ∈ L, ∑ v ∈ L, Φ.w u v * (2 * ‖Q.P u v‖ - Q.q u * Q.q v)) ≤
        k / τ :=
    r_colorable_rem_off Φ Q htr hτ_pos
  -- Split total sum over Fin n × Fin n into H×H, H×L, L×H, L×L:
  have hfull_split :
      ∑ u : Fin n, ∑ v : Fin n,
        Φ.w u v * (Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v) =
      (∑ u ∈ H, ∑ v ∈ H, Φ.w u v * (Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v)) +
      (∑ u ∈ H, ∑ v ∈ L, Φ.w u v * (Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v)) +
      (∑ u ∈ L, ∑ v ∈ H, Φ.w u v * (Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v)) +
      (∑ u ∈ L, ∑ v ∈ L, Φ.w u v * (Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v)) := by
    have hdisj : Disjoint H L := by
      rw [Finset.disjoint_filter]; intro u _ h1 h2; linarith
    have hunion : H ∪ L = Finset.univ := by
      ext u; simp only [H, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge (Q.q u) τ
    rw [← hunion, Finset.sum_union hdisj]
    simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
    ring
  -- Final combination with |H|^(4/3) ≤ k^(4/3) * (1 + 4 τ) and τ = k^(-1/6)!
  have hH43 : (H.card : ℝ) ^ ((4 : ℝ) / 3) ≤ k ^ ((4 : ℝ) / 3) + 4 * k ^ ((7 : ℝ) / 6) := by
    have h1 : (H.card : ℝ) ^ ((4 : ℝ) / 3) ≤ (k / (1 - τ)) ^ ((4 : ℝ) / 3) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hH_le (by norm_num)
    have h2 : (k / (1 - τ)) ^ ((4 : ℝ) / 3) = k ^ ((4 : ℝ) / 3) * (1 - τ) ^ (-(4 : ℝ) / 3) := by
      rw [Real.div_rpow (le_of_lt hk_pos) (le_of_lt h1mτ_pos),
        show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring, Real.rpow_neg (le_of_lt h1mτ_pos),
        div_eq_mul_inv]
    have h3 := rpow_inv_neg_four_thirds_le (le_of_lt hτ_pos) hτ_le_half
    have h4 : k ^ ((4 : ℝ) / 3) * τ = k ^ ((7 : ℝ) / 6) := by
      rw [hτ_def, ← Real.rpow_add hk_pos]; norm_num
    calc (H.card : ℝ) ^ ((4 : ℝ) / 3)
        ≤ k ^ ((4 : ℝ) / 3) * (1 - τ) ^ (-(4 : ℝ) / 3) := by rw [← h2]; exact h1
      _ ≤ k ^ ((4 : ℝ) / 3) * (1 + 4 * τ) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = k ^ ((4 : ℝ) / 3) + 4 * (k ^ ((4 : ℝ) / 3) * τ) := by ring
      _ = k ^ ((4 : ℝ) / 3) + 4 * k ^ ((7 : ℝ) / 6) := by rw [h4]
  have hk_div_τ : k / τ = k ^ ((7 : ℝ) / 6) := by
    calc k / τ
        = k * k ^ ((1 : ℝ) / 6) := by
            rw [hτ_def, show -(1 : ℝ) / 6 = -((1 : ℝ) / 6) by ring, Real.rpow_neg (le_of_lt hk_pos),
              div_inv_eq_mul]
      _ = k ^ (1 : ℝ) * k ^ ((1 : ℝ) / 6) := by rw [Real.rpow_one]
      _ = k ^ ((7 : ℝ) / 6) := by rw [← Real.rpow_add hk_pos]; norm_num
  have hrem_split : ∀ (S T : Finset (Fin n)),
      ∑ u ∈ S, ∑ v ∈ T, Φ.w u v * (Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v) =
      (∑ u ∈ S, ∑ v ∈ T, Φ.w u v * (Q.p u * Q.p v)) +
      (∑ u ∈ S, ∑ v ∈ T, Φ.w u v * (2 * ‖Q.P u v‖ - Q.q u * Q.q v)) := by
    intro S T
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => by ring
  rw [hfull_split, hrem_split H L, hrem_split L H, hrem_split L L] at hdecomp
  have hcopt_pos := cOpt_pos
  have hscale : cOpt * (1 - 1 / (r : ℝ)) * (H.card : ℝ) ^ ((4 : ℝ) / 3) ≤
      cOpt * (1 - 1 / (r : ℝ)) * (k ^ ((4 : ℝ) / 3) + 4 * k ^ ((7 : ℝ) / 6)) :=
    mul_le_mul_of_nonneg_left hH43 (mul_nonneg (le_of_lt hcopt_pos) h1mr_nn)
  linarith

/-- **Theorem 1.3(c) (Sharper `O(k)` Bound on Balanced Complete `r`-Partite Graphs `T(n, r)`).**
For every `r ≥ 2`, every Hermitian contraction-gain magnetic graph `Φ` on `T(n, r)`
(with `r`-coloring `c : Fin n → Fin r`, equal part sizes `n / r`, `w u v = 0` when `c u = c v`,
`w u v = 1` when `c u ≠ c v`), and every subset `I ⊆ Fin n` of size `k = I.card ≥ 2`,
`∑ i ∈ I, λ_i(L_Φ) ≤ m + (1 - 1/r) * (k^2/2 + cOpt * k^(4/3) + k/2 + (7 / 2^(8/3)) k^(2/3) + 1/2)`. -/
theorem theorem_1_3_c_turan_bound {n r : ℕ} (hr : 2 ≤ r) (Φ : MagneticGraph n)
    (c : Fin n → Fin r)
    (hPart : ∀ u v : Fin n, Φ.w u v = if c u = c v then 0 else 1)
    (hBal : ∀ a : Fin r, ((Finset.univ.filter (fun u => c u = a)).card : ℝ) = (n : ℝ) / (r : ℝ))
    (I : Finset (Fin n)) (hk : 2 ≤ I.card) :
    let k : ℝ := (I.card : ℝ)
    ∑ i ∈ I, Φ.laplacian_isHermitian.eigenvalues i ≤
      Φ.totalWeight +
      (1 - 1 / (r : ℝ)) *
        (k ^ 2 / 2 + cOpt * k ^ ((4 : ℝ) / 3) + k / 2 +
         7 / (2 : ℝ) ^ ((8 : ℝ) / 3) * k ^ ((2 : ℝ) / 3) + 1 / 2) := by
  intro k
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have h1mr_nn : 0 ≤ 1 - 1 / (r : ℝ) := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    rw [sub_nonneg, div_le_one hr_pos]; exact this
  have hk2 : (2 : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast hk
  set d : ℝ := (1 - 1 / (r : ℝ)) * (n : ℝ) with hd_def
  -- Every vertex has degree d = (1 - 1/r) n, and totalWeight = (1/2) (1 - 1/r) n^2.
  have hdeg : ∀ u : Fin n, Φ.deg u = d := by
    intro u
    unfold MagneticGraph.deg
    have hsplit : ∑ v : Fin n, Φ.w u v =
        (∑ _v : Fin n, (1 : ℝ)) - ∑ v ∈ Finset.univ.filter (fun v => c v = c u), (1 : ℝ) := by
      have h1 : ∀ v : Fin n, Φ.w u v = 1 - if c v = c u then 1 else 0 := fun v => by
        rw [hPart u v]
        by_cases h : c v = c u
        · rw [if_pos h.symm, if_pos h]; ring
        · rw [if_neg (Ne.symm h), if_neg h]; ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hsplit, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, hBal (c u), hd_def]
    ring
  have hm_eq : Φ.totalWeight = (1 / 2 : ℝ) * (1 - 1 / (r : ℝ)) * (n : ℝ) ^ 2 := by
    unfold MagneticGraph.totalWeight
    have : ∑ u : Fin n, ∑ v : Fin n, Φ.w u v = ∑ _u : Fin n, d :=
      Finset.sum_congr rfl fun u _ => hdeg u
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hd_def]
    ring
  -- Let A = d I - L_Φ, which is Hermitian with zero diagonal blocks and eigenvalues μ_i = d - λ_i.
  let A : Matrix (Fin n) (Fin n) ℂ := ((d : ℝ) : ℂ) • 1 - Φ.laplacian
  have hA_herm : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Φ.laplacian_isHermitian]
    simp [A, Complex.star_def]
  have hA_part : ∀ u v : Fin n, c u = c v → A u v = 0 := by
    intro u v hcv
    simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, MagneticGraph.laplacian,
      Matrix.of_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv; simp [hdeg u]
    · simp [huv, hPart u v, hcv]
  have hA_frob : ∑ i : Fin n, (hA_herm.eigenvalues i) ^ 2 ≤ (1 - 1 / (r : ℝ)) * (n : ℝ) ^ 2 := by
    -- Re(tr(A * A)) = ∑_i (λ_i(A))^2 = ∑_{u,v} ‖A u v‖^2 ≤ ∑_{u,v} w_{uv} = 2 m.
    let U := hA_herm.eigenvectorBasis
    let Qmat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun u j => (U j : Fin n → ℂ) u
    have hU : Qmatᴴ * Qmat = 1 := by
      ext i j
      simp only [Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply, Matrix.one_apply]
      have ho := U.orthonormal
      rw [orthonormal_iff_ite] at ho
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using ho i j
    have hU' : Qmat * Qmatᴴ = 1 := Matrix.mul_eq_one_comm.mp hU
    set D := Qmatᴴ * A * Qmat with hD_def
    have hD_diag : ∀ i j : Fin n, D i j = if i = j then (hA_herm.eigenvalues j : ℂ) else 0 := by
      intro i j
      have hcol : A * Qmat =
          Matrix.of fun u l => (hA_herm.eigenvalues l : ℂ) * (U l : Fin n → ℂ) u := by
        ext u l
        simp only [Matrix.mul_apply, Qmat, Matrix.of_apply]
        have heig := congr_fun (hA_herm.mulVec_eigenvectorBasis l) u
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
              ((hA_herm.eigenvalues j : ℂ) * (U j : Fin n → ℂ) u)
          = (hA_herm.eigenvalues j : ℂ) *
              ∑ u : Fin n, star ((U i : Fin n → ℂ) u) * (U j : Fin n → ℂ) u := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
        _ = (hA_herm.eigenvalues j : ℂ) * (if i = j then 1 else 0) := by rw [hij']
        _ = if i = j then (hA_herm.eigenvalues j : ℂ) else 0 := by by_cases h : i = j <;> simp [h]
    have htr_sq : (D * D).trace = (A * A).trace := by
      calc (D * D).trace
          = (Qmatᴴ * A * (Qmat * Qmatᴴ) * A * Qmat).trace := by simp only [hD_def, Matrix.mul_assoc]
        _ = (Qmatᴴ * (A * A) * Qmat).trace := by rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = ((Qmat * Qmatᴴ) * (A * A)).trace := by rw [Matrix.trace_mul_cycle]
        _ = (A * A).trace := by rw [hU', Matrix.one_mul]
    have hspec : ∑ i : Fin n, (hA_herm.eigenvalues i) ^ 2 = ((A * A).trace).re := by
      rw [← htr_sq]
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.mul_apply, hD_diag, sq]
    have hfrob : ((A * A).trace).re = ∑ u : Fin n, ∑ v : Fin n, ‖A u v‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      have hconj : A v u = star (A u v) := by
        have := congr_fun (congr_fun hA_herm v) u
        simpa [conjTranspose_apply] using this.symm
      rw [hconj, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hspec, hfrob]
    have hle : ∑ u : Fin n, ∑ v : Fin n, ‖A u v‖ ^ 2 ≤ ∑ u : Fin n, ∑ v : Fin n, Φ.w u v := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      by_cases hcv : c u = c v
      · rw [hA_part u v hcv, hPart u v, if_pos hcv]; simp
      · have huv : u ≠ v := fun h => hcv (congr_arg c h)
        simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, huv, ↓reduceIte,
          smul_zero, zero_sub, MagneticGraph.laplacian, Matrix.of_apply, neg_mul, neg_neg,
          hPart u v, hcv, Complex.ofReal_one, one_mul]
        have h1 : ‖Φ.φ u v‖ ≤ 1 := Φ.φ_contr u v
        have h0 : 0 ≤ ‖Φ.φ u v‖ := norm_nonneg _
        nlinarith only [h0, h1]
    have h2m : ∑ u : Fin n, ∑ v : Fin n, Φ.w u v = (1 - 1 / (r : ℝ)) * (n : ℝ) ^ 2 := by
      have : Φ.totalWeight = (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, Φ.w u v := rfl
      linarith [hm_eq]
    linarith
  -- Apply Lemma 5.2 (hermitian_r_partite_pinching) to A!
  have hpinch := hermitian_r_partite_pinching hr c hA_herm hA_part
  have hpos_energy : ∑ i : Fin n, (max (hA_herm.eigenvalues i) 0) ^ 2 ≤
      (1 - 1 / (r : ℝ)) ^ 2 * (n : ℝ) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hA_frob h1mr_nn
    linarith [hpinch]
  -- Complementary projection Q_comp = I - P_I has rank t = n - k and
  -- Re(tr(P_I * L_Φ)) = tr(L_Φ) - t * d + Re(tr(Q_comp * A))!
  set P := spectralProj Φ.laplacian_isHermitian I
  have hP_tr : P.trRe = k := spectralProj_trRe Φ.laplacian_isHermitian I
  have hP_L : ((P.P * Φ.laplacian).trace).re = ∑ i ∈ I, Φ.laplacian_isHermitian.eigenvalues i :=
    spectralProj_trace_mul Φ.laplacian_isHermitian I
  set Qcomp : Matrix (Fin n) (Fin n) ℂ := 1 - P.P
  set t : ℝ := (n : ℝ) - k with ht_def
  have hk_le_n : I.card ≤ n := by
    calc I.card ≤ Finset.univ.card := Finset.card_le_univ I
      _ = n := Fintype.card_fin n
  have ht_nn : 0 ≤ t := by
    have : k ≤ (n : ℝ) := by dsimp only [k]; exact_mod_cast hk_le_n
    linarith
  -- Bound Re(tr(Qcomp * A)) ≤ √(t * ∑_i max(μ_i, 0)^2) ≤ (1 - 1/r) n √t!
  have hQA_le : ((Qcomp * A).trace).re ≤ (1 - 1 / (r : ℝ)) * (n : ℝ) * Real.sqrt t := by
    let U := hA_herm.eigenvectorBasis
    let y : Fin n → ℝ := fun i => (star (U i : Fin n → ℂ) ⬝ᵥ Qcomp.mulVec (U i : Fin n → ℂ)).re
    have hQc_herm : Qcomp.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, P.herm]
    have hQc_idem : Qcomp * Qcomp = Qcomp := by
      dsimp only [Qcomp]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, P.idem]; abel
    have hy_nn : ∀ i, 0 ≤ y i := fun i => by
      dsimp only [y]
      set v := Qcomp.mulVec (U i : Fin n → ℂ)
      have hstar : star v = (star (U i : Fin n → ℂ)) ᵥ* Qcomp := by
        ext u
        simp only [v, Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul']
        refine Finset.sum_congr rfl fun w _ => ?_
        have hconj : star (Qcomp u w) = Qcomp w u := by
          have := congr_fun (congr_fun hQc_herm w) u
          simpa [conjTranspose_apply] using this
        rw [hconj, mul_comm]
      have h1 : star (U i : Fin n → ℂ) ⬝ᵥ Qcomp.mulVec (U i : Fin n → ℂ) = star v ⬝ᵥ v := by
        rw [← hQc_idem, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hstar]
      rw [h1, dotProduct, Complex.re_sum]
      refine Finset.sum_nonneg fun u _ => ?_
      rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
      simp [Complex.normSq_nonneg]
    have hy_le1 : ∀ i, y i ≤ 1 := fun i => by
      have hP_nn : 0 ≤ (star (U i : Fin n → ℂ) ⬝ᵥ P.P.mulVec (U i : Fin n → ℂ)).re := by
        set v := P.P.mulVec (U i : Fin n → ℂ)
        have hstar : star v = (star (U i : Fin n → ℂ)) ᵥ* P.P := by
          ext u
          simp only [v, Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul']
          refine Finset.sum_congr rfl fun w _ => ?_
          have hconj : star (P.P u w) = P.P w u := by
            have := congr_fun (congr_fun P.herm w) u
            simpa [conjTranspose_apply] using this
          rw [hconj, mul_comm]
        have h1 : star (U i : Fin n → ℂ) ⬝ᵥ P.P.mulVec (U i : Fin n → ℂ) = star v ⬝ᵥ v := by
          rw [← P.idem, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hstar]
        rw [h1, dotProduct, Complex.re_sum]
        refine Finset.sum_nonneg fun u _ => ?_
        rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
        simp [Complex.normSq_nonneg]
      have hunit : (star (U i : Fin n → ℂ) ⬝ᵥ (U i : Fin n → ℂ)).re = 1 := by
        have ho := U.orthonormal
        rw [orthonormal_iff_ite] at ho
        have hii := ho i i
        simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct] at hii
        rw [show star (U i : Fin n → ℂ) ⬝ᵥ (U i : Fin n → ℂ) = 1 from hii]; simp
      have hsub : y i = (star (U i : Fin n → ℂ) ⬝ᵥ (U i : Fin n → ℂ)).re -
          (star (U i : Fin n → ℂ) ⬝ᵥ P.P.mulVec (U i : Fin n → ℂ)).re := by
        dsimp only [y, Qcomp]
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
      linarith
    -- Unitary matrix Qmat from U gives tr(Qcomp) = ∑ y_i = t and Re(tr(Qcomp * A)) = ∑ y_i * μ_i.
    let Qmat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun u j => (U j : Fin n → ℂ) u
    have hU : Qmatᴴ * Qmat = 1 := by
      ext i j
      simp only [Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply, Matrix.one_apply]
      have ho := U.orthonormal
      rw [orthonormal_iff_ite] at ho
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using ho i j
    have hU' : Qmat * Qmatᴴ = 1 := Matrix.mul_eq_one_comm.mp hU
    have hy_sum : ∑ i : Fin n, y i = t := by
      have htr : (Qmatᴴ * Qcomp * Qmat).trace = Qcomp.trace := by
        rw [Matrix.trace_mul_cycle, hU', Matrix.one_mul]
      have h1 : ((Qmatᴴ * Qcomp * Qmat).trace).re = ∑ i : Fin n, y i := by
        simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [y, Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply, dotProduct,
          Matrix.mulVec, Pi.star_apply]
        congr 1
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      rw [← h1, htr]
      simp only [Qcomp, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Complex.sub_re,
        Complex.natCast_re]
      rw [← OrthoProj.trRe_eq_trace_re, hP_tr, ht_def]
    have hQA_sum : ((Qcomp * A).trace).re = ∑ i : Fin n, y i * hA_herm.eigenvalues i := by
      have htr : (Qmatᴴ * (Qcomp * A) * Qmat).trace = (Qcomp * A).trace := by
        rw [Matrix.trace_mul_cycle, hU', Matrix.one_mul]
      have hcol : A * Qmat =
          Matrix.of fun u j => (hA_herm.eigenvalues j : ℂ) * (U j : Fin n → ℂ) u := by
        ext u j
        simp only [Matrix.mul_apply, Qmat, Matrix.of_apply]
        have heig := congr_fun (hA_herm.mulVec_eigenvectorBasis j) u
        simpa [Matrix.mulVec, dotProduct, Complex.real_smul] using heig
      rw [← htr, Matrix.mul_assoc Qmatᴴ, Matrix.mul_assoc Qcomp, hcol]
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hent : (Qmatᴴ * (Qcomp * Matrix.of fun u j =>
          (hA_herm.eigenvalues j : ℂ) * (U j : Fin n → ℂ) u)) i i =
          ((hA_herm.eigenvalues i : ℂ)) * (star (U i : Fin n → ℂ) ⬝ᵥ Qcomp.mulVec (U i : Fin n → ℂ)) := by
        simp only [Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply, dotProduct,
          Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
      rw [hent, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      dsimp only [y]; ring
    rw [hQA_sum]
    have hle_pos : ∑ i : Fin n, y i * hA_herm.eigenvalues i ≤
        ∑ i : Fin n, y i * max (hA_herm.eigenvalues i) 0 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (hy_nn i)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin n)))
      (f := y) (g := fun i => max (hA_herm.eigenvalues i) 0)
    have hysq_le : ∑ i : Fin n, (y i) ^ 2 ≤ t := by
      rw [← hy_sum]
      exact Finset.sum_le_sum fun i _ => by nlinarith [hy_nn i, hy_le1 i]
    have hsum_nn : 0 ≤ ∑ i : Fin n, y i * max (hA_herm.eigenvalues i) 0 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hy_nn i) (le_max_right _ _)
    have hprod_le : (∑ i : Fin n, y i * max (hA_herm.eigenvalues i) 0) ^ 2 ≤
        ((1 - 1 / (r : ℝ)) * (n : ℝ) * Real.sqrt t) ^ 2 := by
      have h1 : (∑ i : Fin n, (y i) ^ 2) * ∑ i : Fin n, (max (hA_herm.eigenvalues i) 0) ^ 2 ≤
          t * ((1 - 1 / (r : ℝ)) ^ 2 * (n : ℝ) ^ 2) := by
        have hnn1 : 0 ≤ ∑ i : Fin n, (y i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hnn2 : 0 ≤ ∑ i : Fin n, (max (hA_herm.eigenvalues i) 0) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc (∑ i : Fin n, (y i) ^ 2) * ∑ i : Fin n, (max (hA_herm.eigenvalues i) 0) ^ 2
            ≤ t * ∑ i : Fin n, (max (hA_herm.eigenvalues i) 0) ^ 2 :=
              mul_le_mul_of_nonneg_right hysq_le hnn2
          _ ≤ t * ((1 - 1 / (r : ℝ)) ^ 2 * (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hpos_energy ht_nn
      have h2 : ((1 - 1 / (r : ℝ)) * (n : ℝ) * Real.sqrt t) ^ 2 =
          t * ((1 - 1 / (r : ℝ)) ^ 2 * (n : ℝ) ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt ht_nn]; ring
      linarith
    have hrhs_nn : 0 ≤ (1 - 1 / (r : ℝ)) * (n : ℝ) * Real.sqrt t := by positivity
    have hle_rhs : ∑ i : Fin n, y i * max (hA_herm.eigenvalues i) 0 ≤
        (1 - 1 / (r : ℝ)) * (n : ℝ) * Real.sqrt t :=
      le_of_sq_le_sq_of_nonneg hprod_le hrhs_nn
    linarith
  -- Identity: Re(tr(P * L_Φ)) = 2 m - t d + Re(tr(Qcomp * A)).
  have hPL_id : ((P.P * Φ.laplacian).trace).re = 2 * Φ.totalWeight - t * d + ((Qcomp * A).trace).re := by
    have hL_tr : (Φ.laplacian.trace).re = 2 * Φ.totalWeight := by
      simp only [Matrix.trace, Matrix.diag, MagneticGraph.laplacian, Matrix.of_apply, ↓reduceIte,
        Complex.re_sum, Complex.ofReal_re, MagneticGraph.deg, MagneticGraph.totalWeight]
      ring
    have hmul : P.P * Φ.laplacian = Φ.laplacian - ((d : ℝ) : ℂ) • Qcomp + Qcomp * A := by
      dsimp only [Qcomp, A]
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul]
      abel
    have hQc_tr : (Qcomp.trace).re = t := by
      simp only [Qcomp, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Complex.sub_re,
        Complex.natCast_re, ← OrthoProj.trRe_eq_trace_re, hP_tr, ht_def]
    rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Complex.add_re,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hL_tr, hQc_tr]
    ring
  rw [← hP_L, hPL_id]
  have hkt : (n : ℝ) = k + t := by rw [ht_def]; ring
  have halg := turan_algebraic_bound hk2 ht_nn
  have hdiff : 2 * Φ.totalWeight - t * d + (1 - 1 / (r : ℝ)) * (n : ℝ) * Real.sqrt t -
      (Φ.totalWeight + (1 - 1 / (r : ℝ)) * (k ^ 2 / 2)) =
      (1 - 1 / (r : ℝ)) * ((k + t) * Real.sqrt t - t ^ 2 / 2) := by
    rw [hm_eq, hd_def, hkt]; ring
  have hmul_alg : (1 - 1 / (r : ℝ)) * ((k + t) * Real.sqrt t - t ^ 2 / 2) ≤
      (1 - 1 / (r : ℝ)) *
        (cOpt * k ^ ((4 : ℝ) / 3) + k / 2 +
         7 / (2 : ℝ) ^ ((8 : ℝ) / 3) * k ^ ((2 : ℝ) / 3) + 1 / 2) :=
    mul_le_mul_of_nonneg_left halg h1mr_nn
  linarith

end MagneticBrouwer
