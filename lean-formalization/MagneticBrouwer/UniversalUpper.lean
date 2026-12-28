import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2
import MagneticBrouwer.Pointwise

/-!
# Universal Magnetic Brouwer Upper Bounds (Theorems 1.1(a), 1.1(b), and 1.3(d))

This module defines `[0,1]`-weighted Hermitian contraction-gain (magnetic) graphs
`MagneticGraph n`, their Hermitian Laplacian `MagneticGraph.laplacian`, constructs
the spectral projection onto any `k`-element subset of eigenvalues using Mathlib's
`Matrix.IsHermitian.eigenvectorBasis`, and proves Theorems 1.1(a) and 1.1(b)
directly for eigenvalue sums `∑ i ∈ I, Φ.laplacian_isHermitian.eigenvalues i`.
-/

namespace MagneticBrouwer

open Matrix BigOperators Complex

/-- Helper: Cauchy-Schwarz `(∑ i ∈ s, f i)^2 ≤ s.card * ∑ i ∈ s, (f i)^2`. -/
lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simpa using h

/-- A `[0,1]`-weighted Hermitian contraction-gain (magnetic) graph on `Fin n`. -/
structure MagneticGraph (n : ℕ) where
  w : Fin n → Fin n → ℝ
  w_symm : ∀ u v, w u v = w v u
  w_diag : ∀ u, w u u = 0
  w_nonneg : ∀ u v, 0 ≤ w u v
  w_le_one : ∀ u v, w u v ≤ 1
  φ : Fin n → Fin n → ℂ
  φ_herm : ∀ u v, φ v u = star (φ u v)
  φ_contr : ∀ u v, ‖φ u v‖ ≤ 1

namespace MagneticGraph

variable {n : ℕ} (Φ : MagneticGraph n)

/-- Total edge weight `m = (1/2) ∑_{u, v} w_{uv}`. -/
noncomputable def totalWeight : ℝ := (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, Φ.w u v

/-- Vertex degree `d_u = ∑_v w_{uv}`. -/
def deg (u : Fin n) : ℝ := ∑ v : Fin n, Φ.w u v

/-- The magnetic Laplacian `L_Φ` with diagonal `d_u` and off-diagonal `-w_{uv} φ(u, v)`. -/
def laplacian : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun u v =>
    if u = v then ((Φ.deg u : ℝ) : ℂ) else -((Φ.w u v : ℝ) : ℂ) * Φ.φ u v

lemma laplacian_isHermitian : Φ.laplacian.IsHermitian := by
  ext u v
  simp only [conjTranspose_apply, laplacian, Matrix.of_apply]
  by_cases huv : v = u
  · subst huv
    simp [Complex.star_def]
  · have hvu : u ≠ v := Ne.symm huv
    simp only [huv, hvu, ↓reduceIte]
    rw [star_mul', star_neg, Complex.star_def, Complex.conj_ofReal, Φ.w_symm v u,
      ← Complex.star_def, Φ.φ_herm u v, star_star]

end MagneticGraph

/-- An orthogonal projection `P ∈ M_n(ℂ)`. -/
structure OrthoProj (n : ℕ) where
  P : Matrix (Fin n) (Fin n) ℂ
  herm : P.IsHermitian
  idem : P * P = P

namespace OrthoProj

variable {n : ℕ} (Q : OrthoProj n)

/-- Diagonal entries of a Hermitian projection are real. -/
lemma diag_im_zero (u : Fin n) : (Q.P u u).im = 0 := by
  have h := congr_fun (congr_fun Q.herm u) u
  simp only [conjTranspose_apply, Complex.star_def] at h
  have him := congr_arg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

/-- Real part of the diagonal entry `p_u = Re(P_{uu})`. -/
def p (u : Fin n) : ℝ := (Q.P u u).re

/-- Complementary diagonal entry `q_u = 1 - p_u`. -/
def q (u : Fin n) : ℝ := 1 - Q.p u

/-- `P_{vu} = conj(P_{uv})`. -/
lemma conj_entry (u v : Fin n) : Q.P v u = star (Q.P u v) := by
  have h := congr_fun (congr_fun Q.herm v) u
  simpa [conjTranspose_apply] using h.symm

lemma norm_symm (u v : Fin n) : ‖Q.P v u‖ = ‖Q.P u v‖ := by
  rw [Q.conj_entry u v, norm_star]

/-- Exact row squared-norm identity: `∑_v ‖P_{uv}‖^2 = p_u`. -/
lemma row_norm_sq (u : Fin n) : ∑ v : Fin n, ‖Q.P u v‖ ^ 2 = Q.p u := by
  have hmul := congr_fun (congr_fun Q.idem u) u
  simp only [Matrix.mul_apply] at hmul
  have hre := congr_arg Complex.re hmul
  rw [Complex.re_sum] at hre
  have hterm : ∀ v : Fin n, (Q.P u v * Q.P v u).re = ‖Q.P u v‖ ^ 2 := by
    intro v
    rw [Q.conj_entry u v, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  simp_rw [hterm] at hre
  exact hre

/-- Exact off-diagonal row squared-norm identity: `∑_{v ≠ u} ‖P_{uv}‖^2 = p_u (1 - p_u)`. -/
lemma offdiag_norm_sq (u : Fin n) :
    ∑ v ∈ Finset.univ.erase u, ‖Q.P u v‖ ^ 2 = Q.p u * Q.q u := by
  have hsplit := Finset.add_sum_erase Finset.univ (fun v => ‖Q.P u v‖ ^ 2) (Finset.mem_univ u)
  dsimp only at hsplit
  rw [Q.row_norm_sq u] at hsplit
  have hdiag : ‖Q.P u u‖ ^ 2 = (Q.p u) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Q.diag_im_zero u]
    simp [p, sq]
  rw [hdiag] at hsplit
  unfold q
  linarith

lemma p_nonneg (u : Fin n) : 0 ≤ Q.p u := by
  rw [← Q.row_norm_sq u]
  exact Finset.sum_nonneg fun v _ => sq_nonneg _

lemma p_le_one (u : Fin n) : Q.p u ≤ 1 := by
  have h1 : 0 ≤ Q.p u * (1 - Q.p u) := by
    have := Q.offdiag_norm_sq u
    unfold q at this
    rw [← this]
    exact Finset.sum_nonneg fun v _ => sq_nonneg _
  have h0 := Q.p_nonneg u
  by_contra hgt
  push_neg at hgt
  nlinarith

lemma q_nonneg (u : Fin n) : 0 ≤ Q.q u := by unfold q; linarith [Q.p_le_one u]

lemma q_le_one (u : Fin n) : Q.q u ≤ 1 := by unfold q; linarith [Q.p_nonneg u]

lemma offdiag_eq_zero_of_q_zero {u v : Fin n} (huv : v ≠ u) (hq : Q.q u = 0) :
    Q.P u v = 0 := by
  have hsum : ∑ x ∈ Finset.univ.erase u, ‖Q.P u x‖ ^ 2 = 0 := by
    rw [Q.offdiag_norm_sq u, hq, mul_zero]
  have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv, Finset.mem_univ v⟩
  have hnorm_sq : ‖Q.P u v‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)).mp hsum v hv_mem
  have hnorm : ‖Q.P u v‖ = 0 := sq_eq_zero_iff.mp hnorm_sq
  exact norm_eq_zero.mp hnorm

lemma offdiag_eq_zero_of_either_q_zero {u v : Fin n} (huv : v ≠ u)
    (h : Q.q u = 0 ∨ Q.q v = 0) : ‖Q.P u v‖ = 0 := by
  rcases h with hu | hv
  · simp [Q.offdiag_eq_zero_of_q_zero huv hu]
  · rw [← Q.norm_symm u v]
    simp [Q.offdiag_eq_zero_of_q_zero (Ne.symm huv) hv]

/-- Trace of the projection `k = ∑_u p_u`. -/
def trRe : ℝ := ∑ u : Fin n, Q.p u

lemma trRe_eq_trace_re : Q.trRe = (Q.P.trace).re := by
  simp [trRe, p, Matrix.trace, Matrix.diag]

end OrthoProj

/-- Construct the spectral orthogonal projection onto any subset `I ⊆ Fin n` of
eigenvectors of a Hermitian matrix `H`. -/
noncomputable def spectralProj {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (I : Finset (Fin n)) : OrthoProj n where
  P := Matrix.of fun u v =>
    ∑ i ∈ I, (hH.eigenvectorBasis i : Fin n → ℂ) u * star ((hH.eigenvectorBasis i : Fin n → ℂ) v)
  herm := by
    ext u v
    simp only [conjTranspose_apply, Matrix.of_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  idem := by
    ext u v
    simp only [Matrix.mul_apply, Matrix.of_apply]
    trans ∑ i ∈ I, ∑ j ∈ I,
        ((hH.eigenvectorBasis i : Fin n → ℂ) u * star ((hH.eigenvectorBasis j : Fin n → ℂ) v)) *
        (∑ x : Fin n, star ((hH.eigenvectorBasis i : Fin n → ℂ) x) * (hH.eigenvectorBasis j : Fin n → ℂ) x)
    · simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    · have horth : ∀ i j : Fin n,
          (∑ x : Fin n, star ((hH.eigenvectorBasis i : Fin n → ℂ) x) * (hH.eigenvectorBasis j : Fin n → ℂ) x) =
          if i = j then 1 else 0 := by
        intro i j
        have h := hH.eigenvectorBasis.orthonormal
        rw [orthonormal_iff_ite] at h
        have hij := h i j
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using hij
      simp_rw [horth]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [hi]

lemma spectralProj_trRe {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (I : Finset (Fin n)) :
    (spectralProj hH I).trRe = (I.card : ℝ) := by
  rw [OrthoProj.trRe_eq_trace_re]
  have htr : (spectralProj hH I).P.trace = (I.card : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, spectralProj, Matrix.of_apply]
    rw [Finset.sum_comm]
    have hunit : ∀ i : Fin n,
        ∑ u : Fin n, (hH.eigenvectorBasis i : Fin n → ℂ) u * star ((hH.eigenvectorBasis i : Fin n → ℂ) u) = 1 := by
      intro i
      have h := hH.eigenvectorBasis.orthonormal
      rw [orthonormal_iff_ite] at h
      have hii := h i i
      simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hii
      convert hii using 1
      refine Finset.sum_congr rfl fun u _ => mul_comm _ _
    simp only [← Complex.star_def, hunit, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [htr]
  simp

/-- Exact trace of the spectral projection against `H`:
`Re(tr(P_I * H)) = ∑ i ∈ I, hH.eigenvalues i`. -/
lemma spectralProj_trace_mul {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (I : Finset (Fin n)) :
    (((spectralProj hH I).P * H).trace).re = ∑ i ∈ I, hH.eigenvalues i := by
  have htr : ((spectralProj hH I).P * H).trace = ∑ i ∈ I, (hH.eigenvalues i : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, spectralProj, Matrix.of_apply]
    trans ∑ i ∈ I, ∑ v : Fin n,
        star ((hH.eigenvectorBasis i : Fin n → ℂ) v) *
        (∑ u : Fin n, H v u * (hH.eigenvectorBasis i : Fin n → ℂ) u)
    · trans ∑ u : Fin n, ∑ v : Fin n, ∑ i ∈ I,
          ((hH.eigenvectorBasis i : Fin n → ℂ) u * star ((hH.eigenvectorBasis i : Fin n → ℂ) v)) * H v u
      · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => Finset.sum_mul _ _ _
      · rw [Finset.sum_comm]
        trans ∑ v : Fin n, ∑ i ∈ I, ∑ u : Fin n,
            ((hH.eigenvectorBasis i : Fin n → ℂ) u * star ((hH.eigenvectorBasis i : Fin n → ℂ) v)) * H v u
        · refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => by ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      have heig : ∀ v : Fin n,
          (∑ u : Fin n, H v u * (hH.eigenvectorBasis i : Fin n → ℂ) u) =
          (hH.eigenvalues i : ℂ) * (hH.eigenvectorBasis i : Fin n → ℂ) v := by
        intro v
        have hv := congr_fun (hH.mulVec_eigenvectorBasis i) v
        simpa [Matrix.mulVec, dotProduct, Complex.real_smul] using hv
      simp_rw [heig]
      have hunit :
          ∑ v : Fin n, star ((hH.eigenvectorBasis i : Fin n → ℂ) v) * (hH.eigenvectorBasis i : Fin n → ℂ) v = 1 := by
        have h := hH.eigenvectorBasis.orthonormal
        rw [orthonormal_iff_ite] at h
        have hii := h i i
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using hii
      calc ∑ v : Fin n, star ((hH.eigenvectorBasis i : Fin n → ℂ) v) *
              ((hH.eigenvalues i : ℂ) * (hH.eigenvectorBasis i : Fin n → ℂ) v)
          = (hH.eigenvalues i : ℂ) *
              ∑ v : Fin n, star ((hH.eigenvectorBasis i : Fin n → ℂ) v) * (hH.eigenvectorBasis i : Fin n → ℂ) v := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_; ring
        _ = (hH.eigenvalues i : ℂ) := by rw [hunit, mul_one]
  rw [htr, Complex.re_sum]
  simp

/-- Fundamental trace decomposition (Equation (9) of the paper):
`Re(tr(P * L_Φ)) - m ≤ (1/2) ∑_{u, v} w_{uv} (p_u p_v + 2 ‖P_{uv}‖ - q_u q_v)`. -/
theorem trace_proj_laplacian_sub_weight {n : ℕ} (Φ : MagneticGraph n) (Q : OrthoProj n) :
    ((Q.P * Φ.laplacian).trace).re - Φ.totalWeight ≤
      (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
        Φ.w u v * (Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v) := by
  -- Expand Re(tr(P * L_Φ)) = ∑_u p_u d_u - ∑_{u,v} w_{uv} Re(P_{uv} φ(v,u)).
  have htr : ((Q.P * Φ.laplacian).trace).re =
      ∑ u : Fin n, ∑ v : Fin n,
        Φ.w u v * (Q.p u - (Q.P u v * Φ.φ v u).re) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun v => (Q.P u v * Φ.laplacian v u).re) (Finset.mem_univ u)
    have hsplit2 := Finset.add_sum_erase Finset.univ
      (fun v => Φ.w u v * (Q.p u - (Q.P u v * Φ.φ v u).re)) (Finset.mem_univ u)
    dsimp only at hsplit hsplit2
    rw [← hsplit, ← hsplit2, Φ.w_diag u, zero_mul, zero_add]
    have hdiag : (Q.P u u * Φ.laplacian u u).re = Q.p u * Φ.deg u := by
      simp only [MagneticGraph.laplacian, Matrix.of_apply, ↓reduceIte,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rfl
    rw [hdiag, MagneticGraph.deg, Finset.mul_sum]
    have hdeg_erase := Finset.add_sum_erase Finset.univ
      (fun v => Q.p u * Φ.w u v) (Finset.mem_univ u)
    dsimp only at hdeg_erase
    rw [← hdeg_erase, Φ.w_diag u, mul_zero, zero_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    simp only [MagneticGraph.laplacian, Matrix.of_apply, hvu, ↓reduceIte]
    have hmul : Q.P u v * (-((Φ.w v u : ℝ) : ℂ) * Φ.φ v u) =
        -((Φ.w u v : ℝ) : ℂ) * (Q.P u v * Φ.φ v u) := by
      rw [Φ.w_symm v u]; ring
    rw [hmul, neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  -- Symmetrize ∑_{u,v} w_{uv} p_u = (1/2) ∑_{u,v} w_{uv} (p_u + p_v).
  have hsym_p : ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * Q.p u =
      (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (Q.p u + Q.p v) := by
    have hswap : ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * Q.p v =
        ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * Q.p u := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [Φ.w_symm v u]
    have hadd : ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (Q.p u + Q.p v) =
        (∑ u : Fin n, ∑ v : Fin n, Φ.w u v * Q.p u) +
        (∑ u : Fin n, ∑ v : Fin n, Φ.w u v * Q.p v) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    linarith
  rw [htr, MagneticGraph.totalWeight]
  -- Bound -(P_{uv} φ(v,u)).re ≤ ‖P_{uv}‖ using ‖φ(v,u)‖ ≤ 1.
  have hbound : ∀ u v : Fin n, -(Q.P u v * Φ.φ v u).re ≤ ‖Q.P u v‖ := by
    intro u v
    have h1 : -(Q.P u v * Φ.φ v u).re ≤ ‖Q.P u v * Φ.φ v u‖ := by
      set z := Q.P u v * Φ.φ v u
      have hsq : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        nlinarith [sq_nonneg z.im]
      nlinarith [sq_nonneg (z.re + ‖z‖), norm_nonneg z]
    have h2 : ‖Q.P u v * Φ.φ v u‖ ≤ ‖Q.P u v‖ := by
      rw [norm_mul]
      calc ‖Q.P u v‖ * ‖Φ.φ v u‖ ≤ ‖Q.P u v‖ * 1 :=
            mul_le_mul_of_nonneg_left (Φ.φ_contr v u) (norm_nonneg _)
        _ = ‖Q.P u v‖ := mul_one _
    linarith
  have hstep1 :
      ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (Q.p u - (Q.P u v * Φ.φ v u).re) -
        (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, Φ.w u v
      = (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
          Φ.w u v * (Q.p u + Q.p v - 1 - 2 * (Q.P u v * Φ.φ v u).re) := by
    have h1 : ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (Q.p u - (Q.P u v * Φ.φ v u).re) =
        (∑ u : Fin n, ∑ v : Fin n, Φ.w u v * Q.p u) -
        (∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (Q.P u v * Φ.φ v u).re) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h2 : ∑ u : Fin n, ∑ v : Fin n,
          Φ.w u v * (Q.p u + Q.p v - 1 - 2 * (Q.P u v * Φ.φ v u).re) =
        (∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (Q.p u + Q.p v)) -
        (∑ u : Fin n, ∑ v : Fin n, Φ.w u v) -
        2 * (∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (Q.P u v * Φ.φ v u).re) := by
      have : ∀ u v : Fin n,
          Φ.w u v * (Q.p u + Q.p v - 1 - 2 * (Q.P u v * Φ.φ v u).re) =
          Φ.w u v * (Q.p u + Q.p v) - Φ.w u v - 2 * (Φ.w u v * (Q.P u v * Φ.φ v u).re) := by
        intro u v; ring
      simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith [hsym_p, h1, h2]
  rw [hstep1]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (Φ.w_nonneg u v)
  have hid : Q.p u + Q.p v - 1 = Q.p u * Q.p v - Q.q u * Q.q v := by
    unfold OrthoProj.q; ring
  linarith [hbound u v]

/-- Sum of `‖P_{uv}‖^2 (q_u⁻¹ + q_v⁻¹)` over all `u ≠ v` equals `2 * ∑_{q_u > 0} p_u ≤ 2 k`. -/
lemma offdiag_weighted_sum_le {n : ℕ} (Q : OrthoProj n) :
    (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
      ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹) ≤ Q.trRe := by
  have hsym : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ‖Q.P u v‖ ^ 2 * (Q.q v)⁻¹ =
      ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ‖Q.P u v‖ ^ 2 * (Q.q u)⁻¹ := by
    have h1 : ∀ f : Fin n → Fin n → ℝ,
        ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, f u v =
        ∑ u : Fin n, ∑ v : Fin n, if u = v then 0 else f u v := by
      intro f
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext v; simp [ne_comm]
    rw [h1, h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : v = u
    · subst huv; simp
    · have hvu : u ≠ v := Ne.symm huv
      simp only [huv, hvu, ↓reduceIte]
      rw [Q.norm_symm u v]
  have hsplit : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
        ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹) =
      2 * ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ‖Q.P u v‖ ^ 2 * (Q.q u)⁻¹ := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    linarith [hsym]
  rw [hsplit]
  have hcancel : (1 / 2 : ℝ) * (2 * ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
      ‖Q.P u v‖ ^ 2 * (Q.q u)⁻¹) =
      ∑ u : Fin n, (∑ v ∈ Finset.univ.erase u, ‖Q.P u v‖ ^ 2) * (Q.q u)⁻¹ := by
    simp_rw [← Finset.sum_mul]
    ring
  rw [hcancel, OrthoProj.trRe]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Q.offdiag_norm_sq u]
  by_cases hq : Q.q u = 0
  · simp [hq, Q.p_nonneg u]
  · rw [mul_assoc, mul_inv_cancel₀ hq, mul_one]

/-- Helper: `∑_{u ≠ v} p_u p_v = k^2 - ∑_u p_u^2`. -/
lemma sum_offdiag_pp {n : ℕ} (Q : OrthoProj n) :
    ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, Q.p u * Q.p v =
      Q.trRe ^ 2 - ∑ u : Fin n, Q.p u ^ 2 := by
  have hall : ∑ u : Fin n, ∑ v : Fin n, Q.p u * Q.p v = Q.trRe ^ 2 := by
    rw [OrthoProj.trRe, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
  have hsplit : ∑ u : Fin n, ∑ v : Fin n, Q.p u * Q.p v =
      (∑ u : Fin n, Q.p u ^ 2) +
      (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, Q.p u * Q.p v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    have := Finset.add_sum_erase Finset.univ (fun v => Q.p u * Q.p v) (Finset.mem_univ u)
    rw [← this, sq]
  linarith

/-- **Theorem 1.1(a) (Parametric Form, Equation (1)).**
For every `[0,1]`-weighted Hermitian contraction-gain graph `Φ`, every rank-`k`
orthogonal projection `Q`, and every `β ≥ 1`,
`Re(tr(Q * L_Φ)) ≤ m + (1 + 1/(8β(2β - 1))) * (k^2 / 2) * (1 - 1/n) + β k`
(for `n ≥ 1`; and without the `(1 - 1/n)` factor for all `n`). -/
theorem theorem_1_1_a_parametric_proj {n : ℕ} (Φ : MagneticGraph n) (Q : OrthoProj n)
    {β : ℝ} (hβ : 1 ≤ β) :
    ((Q.P * Φ.laplacian).trace).re ≤
      Φ.totalWeight +
      (1 + 1 / (8 * β * (2 * β - 1))) * ((Q.trRe ^ 2 - ∑ u : Fin n, Q.p u ^ 2) / 2) +
      β * Q.trRe := by
  have hdecomp := trace_proj_laplacian_sub_weight Φ Q
  have hpw : ∑ u : Fin n, ∑ v : Fin n,
        Φ.w u v * (Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v) ≤
      (1 + 1 / (8 * β * (2 * β - 1))) *
        (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, Q.p u * Q.p v) +
      β * (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹)) := by
    have herase : ∀ f : Fin n → Fin n → ℝ,
        ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * f u v =
        ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, Φ.w u v * f u v := by
      intro f
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 := Finset.add_sum_erase Finset.univ (fun v => Φ.w u v * f u v) (Finset.mem_univ u)
      dsimp only at h1
      rw [← h1, Φ.w_diag u, zero_mul, zero_add]
    rw [herase]
    have hsplit : (1 + 1 / (8 * β * (2 * β - 1))) *
          (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, Q.p u * Q.p v) +
        β * (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹)) =
        ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
          ((1 + 1 / (8 * β * (2 * β - 1))) * (Q.p u * Q.p v) +
           β * ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hsplit]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv => ?_
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    have hlem := pointwise_basic hβ (Q.p_nonneg u) (Q.p_le_one u)
      (Q.p_nonneg v) (Q.p_le_one v) (norm_nonneg (Q.P u v))
      (fun h => Q.offdiag_eq_zero_of_either_q_zero hvu h)
    have h1 : Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v ≤
        (1 + 1 / (8 * β * (2 * β - 1))) * (Q.p u * Q.p v) +
        β * ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹) := by
      unfold OrthoProj.q at *
      linarith
    have hrhs_nn : 0 ≤ (1 + 1 / (8 * β * (2 * β - 1))) * (Q.p u * Q.p v) +
        β * ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹) := by
      have hden : 0 < 8 * β * (2 * β - 1) := by nlinarith
      have hpu := Q.p_nonneg u
      have hpv := Q.p_nonneg v
      have hqu := Q.q_nonneg u
      have hqv := Q.q_nonneg v
      positivity
    calc Φ.w u v * (Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v)
        ≤ Φ.w u v * ((1 + 1 / (8 * β * (2 * β - 1))) * (Q.p u * Q.p v) +
            β * ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹)) :=
          mul_le_mul_of_nonneg_left h1 (Φ.w_nonneg u v)
      _ ≤ 1 * ((1 + 1 / (8 * β * (2 * β - 1))) * (Q.p u * Q.p v) +
            β * ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹)) :=
          mul_le_mul_of_nonneg_right (Φ.w_le_one u v) hrhs_nn
      _ = _ := one_mul _
  have hoff := offdiag_weighted_sum_le Q
  have hpp := sum_offdiag_pp Q
  have hβpos : 0 ≤ β := by linarith
  rw [hpp] at hpw
  have hβ_hoff := mul_le_mul_of_nonneg_left hoff hβpos
  have hhalf := mul_le_mul_of_nonneg_left hpw (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hrew1 : (1 / 2 : ℝ) *
      ((1 + 1 / (8 * β * (2 * β - 1))) * (Q.trRe ^ 2 - ∑ u : Fin n, Q.p u ^ 2) +
       β * ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹)) =
      (1 + 1 / (8 * β * (2 * β - 1))) * ((Q.trRe ^ 2 - ∑ u : Fin n, Q.p u ^ 2) / 2) +
      β * ((1 / 2 : ℝ) * ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
        ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹)) := by ring
  linarith

/-- **Theorem 1.1(a) (Clean All-`k` Bound for Eigenvalue Sums, Equation (2)).**
For every `[0,1]`-weighted Hermitian contraction-gain graph `Φ` of order `n` and
every nonempty subset `I ⊆ Fin n` of size `k = I.card ≥ 1`,
`∑ i ∈ I, λ_i(L_Φ) < m + k(k + 1)/2 + cOpt * k^(4/3)`. -/
theorem theorem_1_1_a_eigenvalues {n : ℕ} (Φ : MagneticGraph n) (I : Finset (Fin n))
    (hk : 1 ≤ I.card) :
    ∑ i ∈ I, Φ.laplacian_isHermitian.eigenvalues i <
      Φ.totalWeight + (I.card : ℝ) * ((I.card : ℝ) + 1) / 2 +
      cOpt * (I.card : ℝ) ^ ((4 : ℝ) / 3) := by
  set Q := spectralProj Φ.laplacian_isHermitian I
  have htr : Q.trRe = (I.card : ℝ) := spectralProj_trRe Φ.laplacian_isHermitian I
  have hsum : ((Q.P * Φ.laplacian).trace).re = ∑ i ∈ I, Φ.laplacian_isHermitian.eigenvalues i :=
    spectralProj_trace_mul Φ.laplacian_isHermitian I
  rw [← hsum]
  have hsq_nn : 0 ≤ ∑ u : Fin n, Q.p u ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg _
  by_cases hk1 : I.card = 1
  · have hbase := theorem_1_1_a_parametric_proj Φ Q (β := 1) (le_refl 1)
    rw [htr] at hbase
    rw [hk1] at hbase ⊢
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at hbase ⊢
    have h25 := k1_gap_lt_cOpt
    nlinarith
  · have hk2 : 2 ≤ (I.card : ℝ) := by
      have : 2 ≤ I.card := by omega
      exact_mod_cast this
    have hk_pos : (0 : ℝ) < (I.card : ℝ) := by linarith
    obtain ⟨β, hβ1, hopt⟩ := param_opt_clean (γ := 1) (k := (I.card : ℝ))
      zero_lt_one hk_pos (by linarith)
    have hbase := theorem_1_1_a_parametric_proj Φ Q hβ1
    rw [htr] at hbase
    have hfac : 0 < 1 + 1 / (8 * β * (2 * β - 1)) := by
      have : 0 < 8 * β * (2 * β - 1) := by nlinarith
      positivity
    have hdrop : (1 + 1 / (8 * β * (2 * β - 1))) * (((I.card : ℝ) ^ 2 - ∑ u : Fin n, Q.p u ^ 2) / 2) ≤
        (1 + 1 / (8 * β * (2 * β - 1))) * ((I.card : ℝ) ^ 2 / 2) := by
      nlinarith
    have hrew : (1 + 1 / (8 * β * (2 * β - 1))) * ((I.card : ℝ) ^ 2 / 2) =
        (I.card : ℝ) ^ 2 / 2 + 1 * (I.card : ℝ) ^ 2 / (16 * β * (2 * β - 1)) := by
      have hβ0 : β ≠ 0 := by linarith
      have h2β1 : 2 * β - 1 ≠ 0 := by linarith
      field_simp [hβ0, h2β1]
      ring
    simp only [Real.one_rpow, mul_one] at hopt
    nlinarith

/-- **Theorem 1.1(b) (Shifted Parametric Bound, Equation (3)).**
For every `[0,1]`-weighted Hermitian contraction-gain graph `Φ`, every orthogonal
projection `Q`, and every `β ≥ 5/4`,
`Re(tr(Q * L_Φ)) ≤ m + k^2 / 2 + ((2β - 1) / (64 β^2 (β - 1))) k^2 + (β - 1/2) k`. -/
theorem theorem_1_1_b_parametric_proj {n : ℕ} (Φ : MagneticGraph n) (Q : OrthoProj n)
    {β : ℝ} (hβ : 5 / 4 ≤ β) :
    ((Q.P * Φ.laplacian).trace).re ≤
      Φ.totalWeight + Q.trRe ^ 2 / 2 +
      (2 * β - 1) / (64 * β ^ 2 * (β - 1)) * Q.trRe ^ 2 +
      (β - 1 / 2) * Q.trRe := by
  have hdecomp := trace_proj_laplacian_sub_weight Φ Q
  set α := (2 * β - 1) / (32 * β ^ 2 * (β - 1)) with hα_def
  have hα_pos : 0 < α := by
    rw [hα_def]
    have h1 : 0 < 2 * β - 1 := by linarith
    have h2 : 0 < 32 * β ^ 2 * (β - 1) := by nlinarith
    exact div_pos h1 h2
  have hpw : ∑ u : Fin n, ∑ v : Fin n,
        Φ.w u v * (Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v) ≤
      (1 + α) * (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, Q.p u * Q.p v) +
      ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
        (shiftedWeight β (Q.q u) + shiftedWeight β (Q.q v)) * ‖Q.P u v‖ ^ 2 := by
    have herase : ∀ f : Fin n → Fin n → ℝ,
        ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * f u v =
        ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, Φ.w u v * f u v := by
      intro f
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 := Finset.add_sum_erase Finset.univ (fun v => Φ.w u v * f u v) (Finset.mem_univ u)
      dsimp only at h1
      rw [← h1, Φ.w_diag u, zero_mul, zero_add]
    rw [herase]
    have hsplit : (1 + α) * (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, Q.p u * Q.p v) +
        ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
          (shiftedWeight β (Q.q u) + shiftedWeight β (Q.q v)) * ‖Q.P u v‖ ^ 2 =
        ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
          ((1 + α) * (Q.p u * Q.p v) +
           (shiftedWeight β (Q.q u) + shiftedWeight β (Q.q v)) * ‖Q.P u v‖ ^ 2) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [hsplit]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv => ?_
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    have hlem := pointwise_shifted hβ (Q.p_nonneg u) (Q.p_le_one u)
      (Q.p_nonneg v) (Q.p_le_one v) (norm_nonneg (Q.P u v))
      (fun h => Q.offdiag_eq_zero_of_either_q_zero hvu h)
    have h1 : Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v ≤
        (1 + α) * (Q.p u * Q.p v) +
        (shiftedWeight β (Q.q u) + shiftedWeight β (Q.q v)) * ‖Q.P u v‖ ^ 2 := by
      unfold OrthoProj.q at *
      linarith
    have hrhs_nn : 0 ≤ (1 + α) * (Q.p u * Q.p v) +
        (shiftedWeight β (Q.q u) + shiftedWeight β (Q.q v)) * ‖Q.P u v‖ ^ 2 := by
      have hfu := shiftedWeight_nonneg hβ (Q.q_nonneg u) (Q.q_le_one u)
      have hfv := shiftedWeight_nonneg hβ (Q.q_nonneg v) (Q.q_le_one v)
      have hpu := Q.p_nonneg u
      have hpv := Q.p_nonneg v
      positivity
    calc Φ.w u v * (Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v)
        ≤ Φ.w u v * ((1 + α) * (Q.p u * Q.p v) +
            (shiftedWeight β (Q.q u) + shiftedWeight β (Q.q v)) * ‖Q.P u v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (Φ.w_nonneg u v)
      _ ≤ 1 * ((1 + α) * (Q.p u * Q.p v) +
            (shiftedWeight β (Q.q u) + shiftedWeight β (Q.q v)) * ‖Q.P u v‖ ^ 2) :=
          mul_le_mul_of_nonneg_right (Φ.w_le_one u v) hrhs_nn
      _ = _ := one_mul _
  -- Evaluate the shifted off-diagonal sum and cancel -(1/2) ∑ p_u^2!
  have hshift_cancel :
      (1 / 2 : ℝ) * (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
        (shiftedWeight β (Q.q u) + shiftedWeight β (Q.q v)) * ‖Q.P u v‖ ^ 2) -
      (1 / 2 : ℝ) * ∑ u : Fin n, Q.p u ^ 2 ≤ (β - 1 / 2) * Q.trRe := by
    have hsym : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
          shiftedWeight β (Q.q v) * ‖Q.P u v‖ ^ 2 =
        ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
          shiftedWeight β (Q.q u) * ‖Q.P u v‖ ^ 2 := by
      have h1 : ∀ f : Fin n → Fin n → ℝ,
          ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, f u v =
          ∑ u : Fin n, ∑ v : Fin n, if u = v then 0 else f u v := by
        intro f
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v; simp [ne_comm]
      rw [h1, h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : v = u
      · subst huv; simp
      · have hvu : u ≠ v := Ne.symm huv
        simp only [huv, hvu, ↓reduceIte]
        rw [Q.norm_symm u v]
    have hdouble : (1 / 2 : ℝ) * (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
          (shiftedWeight β (Q.q u) + shiftedWeight β (Q.q v)) * ‖Q.P u v‖ ^ 2) =
        ∑ u : Fin n, shiftedWeight β (Q.q u) * (Q.p u * Q.q u) := by
      have hadd : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
            (shiftedWeight β (Q.q u) + shiftedWeight β (Q.q v)) * ‖Q.P u v‖ ^ 2 =
          2 * ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
            shiftedWeight β (Q.q u) * ‖Q.P u v‖ ^ 2 := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        linarith [hsym]
      rw [hadd]
      have hfactor : (1 / 2 : ℝ) * (2 * ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
          shiftedWeight β (Q.q u) * ‖Q.P u v‖ ^ 2) =
          ∑ u : Fin n, shiftedWeight β (Q.q u) * ∑ v ∈ Finset.univ.erase u, ‖Q.P u v‖ ^ 2 := by
        simp_rw [← Finset.mul_sum]
        ring
      rw [hfactor]
      refine Finset.sum_congr rfl fun u _ => by rw [Q.offdiag_norm_sq u]
    rw [hdouble, OrthoProj.trRe, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hq : Q.q u = 0
    · simp only [shiftedWeight, hq, ↓reduceIte, mul_zero, zero_mul, zero_sub]
      have hp1 : Q.p u = 1 := by unfold OrthoProj.q at hq; linarith
      rw [hp1]; linarith
    · unfold shiftedWeight
      rw [if_neg hq]
      have hid : (β / Q.q u - 1 / 2) * (Q.p u * Q.q u) - 1 / 2 * Q.p u ^ 2 =
          (β - 1 / 2) * Q.p u := by
        have hqp : Q.q u = 1 - Q.p u := rfl
        field_simp
        rw [hqp]
        ring
      linarith
  have hpp := sum_offdiag_pp Q
  have hsq_nn : 0 ≤ ∑ u : Fin n, Q.p u ^ 2 := Finset.sum_nonneg fun u _ => sq_nonneg _
  have hαhalf : α / 2 = (2 * β - 1) / (64 * β ^ 2 * (β - 1)) := by
    rw [hα_def, div_div]; congr 1; ring
  nlinarith

/-- **Theorem 1.1(b) (Sharpened Third-Order Bound for Eigenvalue Sums, Equation (4)).**
For every `[0,1]`-weighted Hermitian contraction-gain graph `Φ` of order `n` and
every subset `I ⊆ Fin n` of size `k = I.card ≥ 16`,
`∑ i ∈ I, λ_i(L_Φ) ≤ m + k^2/2 + cOpt * k^(4/3) - k/4 + 46 k^(4/3) / (3 * 2^(7/3) * (2^(7/3) k^(2/3) - 46/3))`. -/
theorem theorem_1_1_b_eigenvalues {n : ℕ} (Φ : MagneticGraph n) (I : Finset (Fin n))
    (hk : 16 ≤ I.card) :
    ∑ i ∈ I, Φ.laplacian_isHermitian.eigenvalues i ≤
      Φ.totalWeight + (I.card : ℝ) ^ 2 / 2 +
      cOpt * (I.card : ℝ) ^ ((4 : ℝ) / 3) - (I.card : ℝ) / 4 +
      46 * (I.card : ℝ) ^ ((4 : ℝ) / 3) /
        (3 * (2 : ℝ) ^ ((7 : ℝ) / 3) *
          ((2 : ℝ) ^ ((7 : ℝ) / 3) * (I.card : ℝ) ^ ((2 : ℝ) / 3) - 46 / 3)) := by
  set Q := spectralProj Φ.laplacian_isHermitian I
  have htr : Q.trRe = (I.card : ℝ) := spectralProj_trRe Φ.laplacian_isHermitian I
  have hsum : ((Q.P * Φ.laplacian).trace).re = ∑ i ∈ I, Φ.laplacian_isHermitian.eigenvalues i :=
    spectralProj_trace_mul Φ.laplacian_isHermitian I
  rw [← hsum]
  have hkR : (16 : ℝ) ≤ (I.card : ℝ) := by exact_mod_cast hk
  obtain ⟨β, hβ, hopt⟩ := param_opt_shifted hkR
  have hbase := theorem_1_1_b_parametric_proj Φ Q hβ
  rw [htr] at hbase
  linarith

/-- **Motzkin-Straus Inequality (1965), Purely Combinatorial Proof.**
For any `r ≥ 1`, any `[0,1]`-weighted symmetric zero-diagonal `K_{r+1}`-free graph `Φ`,
and any nonnegative vertex weights `p : Fin n → ℝ`,
`∑ u, ∑ v, Φ.w u v * (p u * p v) ≤ (1 - 1/r) * (∑ u, p u)^2`. -/
theorem motzkin_straus {n r : ℕ} (hr : 1 ≤ r) (Φ : MagneticGraph n)
    (hKr1 : ∀ s : Finset (Fin n), s.card = r + 1 →
      ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ Φ.w u v = 0)
    (p : Fin n → ℝ) (hp : ∀ u, 0 ≤ p u) :
    ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (p u * p v) ≤
      (1 - 1 / (r : ℝ)) * (∑ u : Fin n, p u) ^ 2 := by
  let A : Fin n → Fin n → ℝ := fun u v => if Φ.w u v = 0 then 0 else 1
  have hA_symm : ∀ u v, A u v = A v u := fun u v => by simp only [A, Φ.w_symm u v]
  have hA_diag : ∀ u, A u u = 0 := fun u => by simp [A, Φ.w_diag u]
  have hw_le_A : ∀ u v, Φ.w u v ≤ A u v := fun u v => by
    dsimp only [A]
    by_cases h : Φ.w u v = 0
    · simp [h]
    · simp [h, Φ.w_le_one u v]
  suffices hA_bound : ∀ m : ℕ, ∀ q : Fin n → ℝ, (∀ u, 0 ≤ q u) →
      (Finset.univ.filter (fun u => q u ≠ 0)).card ≤ m →
      ∑ u : Fin n, ∑ v : Fin n, A u v * (q u * q v) ≤
        (1 - 1 / (r : ℝ)) * (∑ u : Fin n, q u) ^ 2 by
    have h1 : ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (p u * p v) ≤
        ∑ u : Fin n, ∑ v : Fin n, A u v * (p u * p v) :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_right (hw_le_A u v) (mul_nonneg (hp u) (hp v))
    exact le_trans h1 (hA_bound n p hp (by
      calc (Finset.univ.filter (fun u => p u ≠ 0)).card ≤ Finset.univ.card := Finset.card_filter_le _ _
        _ = n := by simp))
  intro m
  induction m with
  | zero =>
    intro q hq hcard
    have hq0 : ∀ u, q u = 0 := by
      intro u
      by_contra hne
      have hmem : u ∈ Finset.univ.filter (fun x => q x ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩
      have hpos : 0 < (Finset.univ.filter (fun x => q x ≠ 0)).card := Finset.card_pos.mpr ⟨u, hmem⟩
      omega
    simp [hq0]
  | succ m ih =>
    intro q hq hcard
    set S := Finset.univ.filter (fun u => q u ≠ 0) with hS_def
    by_cases hnonadj : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ Φ.w u v = 0
    · -- Shift weight from v to u or from u to v, strictly reducing support size!
      rcases hnonadj with ⟨u, hu, v, hv, huv, hw0⟩
      have hAuv : A u v = 0 := by simp [A, hw0]
      have hAvu : A v u = 0 := by rw [hA_symm]; exact hAuv
      set Du := ∑ x : Fin n, A u x * q x
      set Dv := ∑ x : Fin n, A v x * q x
      have hshift : ∀ (u0 v0 : Fin n), u0 ∈ S → v0 ∈ S → u0 ≠ v0 → A u0 v0 = 0 →
          (∑ x : Fin n, A v0 x * q x) ≤ (∑ x : Fin n, A u0 x * q x) →
          ∑ x : Fin n, ∑ y : Fin n, A x y * (q x * q y) ≤
            (1 - 1 / (r : ℝ)) * (∑ x : Fin n, q x) ^ 2 := by
        intro u0 v0 hu0 hv0 huv0 hA0 hDle
        let q' : Fin n → ℝ := fun x =>
          if x = u0 then q u0 + q v0 else if x = v0 then 0 else q x
        have hq'_nn : ∀ x, 0 ≤ q' x := fun x => by
          dsimp only [q']
          by_cases h1 : x = u0
          · rw [if_pos h1]; linarith [hq u0, hq v0]
          · rw [if_neg h1]
            by_cases h2 : x = v0
            · rw [if_pos h2]
            · rw [if_neg h2]; exact hq x
        have hq'_sum : ∑ x : Fin n, q' x = ∑ x : Fin n, q x := by
          have h1 := Finset.add_sum_erase Finset.univ q' (Finset.mem_univ u0)
          have hv_m : v0 ∈ Finset.univ.erase u0 := Finset.mem_erase.mpr ⟨Ne.symm huv0, Finset.mem_univ v0⟩
          have h2 := Finset.add_sum_erase (Finset.univ.erase u0) q' hv_m
          have h3 := Finset.add_sum_erase Finset.univ q (Finset.mem_univ u0)
          have h4 := Finset.add_sum_erase (Finset.univ.erase u0) q hv_m
          have hrest : ∑ x ∈ (Finset.univ.erase u0).erase v0, q' x =
              ∑ x ∈ (Finset.univ.erase u0).erase v0, q x := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hx1 : x ≠ v0 := (Finset.mem_erase.mp hx).1
            have hx2 : x ≠ u0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [q', hx1, hx2]
          have hqu0 : q' u0 = q u0 + q v0 := by simp [q']
          have hqv0 : q' v0 = 0 := by simp [q', Ne.symm huv0]
          linarith
        have hq'_supp : (Finset.univ.filter (fun x => q' x ≠ 0)).card ≤ m := by
          have hsub : Finset.univ.filter (fun x => q' x ≠ 0) ⊆ S.erase v0 := by
            intro x hx
            have hxne : q' x ≠ 0 := (Finset.mem_filter.mp hx).2
            have hxv : x ≠ v0 := by
              intro h; subst h; simp [q', Ne.symm huv0] at hxne
            refine Finset.mem_erase.mpr ⟨hxv, ?_⟩
            by_cases hxu : x = u0
            · subst hxu; exact hu0
            · simp [q', hxu, hxv] at hxne
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxne⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem hv0] at hc
          omega
        -- Exact algebraic difference: f(q') - f(q) = 2 * q v0 * (Du0 - Dv0) ≥ 0!
        have hf_diff : ∑ x : Fin n, ∑ y : Fin n, A x y * (q' x * q' y) -
            ∑ x : Fin n, ∑ y : Fin n, A x y * (q x * q y) =
            2 * q v0 * ((∑ x : Fin n, A u0 x * q x) - (∑ x : Fin n, A v0 x * q x)) := by
          let δ : Fin n → ℝ := fun x =>
            if x = u0 then q v0 else if x = v0 then -q v0 else 0
          have hq'_eq : ∀ x, q' x = q x + δ x := fun x => by
            dsimp only [q', δ]
            by_cases h1 : x = u0
            · subst h1; simp
            · by_cases h2 : x = v0
              · subst h2; simp [h1]
              · simp [h1, h2]
          have hbilin : ∑ x : Fin n, ∑ y : Fin n, A x y * (q' x * q' y) -
              ∑ x : Fin n, ∑ y : Fin n, A x y * (q x * q y) =
              2 * (∑ x : Fin n, ∑ y : Fin n, A x y * (δ x * q y)) +
              ∑ x : Fin n, ∑ y : Fin n, A x y * (δ x * δ y) := by
            have hswap : ∑ x : Fin n, ∑ y : Fin n, A x y * (q x * δ y) =
                ∑ x : Fin n, ∑ y : Fin n, A x y * (δ x * q y) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
              rw [hA_symm y x]; ring
            have hexp : ∑ x : Fin n, ∑ y : Fin n, A x y * (q' x * q' y) =
                (∑ x : Fin n, ∑ y : Fin n, A x y * (q x * q y)) +
                (∑ x : Fin n, ∑ y : Fin n, A x y * (δ x * q y)) +
                (∑ x : Fin n, ∑ y : Fin n, A x y * (q x * δ y)) +
                (∑ x : Fin n, ∑ y : Fin n, A x y * (δ x * δ y)) := by
              simp_rw [hq'_eq]
              have : ∀ x y : Fin n, A x y * ((q x + δ x) * (q y + δ y)) =
                  A x y * (q x * q y) + A x y * (δ x * q y) +
                  A x y * (q x * δ y) + A x y * (δ x * δ y) := fun x y => by ring
              simp_rw [this, Finset.sum_add_distrib]
            linarith
          have hδδ : ∑ x : Fin n, ∑ y : Fin n, A x y * (δ x * δ y) = 0 := by
            refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
            by_cases hx1 : x = u0
            · rw [hx1]
              by_cases hy1 : y = u0
              · rw [hy1, hA_diag]; ring
              · by_cases hy2 : y = v0
                · rw [hy2, hA0]; ring
                · simp [δ, hy1, hy2]
            · by_cases hx2 : x = v0
              · rw [hx2]
                by_cases hy1 : y = u0
                · rw [hy1, hA_symm v0 u0, hA0]; ring
                · by_cases hy2 : y = v0
                  · rw [hy2, hA_diag]; ring
                  · simp [δ, hy1, hy2]
              · simp [δ, hx1, hx2]
          have hδq : ∑ x : Fin n, ∑ y : Fin n, A x y * (δ x * q y) =
              q v0 * ((∑ y : Fin n, A u0 y * q y) - (∑ y : Fin n, A v0 y * q y)) := by
            have h1 := Finset.add_sum_erase Finset.univ
              (fun x => ∑ y : Fin n, A x y * (δ x * q y)) (Finset.mem_univ u0)
            have hv_m : v0 ∈ Finset.univ.erase u0 := Finset.mem_erase.mpr ⟨Ne.symm huv0, Finset.mem_univ v0⟩
            have h2 := Finset.add_sum_erase (Finset.univ.erase u0)
              (fun x => ∑ y : Fin n, A x y * (δ x * q y)) hv_m
            have hrest : ∑ x ∈ (Finset.univ.erase u0).erase v0, ∑ y : Fin n, A x y * (δ x * q y) = 0 := by
              refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => ?_
              have hx1 : x ≠ v0 := (Finset.mem_erase.mp hx).1
              have hx2 : x ≠ u0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              simp [δ, hx1, hx2]
            have htu : ∑ y : Fin n, A u0 y * (δ u0 * q y) = q v0 * ∑ y : Fin n, A u0 y * q y := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by simp [δ]; ring
            have htv : ∑ y : Fin n, A v0 y * (δ v0 * q y) = -(q v0 * ∑ y : Fin n, A v0 y * q y) := by
              rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun y _ => by simp [δ, Ne.symm huv0]; ring
            linarith
          linarith
        have hih := ih q' hq'_nn hq'_supp
        rw [hq'_sum] at hih
        have hprod_nn : 0 ≤ 2 * q v0 * ((∑ x : Fin n, A u0 x * q x) - (∑ x : Fin n, A v0 x * q x)) :=
          mul_nonneg (mul_nonneg zero_le_two (hq v0)) (sub_nonneg.mpr hDle)
        linarith
      rcases le_total Dv Du with h | h
      · exact hshift u v hu hv huv hAuv h
      · exact hshift v u hv hu (Ne.symm huv) hAvu h
    · -- Every pair u ≠ v in S has Φ.w u v ≠ 0, so S is a clique of size ≤ r!
      push_neg at hnonadj
      have hS_le_r : S.card ≤ r := by
        by_contra hgt
        push_neg at hgt
        obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (by omega : r + 1 ≤ S.card)
        obtain ⟨u, huT, v, hvT, huv, hw0⟩ := hKr1 T hT_card
        exact hnonadj u (hT_sub huT) v (hT_sub hvT) huv hw0
      by_cases hS0 : S.card = 0
      · have hq0 : ∀ u, q u = 0 := by
          intro u; by_contra hne
          have hpos : 0 < S.card := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩⟩
          omega
        simp [hq0]
      · have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
          have : 0 < S.card := Nat.pos_of_ne_zero hS0
          exact_mod_cast this
        have hS_le_rR : (S.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hS_le_r
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        have hsum_S : ∑ u : Fin n, q u = ∑ u ∈ S, q u := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => q u ≠ 0) q]
          have h0 : ∑ u ∈ Finset.univ.filter (fun u => ¬ q u ≠ 0), q u = 0 :=
            Finset.sum_eq_zero fun u hu => by simpa using (Finset.mem_filter.mp hu).2
          linarith
        have hA_le_clique : ∑ u : Fin n, ∑ v : Fin n, A u v * (q u * q v) ≤
            (∑ u ∈ S, q u) ^ 2 - ∑ u ∈ S, (q u) ^ 2 := by
          have hall : (∑ u : Fin n, q u) ^ 2 - ∑ u : Fin n, (q u) ^ 2 =
              ∑ u : Fin n, ∑ v : Fin n, (if u = v then (0 : ℝ) else 1) * (q u * q v) := by
            have hsq1 : (∑ u : Fin n, q u) ^ 2 = ∑ u : Fin n, ∑ v : Fin n, q u * q v := by
              rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _
            have hsplit : ∑ u : Fin n, ∑ v : Fin n, q u * q v =
                (∑ u : Fin n, (q u) ^ 2) +
                ∑ u : Fin n, ∑ v : Fin n, (if u = v then (0 : ℝ) else 1) * (q u * q v) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun u _ => ?_
              have h1 := Finset.add_sum_erase Finset.univ (fun v => q u * q v) (Finset.mem_univ u)
              have h2 := Finset.add_sum_erase Finset.univ
                (fun v => (if u = v then (0 : ℝ) else 1) * (q u * q v)) (Finset.mem_univ u)
              dsimp only at h1 h2
              rw [← h1, ← h2, if_pos rfl, zero_mul, zero_add, sq]
              congr 1
              refine Finset.sum_congr rfl fun v hv => ?_
              have huv : u ≠ v := Ne.symm (Finset.mem_erase.mp hv).1
              simp [huv]
            linarith
          have hsum_sq_S : ∑ u : Fin n, (q u) ^ 2 = ∑ u ∈ S, (q u) ^ 2 := by
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u => q u ≠ 0) (fun u => (q u) ^ 2)]
            have h0 : ∑ u ∈ Finset.univ.filter (fun u => ¬ q u ≠ 0), (q u) ^ 2 = 0 :=
              Finset.sum_eq_zero fun u hu => by
                have : q u = 0 := by simpa using (Finset.mem_filter.mp hu).2
                simp [this]
            linarith
          rw [← hsum_S, ← hsum_sq_S, hall]
          refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hq u) (hq v))
          by_cases huv : u = v
          · subst huv; simp [hA_diag]
          · simp only [huv, ↓reduceIte, A]
            by_cases h0 : Φ.w u v = 0 <;> simp [h0]
        have hcs := sq_sum_le_card_mul_sum_sq S q
        have hdiv : (∑ u ∈ S, q u) ^ 2 / (r : ℝ) ≤ ∑ u ∈ S, (q u) ^ 2 := by
          have h1 : (∑ u ∈ S, q u) ^ 2 / (S.card : ℝ) ≤ ∑ u ∈ S, (q u) ^ 2 := by
            rw [div_le_iff₀ hS_pos]; linarith
          have h2 : (∑ u ∈ S, q u) ^ 2 / (r : ℝ) ≤ (∑ u ∈ S, q u) ^ 2 / (S.card : ℝ) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hS_pos hS_le_rR
          linarith
        rw [← hsum_S] at hA_le_clique hdiv
        have hrew : (1 - 1 / (r : ℝ)) * (∑ u : Fin n, q u) ^ 2 =
            (∑ u : Fin n, q u) ^ 2 - (∑ u : Fin n, q u) ^ 2 / (r : ℝ) := by ring
        linarith

/-- **Theorem 1.3(d) (`K_{r+1}`-Free Magnetic Graphs via Motzkin-Straus).**
For every `r ≥ 2`, every `[0,1]`-weighted `K_{r+1}`-free magnetic graph `Φ`, and every
subset `I ⊆ Fin n` of size `k = I.card` satisfying `(1 - 1/r) * k ≥ 2`,
`∑ i ∈ I, λ_i(L_Φ) < m + (1 - 1/r) * k^2 / 2 + cOpt * (1 - 1/r)^(1/3) * k^(4/3) + k / 2`. -/
theorem theorem_1_3_d_kr1_free {n r : ℕ} (hr : 2 ≤ r) (Φ : MagneticGraph n)
    (hKr1 : ∀ s : Finset (Fin n), s.card = r + 1 →
      ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ Φ.w u v = 0)
    (I : Finset (Fin n)) (hk : 2 ≤ (1 - 1 / (r : ℝ)) * (I.card : ℝ)) :
    let γ : ℝ := 1 - 1 / (r : ℝ)
    let k : ℝ := (I.card : ℝ)
    ∑ i ∈ I, Φ.laplacian_isHermitian.eigenvalues i <
      Φ.totalWeight + γ * k ^ 2 / 2 + cOpt * γ ^ ((1 : ℝ) / 3) * k ^ ((4 : ℝ) / 3) + k / 2 := by
  intro γ k
  have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hγ_pos : 0 < γ := by
    dsimp only [γ]
    rw [sub_pos, div_lt_one hr_pos]; linarith
  have hk_pos : 0 < k := by
    by_contra h
    push_neg at h
    have : γ * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hγ_pos) h
    dsimp only [γ, k] at this
    linarith
  obtain ⟨β, hβ1, hopt⟩ := param_opt_clean hγ_pos hk_pos hk
  set Q := spectralProj Φ.laplacian_isHermitian I
  have htr : Q.trRe = k := spectralProj_trRe Φ.laplacian_isHermitian I
  have hsum : ((Q.P * Φ.laplacian).trace).re = ∑ i ∈ I, Φ.laplacian_isHermitian.eigenvalues i :=
    spectralProj_trace_mul Φ.laplacian_isHermitian I
  rw [← hsum]
  have hdecomp := trace_proj_laplacian_sub_weight Φ Q
  have hms := motzkin_straus hr1 Φ hKr1 Q.p Q.p_nonneg
  rw [show ∑ u : Fin n, Q.p u = k from htr] at hms
  have hpw : ∑ u : Fin n, ∑ v : Fin n,
        Φ.w u v * (Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v) ≤
      (1 + 1 / (8 * β * (2 * β - 1))) * (∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (Q.p u * Q.p v)) +
      β * (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹)) := by
    have herase : ∀ f : Fin n → Fin n → ℝ,
        ∑ u : Fin n, ∑ v : Fin n, Φ.w u v * f u v =
        ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, Φ.w u v * f u v := by
      intro f
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 := Finset.add_sum_erase Finset.univ (fun v => Φ.w u v * f u v) (Finset.mem_univ u)
      dsimp only at h1
      rw [← h1, Φ.w_diag u, zero_mul, zero_add]
    rw [herase, herase]
    have hsplit : (1 + 1 / (8 * β * (2 * β - 1))) *
          (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, Φ.w u v * (Q.p u * Q.p v)) +
        β * (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹)) =
        ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
          (Φ.w u v * ((1 + 1 / (8 * β * (2 * β - 1))) * (Q.p u * Q.p v)) +
           β * ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hsplit]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv => ?_
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    have hlem := pointwise_basic hβ1 (Q.p_nonneg u) (Q.p_le_one u)
      (Q.p_nonneg v) (Q.p_le_one v) (norm_nonneg (Q.P u v))
      (fun h => Q.offdiag_eq_zero_of_either_q_zero hvu h)
    have h1 : Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v ≤
        (1 + 1 / (8 * β * (2 * β - 1))) * (Q.p u * Q.p v) +
        β * ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹) := by
      unfold OrthoProj.q at *; linarith
    have hterm2_nn : 0 ≤ β * ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹) := by
      have := Q.q_nonneg u; have := Q.q_nonneg v; positivity
    calc Φ.w u v * (Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v)
        ≤ Φ.w u v * ((1 + 1 / (8 * β * (2 * β - 1))) * (Q.p u * Q.p v) +
            β * ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹)) :=
          mul_le_mul_of_nonneg_left h1 (Φ.w_nonneg u v)
      _ = Φ.w u v * ((1 + 1 / (8 * β * (2 * β - 1))) * (Q.p u * Q.p v)) +
          Φ.w u v * (β * ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹)) := mul_add _ _ _
      _ ≤ Φ.w u v * ((1 + 1 / (8 * β * (2 * β - 1))) * (Q.p u * Q.p v)) +
          1 * (β * ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹)) :=
          add_le_add_left (mul_le_mul_of_nonneg_right (Φ.w_le_one u v) hterm2_nn) _
      _ = _ := by rw [one_mul]
  have hoff := offdiag_weighted_sum_le Q
  rw [htr] at hoff
  have hfac_pos : 0 < 1 + 1 / (8 * β * (2 * β - 1)) := by
    have : 0 < 8 * β * (2 * β - 1) := by nlinarith only [hβ1]
    positivity
  have hms_scaled : (1 / 2 : ℝ) * ((1 + 1 / (8 * β * (2 * β - 1))) *
      (∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (Q.p u * Q.p v))) ≤
      γ * k ^ 2 / 2 + γ * k ^ 2 / (16 * β * (2 * β - 1)) := by
    have h1 : (1 / 2 : ℝ) * ((1 + 1 / (8 * β * (2 * β - 1))) *
        (∑ u : Fin n, ∑ v : Fin n, Φ.w u v * (Q.p u * Q.p v))) ≤
        (1 / 2 : ℝ) * ((1 + 1 / (8 * β * (2 * β - 1))) * (γ * k ^ 2)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hms (le_of_lt hfac_pos)) (by norm_num)
    have h2 : (1 / 2 : ℝ) * ((1 + 1 / (8 * β * (2 * β - 1))) * (γ * k ^ 2)) =
        γ * k ^ 2 / 2 + γ * k ^ 2 / (16 * β * (2 * β - 1)) := by
      have hβ0 : β ≠ 0 := by linarith
      have h2β1 : 2 * β - 1 ≠ 0 := by linarith
      field_simp [hβ0, h2β1]
      ring
    linarith
  have hβ_nn : 0 ≤ β := by linarith
  have hβ_hoff : (1 / 2 : ℝ) * (β * ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
      ‖Q.P u v‖ ^ 2 * ((Q.q u)⁻¹ + (Q.q v)⁻¹)) ≤ β * k := by
    have hmul := mul_le_mul_of_nonneg_left hoff hβ_nn
    linarith
  have hhalf_pw : (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n,
      Φ.w u v * (Q.p u * Q.p v + 2 * ‖Q.P u v‖ - Q.q u * Q.q v) ≤
      γ * k ^ 2 / 2 + γ * k ^ 2 / (16 * β * (2 * β - 1)) + β * k := by
    linarith
  linarith

end MagneticBrouwer
