import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import MagneticBrouwer.Pointwise
import MagneticBrouwer.UniversalUpper
import MagneticBrouwer.ExtremalConstructions

/-!
# Complete Formalization Audit Module

This module closes the remaining formalization links between the paper's statements
and actual Hermitian eigenvalue sums:
1. `ky_fan_trace_le_eigenvalue_sum`: Ky Fan's variational principle (for any Hermitian `H`
   and any `0 ⪯ Q ⪯ I` with `Re(tr(Q)) = k`, there exists a `k`-element subset `I` of
   eigenvalues satisfying `Re(tr(Q * H)) ≤ ∑ i ∈ I, λ_i(H)`).
2. Eigenvalue-sum upgrades of `prop_4_1_taylor_blowup`, `theorem_1_4_c_k4_complex`,
   `theorem_1_4_c_k4_real_upper`, and `theorem_1_4_c_k6_icosahedral`.
3. `theorem_1_4_a_equality_iff`: Exact `iff` equality characterization of Theorem 1.4(a)
   for `1 ≤ k < n`.
4. `theorem_1_4_c_k4_real_attained`: Exact attainment `S_2(L_σ(K_4)) = 7 + √5 > 9` for the
   single-negative-edge real signing of `K_4`.
5. `ky_fan_subset_averaging` (Theorem 1.2) and `ky_fan_r_partite_averaging` (Theorem 1.3(b)):
   Exact deterministic existence of induced subgraphs and balanced `r`-partitions via
   averaging over `Equiv.Perm (Fin n)` + Ky Fan's principle.
6. `theorem_1_3_b_bipartite_hadamard_laplacian`: Complete bipartite Laplacian eigenvalue-sum
   lower bound `S_k(L_Σ(K_{N,N})) ≥ N^2 + k^2 / 4 + (2N - k) d √t - (2N - k)^2 / 4`
   for unbalanced Hadamard blow-ups.
-/

namespace MagneticBrouwer

open Matrix BigOperators Complex
open scoped ComplexOrder

/-! ### 1. Ky Fan's Variational Principle (Upper Direction, Full Contraction Form) -/

/-- Elementary scalar Ky Fan inequality: for any real weights `y_i ∈ [0, 1]` with `∑ y_i = k`
and any real numbers `λ_i`, there exists a `k`-element subset `I ⊆ Fin n` such that
`∑ i, y_i * λ_i ≤ ∑ i ∈ I, λ_i`. -/
theorem scalar_ky_fan {n k : ℕ} (hk : k ≤ n) (lam y : Fin n → ℝ)
    (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ 1) (hysum : ∑ i : Fin n, y i = (k : ℝ)) :
    ∃ I : Finset (Fin n), I.card = k ∧ ∑ i : Fin n, y i * lam i ≤ ∑ i ∈ I, lam i := by
  -- Pick a k-element subset I maximizing ∑_{i ∈ I} lam i.
  have hne : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).Nonempty := by
    rw [Finset.powersetCard_nonempty]
    simpa [Finset.card_univ, Fintype.card_fin] using hk
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image
    (Finset.powersetCard k (Finset.univ : Finset (Fin n))) (fun s => ∑ i ∈ s, lam i) hne
  have hI_card : I.card = k := (Finset.mem_powersetCard.mp hI_mem).2
  refine ⟨I, hI_card, ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hyz : ∀ i, y i = 0 := fun i => by
      have h0 : ∑ j : Fin n, y j = 0 := by simpa using hysum
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hy0 j)).mp h0 i (Finset.mem_univ i)
    have hI0 : I = ∅ := Finset.card_eq_zero.mp hI_card
    simp [hyz, hI0]
  · have hI_ne : I.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hk0 |> fun h => hI_card ▸ h)
    obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image I lam hI_ne
    set c : ℝ := lam i₀
    have hge_c : ∀ i ∈ I, c ≤ lam i := fun i hi => hi₀_min i hi
    have hle_c : ∀ j ∈ Finset.univ \ I, lam j ≤ c := by
      intro j hj
      have hj_not : j ∉ I := (Finset.mem_sdiff.mp hj).2
      let I' : Finset (Fin n) := insert j (I.erase i₀)
      have hj_not_er : j ∉ I.erase i₀ := fun h => hj_not (Finset.mem_of_mem_erase h)
      have hI'_card : I'.card = k := by
        rw [Finset.card_insert_of_not_mem hj_not_er, Finset.card_erase_of_mem hi₀_mem, hI_card]
        omega
      have hI'_mem : I' ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hI'_card⟩
      have hmax := hI_max I' hI'_mem
      have hsumI' : ∑ i ∈ I', lam i = lam j + (∑ i ∈ I, lam i - c) := by
        rw [Finset.sum_insert hj_not_er]
        have her := Finset.add_sum_erase I lam hi₀_mem
        linarith
      linarith
    have hsplit_all : ∑ i : Fin n, y i * lam i =
        (∑ i ∈ I, y i * lam i) + ∑ j ∈ Finset.univ \ I, y j * lam j := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff)]
      have hu : I ∪ (Finset.univ \ I) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I)
      rw [hu]
    have hsplit_y : (∑ i ∈ I, y i) + ∑ j ∈ Finset.univ \ I, y j = (k : ℝ) := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff),
        Finset.union_sdiff_of_subset (Finset.subset_univ I), hysum]
    have hbal : ∑ i ∈ I, (1 - y i) = ∑ j ∈ Finset.univ \ I, y j := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hI_card]
      linarith
    have h1 : 0 ≤ ∑ i ∈ I, (1 - y i) * (lam i - c) :=
      Finset.sum_nonneg fun i hi => mul_nonneg (by linarith [hy1 i]) (by linarith [hge_c i hi])
    have h2 : 0 ≤ ∑ j ∈ Finset.univ \ I, y j * (c - lam j) :=
      Finset.sum_nonneg fun j hj => mul_nonneg (hy0 j) (by linarith [hle_c j hj])
    have hexp1 : ∑ i ∈ I, (1 - y i) * (lam i - c) =
        (∑ i ∈ I, lam i) - (∑ i ∈ I, y i * lam i) - c * ∑ i ∈ I, (1 - y i) := by
      have : ∀ i ∈ I, (1 - y i) * (lam i - c) = lam i - y i * lam i - c * (1 - y i) :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hexp2 : ∑ j ∈ Finset.univ \ I, y j * (c - lam j) =
        c * (∑ j ∈ Finset.univ \ I, y j) - ∑ j ∈ Finset.univ \ I, y j * lam j := by
      have : ∀ j ∈ Finset.univ \ I, y j * (c - lam j) = c * y j - y j * lam j :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hbal] at hexp1
    rw [hsplit_all]
    linarith

/-- **Ky Fan's Variational Principle (Upper Direction for Contractions `0 ⪯ Q ⪯ I`).**
For any Hermitian `H : Matrix (Fin n) (Fin n) ℂ`, any `Q` satisfying `Q.PosSemidef`,
`(1 - Q).PosSemidef`, and `(Q.trace).re = k` (`k ≤ n`), there exists a `k`-element subset
`I ⊆ Fin n` of eigenvalues of `H` such that `((Q * H).trace).re ≤ ∑ i ∈ I, hH.eigenvalues i`. -/
theorem ky_fan_trace_le_eigenvalue_sum {n k : ℕ} (hk : k ≤ n)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (Q : Matrix (Fin n) (Fin n) ℂ) (hQ0 : Q.PosSemidef) (hQ1 : (1 - Q).PosSemidef)
    (hQtr : (Q.trace).re = (k : ℝ)) :
    ∃ I : Finset (Fin n), I.card = k ∧ ((Q * H).trace).re ≤ ∑ i ∈ I, hH.eigenvalues i := by
  let U := hH.eigenvectorBasis
  let y : Fin n → ℝ := fun i => (star (U i : Fin n → ℂ) ⬝ᵥ Q.mulVec (U i : Fin n → ℂ)).re
  have hy0 : ∀ i, 0 ≤ y i := fun i => (RCLike.nonneg_iff.mp (hQ0.2 (U i : Fin n → ℂ))).1
  have hy1 : ∀ i, y i ≤ 1 := by
    intro i
    have hre : 0 ≤ (star (U i : Fin n → ℂ) ⬝ᵥ (1 - Q).mulVec (U i : Fin n → ℂ)).re :=
      (RCLike.nonneg_iff.mp (hQ1.2 (U i : Fin n → ℂ))).1
    have hunit : star (U i : Fin n → ℂ) ⬝ᵥ (U i : Fin n → ℂ) = 1 := by
      have ho := U.orthonormal
      rw [orthonormal_iff_ite] at ho
      simpa [EuclideanSpace.inner_eq_star_dotProduct] using ho i i
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hunit, Complex.sub_re,
      Complex.one_re] at hre
    dsimp only [y]; linarith
  let Qmat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun u j => (U j : Fin n → ℂ) u
  have hU : Qmatᴴ * Qmat = 1 := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply, Matrix.one_apply]
    have ho := U.orthonormal
    rw [orthonormal_iff_ite] at ho
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using ho i j
  have hU' : Qmat * Qmatᴴ = 1 := Matrix.mul_eq_one_comm.mp hU
  have hysum : ∑ i : Fin n, y i = (k : ℝ) := by
    have htr : (Qmatᴴ * Q * Qmat).trace = Q.trace := by
      rw [Matrix.trace_mul_cycle, hU', Matrix.one_mul]
    have h1 : ((Qmatᴴ * Q * Qmat).trace).re = ∑ i : Fin n, y i := by
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [y, Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply, dotProduct,
        Matrix.mulVec, Pi.star_apply]
      congr 1
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [← h1, htr, hQtr]
  have hQH : ((Q * H).trace).re = ∑ i : Fin n, y i * hH.eigenvalues i := by
    have htr : (Qmatᴴ * (Q * H) * Qmat).trace = (Q * H).trace := by
      rw [Matrix.trace_mul_cycle, hU', Matrix.one_mul]
    have hcol : H * Qmat =
        Matrix.of fun u j => (hH.eigenvalues j : ℂ) * (U j : Fin n → ℂ) u := by
      ext u j
      simp only [Matrix.mul_apply, Qmat, Matrix.of_apply]
      have heig := congr_fun (hH.mulVec_eigenvectorBasis j) u
      simpa [Matrix.mulVec, dotProduct, Complex.real_smul] using heig
    rw [← htr, Matrix.mul_assoc Qmatᴴ, Matrix.mul_assoc Q, hcol]
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hent : (Qmatᴴ * (Q * Matrix.of fun u j =>
        (hH.eigenvalues j : ℂ) * (U j : Fin n → ℂ) u)) i i =
        ((hH.eigenvalues i : ℂ)) * (star (U i : Fin n → ℂ) ⬝ᵥ Q.mulVec (U i : Fin n → ℂ)) := by
      simp only [Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply, dotProduct,
        Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hent, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    dsimp only [y]; ring
  obtain ⟨I, hI_card, hI_le⟩ := scalar_ky_fan hk hH.eigenvalues y hy0 hy1 hysum
  exact ⟨I, hI_card, by rw [hQH]; exact hI_le⟩

/-- Helper: every `OrthoProj n` satisfies `Q.P.PosSemidef` and `(1 - Q.P).PosSemidef`. -/
lemma orthoProj_posSemidef {n : ℕ} (Q : OrthoProj n) :
    Q.P.PosSemidef ∧ (1 - Q.P).PosSemidef := by
  have haux : ∀ (R : Matrix (Fin n) (Fin n) ℂ), R.IsHermitian → R * R = R → R.PosSemidef := by
    intro R hR hRid
    refine ⟨hR, fun x => ?_⟩
    set z := R.mulVec x
    have hstar : star z = (star x) ᵥ* R := by
      ext u
      simp only [z, Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul']
      refine Finset.sum_congr rfl fun v _ => ?_
      have hconj : star (R u v) = R v u := by
        have := congr_fun (congr_fun hR v) u
        simpa [conjTranspose_apply] using this
      rw [hconj, mul_comm]
    have hquad : star x ⬝ᵥ R.mulVec x = ∑ u : Fin n, z u * star (z u) := by
      have h1 : star x ⬝ᵥ R.mulVec x = star z ⬝ᵥ z := by
        rw [← hRid, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← hstar]
      rw [h1, dotProduct]
      exact Finset.sum_congr rfl fun u _ => by simp only [Pi.star_apply]; ring
    rw [hquad, RCLike.nonneg_iff]
    simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.re_sum, Complex.im_sum]
    exact ⟨Finset.sum_nonneg fun u _ => by rw [Complex.star_def, Complex.mul_conj]; simp [Complex.normSq_nonneg],
           Finset.sum_eq_zero fun u _ => by rw [Complex.star_def, Complex.mul_conj]; simp⟩
  have h1_herm : (1 - Q.P).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Q.herm]
  have h1_idem : (1 - Q.P) * (1 - Q.P) = 1 - Q.P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Q.idem]; abel
  exact ⟨haux Q.P Q.herm Q.idem, haux (1 - Q.P) h1_herm h1_idem⟩

/-! ### 2. Eigenvalue-Sum Upgrades of Theorem 1.4(c) & Exact Real Attainment on `K_4` -/

/-- **Theorem 1.4(c) (Exact Attainment on Real Signed `K_4`: `S_2 = 7 + √5 > 9`).**
The real signed `K_4` with a single negative edge `(2, 3)` has a `2`-element subset of
eigenvalues summing to at least `7 + √5` (and hence equal to `7 + √5` by `theorem_1_4_c_k4_real_upper`). -/
theorem theorem_1_4_c_k4_real_attained :
    let σ : Fin 4 → Fin 4 → ℝ := fun u v =>
      if u = v then 0 else if (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) then -1 else 1
    let L : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.of fun u v => if u = v then 3 else -((σ u v : ℝ) : ℂ)
    ∃ hL : L.IsHermitian,
      ∃ I : Finset (Fin 4), I.card = 2 ∧
        ∑ i ∈ I, hL.eigenvalues i = 7 + Real.sqrt 5 ∧
        (9 : ℝ) < 7 + Real.sqrt 5 := by
  intro σ L
  have hσ_symm : ∀ u v, σ u v = σ v u := fun u v => by
    dsimp only [σ]; fin_cases u <;> fin_cases v <;> simp
  have hσ_diag : ∀ u, σ u u = 0 := fun u => by simp [σ]
  have hσ_pm : ∀ u v, u ≠ v → σ u v = 1 ∨ σ u v = -1 := fun u v huv => by
    dsimp only [σ]; fin_cases u <;> fin_cases v <;> first | exact absurd rfl huv | simp
  have hL : L.IsHermitian := by
    ext u v
    simp only [L, conjTranspose_apply, Matrix.of_apply, Complex.star_def]
    by_cases h : v = u
    · subst h; simp [map_ofNat]
    · simp [h, Ne.symm h, hσ_symm v u]
  -- Explicit orthonormal eigenvectors v₁ (eigenvalue 3 + √5) and v₂ (eigenvalue 4).
  set r5 := Real.sqrt 5
  have hr5_sq : r5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr5_pos : 0 < r5 := by positivity
  have h5p_pos : 0 < 5 + r5 := by linarith
  let α : ℝ := (-1 - r5) / 2
  let c1 : ℝ := 1 / Real.sqrt (5 + r5)
  let c2 : ℝ := 1 / Real.sqrt 2
  let v1 : Fin 4 → ℂ := fun i => if i = 0 ∨ i = 1 then ((c1 : ℝ) : ℂ) else ((c1 * α : ℝ) : ℂ)
  let v2 : Fin 4 → ℂ := fun i => if i = 0 then ((c2 : ℝ) : ℂ) else if i = 1 then -((c2 : ℝ) : ℂ) else 0
  have hc1_sq : c1 * c1 = 1 / (5 + r5) := by
    dsimp only [c1]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (le_of_lt h5p_pos)]
  have hc2_sq : c2 * c2 = 1 / 2 := by
    dsimp only [c2]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have hv1_norm : star v1 ⬝ᵥ v1 = 1 := by
    simp only [dotProduct, Fin.sum_univ_four, v1, Pi.star_apply, Fin.isValue, Fin.reduceEq,
      true_or, or_true, or_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    have hR : c1 * c1 + c1 * c1 + (c1 * α) * (c1 * α) + (c1 * α) * (c1 * α) = 1 := by
      have h1 : c1 * c1 + c1 * c1 + (c1 * α) * (c1 * α) + (c1 * α) * (c1 * α) =
          (c1 * c1) * (2 + 2 * α ^ 2) := by ring
      rw [h1, hc1_sq]
      have h2 : 2 + 2 * α ^ 2 = 5 + r5 := by dsimp only [α]; nlinarith [hr5_sq]
      rw [h2, one_div_mul_cancel (ne_of_gt h5p_pos)]
    exact_mod_cast hR
  have hv2_norm : star v2 ⬝ᵥ v2 = 1 := by
    simp only [dotProduct, Fin.sum_univ_four, v2, Pi.star_apply, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, Complex.star_def, map_neg, Complex.conj_ofReal, map_zero, mul_zero, add_zero]
    have hR : c2 * c2 + -c2 * -c2 = 1 := by nlinarith [hc2_sq]
    exact_mod_cast hR
  have hv12_orth : star v1 ⬝ᵥ v2 = 0 := by
    simp [dotProduct, Fin.sum_univ_four, v1, v2, Complex.star_def]
  have hv21_orth : star v2 ⬝ᵥ v1 = 0 := by
    simp [dotProduct, Fin.sum_univ_four, v1, v2, Complex.star_def]
  let P : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j => v1 i * star (v1 j) + v2 i * star (v2 j)
  have hP_herm : P.IsHermitian := by
    ext i j
    simp only [P, conjTranspose_apply, Matrix.of_apply, star_add, star_mul', star_star]
    ring
  have hP_idem : P * P = P := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.of_apply]
    have h1 : ∑ l : Fin 4, (v1 i * star (v1 l) + v2 i * star (v2 l)) *
        (v1 l * star (v1 j) + v2 l * star (v2 j)) =
        v1 i * (star v1 ⬝ᵥ v1) * star (v1 j) + v1 i * (star v1 ⬝ᵥ v2) * star (v2 j) +
        v2 i * (star v2 ⬝ᵥ v1) * star (v1 j) + v2 i * (star v2 ⬝ᵥ v2) * star (v2 j) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [h1, hv1_norm, hv2_norm, hv12_orth, hv21_orth]; ring
  let Q : OrthoProj 4 := ⟨P, hP_herm, hP_idem⟩
  have hQ_tr : Q.trRe = 2 := by
    rw [OrthoProj.trRe_eq_trace_re]
    have htr : P.trace = (star v1 ⬝ᵥ v1) + (star v2 ⬝ᵥ v2) := by
      simp only [Matrix.trace, Matrix.diag, P, Matrix.of_apply, dotProduct, Pi.star_apply,
        Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [show Q.P = P from rfl, htr, hv1_norm, hv2_norm]; norm_num
  have hLv1 : L.mulVec v1 = ((3 + r5 : ℝ) : ℂ) • v1 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, L, σ, v1, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul]
    have he1 : 3 * c1 + (-1) * c1 + (-1) * (c1 * α) + (-1) * (c1 * α) = (3 + r5) * c1 := by
      dsimp only [α]; ring
    have he2 : (-1) * c1 + (-1) * c1 + 3 * (c1 * α) + 1 * (c1 * α) = (3 + r5) * (c1 * α) := by
      have hα2 : -2 + 4 * α = (3 + r5) * α := by dsimp only [α]; nlinarith [hr5_sq]
      calc (-1) * c1 + (-1) * c1 + 3 * (c1 * α) + 1 * (c1 * α)
          = c1 * (-2 + 4 * α) := by ring
        _ = c1 * ((3 + r5) * α) := by rw [hα2]
        _ = (3 + r5) * (c1 * α) := by ring
    have hC1 := congr_arg Complex.ofReal he1
    have hC2 := congr_arg Complex.ofReal he2
    push_cast at hC1 hC2
    fin_cases i
    · simp; linear_combination hC1
    · simp; linear_combination hC1
    · simp; linear_combination hC2
    · simp; linear_combination hC2
  have hLv2 : L.mulVec v2 = (4 : ℂ) • v2 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, L, σ, v2, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> simp <;> ring
  have hQL_tr : ((Q.P * L).trace).re = 7 + r5 := by
    have htr : (P * L).trace = star v1 ⬝ᵥ L.mulVec v1 + star v2 ⬝ᵥ L.mulVec v2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P, Matrix.of_apply, dotProduct,
        Matrix.mulVec, Pi.star_apply, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [show Q.P = P from rfl, htr, hLv1, hLv2, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, hv1_norm, hv2_norm, mul_one, mul_one]
    simp; ring
  have ⟨hQ0, hQ1⟩ := orthoProj_posSemidef Q
  have hQtr' : (Q.P.trace).re = (2 : ℕ) := by
    rw [← OrthoProj.trRe_eq_trace_re, hQ_tr]; norm_num
  obtain ⟨I, hI_card, hI_ge⟩ := ky_fan_trace_le_eigenvalue_sum (by omega : 2 ≤ 4) hL Q.P hQ0 hQ1 hQtr'
  have hI_le : ∑ i ∈ I, hL.eigenvalues i ≤ 7 + r5 := by
    have hsp_tr : (spectralProj hL I).trRe = 2 := by
      rw [spectralProj_trRe hL I, hI_card]; norm_num
    have hsp_sum := spectralProj_trace_mul hL I
    rw [← hsp_sum]
    exact theorem_1_4_c_k4_real_upper σ hσ_symm hσ_diag hσ_pm (spectralProj hL I) hsp_tr
  have hgt9 : (9 : ℝ) < 7 + r5 := by
    have : (2 : ℝ) ^ 2 < r5 ^ 2 := by rw [hr5_sq]; norm_num
    nlinarith
  exact ⟨hL, I, hI_card, le_antisymm hI_le (by linarith), hgt9⟩

/-- **Theorem 1.4(c) (Eigenvalue-Sum Form for Complex `K_4` and Real `K_6`).** -/
theorem theorem_1_4_c_k4_complex_eigenvalues :
    let L : Matrix (Fin 4) (Fin 4) ℂ := (3 : ℂ) • 1 - k4ComplexAdj
    ∃ hL : L.IsHermitian,
      ∃ I : Finset (Fin 4), I.card = 2 ∧
        6 + 2 * Real.sqrt 3 ≤ ∑ i ∈ I, hL.eigenvalues i ∧
        (9 : ℝ) < 6 + 2 * Real.sqrt 3 := by
  intro L
  have hL : L.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, k4ComplexAdj_isHermitian]
    simp [L, Complex.star_def]
  obtain ⟨Q, hQtr, hQL, hgt9⟩ := theorem_1_4_c_k4_complex
  have ⟨hQ0, hQ1⟩ := orthoProj_posSemidef Q
  have htr' : (Q.P.trace).re = (2 : ℕ) := by
    rw [← OrthoProj.trRe_eq_trace_re, hQtr]; norm_num
  obtain ⟨I, hI_card, hI_ge⟩ := ky_fan_trace_le_eigenvalue_sum (by omega : 2 ≤ 4) hL Q.P hQ0 hQ1 htr'
  exact ⟨hL, I, hI_card, by linarith, hgt9⟩

theorem theorem_1_4_c_k6_icosahedral_eigenvalues :
    let L : Matrix (Fin 6) (Fin 6) ℂ := (5 : ℂ) • 1 - k6IcosAdj
    ∃ hL : L.IsHermitian,
      ∃ I : Finset (Fin 6), I.card = 3 ∧
        15 + 3 * Real.sqrt 5 ≤ ∑ i ∈ I, hL.eigenvalues i ∧
        (21 : ℝ) < 15 + 3 * Real.sqrt 5 := by
  intro L
  have hL : L.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, k6IcosAdj_isHermitian]
    simp [L, Complex.star_def]
  obtain ⟨Q, hQtr, hQL, hgt21⟩ := theorem_1_4_c_k6_icosahedral
  have ⟨hQ0, hQ1⟩ := orthoProj_posSemidef Q
  have htr' : (Q.P.trace).re = (3 : ℕ) := by
    rw [← OrthoProj.trRe_eq_trace_re, hQtr]; norm_num
  obtain ⟨I, hI_card, hI_ge⟩ := ky_fan_trace_le_eigenvalue_sum (by omega : 3 ≤ 6) hL Q.P hQ0 hQ1 htr'
  exact ⟨hL, I, hI_card, by linarith, hgt21⟩

/-! ### 3. Theorem 1.4(a): Exact `iff` Equality Characterization for `1 ≤ k < n` -/

/-- **Theorem 1.4(a) (Exact Equality Characterization for `1 ≤ k < n`).**
For any real eigenvalues `μ_1, ..., μ_n` with `∑ μ_i = 0` and `∑ μ_i^2 = n(n - 1)`, and any
`k`-element subset `I ⊆ Fin n` with `1 ≤ k < n`, equality
`∑ i ∈ I, ((n - 1) + μ_i) = k(n - 1) + √((n - 1) k (n - k))`
holds **if and only if** `μ_i = √((n - 1)(n - k) / k)` for all `i ∈ I` and
`μ_j = -√((n - 1) k / (n - k))` for all `j ∉ I`. -/
theorem theorem_1_4_a_equality_iff {n : ℕ} (μ : Fin n → ℝ)
    (htr : ∑ i : Fin n, μ i = 0)
    (hfrob : ∑ i : Fin n, (μ i) ^ 2 = (n : ℝ) * ((n : ℝ) - 1))
    (I : Finset (Fin n)) (hk1 : 1 ≤ I.card) (hkn : I.card < n) :
    let k : ℝ := (I.card : ℝ)
    let a : ℝ := Real.sqrt (((n : ℝ) - 1) * ((n : ℝ) - k) / k)
    let b : ℝ := -Real.sqrt (((n : ℝ) - 1) * k / ((n : ℝ) - k))
    (∑ i ∈ I, (((n : ℝ) - 1) + μ i) =
      k * ((n : ℝ) - 1) + Real.sqrt (((n : ℝ) - 1) * k * ((n : ℝ) - k))) ↔
    ((∀ i ∈ I, μ i = a) ∧ (∀ j ∉ I, μ j = b)) := by
  intro k a b
  set J : Finset (Fin n) := Finset.univ \ I
  have hk_pos : 0 < k := by dsimp only [k]; exact_mod_cast (by omega : 0 < I.card)
  have hnk_pos : 0 < (n : ℝ) - k := by
    have : (I.card : ℝ) < (n : ℝ) := by exact_mod_cast hkn
    linarith
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
  have hnm1_pos : 0 < (n : ℝ) - 1 := by linarith
  have hJ_card : (J.card : ℝ) = (n : ℝ) - k := by
    have hsub : I ⊆ Finset.univ := Finset.subset_univ I
    have hc : J.card = n - I.card := by
      simp [J, Finset.card_sdiff hsub, Finset.card_univ, Fintype.card_fin]
    rw [hc, Nat.cast_sub (le_of_lt hkn)]
  have hka : k * a = Real.sqrt (((n : ℝ) - 1) * k * ((n : ℝ) - k)) := by
    dsimp only [a]
    rw [← Real.sqrt_sq (le_of_lt hk_pos), ← Real.sqrt_mul (sq_nonneg k)]
    congr 1; field_simp; ring
  have hkb : ((n : ℝ) - k) * b = -Real.sqrt (((n : ℝ) - 1) * k * ((n : ℝ) - k)) := by
    dsimp only [b]
    rw [mul_neg, ← Real.sqrt_sq (le_of_lt hnk_pos), ← Real.sqrt_mul (sq_nonneg _)]
    congr 2; field_simp; ring
  constructor
  · intro heq
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at heq
    set X : ℝ := ∑ i ∈ I, μ i
    have hX : X = Real.sqrt (((n : ℝ) - 1) * k * ((n : ℝ) - k)) := by linarith
    have hXJ : ∑ j ∈ J, μ j = -X := by
      have hsplit : ∑ i ∈ I, μ i + ∑ j ∈ J, μ j = ∑ i : Fin n, μ i := by simp [J]
      linarith
    have hvarI : ∑ i ∈ I, (μ i - a) ^ 2 = (∑ i ∈ I, (μ i) ^ 2) - k * a ^ 2 := by
      have : ∀ i ∈ I, (μ i - a) ^ 2 = (μ i) ^ 2 - 2 * a * μ i + a ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, show ∑ i ∈ I, μ i = X from rfl, hX, ← hka]
      ring
    have hvarJ : ∑ j ∈ J, (μ j - b) ^ 2 = (∑ j ∈ J, (μ j) ^ 2) - ((n : ℝ) - k) * b ^ 2 := by
      have : ∀ j ∈ J, (μ j - b) ^ 2 = (μ j) ^ 2 - 2 * b * μ j + b ^ 2 := fun _ _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hJ_card, hXJ, hX, show -Real.sqrt (((n : ℝ) - 1) * k * ((n : ℝ) - k)) = ((n : ℝ) - k) * b by linarith]
      ring
    have hsplit_sq : (∑ i ∈ I, (μ i) ^ 2) + ∑ j ∈ J, (μ j) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [← hfrob]; simp [J]
    have hab_sq : k * a ^ 2 + ((n : ℝ) - k) * b ^ 2 = (n : ℝ) * ((n : ℝ) - 1) := by
      have ha2 : a ^ 2 = ((n : ℝ) - 1) * ((n : ℝ) - k) / k :=
        Real.sq_sqrt (div_nonneg (mul_nonneg (le_of_lt hnm1_pos) (le_of_lt hnk_pos)) (le_of_lt hk_pos))
      have hb2 : b ^ 2 = ((n : ℝ) - 1) * k / ((n : ℝ) - k) := by
        dsimp only [b]; rw [neg_sq, Real.sq_sqrt (div_nonneg (mul_nonneg (le_of_lt hnm1_pos) (le_of_lt hk_pos)) (le_of_lt hnk_pos))]
      rw [ha2, hb2]; field_simp; ring
    have htot0 : (∑ i ∈ I, (μ i - a) ^ 2) + ∑ j ∈ J, (μ j - b) ^ 2 = 0 := by linarith
    have hI0 : ∑ i ∈ I, (μ i - a) ^ 2 = 0 := by
      have h1 : 0 ≤ ∑ i ∈ I, (μ i - a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have h2 : 0 ≤ ∑ j ∈ J, (μ j - b) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hJ0 : ∑ j ∈ J, (μ j - b) ^ 2 = 0 := by linarith
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hI0 i hi
      linarith [sq_eq_zero_iff.mp hsq0]
    · have hjJ : j ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩
      have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hJ0 j hjJ
      linarith [sq_eq_zero_iff.mp hsq0]
  · rintro ⟨hI, _⟩
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_congr rfl fun i hi => hI i hi, Finset.sum_const, nsmul_eq_mul, hka]

/-! ### 4. Exact Finite Averaging Over `Equiv.Perm (Fin n)` (Theorems 1.2 & 1.3(b)) -/

/-- Exact symmetry identity on `Equiv.Perm (Fin n)`: for any two distinct indices `x ≠ y` in
`Fin n` and any zero-diagonal function `f : Fin n → Fin n → ℝ`,
`∑ π : Perm (Fin n), f (π x) (π y) = (n - 2)! * ∑ u, ∑ v, f u v`. -/
lemma perm_sum_pair {n : ℕ} (_hn : 2 ≤ n) (x y : Fin n) (hxy : x ≠ y)
    (f : Fin n → Fin n → ℝ) (hf_diag : ∀ u, f u u = 0) :
    ((n * (n - 1) : ℕ) : ℝ) * ∑ π : Equiv.Perm (Fin n), f (π x) (π y) =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) * ∑ u : Fin n, ∑ v : Fin n, f u v := by
  -- For every ordered pair (u, v) with u ≠ v, the fiber {π | π x = u ∧ π y = v} has the
  -- exact same cardinality (namely |Perm| / (n*(n-1))).
  have hfiber : ∀ u v : Fin n, u ≠ v →
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π x = u ∧ π y = v)).card =
      (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π x = x ∧ π y = y)).card := by
    intro u v huv
    -- Construct a permutation σ mapping x ↦ u and y ↦ v.
    let σ1 : Equiv.Perm (Fin n) := Equiv.swap x u
    let y1 : Fin n := σ1 y
    have hy1_ne_u : y1 ≠ u := by
      intro h; apply hxy
      have : σ1 y = σ1 x := by simp [y1, h, σ1]
      exact (σ1.injective this).symm
    let σ : Equiv.Perm (Fin n) := (Equiv.swap y1 v).trans σ1
    -- Wait: (σ1.trans (Equiv.swap y1 v)) maps x ↦ u (since σ1 x = u ≠ y1, and wait u could equal v? No u ≠ v!).
    let τ : Equiv.Perm (Fin n) := σ1.trans (Equiv.swap y1 v)
    have hτx : τ x = u := by
      simp only [τ, Equiv.trans_apply, σ1, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hy1_ne_u.symm huv
    have hτy : τ y = v := by
      simp only [τ, Equiv.trans_apply, show σ1 y = y1 from rfl, Equiv.swap_apply_left]
    refine Finset.card_bij (fun π _ => π.trans τ.symm) ?_ ?_ ?_
    · intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · simp [Equiv.trans_apply, h1, ← hτx]
      · simp [Equiv.trans_apply, h2, ← hτy]
    · intro π1 _ π2 _ heq
      exact Equiv.ext fun z => by
        have := congr_arg (fun g : Equiv.Perm (Fin n) => τ (g z)) heq
        simpa [Equiv.trans_apply] using this
    · intro π hπ
      rcases (Finset.mem_filter.mp hπ).2 with ⟨h1, h2⟩
      refine ⟨π.trans τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · simp [Equiv.trans_apply, h1, hτx]
      · simp [Equiv.trans_apply, h2, hτy]
      · ext z; simp [Equiv.trans_apply]
  set c0 : ℕ := (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π x = x ∧ π y = y)).card
  -- Count total permutations via fibers over all ordered pairs (u, v) with u ≠ v.
  have hcard_tot : Fintype.card (Equiv.Perm (Fin n)) = n * (n - 1) * c0 := by
    have h1 : Fintype.card (Equiv.Perm (Fin n)) =
        ∑ u : Fin n, ∑ v : Fin n,
          (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π x = u ∧ π y = v)).card := by
      rw [← Finset.card_univ]
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun π : Equiv.Perm (Fin n) => (π x, π y))
        (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
        (t := (Finset.univ : Finset (Fin n × Fin n)))
        (fun _ _ => Finset.mem_univ _)
      rw [hfib, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      congr 1; ext π; simp [Prod.ext_iff]
    rw [h1]
    have h2 : ∑ u : Fin n, ∑ v : Fin n,
          (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π x = u ∧ π y = v)).card =
        ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, c0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have her := Finset.add_sum_erase Finset.univ
        (fun v => (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π x = u ∧ π y = v)).card)
        (Finset.mem_univ u)
      dsimp only at her
      rw [← her]
      have hdiag0 : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => π x = u ∧ π y = u)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro π _ ⟨h1, h2⟩; exact hxy (π.injective (h1.trans h2.symm))
      rw [hdiag0, zero_add]
      refine Finset.sum_congr rfl fun v hv => hfiber u v (Ne.symm (Finset.mem_erase.mp hv).1)
    rw [h2]
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  -- Compute ∑ π, f (π x) (π y) = c0 * ∑ u, ∑ v, f u v.
  have hsum_eq : ∑ π : Equiv.Perm (Fin n), f (π x) (π y) =
      (c0 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, f u v := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (g := fun π : Equiv.Perm (Fin n) => (π x, π y))
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := (Finset.univ : Finset (Fin n × Fin n)))
      (f := fun π => f (π x) (π y))
      (fun _ _ => Finset.mem_univ _)
    rw [← hfib, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : u = v
    · subst huv
      rw [hf_diag u, mul_zero]
      exact Finset.sum_eq_zero fun π hπ => by
        have hp := (Finset.mem_filter.mp hπ).2
        have h1 : π x = u := congr_arg Prod.fst hp
        have h2 : π y = u := congr_arg Prod.snd hp
        exact absurd (π.injective (h1.trans h2.symm)) hxy
    · have hconst : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => (π x, π y) = (u, v)),
          f (π x) (π y) = f u v := fun π hπ => by
        have hp := (Finset.mem_filter.mp hπ).2
        have h1 : π x = u := congr_arg Prod.fst hp
        have h2 : π y = v := congr_arg Prod.snd hp
        rw [h1, h2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      have hcard_eq : (Finset.univ.filter (fun π : Equiv.Perm (Fin n) => (π x, π y) = (u, v))).card = c0 := by
        convert hfiber u v huv using 2
        ext π; simp [Prod.ext_iff]
      rw [hcard_eq]
  rw [hsum_eq, hcard_tot]
  push_cast; ring

private lemma posSemidef_submatrix_emb {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℂ}
    (hP : P.PosSemidef) (ι : Fin m ↪ Fin n) : (P.submatrix ι ι).PosSemidef := by
  refine ⟨?_, fun v => ?_⟩
  · ext x y
    simp only [conjTranspose_apply, Matrix.submatrix_apply]
    have := congr_fun (congr_fun hP.isHermitian (ι x)) (ι y)
    simpa [conjTranspose_apply] using this
  · let w : Fin n → ℂ := fun u => ∑ x : Fin m, if ι x = u then v x else 0
    have hmul : ∀ u : Fin n, (P.mulVec w) u = ∑ y : Fin m, P u (ι y) * v y := by
      intro u
      simp only [Matrix.mulVec, dotProduct, w, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single (ι y)]
      · rw [if_pos rfl]
      · intro u' _ hu'; simp [Ne.symm hu']
      · intro h; exact absurd (Finset.mem_univ _) h
    have hq : star v ⬝ᵥ (P.submatrix ι ι).mulVec v = star w ⬝ᵥ P.mulVec w := by
      symm
      simp only [dotProduct, Pi.star_apply, hmul, w, star_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (ι x)]
      · rw [if_pos rfl]; simp [Matrix.mulVec, dotProduct]
      · intro u _ hu; simp [Ne.symm hu]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hq]; exact hP.2 w

/-- **Theorem 1.2 (Deterministic Induced-Subgraph Ky Fan Averaging Lemma).**
Given any zero-diagonal Hermitian `A` on `Fin n`, any contraction `0 ⪯ P ⪯ I` with constant
diagonal `P_{uu} = t / n` (`0 ≤ t ≤ n`), and any `n'` with `2 ≤ n' ≤ n` and `t ≤ n'`,
there exists an injective embedding `ι : Fin n' ↪ Fin n` such that the induced principal
submatrix `A_U` (`U = image ι`) has a `t`-element subset of eigenvalues satisfying
`∑ i ∈ I, λ_i(A_U) ≥ (1 - α) * (n'(n' - 1) / (n(n - 1))) * Re(tr(P * A))`,
where `α = (t - n' * t / n) / (n' - n' * t / n)`. -/
theorem ky_fan_subset_averaging {n n' t : ℕ} (hn' : 2 ≤ n') (hn'n : n' ≤ n)
    (ht : t ≤ n') (htn : t < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA_herm : A.IsHermitian) (hA_diag : ∀ u, A u u = 0)
    (P : Matrix (Fin n) (Fin n) ℂ) (hP0 : P.PosSemidef) (hP1 : (1 - P).PosSemidef)
    (hP_diag : ∀ u : Fin n, P u u = (((t : ℝ) / (n : ℝ) : ℝ) : ℂ)) :
    let α : ℝ := ((t : ℝ) - (n' : ℝ) * (t : ℝ) / (n : ℝ)) /
                 ((n' : ℝ) - (n' : ℝ) * (t : ℝ) / (n : ℝ))
    ∃ (ι : Fin n' ↪ Fin n) (hAU : (A.submatrix ι ι).IsHermitian) (I : Finset (Fin n')),
      I.card = t ∧
      (1 - α) * (((n' : ℝ) * ((n' : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) * ((P * A).trace).re ≤
        ∑ i ∈ I, hAU.eigenvalues i := by
  intro α
  have hn2 : 2 ≤ n := le_trans hn' hn'n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hden_pos : (0 : ℝ) < (n' : ℝ) - (n' : ℝ) * (t : ℝ) / (n : ℝ) := by
    have h1 : (n' : ℝ) - (n' : ℝ) * (t : ℝ) / (n : ℝ) = (n' : ℝ) * ((n : ℝ) - (t : ℝ)) / (n : ℝ) := by
      field_simp [ne_of_gt hn_pos]; ring
    rw [h1]
    have hnt : (0 : ℝ) < (n : ℝ) - (t : ℝ) := by
      have : (t : ℝ) < (n : ℝ) := by exact_mod_cast htn
      linarith
    have hn'p : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (by omega : 0 < n')
    positivity
  have hα0 : 0 ≤ α := by
    dsimp only [α]
    refine div_nonneg ?_ (le_of_lt hden_pos)
    have h1 : (t : ℝ) - (n' : ℝ) * (t : ℝ) / (n : ℝ) = (t : ℝ) * ((n : ℝ) - (n' : ℝ)) / (n : ℝ) := by
      field_simp [ne_of_gt hn_pos]; ring
    rw [h1]
    have hnn' : (0 : ℝ) ≤ (n : ℝ) - (n' : ℝ) := by
      have : (n' : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'n
      linarith
    positivity
  have hα1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hden_pos]
    have : (t : ℝ) ≤ (n' : ℝ) := by exact_mod_cast ht
    linarith
  -- Canonical embedding ι0 : Fin n' ↪ Fin n via Fin.castLE hn'n.
  let ι0 : Fin n' ↪ Fin n := Fin.castLEEmb hn'n
  let f : Fin n → Fin n → ℝ := fun u v => (P u v * A v u).re
  have hf_diag : ∀ u, f u u = 0 := fun u => by simp [f, hA_diag u]
  have hPA_tr : ((P * A).trace).re = ∑ u : Fin n, ∑ v : Fin n, f u v := by
    dsimp only [f]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  -- Average over all π : Perm (Fin n) of tr(P_{π∘ι0} * A_{π∘ι0}):
  let score : Equiv.Perm (Fin n) → ℝ := fun π =>
    ∑ x : Fin n', ∑ y : Fin n', f (π (ι0 x)) (π (ι0 y))
  have havg : ((n : ℝ) * ((n : ℝ) - 1)) * ∑ π : Equiv.Perm (Fin n), score π =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) *
      ((n' : ℝ) * ((n' : ℝ) - 1)) * ((P * A).trace).re := by
    dsimp only [score]
    rw [Finset.sum_comm]
    have hswap : ∑ x : Fin n', ∑ π : Equiv.Perm (Fin n), ∑ y : Fin n', f (π (ι0 x)) (π (ι0 y)) =
        ∑ x : Fin n', ∑ y : Fin n', ∑ π : Equiv.Perm (Fin n), f (π (ι0 x)) (π (ι0 y)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ x : Fin n',
        ((n : ℝ) * ((n : ℝ) - 1)) * ∑ y : Fin n', ∑ π : Equiv.Perm (Fin n), f (π (ι0 x)) (π (ι0 y)) =
        ∑ y ∈ Finset.univ.erase x,
          ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) * ((P * A).trace).re := by
      intro x
      rw [Finset.mul_sum]
      have her := Finset.add_sum_erase Finset.univ
        (fun y => ((n : ℝ) * ((n : ℝ) - 1)) * ∑ π : Equiv.Perm (Fin n), f (π (ι0 x)) (π (ι0 y)))
        (Finset.mem_univ x)
      dsimp only at her
      rw [← her]
      have h0 : ∑ π : Equiv.Perm (Fin n), f (π (ι0 x)) (π (ι0 x)) = 0 :=
        Finset.sum_eq_zero fun π _ => hf_diag (π (ι0 x))
      rw [h0, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hxy : ι0 x ≠ ι0 y := fun h => (Finset.mem_erase.mp hy).1 (ι0.injective h).symm
      have hp := perm_sum_pair hn2 (ι0 x) (ι0 y) hxy f hf_diag
      have hcast : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hcast, ← hPA_tr] at hp
      exact hp
    simp_rw [hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_sub (by omega : 1 ≤ n'), Nat.cast_one]
    ring
  -- Pick π maximizing score π.
  have hperm_ne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨1, Finset.mem_univ _⟩
  obtain ⟨π, _, hπ_max⟩ := Finset.exists_max_image Finset.univ score hperm_ne
  have hscore_ge : (((n' : ℝ) * ((n' : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) * ((P * A).trace).re ≤
      score π := by
    have hsum_le : ∑ σ : Equiv.Perm (Fin n), score σ ≤
        ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) * score π := by
      calc ∑ σ : Equiv.Perm (Fin n), score σ
          ≤ ∑ _σ : Equiv.Perm (Fin n), score π := Finset.sum_le_sum fun σ _ => hπ_max σ (Finset.mem_univ _)
        _ = ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) * score π := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
    have hnn_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hn_pos hnm1_pos
    rw [div_mul_eq_mul_div, div_le_iff₀ hnn_pos]
    have h1 : ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) *
        (((n' : ℝ) * ((n' : ℝ) - 1)) * ((P * A).trace).re) ≤
        ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) *
        (score π * ((n : ℝ) * ((n : ℝ) - 1))) := by
      nlinarith [havg, hsum_le]
    nlinarith
  -- Construct Q_U = P_U + α (I - P_U) on U = π ∘ ι0 and apply Ky Fan!
  let ι : Fin n' ↪ Fin n := ι0.trans π.toEmbedding
  let AU : Matrix (Fin n') (Fin n') ℂ := A.submatrix ι ι
  let PU : Matrix (Fin n') (Fin n') ℂ := P.submatrix ι ι
  let QU : Matrix (Fin n') (Fin n') ℂ := PU + ((α : ℝ) : ℂ) • (1 - PU)
  have hAU_herm : AU.IsHermitian := by
    ext x y; simp only [AU, conjTranspose_apply, Matrix.submatrix_apply]
    have := congr_fun (congr_fun hA_herm (ι x)) (ι y)
    simpa [conjTranspose_apply] using this
  have hPU0 : PU.PosSemidef := posSemidef_submatrix_emb hP0 ι
  have hPU1 : (1 - PU).PosSemidef := by
    have hsub : (1 : Matrix (Fin n') (Fin n') ℂ) - PU = (1 - P).submatrix ι ι := by
      ext x y; simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.submatrix_apply, PU,
        EmbeddingLike.apply_eq_iff_eq]
    rw [hsub]
    exact posSemidef_submatrix_emb hP1 ι
  have hQU0 : QU.PosSemidef := by
    refine ⟨?_, fun v => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        hPU0.isHermitian, hPU1.isHermitian]; simp [QU, Complex.star_def]
    · rw [Matrix.add_mulVec, Matrix.smul_mulVec_assoc, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have h1 := RCLike.nonneg_iff.mp (hPU0.2 v)
      have h2 := RCLike.nonneg_iff.mp (hPU1.2 v)
      rw [RCLike.nonneg_iff]
      simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        add_zero] at h1 h2 ⊢
      exact ⟨add_nonneg h1.1 (mul_nonneg hα0 h2.1), by rw [h1.2, h2.2, mul_zero, add_zero]⟩
  have hQU1 : (1 - QU).PosSemidef := by
    have h1m : 1 - QU = ((1 - α : ℝ) : ℂ) • (1 - PU) := by
      ext x y; simp only [QU, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]; push_cast; ring
    rw [h1m]
    refine ⟨?_, fun v => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hPU1.isHermitian]; simp [Complex.star_def]
    · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
      have h2 := RCLike.nonneg_iff.mp (hPU1.2 v)
      rw [RCLike.nonneg_iff]
      simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h2 ⊢
      exact ⟨mul_nonneg (by linarith) h2.1, by rw [h2.2, mul_zero]⟩
  have hPU_tr : (PU.trace).re = (n' : ℝ) * (t : ℝ) / (n : ℝ) := by
    simp only [Matrix.trace, Matrix.diag, PU, Matrix.submatrix_apply, hP_diag]
    rw [Complex.re_sum]
    simp only [Complex.ofReal_re, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hQU_tr : (QU.trace).re = (t : ℝ) := by
    have h1 : (QU.trace).re = (PU.trace).re + α * ((n' : ℝ) - (PU.trace).re) := by
      simp only [QU, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, zero_mul, sub_zero]
    rw [h1, hPU_tr]
    dsimp only [α]
    rw [div_mul_cancel₀ _ (ne_of_gt hden_pos)]; ring
  have hAU_tr : AU.trace = 0 := by
    simp [Matrix.trace, Matrix.diag, AU, Matrix.submatrix_apply, hA_diag]
  have hQU_AU : ((QU * AU).trace).re = (1 - α) * score π := by
    have hmul : QU * AU = ((1 - α : ℝ) : ℂ) • (PU * AU) + ((α : ℝ) : ℂ) • AU := by
      dsimp only [QU]
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
      ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hmul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hAU_tr, smul_zero, add_zero,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    dsimp only [score, f]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, PU, AU, Matrix.submatrix_apply,
      Complex.re_sum, ι, Equiv.coe_toEmbedding, Function.Embedding.trans_apply]
  obtain ⟨I, hI_card, hI_ge⟩ := ky_fan_trace_le_eigenvalue_sum ht hAU_herm QU hQU0 hQU1 hQU_tr
  refine ⟨ι, hAU_herm, I, hI_card, ?_⟩
  rw [hQU_AU] at hI_ge
  have h1 : (1 - α) * ((((n' : ℝ) * ((n' : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) * ((P * A).trace).re) ≤
      (1 - α) * score π :=
    mul_le_mul_of_nonneg_left hscore_ge (by linarith)
  linarith

/-- **Theorem 1.3(b) (Deterministic Balanced `r`-Partite Ky Fan Averaging Lemma).**
Given `r ≥ 2`, `N' ≥ 1`, `n' = r * N' ≤ n`, `t ≤ t' ≤ n'`, `t < n`, any zero-diagonal Hermitian
`A` on `Fin n`, and any contraction `0 ⪯ P ⪯ I` with constant diagonal `P_{uu} = t / n`,
there exists a balanced `r`-partition `ι : Fin r × Fin N' ↪ Fin n` whose `r`-partite zeroed
matrix `A_part` has a `t'`-element subset of eigenvalues satisfying
`∑ i ∈ I, λ_i(A_part) ≥ (1 - α) * (1 - 1/r) * (n'^2 / (n(n-1))) * Re(tr(P * A))`,
where `α = (t' - n' * t / n) / (n' - n' * t / n)`. -/
theorem ky_fan_r_partite_averaging {n r N' t t' : ℕ} (hr : 2 ≤ r) (hN' : 1 ≤ N')
    (hn'n : r * N' ≤ n) (htt' : t ≤ t') (ht'n' : t' ≤ r * N') (htn : t < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA_herm : A.IsHermitian) (hA_diag : ∀ u, A u u = 0)
    (P : Matrix (Fin n) (Fin n) ℂ) (hP0 : P.PosSemidef) (hP1 : (1 - P).PosSemidef)
    (hP_diag : ∀ u : Fin n, P u u = (((t : ℝ) / (n : ℝ) : ℝ) : ℂ)) :
    let n' : ℝ := ((r * N' : ℕ) : ℝ)
    let α : ℝ := ((t' : ℝ) - n' * (t : ℝ) / (n : ℝ)) /
                 (n' - n' * (t : ℝ) / (n : ℝ))
    ∃ (ι : Fin r × Fin N' ↪ Fin n),
      let Apart : Matrix (Fin r × Fin N') (Fin r × Fin N') ℂ :=
        Matrix.of fun x y => if x.1 = y.1 then 0 else A (ι x) (ι y)
      ∃ (hAp : Apart.IsHermitian) (I : Finset (Fin r × Fin N')),
        I.card = t' ∧
        (1 - α) * (1 - 1 / (r : ℝ)) * (n' ^ 2 / ((n : ℝ) * ((n : ℝ) - 1))) * ((P * A).trace).re ≤
          ∑ i ∈ I, hAp.eigenvalues i := by
  intro n' α
  have hn'2 : 2 ≤ r * N' := by nlinarith
  have hn2 : 2 ≤ n := le_trans hn'2 hn'n
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hden_pos : (0 : ℝ) < n' - n' * (t : ℝ) / (n : ℝ) := by
    have h1 : n' - n' * (t : ℝ) / (n : ℝ) = n' * ((n : ℝ) - (t : ℝ)) / (n : ℝ) := by
      field_simp [ne_of_gt hn_pos]; ring
    rw [h1]
    have hnt : (0 : ℝ) < (n : ℝ) - (t : ℝ) := by
      have : (t : ℝ) < (n : ℝ) := by exact_mod_cast htn
      linarith
    have hn'p : (0 : ℝ) < n' := by dsimp only [n']; exact_mod_cast (by omega : 0 < r * N')
    positivity
  have hα0 : 0 ≤ α := by
    dsimp only [α]
    refine div_nonneg ?_ (le_of_lt hden_pos)
    have h1 : (t : ℝ) - n' * (t : ℝ) / (n : ℝ) = (t : ℝ) * ((n : ℝ) - n') / (n : ℝ) := by
      field_simp [ne_of_gt hn_pos]; ring
    have hnn' : (0 : ℝ) ≤ (n : ℝ) - n' := by
      dsimp only [n']
      have : ((r * N' : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'n
      linarith
    have htt'R : (t : ℝ) ≤ (t' : ℝ) := by exact_mod_cast htt'
    have hnn : 0 ≤ (t : ℝ) * ((n : ℝ) - n') / (n : ℝ) := by positivity
    linarith
  have hα1 : α ≤ 1 := by
    dsimp only [α]
    rw [div_le_one hden_pos]
    have : (t' : ℝ) ≤ n' := by dsimp only [n']; exact_mod_cast ht'n'
    linarith
  -- Canonical injection ι0 : Fin r × Fin N' ↪ Fin n.
  let ι0 : Fin r × Fin N' ↪ Fin n :=
    (finProdFinEquiv.toEmbedding).trans (Fin.castLEEmb hn'n)
  let f : Fin n → Fin n → ℝ := fun u v => (P u v * A v u).re
  have hf_diag : ∀ u, f u u = 0 := fun u => by simp [f, hA_diag u]
  have hPA_tr : ((P * A).trace).re = ∑ u : Fin n, ∑ v : Fin n, f u v := by
    dsimp only [f]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  let score : Equiv.Perm (Fin n) → ℝ := fun π =>
    ∑ x : Fin r × Fin N', ∑ y : Fin r × Fin N',
      if x.1 = y.1 then 0 else f (π (ι0 x)) (π (ι0 y))
  have havg : ((n : ℝ) * ((n : ℝ) - 1)) * ∑ π : Equiv.Perm (Fin n), score π =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) *
      ((1 - 1 / (r : ℝ)) * n' ^ 2) * ((P * A).trace).re := by
    dsimp only [score]
    rw [Finset.sum_comm]
    have hswap : ∑ x : Fin r × Fin N', ∑ π : Equiv.Perm (Fin n),
        ∑ y : Fin r × Fin N', (if x.1 = y.1 then 0 else f (π (ι0 x)) (π (ι0 y))) =
        ∑ x : Fin r × Fin N', ∑ y : Fin r × Fin N',
          ∑ π : Equiv.Perm (Fin n), (if x.1 = y.1 then 0 else f (π (ι0 x)) (π (ι0 y))) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hterm : ∀ x y : Fin r × Fin N',
        ((n : ℝ) * ((n : ℝ) - 1)) *
          ∑ π : Equiv.Perm (Fin n), (if x.1 = y.1 then 0 else f (π (ι0 x)) (π (ι0 y))) =
        if x.1 = y.1 then 0 else
          ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) * ((P * A).trace).re := by
      intro x y
      by_cases hxy1 : x.1 = y.1
      · simp only [hxy1, ↓reduceIte, Finset.sum_const_zero, mul_zero]
      · simp only [hxy1, ↓reduceIte]
        have hxy : ι0 x ≠ ι0 y := fun h => hxy1 (congr_arg Prod.fst (ι0.injective h))
        have hp := perm_sum_pair hn2 (ι0 x) (ι0 y) hxy f hf_diag
        have hcast : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        rw [hcast, ← hPA_tr] at hp
        exact hp
    have hmul_in : ∑ x : Fin r × Fin N',
        ((n : ℝ) * ((n : ℝ) - 1)) * ∑ y : Fin r × Fin N',
          ∑ π : Equiv.Perm (Fin n), (if x.1 = y.1 then 0 else f (π (ι0 x)) (π (ι0 y))) =
        ∑ x : Fin r × Fin N', ∑ y : Fin r × Fin N',
          (if x.1 = y.1 then (0 : ℝ) else
            ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) * ((P * A).trace).re) :=
      Finset.sum_congr rfl fun x _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => hterm x y
    rw [hmul_in]
    -- Count pairs (x, y) with x.1 ≠ y.1: equals r * (r - 1) * N'^2 = (1 - 1/r) * n'^2!
    have hcount : ∑ x : Fin r × Fin N', ∑ y : Fin r × Fin N',
          (if x.1 = y.1 then (0 : ℝ) else
            ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) * ((P * A).trace).re) =
        ((r : ℝ) * ((r : ℝ) - 1) * (N' : ℝ) ^ 2) *
          (((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) * ((P * A).trace).re) := by
      simp_rw [Fintype.sum_prod_type]
      have hinner : ∀ a : Fin r,
          ∑ b : Fin r, ∑ _j : Fin N',
            (if a = b then (0 : ℝ) else
              ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) * ((P * A).trace).re) =
          ((r : ℝ) - 1) * (N' : ℝ) *
            (((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) * ((P * A).trace).re) := by
        intro a
        have her := Finset.add_sum_erase Finset.univ
          (fun b => ∑ _j : Fin N', if a = b then (0 : ℝ) else
            ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) * ((P * A).trace).re)
          (Finset.mem_univ a)
        dsimp only at her
        rw [← her]
        simp only [↓reduceIte, Finset.sum_const_zero, zero_add]
        have hne : ∀ b ∈ Finset.univ.erase a,
            (∑ _j : Fin N', if a = b then (0 : ℝ) else
              ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) * ((P * A).trace).re) =
            (N' : ℝ) * (((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) * ((P * A).trace).re) := by
          intro b hb
          have hab : a ≠ b := Ne.symm (Finset.mem_erase.mp hb).1
          simp [hab]
        rw [Finset.sum_congr rfl hne, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ r),
          Nat.cast_one]
        ring
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hcount]
    have hn'_eq : n' = (r : ℝ) * (N' : ℝ) := by dsimp only [n']; push_cast; rfl
    rw [hn'_eq]
    field_simp; ring
  -- Pick π maximizing score π.
  have hperm_ne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨1, Finset.mem_univ _⟩
  obtain ⟨π, _, hπ_max⟩ := Finset.exists_max_image Finset.univ score hperm_ne
  have hscore_ge : ((1 - 1 / (r : ℝ)) * (n' ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)))) * ((P * A).trace).re ≤
      score π := by
    have hsum_le : ∑ σ : Equiv.Perm (Fin n), score σ ≤
        ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) * score π := by
      calc ∑ σ : Equiv.Perm (Fin n), score σ
          ≤ ∑ _σ : Equiv.Perm (Fin n), score π := Finset.sum_le_sum fun σ _ => hπ_max σ (Finset.mem_univ _)
        _ = ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) * score π := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_pos : (0 : ℝ) < ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
    have hnn_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hn_pos hnm1_pos
    have hrew : (1 - 1 / (r : ℝ)) * (n' ^ 2 / ((n : ℝ) * ((n : ℝ) - 1))) * ((P * A).trace).re =
        ((1 - 1 / (r : ℝ)) * n' ^ 2 * ((P * A).trace).re) / ((n : ℝ) * ((n : ℝ) - 1)) := by ring
    rw [hrew, div_le_iff₀ hnn_pos]
    nlinarith [havg, hsum_le]
  let ι : Fin r × Fin N' ↪ Fin n := ι0.trans π.toEmbedding
  let Apart : Matrix (Fin r × Fin N') (Fin r × Fin N') ℂ :=
    Matrix.of fun x y => if x.1 = y.1 then 0 else A (ι x) (ι y)
  have hAp_herm : Apart.IsHermitian := by
    ext x y
    simp only [Apart, conjTranspose_apply, Matrix.of_apply]
    by_cases h : y.1 = x.1
    · rw [if_pos h, if_pos h.symm, star_zero]
    · simp only [h, Ne.symm h, ↓reduceIte]
      have := congr_fun (congr_fun hA_herm (ι x)) (ι y)
      simpa [conjTranspose_apply] using this
  -- Build Q_U = P_U + α (I - P_U) via `finProdFinEquiv` so we can apply `ky_fan_trace_le_eigenvalue_sum`!
  let e := finProdFinEquiv (m := r) (n := N')
  let ι' : Fin (r * N') ↪ Fin n := e.symm.toEmbedding.trans ι
  let A' : Matrix (Fin (r * N')) (Fin (r * N')) ℂ := Apart.submatrix e.symm e.symm
  let PU : Matrix (Fin (r * N')) (Fin (r * N')) ℂ := P.submatrix ι' ι'
  let QU : Matrix (Fin (r * N')) (Fin (r * N')) ℂ := PU + ((α : ℝ) : ℂ) • (1 - PU)
  have hA'_herm : A'.IsHermitian := by
    ext i j; simp only [A', conjTranspose_apply, Matrix.submatrix_apply]
    have := congr_fun (congr_fun hAp_herm (e.symm i)) (e.symm j)
    simpa [conjTranspose_apply] using this
  have hPU0 : PU.PosSemidef := posSemidef_submatrix_emb hP0 ι'
  have hPU1 : (1 - PU).PosSemidef := by
    have hsub : (1 : Matrix (Fin (r * N')) (Fin (r * N')) ℂ) - PU = (1 - P).submatrix ι' ι' := by
      ext x y; simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.submatrix_apply, PU,
        EmbeddingLike.apply_eq_iff_eq]
    rw [hsub]
    exact posSemidef_submatrix_emb hP1 ι'
  have hQU0 : QU.PosSemidef := by
    refine ⟨?_, fun v => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
        hPU0.isHermitian, hPU1.isHermitian]; simp [QU, Complex.star_def]
    · rw [Matrix.add_mulVec, Matrix.smul_mulVec_assoc, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have h1 := RCLike.nonneg_iff.mp (hPU0.2 v)
      have h2 := RCLike.nonneg_iff.mp (hPU1.2 v)
      rw [RCLike.nonneg_iff]
      simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        add_zero] at h1 h2 ⊢
      exact ⟨add_nonneg h1.1 (mul_nonneg hα0 h2.1), by rw [h1.2, h2.2, mul_zero, add_zero]⟩
  have hQU1 : (1 - QU).PosSemidef := by
    have h1m : 1 - QU = ((1 - α : ℝ) : ℂ) • (1 - PU) := by
      ext x y; simp only [QU, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]; push_cast; ring
    rw [h1m]
    refine ⟨?_, fun v => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hPU1.isHermitian]; simp [Complex.star_def]
    · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
      have h2 := RCLike.nonneg_iff.mp (hPU1.2 v)
      rw [RCLike.nonneg_iff]
      simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h2 ⊢
      exact ⟨mul_nonneg (by linarith) h2.1, by rw [h2.2, mul_zero]⟩
  have hPU_tr : (PU.trace).re = n' * (t : ℝ) / (n : ℝ) := by
    simp only [Matrix.trace, Matrix.diag, PU, Matrix.submatrix_apply, hP_diag]
    rw [Complex.re_sum]
    simp only [Complex.ofReal_re, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, n']
    ring
  have hQU_tr : (QU.trace).re = (t' : ℝ) := by
    have h1 : (QU.trace).re = (PU.trace).re + α * (n' - (PU.trace).re) := by
      simp only [QU, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, zero_mul, sub_zero, n']
    rw [h1, hPU_tr]
    dsimp only [α]
    rw [div_mul_cancel₀ _ (ne_of_gt hden_pos)]; ring
  have hA'_tr : A'.trace = 0 := by
    simp [Matrix.trace, Matrix.diag, A', Apart, Matrix.submatrix_apply]
  have hQU_A' : ((QU * A').trace).re = (1 - α) * score π := by
    have hmul : QU * A' = ((1 - α : ℝ) : ℂ) • (PU * A') + ((α : ℝ) : ℂ) • A' := by
      dsimp only [QU]
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
      ext x y; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hmul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hA'_tr, smul_zero, add_zero,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    congr 1
    dsimp only [score, f]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, PU, A', Apart, Matrix.submatrix_apply,
      Matrix.of_apply, Complex.re_sum, ι', ι, Equiv.coe_toEmbedding,
      Function.Embedding.trans_apply]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : (e.symm x).1 = (e.symm y).1
    · rw [if_pos h.symm, if_pos h, mul_zero, Complex.zero_re]
    · rw [if_neg (Ne.symm h), if_neg h]
  -- Transfer eigenvalues between Apart (on Fin r × Fin N') and A' (on Fin (r * N')) via `e`!
  -- Actually, directly apply scalar Ky Fan on Apart using `Q_part := QU.submatrix e e`!
  let Qpart : Matrix (Fin r × Fin N') (Fin r × Fin N') ℂ := QU.submatrix e e
  let Up := hAp_herm.eigenvectorBasis
  let yp : Fin r × Fin N' → ℝ := fun i =>
    (star (Up i : Fin r × Fin N' → ℂ) ⬝ᵥ Qpart.mulVec (Up i : Fin r × Fin N' → ℂ)).re
  have hQpart_quad : ∀ v : Fin r × Fin N' → ℂ,
      star v ⬝ᵥ Qpart.mulVec v = star (v ∘ e.symm) ⬝ᵥ QU.mulVec (v ∘ e.symm) := by
    intro v
    simp only [dotProduct, Matrix.mulVec, Qpart, Matrix.submatrix_apply, Pi.star_apply,
      Function.comp_apply]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← Equiv.sum_comp e.symm]
    simp
  have hyp0 : ∀ i, 0 ≤ yp i := fun i => by
    dsimp only [yp]; rw [hQpart_quad]; exact (RCLike.nonneg_iff.mp (hQU0.2 _)).1
  have hyp1 : ∀ i, yp i ≤ 1 := by
    intro i
    have hre : 0 ≤ (star ((Up i : Fin r × Fin N' → ℂ) ∘ e.symm) ⬝ᵥ
        (1 - QU).mulVec ((Up i : Fin r × Fin N' → ℂ) ∘ e.symm)).re :=
      (RCLike.nonneg_iff.mp (hQU1.2 _)).1
    have hunit : star ((Up i : Fin r × Fin N' → ℂ) ∘ e.symm) ⬝ᵥ
        ((Up i : Fin r × Fin N' → ℂ) ∘ e.symm) = 1 := by
      have ho := Up.orthonormal
      rw [orthonormal_iff_ite] at ho
      have hii := ho i i
      simp only [↓reduceIte, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply] at hii
      simp only [dotProduct, Pi.star_apply, Function.comp_apply]
      rw [Equiv.sum_comp e.symm (fun x => star ((Up i : Fin r × Fin N' → ℂ) x) * (Up i : Fin r × Fin N' → ℂ) x)]
      exact hii
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hunit, Complex.sub_re,
      Complex.one_re, ← hQpart_quad] at hre
    dsimp only [yp]; linarith
  let Qmat : Matrix (Fin r × Fin N') (Fin r × Fin N') ℂ :=
    Matrix.of fun u j => (Up j : Fin r × Fin N' → ℂ) u
  have hUp : Qmatᴴ * Qmat = 1 := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply, Matrix.one_apply]
    have ho := Up.orthonormal; rw [orthonormal_iff_ite] at ho
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using ho i j
  have hUp' : Qmat * Qmatᴴ = 1 := Matrix.mul_eq_one_comm.mp hUp
  have hyp_sum : ∑ i : Fin r × Fin N', yp i = (t' : ℝ) := by
    have htr : (Qmatᴴ * Qpart * Qmat).trace = Qpart.trace := by
      rw [Matrix.trace_mul_cycle, hUp', Matrix.one_mul]
    have h1 : ((Qmatᴴ * Qpart * Qmat).trace).re = ∑ i : Fin r × Fin N', yp i := by
      simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [yp, Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply, dotProduct,
        Matrix.mulVec, Pi.star_apply]
      congr 1; simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    have htr2 : Qpart.trace = QU.trace := by
      simp only [Matrix.trace, Matrix.diag, Qpart, Matrix.submatrix_apply]
      exact Equiv.sum_comp e (fun j => QU j j)
    rw [← h1, htr, htr2, hQU_tr]
  have hQA_sum : ((Qpart * Apart).trace).re = ∑ i : Fin r × Fin N', yp i * hAp_herm.eigenvalues i := by
    have htr : (Qmatᴴ * (Qpart * Apart) * Qmat).trace = (Qpart * Apart).trace := by
      rw [Matrix.trace_mul_cycle, hUp', Matrix.one_mul]
    have hcol : Apart * Qmat =
        Matrix.of fun u j => (hAp_herm.eigenvalues j : ℂ) * (Up j : Fin r × Fin N' → ℂ) u := by
      ext u j
      simp only [Matrix.mul_apply, Qmat, Matrix.of_apply]
      have heig := congr_fun (hAp_herm.mulVec_eigenvectorBasis j) u
      simpa [Matrix.mulVec, dotProduct, Complex.real_smul] using heig
    rw [← htr, Matrix.mul_assoc Qmatᴴ, Matrix.mul_assoc Qpart, hcol]
    simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hent : (Qmatᴴ * (Qpart * Matrix.of fun u j =>
        (hAp_herm.eigenvalues j : ℂ) * (Up j : Fin r × Fin N' → ℂ) u)) i i =
        ((hAp_herm.eigenvalues i : ℂ)) *
          (star (Up i : Fin r × Fin N' → ℂ) ⬝ᵥ Qpart.mulVec (Up i : Fin r × Fin N' → ℂ)) := by
      simp only [Matrix.mul_apply, conjTranspose_apply, Qmat, Matrix.of_apply, dotProduct,
        Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hent, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    dsimp only [yp]; ring
  have hQpart_Apart : ((Qpart * Apart).trace).re = ((QU * A').trace).re := by
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Qpart, A', Matrix.submatrix_apply]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp e.symm]
    simp
  -- Apply scalar_ky_fan transferred via `e`!
  obtain ⟨I', hI'_card, hI'_ge⟩ := scalar_ky_fan ht'n' (hAp_herm.eigenvalues ∘ e.symm) (yp ∘ e.symm)
    (fun i => hyp0 (e.symm i)) (fun i => hyp1 (e.symm i))
    (by rw [← hyp_sum]; exact Equiv.sum_comp e.symm yp)
  let I : Finset (Fin r × Fin N') := I'.map e.symm.toEmbedding
  have hI_card : I.card = t' := by rw [Finset.card_map, hI'_card]
  have hI_sum : ∑ i ∈ I, hAp_herm.eigenvalues i = ∑ i ∈ I', (hAp_herm.eigenvalues ∘ e.symm) i := by
    simp [I]
  have hsum_y : ∑ i : Fin (r * N'), (yp ∘ e.symm) i * (hAp_herm.eigenvalues ∘ e.symm) i =
      ∑ i : Fin r × Fin N', yp i * hAp_herm.eigenvalues i :=
    Equiv.sum_comp e.symm (fun x => yp x * hAp_herm.eigenvalues x)
  refine ⟨ι, hAp_herm, I, hI_card, ?_⟩
  rw [hI_sum]
  have hle1 : (1 - α) * score π ≤ ∑ i ∈ I', (hAp_herm.eigenvalues ∘ e.symm) i := by
    linarith [hI'_ge, hsum_y, hQA_sum, hQpart_Apart, hQU_A']
  have hle2 : (1 - α) * ((1 - 1 / (r : ℝ)) * (n' ^ 2 / ((n : ℝ) * ((n : ℝ) - 1))) * ((P * A).trace).re) ≤
      (1 - α) * score π :=
    mul_le_mul_of_nonneg_left hscore_ge (by linarith)
  linarith

/-! ### 5. Theorem 1.3(b): Full Bipartite Laplacian Eigenvalue Sum for Unbalanced Hadamard Blow-Up -/

private lemma sum_fin_two_mul {N : ℕ} (f : Fin (2 * N) → ℂ) :
    ∑ i : Fin (2 * N), f i =
      (∑ j : Fin N, f ⟨j.val, by omega⟩) + ∑ j : Fin N, f ⟨N + j.val, by omega⟩ := by
  have h1 : ∑ i : Fin (2 * N), f i =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * N) => i.val < N), f i +
      ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * N) => ¬ i.val < N), f i :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [h1]; congr 1
  · refine Finset.sum_bij (fun i hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i1 _ i2 _ h; have hv := congr_arg Fin.val h; exact Fin.ext hv
    · intro j _; exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
    · intro _ _; rfl
  · refine Finset.sum_bij (fun i hi => (⟨i.val - N, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i1 h1 i2 h2 h
      have hi1 := (Finset.mem_filter.mp h1).2
      have hi2 := (Finset.mem_filter.mp h2).2
      have hv := congr_arg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨N + j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, ?_⟩
      exact Fin.ext (by dsimp only; omega)
    · intro i hi
      have hni := (Finset.mem_filter.mp hi).2
      congr 1; exact Fin.ext (by dsimp only; omega)

private lemma mulVec_dotProduct_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u v : Fin n → ℝ) :
    (A.mulVec u) ⬝ᵥ (A.mulVec v) = u ⬝ᵥ ((Aᵀ * A).mulVec v) := by
  symm
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- **Theorem 1.3(b) (Complete Bipartite Hadamard Blow-Up Laplacian Eigenvalue Sum).**
Given any `t × t` real Hadamard matrix `H` (`Hᵀ H = t I_t`), any block assignment
`blk : Fin N → Fin t` whose blocks all have size `d_a ≥ d ≥ 1`, and any `k` with
`2 * N - t ≤ k ≤ 2 * N` (so `t' := 2 * N - k ≤ t`), the signed bipartite complete graph
`Σ = (K_{N, N}, σ)` with biadjacency `B_{uv} = H_{blk u, blk v}` satisfies:
there exists a `k`-element subset `I` of eigenvalues of `L_Σ` such that
`∑ i ∈ I, λ_i(L_Σ) ≥ N^2 + k^2 / 4 + t' * d * √t - (t')^2 / 4`. -/
theorem theorem_1_3_b_bipartite_hadamard_laplacian {N t d k : ℕ}
    (ht : 1 ≤ t) (hd : 1 ≤ d)
    (H : Matrix (Fin t) (Fin t) ℝ)
    (hH : Hᵀ * H = (t : ℝ) • (1 : Matrix (Fin t) (Fin t) ℝ))
    (blk : Fin N → Fin t)
    (hdd : ∀ a : Fin t, d ≤ (Finset.univ.filter (fun u => blk u = a)).card)
    (hk_lo : 2 * N - t ≤ k) (hk_hi : k ≤ 2 * N) :
    let B : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun u v => H (blk u) (blk v)
    let L : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
      Matrix.of fun i j =>
        if i = j then (N : ℂ)
        else if hi : i.val < N then
          if hj : j.val < N then 0 else -((B ⟨i.val, hi⟩ ⟨j.val - N, by omega⟩ : ℝ) : ℂ)
        else
          if hj : j.val < N then -((B ⟨j.val, hj⟩ ⟨i.val - N, by omega⟩ : ℝ) : ℂ) else 0
    ∃ (hL : L.IsHermitian) (I : Finset (Fin (2 * N))),
      I.card = k ∧
      (N : ℝ) ^ 2 + (k : ℝ) ^ 2 / 4 +
        ((2 * N - k : ℕ) : ℝ) * (d : ℝ) * Real.sqrt (t : ℝ) -
        (((2 * N - k : ℕ) : ℝ) ^ 2) / 4 ≤
      ∑ i ∈ I, hL.eigenvalues i := by
  intro B L
  have hL : L.IsHermitian := by
    ext i j
    simp only [L, conjTranspose_apply, Matrix.of_apply, Complex.star_def]
    by_cases hij : j = i
    · subst hij; simp
    · simp only [hij, Ne.symm hij, ↓reduceIte]
      by_cases hi : i.val < N <;> by_cases hj : j.val < N <;>
        simp [hi, hj]
  -- Block sizes dd a = |(blk ⁻¹ {a})| ≥ d ≥ 1.
  let dd : Fin t → ℝ := fun a => ((Finset.univ.filter (fun u => blk u = a)).card : ℝ)
  have hdd_ge : ∀ a : Fin t, (d : ℝ) ≤ dd a := fun a => by dsimp only [dd]; exact_mod_cast hdd a
  have hdd_pos : ∀ a : Fin t, (0 : ℝ) < dd a := fun a => by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith [hdd_ge a]
  let D : Matrix (Fin t) (Fin t) ℝ := Matrix.diagonal fun a => Real.sqrt (dd a)
  let M : Matrix (Fin t) (Fin t) ℝ := D * H * D
  let G : Matrix (Fin t) (Fin t) ℝ := Mᵀ * M
  have hG_herm : G.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  -- Orthonormal eigenbasis of G on ℝ^t with eigenvalues μ_a ≥ d^2 * t > 0!
  let vg := hG_herm.eigenvectorBasis
  have hμ_ge : ∀ a : Fin t, (d : ℝ) ^ 2 * (t : ℝ) ≤ hG_herm.eigenvalues a := by
    intro a
    let x : Fin t → ℝ := vg a
    have hunit : x ⬝ᵥ x = 1 := by
      have ho := vg.orthonormal; rw [orthonormal_iff_ite] at ho
      simpa [x, EuclideanSpace.inner_eq_star_dotProduct] using ho a a
    have hray : hG_herm.eigenvalues a = (M.mulVec x) ⬝ᵥ (M.mulVec x) := by
      have heig : G.mulVec x = (hG_herm.eigenvalues a) • x := hG_herm.mulVec_eigenvectorBasis a
      have h1 : x ⬝ᵥ (G.mulVec x) = hG_herm.eigenvalues a := by
        rw [heig, dotProduct_smul, smul_eq_mul, hunit, mul_one]
      have h2 : x ⬝ᵥ (G.mulVec x) = (M.mulVec x) ⬝ᵥ (M.mulVec x) := by
        dsimp only [G]; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      linarith
    have hgram := hadamard_blowup_gram_ge H hH (Nat.cast_nonneg d) dd hdd_ge x
    rw [hunit, mul_one] at hgram
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hμ_pos : ∀ a : Fin t, 0 < hG_herm.eigenvalues a := fun a =>
    lt_of_lt_of_le (by positivity) (hμ_ge a)
  -- Block-isometry W : Fin N × Fin t with W_{u, a} = d_a^(-1/2) 1_{blk u = a}, so Wᵀ W = I_t and B = W M Wᵀ.
  let W : Matrix (Fin N) (Fin t) ℝ :=
    Matrix.of fun u a => if blk u = a then (Real.sqrt (dd a))⁻¹ else 0
  have hWtW : Wᵀ * W = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, W, Matrix.of_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      have h1 : ∀ u : Fin N,
          (if blk u = a then (Real.sqrt (dd a))⁻¹ else 0) *
          (if blk u = a then (Real.sqrt (dd a))⁻¹ else 0) =
          if blk u = a then (dd a)⁻¹ else 0 := fun u => by
        by_cases h : blk u = a
        · simp only [h, ↓reduceIte, ← mul_inv, Real.mul_self_sqrt (le_of_lt (hdd_pos a))]
        · simp [h]
      simp_rw [h1, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hpos := hdd_pos a
      dsimp only [dd] at hpos ⊢
      exact mul_inv_cancel₀ (ne_of_gt hpos)
    · simp only [hab, ↓reduceIte]
      exact Finset.sum_eq_zero fun u _ => by
        by_cases h : blk u = a
        · simp [h, hab]
        · simp [h]
  have hM_ent : ∀ a b : Fin t, M a b = Real.sqrt (dd a) * H a b * Real.sqrt (dd b) := fun a b => by
    simp only [M, D, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hB_eq : B = W * M * Wᵀ := by
    ext u v
    simp only [B, Matrix.mul_apply, Matrix.transpose_apply, W, Matrix.of_apply]
    rw [Finset.sum_eq_single (blk v)]
    · rw [if_pos rfl, Finset.sum_eq_single (blk u)]
      · rw [if_pos rfl, hM_ent]
        have h1 : (Real.sqrt (dd (blk u)))⁻¹ * Real.sqrt (dd (blk u)) = 1 :=
          inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hdd_pos (blk u))))
        have h2 : Real.sqrt (dd (blk v)) * (Real.sqrt (dd (blk v)))⁻¹ = 1 :=
          mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hdd_pos (blk v))))
        symm
        calc (Real.sqrt (dd (blk u)))⁻¹ * (Real.sqrt (dd (blk u)) * H (blk u) (blk v) * Real.sqrt (dd (blk v))) *
              (Real.sqrt (dd (blk v)))⁻¹
            = ((Real.sqrt (dd (blk u)))⁻¹ * Real.sqrt (dd (blk u))) * H (blk u) (blk v) *
              (Real.sqrt (dd (blk v)) * (Real.sqrt (dd (blk v)))⁻¹) := by ring
          _ = H (blk u) (blk v) := by rw [h1, h2, one_mul, mul_one]
      · intro a _ ha; simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Define orthonormal vectors z_a ∈ ℝ^{2N} (a ∈ Fin t) with z_a^T A z_a = √(μ_a) ≥ d √t!
  let xv : Fin t → (Fin N → ℝ) := fun a => W.mulVec (vg a)
  let yv : Fin t → (Fin N → ℝ) := fun a => (Real.sqrt (hG_herm.eigenvalues a))⁻¹ • (B.mulVec (xv a))
  have hBx : ∀ a : Fin t, B.mulVec (xv a) = W.mulVec (M.mulVec (vg a)) := by
    intro a
    dsimp only [xv]
    calc B.mulVec (W.mulVec (vg a))
        = ((W * M * Wᵀ) * W).mulVec (vg a) := by rw [hB_eq, Matrix.mulVec_mulVec]
      _ = (W * M * (Wᵀ * W)).mulVec (vg a) := by simp only [Matrix.mul_assoc]
      _ = (W * M).mulVec (vg a) := by rw [hWtW, Matrix.mul_one]
      _ = W.mulVec (M.mulVec (vg a)) := by rw [← Matrix.mulVec_mulVec]
  have hx_orth : ∀ a b : Fin t, xv a ⬝ᵥ xv b = if a = b then 1 else 0 := by
    intro a b
    dsimp only [xv]
    have h1 : (W.mulVec (vg a)) ⬝ᵥ (W.mulVec (vg b)) = (vg a : Fin t → ℝ) ⬝ᵥ ((Wᵀ * W).mulVec (vg b)) :=
      mulVec_dotProduct_mulVec W (vg a) (vg b)
    rw [h1, hWtW, Matrix.one_mulVec]
    have ho := vg.orthonormal; rw [orthonormal_iff_ite] at ho
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using ho a b
  have hy_orth : ∀ a b : Fin t, yv a ⬝ᵥ yv b = if a = b then 1 else 0 := by
    intro a b
    dsimp only [yv]
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hBx a, hBx b]
    have h1 : (W.mulVec (M.mulVec (vg a))) ⬝ᵥ (W.mulVec (M.mulVec (vg b))) =
        (vg a : Fin t → ℝ) ⬝ᵥ (G.mulVec (vg b)) := by
      calc (W.mulVec (M.mulVec (vg a))) ⬝ᵥ (W.mulVec (M.mulVec (vg b)))
          = (M.mulVec (vg a)) ⬝ᵥ ((Wᵀ * W).mulVec (M.mulVec (vg b))) :=
            mulVec_dotProduct_mulVec W (M.mulVec (vg a)) (M.mulVec (vg b))
        _ = (M.mulVec (vg a)) ⬝ᵥ (M.mulVec (vg b)) := by rw [hWtW, Matrix.one_mulVec]
        _ = (vg a : Fin t → ℝ) ⬝ᵥ ((Mᵀ * M).mulVec (vg b)) :=
            mulVec_dotProduct_mulVec M (vg a) (vg b)
    have heig : G.mulVec (vg b) = (hG_herm.eigenvalues b) • (vg b : Fin t → ℝ) :=
      hG_herm.mulVec_eigenvectorBasis b
    rw [h1, heig, dotProduct_smul, smul_eq_mul]
    have ho := vg.orthonormal; rw [orthonormal_iff_ite] at ho
    have hab : (vg a : Fin t → ℝ) ⬝ᵥ (vg b : Fin t → ℝ) = if a = b then 1 else 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct] using ho a b
    rw [hab]
    by_cases h : a = b
    · subst h
      simp only [↓reduceIte, mul_one]
      have hpos := hμ_pos a
      have hsq : Real.sqrt (hG_herm.eigenvalues a) * Real.sqrt (hG_herm.eigenvalues a) =
          hG_herm.eigenvalues a := Real.mul_self_sqrt (le_of_lt hpos)
      calc (Real.sqrt (hG_herm.eigenvalues a))⁻¹ *
            ((Real.sqrt (hG_herm.eigenvalues a))⁻¹ * hG_herm.eigenvalues a)
          = ((Real.sqrt (hG_herm.eigenvalues a))⁻¹ * (Real.sqrt (hG_herm.eigenvalues a))⁻¹) *
            hG_herm.eigenvalues a := by ring
        _ = (Real.sqrt (hG_herm.eigenvalues a) * Real.sqrt (hG_herm.eigenvalues a))⁻¹ *
            hG_herm.eigenvalues a := by rw [← mul_inv]
        _ = (hG_herm.eigenvalues a)⁻¹ * hG_herm.eigenvalues a := by rw [hsq]
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hpos)
    · simp [h]
  have hyBx : ∀ a : Fin t, yv a ⬝ᵥ (B.mulVec (xv a)) = Real.sqrt (hG_herm.eigenvalues a) := by
    intro a
    have hnorm : (B.mulVec (xv a)) ⬝ᵥ (B.mulVec (xv a)) = hG_herm.eigenvalues a := by
      rw [hBx a]
      calc (W.mulVec (M.mulVec (vg a))) ⬝ᵥ (W.mulVec (M.mulVec (vg a)))
          = (M.mulVec (vg a)) ⬝ᵥ ((Wᵀ * W).mulVec (M.mulVec (vg a))) :=
            mulVec_dotProduct_mulVec W (M.mulVec (vg a)) (M.mulVec (vg a))
        _ = (M.mulVec (vg a)) ⬝ᵥ (M.mulVec (vg a)) := by rw [hWtW, Matrix.one_mulVec]
        _ = (vg a : Fin t → ℝ) ⬝ᵥ (G.mulVec (vg a)) :=
            mulVec_dotProduct_mulVec M (vg a) (vg a)
        _ = hG_herm.eigenvalues a := by
            have heig : G.mulVec (vg a) = (hG_herm.eigenvalues a) • (vg a : Fin t → ℝ) :=
              hG_herm.mulVec_eigenvectorBasis a
            rw [heig, dotProduct_smul, smul_eq_mul]
            have ho := vg.orthonormal; rw [orthonormal_iff_ite] at ho
            have haa : (vg a : Fin t → ℝ) ⬝ᵥ (vg a : Fin t → ℝ) = 1 := by
              simpa [EuclideanSpace.inner_eq_star_dotProduct] using ho a a
            rw [haa, mul_one]
    dsimp only [yv]
    rw [smul_dotProduct, smul_eq_mul, hnorm]
    have hpos := hμ_pos a
    calc (Real.sqrt (hG_herm.eigenvalues a))⁻¹ * hG_herm.eigenvalues a
        = (Real.sqrt (hG_herm.eigenvalues a))⁻¹ *
            (Real.sqrt (hG_herm.eigenvalues a) * Real.sqrt (hG_herm.eigenvalues a)) := by
          rw [Real.mul_self_sqrt (le_of_lt hpos)]
      _ = Real.sqrt (hG_herm.eigenvalues a) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr hpos)), one_mul]
  -- Embed into ℂ^{2N}: z_a = (1/√2) * (y_a, x_a) for a < t' := 2N - k ≤ t!
  let t' : ℕ := 2 * N - k
  have ht'_le_t : t' ≤ t := by dsimp only [t']; omega
  let zv : Fin t → (Fin (2 * N) → ℂ) := fun a i =>
    if hi : i.val < N then ((yv a ⟨i.val, hi⟩ / Real.sqrt 2 : ℝ) : ℂ)
    else ((xv a ⟨i.val - N, by omega⟩ / Real.sqrt 2 : ℝ) : ℂ)
  have hzv_lo : ∀ (a : Fin t) (j : Fin N),
      zv a ⟨j.val, by omega⟩ = ((yv a j / Real.sqrt 2 : ℝ) : ℂ) := fun a j => by
    simp only [zv, j.isLt, ↓reduceDIte, Fin.eta]
  have hzv_hi : ∀ (a : Fin t) (j : Fin N),
      zv a ⟨N + j.val, by omega⟩ = ((xv a j / Real.sqrt 2 : ℝ) : ℂ) := fun a j => by
    have hnot : ¬ (N + j.val < N) := by omega
    have hsub : (⟨N + j.val - N, by omega⟩ : Fin N) = j := Fin.ext (by dsimp only; omega)
    simp only [zv, hnot, ↓reduceDIte, hsub]
  have hz_orth : ∀ a b : Fin t, star (zv a) ⬝ᵥ zv b = if a = b then 1 else 0 := by
    intro a b
    rw [dotProduct, sum_fin_two_mul]
    have hlo : ∑ j : Fin N, star (zv a) ⟨j.val, by omega⟩ * zv b ⟨j.val, by omega⟩ =
        (((yv a ⬝ᵥ yv b) / 2 : ℝ) : ℂ) := by
      simp only [Pi.star_apply, hzv_lo, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, ← Complex.ofReal_sum, dotProduct]
      congr 1; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    have hhi : ∑ j : Fin N, star (zv a) ⟨N + j.val, by omega⟩ * zv b ⟨N + j.val, by omega⟩ =
        (((xv a ⬝ᵥ xv b) / 2 : ℝ) : ℂ) := by
      simp only [Pi.star_apply, hzv_hi, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, ← Complex.ofReal_sum, dotProduct]
      congr 1; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
    rw [hlo, hhi, hy_orth a b, hx_orth a b]
    by_cases h : a = b
    · simp [h]; norm_num
    · simp [h]
  -- Compute Rayleigh quotient (star (zv a) ⬝ᵥ L.mulVec (zv a)).re = N - √(μ_a)!
  have hz_L : ∀ a : Fin t, (star (zv a) ⬝ᵥ L.mulVec (zv a)).re =
      (N : ℝ) - Real.sqrt (hG_herm.eigenvalues a) := by
    intro a
    let Abip : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ := (N : ℂ) • 1 - L
    have hL_eq : L = (N : ℂ) • 1 - Abip := by dsimp only [Abip]; abel
    have hA_ent : ∀ i j : Fin (2 * N), Abip i j =
        if hi : i.val < N then
          if hj : j.val < N then 0 else ((B ⟨i.val, hi⟩ ⟨j.val - N, by omega⟩ : ℝ) : ℂ)
        else
          if hj : j.val < N then ((B ⟨j.val, hj⟩ ⟨i.val - N, by omega⟩ : ℝ) : ℂ) else 0 := by
      intro i j
      simp only [Abip, L, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
        smul_eq_mul]
      by_cases hij : i = j
      · subst hij; by_cases hi : i.val < N <;> simp [hi]
      · simp only [hij, ↓reduceIte, mul_zero, zero_sub]
        by_cases hi : i.val < N <;> by_cases hj : j.val < N <;> simp [hi, hj]
    have hA_ll : ∀ u v : Fin N, Abip ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ = 0 := fun u v => by
      simp [hA_ent, u.isLt, v.isLt]
    have hA_lh : ∀ u v : Fin N, Abip ⟨u.val, by omega⟩ ⟨N + v.val, by omega⟩ = ((B u v : ℝ) : ℂ) := by
      intro u v
      have hnot : ¬ (N + v.val < N) := by omega
      have hsub : (⟨N + v.val - N, by omega⟩ : Fin N) = v := Fin.ext (by dsimp only; omega)
      simp [hA_ent, u.isLt, hnot, hsub]
    have hA_hl : ∀ u v : Fin N, Abip ⟨N + u.val, by omega⟩ ⟨v.val, by omega⟩ = ((B v u : ℝ) : ℂ) := by
      intro u v
      have hnot : ¬ (N + u.val < N) := by omega
      have hsub : (⟨N + u.val - N, by omega⟩ : Fin N) = u := Fin.ext (by dsimp only; omega)
      simp [hA_ent, v.isLt, hnot, hsub]
    have hA_hh : ∀ u v : Fin N, Abip ⟨N + u.val, by omega⟩ ⟨N + v.val, by omega⟩ = 0 := by
      intro u v
      have hnot1 : ¬ (N + u.val < N) := by omega
      have hnot2 : ¬ (N + v.val < N) := by omega
      simp [hA_ent, hnot1, hnot2]
    have hA_quad : (star (zv a) ⬝ᵥ Abip.mulVec (zv a)).re = Real.sqrt (hG_herm.eigenvalues a) := by
      have hC : star (zv a) ⬝ᵥ Abip.mulVec (zv a) = ((yv a ⬝ᵥ (B.mulVec (xv a)) : ℝ) : ℂ) := by
        rw [dotProduct, sum_fin_two_mul]
        have htop : ∑ u : Fin N, star (zv a) ⟨u.val, by omega⟩ *
            (Abip.mulVec (zv a)) ⟨u.val, by omega⟩ =
            (((yv a ⬝ᵥ (B.mulVec (xv a))) / 2 : ℝ) : ℂ) := by
          simp only [Matrix.mulVec, dotProduct, Pi.star_apply]
          simp_rw [sum_fin_two_mul, hA_ll, hA_lh, hzv_lo, hzv_hi]
          simp only [zero_mul, Finset.sum_const_zero, zero_add, Complex.star_def,
            Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
          congr 1
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun v _ => ?_
          calc yv a u / Real.sqrt 2 * (B u v * (xv a v / Real.sqrt 2))
              = yv a u * (B u v * xv a v) / (Real.sqrt 2 * Real.sqrt 2) := by ring
            _ = yv a u * (B u v * xv a v) / 2 := by rw [Real.mul_self_sqrt (by norm_num)]
        have hbot : ∑ v : Fin N, star (zv a) ⟨N + v.val, by omega⟩ *
            (Abip.mulVec (zv a)) ⟨N + v.val, by omega⟩ =
            (((yv a ⬝ᵥ (B.mulVec (xv a))) / 2 : ℝ) : ℂ) := by
          simp only [Matrix.mulVec, dotProduct, Pi.star_apply]
          simp_rw [sum_fin_two_mul, hA_hl, hA_hh, hzv_lo, hzv_hi]
          simp only [zero_mul, Finset.sum_const_zero, add_zero, Complex.star_def,
            Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
          congr 1
          rw [Finset.sum_div]
          simp_rw [Finset.mul_sum, Finset.sum_div]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          calc xv a v / Real.sqrt 2 * (B u v * (yv a u / Real.sqrt 2))
              = yv a u * (B u v * xv a v) / (Real.sqrt 2 * Real.sqrt 2) := by ring
            _ = yv a u * (B u v * xv a v) / 2 := by rw [Real.mul_self_sqrt (by norm_num)]
        rw [htop, hbot, ← Complex.ofReal_add]; congr 1; ring
      rw [hC, Complex.ofReal_re, hyBx a]
    rw [hL_eq, Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hz_orth a a, if_pos rfl, mul_one, Complex.sub_re,
      Complex.natCast_re, hA_quad]
  -- Build orthogonal projection P_t' = ∑_{a < t'} z_a z_a^* and complementary Q_k = I - P_t'!
  let S_t' : Finset (Fin t) := Finset.univ.filter (fun a : Fin t => a.val < t')
  have hSt'_card : S_t'.card = t' := by
    have hbij : S_t'.card = (Finset.univ : Finset (Fin t')).card := by
      refine Finset.card_bij (fun a ha => (⟨a.val, (Finset.mem_filter.mp ha).2⟩ : Fin t')) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a1 _ a2 _ h; have hv := congr_arg Fin.val h; exact Fin.ext hv
      · intro b _
        exact ⟨⟨b.val, lt_of_lt_of_le b.isLt ht'_le_t⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
    simpa [Fintype.card_fin] using hbij
  let P_low : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
    Matrix.of fun i j => ∑ a ∈ S_t', zv a i * star (zv a j)
  have hP_herm : P_low.IsHermitian := by
    ext i j; simp only [P_low, conjTranspose_apply, Matrix.of_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hP_idem : P_low * P_low = P_low := by
    ext i j
    simp only [P_low, Matrix.mul_apply, Matrix.of_apply]
    trans ∑ a ∈ S_t', ∑ b ∈ S_t', zv a i * (star (zv a) ⬝ᵥ zv b) * star (zv b j)
    · simp_rw [Finset.sum_mul, Finset.mul_sum, dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => by ring
    · simp_rw [hz_orth]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [Ne.symm hba]
      · intro h; exact absurd ha h
  let Q_low : OrthoProj (2 * N) := ⟨P_low, hP_herm, hP_idem⟩
  let Q_top : OrthoProj (2 * N) :=
    { P := 1 - P_low
      herm := by rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm]
      idem := by rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP_idem]; abel }
  have hP_tr : (P_low.trace).re = (t' : ℝ) := by
    have htr : P_low.trace = ∑ a ∈ S_t', star (zv a) ⬝ᵥ zv a := by
      simp only [Matrix.trace, Matrix.diag, P_low, Matrix.of_apply, dotProduct, Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [htr, Complex.re_sum]
    have : ∀ a ∈ S_t', (star (zv a) ⬝ᵥ zv a).re = 1 := fun a _ => by rw [hz_orth a a]; simp
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one, hSt'_card]
  have hQ_tr : (Q_top.P.trace).re = (k : ℝ) := by
    simp only [Q_top, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, Complex.sub_re,
      Complex.natCast_re, hP_tr]
    have hkt' : t' + k = 2 * N := by dsimp only [t']; omega
    have hR : (t' : ℝ) + (k : ℝ) = ((2 * N : ℕ) : ℝ) := by exact_mod_cast hkt'
    linarith
  have hPL_tr : ((P_low * L).trace).re = ∑ a ∈ S_t', ((N : ℝ) - Real.sqrt (hG_herm.eigenvalues a)) := by
    have htr : (P_low * L).trace = ∑ a ∈ S_t', star (zv a) ⬝ᵥ L.mulVec (zv a) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, P_low, Matrix.of_apply, dotProduct,
        Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      trans ∑ i : Fin (2 * N), ∑ a ∈ S_t', ∑ j : Fin (2 * N),
          zv a i * star (zv a j) * L j i
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [htr, Complex.re_sum]
    exact Finset.sum_congr rfl fun a _ => hz_L a
  have hL_tr : (L.trace).re = 2 * (N : ℝ) ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, L, Matrix.of_apply, ↓reduceIte]
    rw [Complex.re_sum]
    simp only [Complex.natCast_re, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hQL_tr : ((Q_top.P * L).trace).re =
      2 * (N : ℝ) ^ 2 - (t' : ℝ) * (N : ℝ) + ∑ a ∈ S_t', Real.sqrt (hG_herm.eigenvalues a) := by
    simp only [Q_top, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, hL_tr,
      hPL_tr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hSt'_card]
    ring
  have hsum_sqrt_ge : (t' : ℝ) * (d : ℝ) * Real.sqrt (t : ℝ) ≤
      ∑ a ∈ S_t', Real.sqrt (hG_herm.eigenvalues a) := by
    calc (t' : ℝ) * (d : ℝ) * Real.sqrt (t : ℝ)
        = ∑ _a ∈ S_t', (d : ℝ) * Real.sqrt (t : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hSt'_card]; ring
      _ ≤ ∑ a ∈ S_t', Real.sqrt (hG_herm.eigenvalues a) := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h1 : Real.sqrt ((d : ℝ) ^ 2 * (t : ℝ)) ≤ Real.sqrt (hG_herm.eigenvalues a) :=
            Real.sqrt_le_sqrt (hμ_ge a)
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hd_pos)] at h1
          exact h1
  have ⟨hQ0, hQ1⟩ := orthoProj_posSemidef Q_top
  obtain ⟨I, hI_card, hI_ge⟩ := ky_fan_trace_le_eigenvalue_sum hk_hi hL Q_top.P hQ0 hQ1 hQ_tr
  have hkt'R : (k : ℝ) = 2 * (N : ℝ) - (t' : ℝ) := by
    have : t' + k = 2 * N := by dsimp only [t']; omega
    have hR : (t' : ℝ) + (k : ℝ) = 2 * (N : ℝ) := by exact_mod_cast this
    linarith
  have halg : (N : ℝ) ^ 2 + (k : ℝ) ^ 2 / 4 - ((t' : ℝ) ^ 2) / 4 =
      2 * (N : ℝ) ^ 2 - (t' : ℝ) * (N : ℝ) := by
    rw [hkt'R]; ring
  refine ⟨hL, I, hI_card, ?_⟩
  linarith

end MagneticBrouwer
