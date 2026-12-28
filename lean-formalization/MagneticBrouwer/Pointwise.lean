import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.PushNeg

/-!
# Pointwise Decoupling Inequalities and Parameter Optimizations

This module formalizes Section 2 of *Sharp Brouwer-Type Eigenvalue Sum Bounds for
Signed and Magnetic Graph Laplacians*, including:
* `pointwise_basic` (Lemma 2.1): basic two-square pointwise decoupling for `β ≥ 1`.
* `pointwise_shifted` (Lemma 2.2): shifted pointwise decoupling for `β ≥ 5/4`
  with `f_β(q) = β / q - 1/2`.
* `am_gm_four_term` & `am_gm_four_term_c`: exact polynomial four-term AM-GM bounds.
* `rpow_inv_neg_third_le` & `rpow_inv_neg_four_thirds_le`: elementary algebraic
  bounds for `(1 - x)^(-1/3)` and `(1 - τ)^(-4/3)`.
* `param_opt_clean`, `param_opt_k1`, `param_opt_shifted`: exact parameter optimizations
  yielding Theorems 1.1(a), 1.1(b), and 1.3(d).
-/

namespace MagneticBrouwer

open Real

/-- The optimal universal Brouwer excess constant `c_⋆ = 3 / 2^(7/3)`. -/
noncomputable def cOpt : ℝ := 3 / (2 : ℝ) ^ ((7 : ℝ) / 3)

lemma cOpt_pos : 0 < cOpt := by
  unfold cOpt
  positivity

/-- Helper: `2^(7/3) = 4 * 2^(1/3)`. -/
lemma two_rpow_seven_thirds : (2 : ℝ) ^ ((7 : ℝ) / 3) = 4 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  have h : (7 : ℝ) / 3 = 2 + 1 / 3 := by norm_num
  rw [h, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- Helper: `(2 : ℝ)^(1/3) < 3/2` (since `2 < 27/8`). -/
lemma two_rpow_one_third_lt : (2 : ℝ) ^ ((1 : ℝ) / 3) < 3 / 2 := by
  have h1 : (2 : ℝ) < (3 / 2 : ℝ) ^ (3 : ℕ) := by norm_num
  have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  by_contra h
  push_neg at h
  have h3 : (3 / 2 : ℝ) ^ (3 : ℕ) ≤ ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h 3
  linarith

/-- Helper: `25/16 < 1 + cOpt`, i.e., `9/16 < 3 / 2^(7/3)` (since `2^(7/3) < 16/3`,
which holds because `2^7 = 128 < (16/3)^3 = 4096/27 ≈ 151.7`). -/
lemma k1_gap_lt_cOpt : (25 : ℝ) / 16 < 1 + cOpt := by
  unfold cOpt
  have h27 : (2 : ℝ) ^ ((7 : ℝ) / 3) < 16 / 3 := by
    have hpow : ((2 : ℝ) ^ ((7 : ℝ) / 3)) ^ (3 : ℕ) = 128 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h128 : (128 : ℝ) < (16 / 3 : ℝ) ^ (3 : ℕ) := by norm_num
    by_contra h
    push_neg at h
    have h3 : (16 / 3 : ℝ) ^ (3 : ℕ) ≤ ((2 : ℝ) ^ ((7 : ℝ) / 3)) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) h 3
    linarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((7 : ℝ) / 3) := by positivity
  rw [show (25 : ℝ) / 16 < 1 + 3 / (2 : ℝ) ^ ((7 : ℝ) / 3) ↔
      9 / 16 < 3 / (2 : ℝ) ^ ((7 : ℝ) / 3) by constructor <;> intro h <;> linarith]
  rw [div_lt_div_iff₀ (by norm_num) hpos]
  linarith

/-- **Lemma 2.1 (Basic Pointwise Decoupling Lemma).**
For all `β ≥ 1`, `p_u, p_v ∈ [0,1]` with `q_u = 1 - p_u`, `q_v = 1 - p_v`, and `x ≥ 0`
vanishing whenever `q_u = 0` or `q_v = 0`,
`2x - q_u q_v ≤ (1 / (8β(2β - 1))) p_u p_v + β x^2 (q_u⁻¹ + q_v⁻¹)`. -/
theorem pointwise_basic
    {β p_u p_v x : ℝ}
    (hβ : 1 ≤ β)
    (hpu0 : 0 ≤ p_u) (hpu1 : p_u ≤ 1)
    (hpv0 : 0 ≤ p_v) (hpv1 : p_v ≤ 1)
    (hx : 0 ≤ x)
    (hx0 : 1 - p_u = 0 ∨ 1 - p_v = 0 → x = 0) :
    2 * x - (1 - p_u) * (1 - p_v) ≤
      1 / (8 * β * (2 * β - 1)) * (p_u * p_v) +
      β * x ^ 2 * ((1 - p_u)⁻¹ + (1 - p_v)⁻¹) := by
  set q_u := 1 - p_u with hqu_def
  set q_v := 1 - p_v with hqv_def
  have hqu0 : 0 ≤ q_u := by linarith
  have hqv0 : 0 ≤ q_v := by linarith
  have hqu1 : q_u ≤ 1 := by linarith
  have hqv1 : q_v ≤ 1 := by linarith
  have hden : 0 < 8 * β * (2 * β - 1) := by nlinarith only [hβ]
  by_cases hzero : q_u = 0 ∨ q_v = 0
  · have hx_eq : x = 0 := hx0 hzero
    subst hx_eq
    have hqq : q_u * q_v = 0 := by rcases hzero with h | h <;> simp [h]
    rw [hqq]
    have hterm : 0 ≤ 1 / (8 * β * (2 * β - 1)) * (p_u * p_v) := by positivity
    linarith only [hterm]
  · push_neg at hzero
    have hqu_pos : 0 < q_u := lt_of_le_of_ne hqu0 (Ne.symm hzero.1)
    have hqv_pos : 0 < q_v := lt_of_le_of_ne hqv0 (Ne.symm hzero.2)
    set s := q_u + q_v with hs_def
    set z := q_u * q_v with hz_def
    have hs_pos : 0 < s := by linarith
    have hz_pos : 0 < z := mul_pos hqu_pos hqv_pos
    -- Step 1: Complete the square in x.
    have h_quad : 2 * x - z / (β * s) ≤ β * x ^ 2 * (q_u⁻¹ + q_v⁻¹) := by
      have hinv : q_u⁻¹ + q_v⁻¹ = s / z := by
        rw [hs_def, hz_def]
        field_simp
        ring
      rw [hinv]
      have hβs : 0 < β * s := mul_pos (by linarith) hs_pos
      have hsq : 0 ≤ (β * s / z) * (x - z / (β * s)) ^ 2 := by positivity
      have hid : β * x ^ 2 * (s / z) - (2 * x - z / (β * s)) =
          (β * s / z) * (x - z / (β * s)) ^ 2 := by
        field_simp
        ring
      linarith
    -- Step 2: Reduce to z / (β s) - z ≤ (1 / (8β(2β - 1))) * p_u * p_v.
    suffices h_red : z / (β * s) - z ≤ 1 / (8 * β * (2 * β - 1)) * (p_u * p_v) by
      linarith
    by_cases hs_ge : 1 ≤ β * s
    · have hle : z / (β * s) - z ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ (by positivity)]
        nlinarith only [hs_ge, hz_pos]
      have hrhs : 0 ≤ 1 / (8 * β * (2 * β - 1)) * (p_u * p_v) := by positivity
      linarith only [hle, hrhs]
    · push_neg at hs_ge
      -- Here β * s < 1 and β ≥ 1, hence s < 1 and 1 - s > 0.
      have hs_lt1 : s < 1 := by nlinarith only [hβ, hs_ge, hs_pos]
      have h1ms : 0 < 1 - s := by linarith only [hs_lt1]
      have hpp : p_u * p_v = 1 - s + z := by
        rw [hs_def, hz_def, hqu_def, hqv_def]; ring
      have hpp_pos : 0 < 1 - s + z := by linarith only [h1ms, hz_pos]
      have hz_le : z ≤ s ^ 2 / 4 := by
        rw [hs_def, hz_def]
        have hid : (q_u + q_v) ^ 2 / 4 - q_u * q_v = (q_u - q_v) ^ 2 / 4 := by ring
        exact sub_nonneg.mp (hid ▸ div_nonneg (sq_nonneg (q_u - q_v)) (by norm_num))
      set q := s / 2 with hq_def
      have h1mq_pos : 0 < 1 - q := by
        rw [hq_def]
        exact sub_pos.mpr (lt_trans (div_lt_div_of_pos_right hs_lt1 zero_lt_two) (by norm_num))
      have hfrac_pos : 0 < 1 / (β * s) - 1 := by
        rw [sub_pos, lt_div_iff₀ (by positivity)]; linarith only [hs_ge]
      -- Step 2a: z / (1 - s + z) ≤ q^2 / (1 - q)^2 because 1 - s > 0 and z ≤ q^2.
      have hmon : z / (1 - s + z) ≤ q ^ 2 / (1 - q) ^ 2 := by
        have h1ms_q : 1 - s + q ^ 2 = (1 - q) ^ 2 := by rw [hq_def]; ring
        rw [div_le_div_iff₀ hpp_pos (by positivity)]
        have hz_q : z ≤ q ^ 2 := by rw [hq_def]; linarith only [hz_le]
        nlinarith only [h1ms_q, h1ms, hz_q]
      -- Step 2b: Perfect-square inequality (1/(β s) - 1) * q^2 / (1 - q)^2 ≤ 1/(8β(2β-1)).
      have hperf : (1 / (β * s) - 1) * (q ^ 2 / (1 - q) ^ 2) ≤ 1 / (8 * β * (2 * β - 1)) := by
        have hsq : 0 ≤ (1 - (4 * β - 1) * q) ^ 2 := sq_nonneg _
        have hs2q : s = 2 * q := by rw [hq_def]; ring
        have hq_pos : 0 < q := by linarith
        rw [hs2q]
        have hβ2q : 0 < β * (2 * q) := by positivity
        have h1mq2 : 0 < (1 - q) ^ 2 := by positivity
        have hkey : (1 / (β * (2 * q)) - 1) * q ^ 2 * (8 * β * (2 * β - 1)) ≤ (1 - q) ^ 2 := by
          have hid : (1 - q) ^ 2 - (1 / (β * (2 * q)) - 1) * q ^ 2 * (8 * β * (2 * β - 1)) =
              (1 - (4 * β - 1) * q) ^ 2 := by
            field_simp
            ring
          linarith
        have hstep : (1 / (β * (2 * q)) - 1) * (q ^ 2 / (1 - q) ^ 2) =
            ((1 / (β * (2 * q)) - 1) * q ^ 2) / (1 - q) ^ 2 := by ring
        rw [hstep, div_le_div_iff₀ h1mq2 hden]
        linarith
      -- Combine Steps 2a and 2b.
      have hcomb : (1 / (β * s) - 1) * (z / (1 - s + z)) ≤ 1 / (8 * β * (2 * β - 1)) := by
        calc (1 / (β * s) - 1) * (z / (1 - s + z))
            ≤ (1 / (β * s) - 1) * (q ^ 2 / (1 - q) ^ 2) :=
              mul_le_mul_of_nonneg_left hmon (le_of_lt hfrac_pos)
          _ ≤ 1 / (8 * β * (2 * β - 1)) := hperf
      have hlhs_eq : z / (β * s) - z = (1 / (β * s) - 1) * (z / (1 - s + z)) * (1 - s + z) := by
        field_simp
        ring
      rw [hpp, hlhs_eq]
      exact mul_le_mul_of_nonneg_right hcomb (le_of_lt hpp_pos)

/-- The shifted vertex weight `f_β(q) = β / q - 1/2` for `q > 0`, and `0` for `q = 0`. -/
noncomputable def shiftedWeight (β q : ℝ) : ℝ :=
  if q = 0 then 0 else β / q - 1 / 2

lemma shiftedWeight_pos {β q : ℝ} (hβ : 5 / 4 ≤ β) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    0 < shiftedWeight β q := by
  unfold shiftedWeight
  rw [if_neg (ne_of_gt hq0)]
  have h1 : β ≤ β / q := by
    rw [le_div_iff₀ hq0]
    nlinarith only [hβ, hq0, hq1]
  linarith only [hβ, h1]

lemma shiftedWeight_nonneg {β q : ℝ} (hβ : 5 / 4 ≤ β) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ shiftedWeight β q := by
  rcases eq_or_lt_of_le hq0 with rfl | hpos
  · simp [shiftedWeight]
  · exact le_of_lt (shiftedWeight_pos hβ hpos hq1)

/-- **Lemma 2.2 (Shifted Pointwise Decoupling Lemma).**
For all `β ≥ 5/4`, `p_u, p_v ∈ [0,1]` with `q_u = 1 - p_u`, `q_v = 1 - p_v`, and `x ≥ 0`
vanishing whenever `q_u = 0` or `q_v = 0`,
`2x - q_u q_v ≤ ((2β - 1) / (32 β^2 (β - 1))) p_u p_v + (f_β(q_u) + f_β(q_v)) x^2`. -/
theorem pointwise_shifted
    {β p_u p_v x : ℝ}
    (hβ : 5 / 4 ≤ β)
    (hpu0 : 0 ≤ p_u) (hpu1 : p_u ≤ 1)
    (hpv0 : 0 ≤ p_v) (hpv1 : p_v ≤ 1)
    (hx : 0 ≤ x)
    (hx0 : 1 - p_u = 0 ∨ 1 - p_v = 0 → x = 0) :
    2 * x - (1 - p_u) * (1 - p_v) ≤
      (2 * β - 1) / (32 * β ^ 2 * (β - 1)) * (p_u * p_v) +
      (shiftedWeight β (1 - p_u) + shiftedWeight β (1 - p_v)) * x ^ 2 := by
  set q_u := 1 - p_u with hqu_def
  set q_v := 1 - p_v with hqv_def
  have hqu0 : 0 ≤ q_u := by linarith
  have hqv0 : 0 ≤ q_v := by linarith
  have hqu1 : q_u ≤ 1 := by linarith
  have hqv1 : q_v ≤ 1 := by linarith
  set α := (2 * β - 1) / (32 * β ^ 2 * (β - 1)) with hα_def
  have hα_pos : 0 < α := by
    rw [hα_def]
    have h1 : 0 < 2 * β - 1 := by linarith only [hβ]
    have h2 : 0 < 32 * β ^ 2 * (β - 1) := by nlinarith only [hβ]
    exact div_pos h1 h2
  by_cases hzero : q_u = 0 ∨ q_v = 0
  · have hx_eq : x = 0 := hx0 hzero
    subst hx_eq
    have hqq : q_u * q_v = 0 := by rcases hzero with h | h <;> simp [h]
    rw [hqq]
    have hterm : 0 ≤ α * (p_u * p_v) := by positivity
    linarith only [hterm]
  · push_neg at hzero
    have hqu_pos : 0 < q_u := lt_of_le_of_ne hqu0 (Ne.symm hzero.1)
    have hqv_pos : 0 < q_v := lt_of_le_of_ne hqv0 (Ne.symm hzero.2)
    set s := q_u + q_v with hs_def
    set z := q_u * q_v with hz_def
    have hs_pos : 0 < s := by rw [hs_def]; linarith only [hqu_pos, hqv_pos]
    have hz_pos : 0 < z := mul_pos hqu_pos hqv_pos
    have hz_le_half_s : z ≤ s / 2 := by
      rw [hs_def, hz_def]
      have hid : (q_u + q_v) / 2 - q_u * q_v = (q_u * (1 - q_v) + q_v * (1 - q_u)) / 2 := by ring
      exact sub_nonneg.mp (hid ▸ div_nonneg
        (add_nonneg (mul_nonneg hqu0 (sub_nonneg.mpr hqv1)) (mul_nonneg hqv0 (sub_nonneg.mpr hqu1)))
        zero_le_two)
    have hβsz_pos : 0 < β * s - z := by
      have h1 : (5 / 4 : ℝ) * s ≤ β * s := mul_le_mul_of_nonneg_right hβ (le_of_lt hs_pos)
      have h2 : s / 2 < (5 / 4 : ℝ) * s := by
        have : (1 / 2 : ℝ) * s < (5 / 4 : ℝ) * s := mul_lt_mul_of_pos_right (by norm_num) hs_pos
        linarith only [this]
      exact sub_pos.mpr (lt_of_le_of_lt hz_le_half_s (lt_of_lt_of_le h2 h1))
    have hfsum : shiftedWeight β q_u + shiftedWeight β q_v = (β * s - z) / z := by
      unfold shiftedWeight
      rw [if_neg (ne_of_gt hqu_pos), if_neg (ne_of_gt hqv_pos), hs_def, hz_def]
      field_simp
      ring
    -- Step 1: Complete the square in x.
    have h_quad : 2 * x - z / (β * s - z) ≤
        (shiftedWeight β q_u + shiftedWeight β q_v) * x ^ 2 := by
      rw [hfsum]
      have hsq : 0 ≤ ((β * s - z) / z) * (x - z / (β * s - z)) ^ 2 := by positivity
      have hid : ((β * s - z) / z) * x ^ 2 - (2 * x - z / (β * s - z)) =
          ((β * s - z) / z) * (x - z / (β * s - z)) ^ 2 := by
        field_simp
        ring
      linarith
    suffices h_red : z / (β * s - z) - z ≤ α * (p_u * p_v) by linarith
    by_cases hge : 1 ≤ β * s - z
    · have hle : z / (β * s - z) - z ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ hβsz_pos]
        nlinarith only [hge, hz_pos]
      have hrhs : 0 ≤ α * (p_u * p_v) := by positivity
      linarith only [hle, hrhs]
    · push_neg at hge
      -- Here β * s - z < 1 and β ≥ 5/4, so necessarily s < 1.
      have hz_le : z ≤ s ^ 2 / 4 := by
        rw [hs_def, hz_def]
        have hid : (q_u + q_v) ^ 2 / 4 - q_u * q_v = (q_u - q_v) ^ 2 / 4 := by ring
        exact sub_nonneg.mp (hid ▸ div_nonneg (sq_nonneg (q_u - q_v)) (by norm_num))
      have hs_lt1 : s < 1 := by
        by_contra h1
        push_neg at h1
        have hs_le2 : s ≤ 2 := by rw [hs_def]; linarith only [hqu1, hqv1]
        have hconc : 1 ≤ β * s - s ^ 2 / 4 := by
          have hid : β * s - s ^ 2 / 4 - 1 = (β - 5 / 4) * s + (s - 1) * (4 - s) / 4 := by ring
          have hs0 : 0 ≤ s := le_trans zero_le_one h1
          have h4ms : 0 ≤ 4 - s := by linarith only [hs_le2]
          exact sub_nonneg.mp (hid ▸ add_nonneg
            (mul_nonneg (sub_nonneg.mpr hβ) hs0)
            (div_nonneg (mul_nonneg (sub_nonneg.mpr h1) h4ms) (by norm_num)))
        exact absurd (le_trans hconc (sub_le_sub_left hz_le (β * s))) (not_le_of_gt hge)
      have h1ms : 0 < 1 - s := by linarith only [hs_lt1]
      have hpp : p_u * p_v = 1 - s + z := by
        rw [hs_def, hz_def, hqu_def, hqv_def]; ring
      have hpp_pos : 0 < 1 - s + z := by linarith only [h1ms, hz_pos]
      set q := s / 2 with hq_def
      have hq_pos : 0 < q := by rw [hq_def]; exact half_pos hs_pos
      have hq_lt_half : q < 1 / 2 := by rw [hq_def]; exact div_lt_div_of_pos_right hs_lt1 zero_lt_two
      have h1mq_pos : 0 < 1 - q := by linarith only [hq_lt_half]
      have h2βmq_pos : 0 < 2 * β - q := by linarith only [hβ, hq_lt_half]
      have h2βqmq2_pos : 0 < 2 * β * q - q ^ 2 := by nlinarith only [hq_pos, h2βmq_pos]
      have hz_q : z ≤ q ^ 2 := by rw [hq_def]; linarith only [hz_le]
      have hβs_eq : β * s = 2 * β * q := by rw [hq_def]; ring
      -- Step 2a: Monotonicity of both factors in z on (0, q^2].
      have hfac1_pos : 0 < 1 / (β * s - z) - 1 := by
        rw [sub_pos, lt_div_iff₀ hβsz_pos]; linarith only [hge]
      have hfac1_mon : 1 / (β * s - z) - 1 ≤ 1 / (2 * β * q - q ^ 2) - 1 := by
        rw [sub_le_sub_iff_right, div_le_div_iff₀ hβsz_pos h2βqmq2_pos]
        rw [hβs_eq]
        linarith only [hz_q]
      have hfac2_mon : z / (1 - s + z) ≤ q ^ 2 / (1 - q) ^ 2 := by
        have h1ms_q : 1 - s + q ^ 2 = (1 - q) ^ 2 := by rw [hq_def]; ring
        rw [div_le_div_iff₀ hpp_pos (by positivity)]
        nlinarith only [h1ms_q, h1ms, hz_q]
      have hprod_mon : (1 / (β * s - z) - 1) * (z / (1 - s + z)) ≤
          (1 / (2 * β * q - q ^ 2) - 1) * (q ^ 2 / (1 - q) ^ 2) := by
        have hfac2_nonneg : 0 ≤ z / (1 - s + z) := by positivity
        have hfac1_rhs_nonneg : 0 ≤ 1 / (2 * β * q - q ^ 2) - 1 := by linarith
        calc (1 / (β * s - z) - 1) * (z / (1 - s + z))
            ≤ (1 / (2 * β * q - q ^ 2) - 1) * (z / (1 - s + z)) :=
              mul_le_mul_of_nonneg_right hfac1_mon hfac2_nonneg
          _ ≤ (1 / (2 * β * q - q ^ 2) - 1) * (q ^ 2 / (1 - q) ^ 2) :=
              mul_le_mul_of_nonneg_left hfac2_mon hfac1_rhs_nonneg
      -- Step 2b: Bound (q / (2β - q) - q^2) / (1 - q)^2 ≤ α via A q - B q^2 and perfect square.
      have h2b : (1 / (2 * β * q - q ^ 2) - 1) * (q ^ 2 / (1 - q) ^ 2) ≤ α := by
        have hsimp : (1 / (2 * β * q - q ^ 2) - 1) * (q ^ 2 / (1 - q) ^ 2) =
            (q / (2 * β - q) - q ^ 2) / (1 - q) ^ 2 := by
          field_simp
          ring
        rw [hsimp, div_le_iff₀ (by positivity)]
        -- Since q < 1/2 < 1, 2β - q > 2β - 1 > 0, hence q / (2β - q) - q^2 ≤ A q - B q^2.
        have h2βm1 : 0 < 2 * β - 1 := by linarith
        have hAqBq : q / (2 * β - q) - q ^ 2 ≤
            (1 / (2 * β)) * q - (1 - 1 / (2 * β * (2 * β - 1))) * q ^ 2 := by
          have hid : (1 / (2 * β)) * q - (1 - 1 / (2 * β * (2 * β - 1))) * q ^ 2 -
              (q / (2 * β - q) - q ^ 2) =
              q ^ 2 * (1 - q) / (2 * β * (2 * β - 1) * (2 * β - q)) := by
            field_simp
            ring
          have hpos : 0 ≤ q ^ 2 * (1 - q) / (2 * β * (2 * β - 1) * (2 * β - q)) := by
            have hd : 0 < 2 * β * (2 * β - 1) * (2 * β - q) := by positivity
            exact div_nonneg (by positivity) (le_of_lt hd)
          linarith
        -- Exact perfect square: α * (1 - q)^2 - (A q - B q^2) = ((2β - 1) - (8β^2 - 6β - 1) q)^2 / (32 β^2 (β - 1) (2β - 1)) ≥ 0.
        have hperf : (1 / (2 * β)) * q - (1 - 1 / (2 * β * (2 * β - 1))) * q ^ 2 ≤
            α * (1 - q) ^ 2 := by
          have hD_pos : 0 < 32 * β ^ 2 * (β - 1) * (2 * β - 1) := by
            have : 0 < 32 * β ^ 2 * (β - 1) := by nlinarith only [hβ]
            exact mul_pos this h2βm1
          have hsq : 0 ≤ ((2 * β - 1) - (8 * β ^ 2 - 6 * β - 1) * q) ^ 2 /
              (32 * β ^ 2 * (β - 1) * (2 * β - 1)) :=
            div_nonneg (sq_nonneg _) (le_of_lt hD_pos)
          have hid : α * (1 - q) ^ 2 -
              ((1 / (2 * β)) * q - (1 - 1 / (2 * β * (2 * β - 1))) * q ^ 2) =
              ((2 * β - 1) - (8 * β ^ 2 - 6 * β - 1) * q) ^ 2 /
                (32 * β ^ 2 * (β - 1) * (2 * β - 1)) := by
            rw [hα_def]
            have hβm1 : β - 1 ≠ 0 := by linarith only [hβ]
            have h2βm1' : 2 * β - 1 ≠ 0 := by linarith only [hβ]
            have hβ0 : β ≠ 0 := by linarith only [hβ]
            field_simp [hβ0, hβm1, h2βm1']
            ring
          linarith only [hsq, hid]
        linarith
      have hlhs_eq : z / (β * s - z) - z =
          (1 / (β * s - z) - 1) * (z / (1 - s + z)) * (1 - s + z) := by
        field_simp
        ring
      rw [hpp, hlhs_eq]
      exact mul_le_mul_of_nonneg_right (le_trans hprod_mon h2b) (le_of_lt hpp_pos)

/-- Exact polynomial four-term AM-GM: for `u ≥ 0` and `A ≥ 0`,
`A * u - (1/2) * u^4 ≤ cOpt * A^(4/3)`. -/
theorem am_gm_four_term {A u : ℝ} (hA : 0 ≤ A) (hu : 0 ≤ u) :
    A * u - u ^ 4 / 2 ≤ cOpt * A ^ ((4 : ℝ) / 3) := by
  set a := (A / 2) ^ ((1 : ℝ) / 3) with ha_def
  have ha0 : 0 ≤ a := by positivity
  have ha3 : 2 * a ^ 3 = A := by
    rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ A / 2)]
    norm_num
    ring
  have hpoly : 0 ≤ (u - a) ^ 2 * (u ^ 2 + 2 * a * u + 3 * a ^ 2) / 2 := by
    have h1 : 0 ≤ u ^ 2 + 2 * a * u + 3 * a ^ 2 := by positivity
    positivity
  have hstep : A * u - u ^ 4 / 2 ≤ 3 / 2 * a ^ 4 := by
    have hid : 3 / 2 * a ^ 4 - (2 * a ^ 3 * u - u ^ 4 / 2) =
        (u - a) ^ 2 * (u ^ 2 + 2 * a * u + 3 * a ^ 2) / 2 := by ring
    rw [← ha3]
    exact sub_nonneg.mp (hid ▸ hpoly)
  have ha4 : 3 / 2 * a ^ 4 = cOpt * A ^ ((4 : ℝ) / 3) := by
    unfold cOpt
    rw [ha_def, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ A / 2)]
    norm_num
    rw [Real.div_rpow hA (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : (2 : ℝ) * (2 : ℝ) ^ ((4 : ℝ) / 3) = (2 : ℝ) ^ ((7 : ℝ) / 3) := by
      have : (7 : ℝ) / 3 = 1 + 4 / 3 := by norm_num
      rw [this, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    have h2ne : (2 : ℝ) ^ ((7 : ℝ) / 3) ≠ 0 := by positivity
    have h24ne : (2 : ℝ) ^ ((4 : ℝ) / 3) ≠ 0 := by positivity
    field_simp
    simp [← h2]
  linarith

/-- Exact weighted four-term AM-GM: for `c > 0`, `u0 ≥ 0`, and any `v ∈ ℝ`,
`2 * u0^3 * v - (c/2) * v^4 ≤ (3 / (2 * c^(1/3))) * u0^4`. -/
theorem am_gm_four_term_c {c u0 v : ℝ} (hc : 0 < c) (hu0 : 0 ≤ u0) :
    2 * u0 ^ 3 * v - c / 2 * v ^ 4 ≤ 3 / (2 * c ^ ((1 : ℝ) / 3)) * u0 ^ 4 := by
  set w := c ^ (-(1 : ℝ) / 3) * u0 with hw_def
  have hw0 : 0 ≤ w := by positivity
  have hcw3 : c * w ^ 3 = u0 ^ 3 := by
    rw [hw_def, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hc)]
    have he : (-(1 : ℝ) / 3) * (3 : ℕ) = -1 := by norm_num
    rw [he, Real.rpow_neg_one]
    field_simp
  have hcw4 : 3 / 2 * c * w ^ 4 = 3 / (2 * c ^ ((1 : ℝ) / 3)) * u0 ^ 4 := by
    rw [hw_def, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hc)]
    have he : (-(1 : ℝ) / 3) * (4 : ℕ) = -1 - 1 / 3 := by norm_num
    rw [he, Real.rpow_sub hc, Real.rpow_neg_one]
    have hc13 : c ^ ((1 : ℝ) / 3) ≠ 0 := by positivity
    field_simp
    ring
  have hpoly : 0 ≤ c / 2 * (v - w) ^ 2 * (v ^ 2 + 2 * v * w + 3 * w ^ 2) := by
    have hq : 0 ≤ v ^ 2 + 2 * v * w + 3 * w ^ 2 := by
      have : v ^ 2 + 2 * v * w + 3 * w ^ 2 = (v + w) ^ 2 + 2 * w ^ 2 := by ring
      rw [this]; positivity
    positivity
  have hid : 3 / 2 * c * w ^ 4 - (2 * (c * w ^ 3) * v - c / 2 * v ^ 4) =
      c / 2 * (v - w) ^ 2 * (v ^ 2 + 2 * v * w + 3 * w ^ 2) := by ring
  rw [hcw3, hcw4] at hid
  linarith

/-- Elementary algebraic bound: `(1 - x)^(-1/3) ≤ 1 + x` for `x ∈ [0, 1/2]`. -/
theorem rpow_inv_neg_third_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x) ^ (-(1 : ℝ) / 3) ≤ 1 + x := by
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have hpoly : (1 : ℝ) ≤ (1 - x) * (1 + x) ^ (3 : ℕ) := by
    have hid : (1 - x) * (1 + x) ^ (3 : ℕ) - 1 = x * (2 - 2 * x ^ 2 - x ^ 3) := by ring
    have h2 : 0 ≤ 2 - 2 * x ^ 2 - x ^ 3 := by nlinarith only [hx0, hx1]
    nlinarith only [hid, hx0, h2]
  have hrpow : (1 : ℝ) ≤ ((1 - x) * (1 + x) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
    simpa using Real.rpow_le_rpow (by norm_num) hpoly (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [Real.mul_rpow (le_of_lt h1mx) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h1px)] at hrpow
  norm_num at hrpow
  have hneg : (1 - x) ^ (-(1 : ℝ) / 3) = ((1 - x) ^ ((1 : ℝ) / 3))⁻¹ := by
    rw [show -(1 : ℝ) / 3 = -((1 : ℝ) / 3) by ring, Real.rpow_neg (le_of_lt h1mx)]
  rw [hneg]
  have hpos : 0 < (1 - x) ^ ((1 : ℝ) / 3) := by positivity
  rw [inv_le_comm₀ hpos h1px]
  rw [inv_le_iff_one_le_mul₀' h1px, mul_comm]
  exact hrpow

/-- Elementary algebraic bound: `(1 - τ)^(-4/3) ≤ 1 + 4τ` for `τ ∈ [0, 1/2]`. -/
theorem rpow_inv_neg_four_thirds_le {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 2) :
    (1 - τ) ^ (-(4 : ℝ) / 3) ≤ 1 + 4 * τ := by
  have h1m : 0 < 1 - τ := by linarith
  have h1p4 : 0 < 1 + 4 * τ := by linarith
  have hquad : 1 + τ ≤ (1 - τ) * (1 + 4 * τ) := by nlinarith only [hτ0, hτ1]
  have hcube : (1 + τ) ^ (3 : ℕ) ≤ ((1 - τ) * (1 + 4 * τ)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by linarith only [hτ0]) hquad 3
  have hpoly1 : (1 : ℝ) ≤ (1 - τ) * (1 + τ) ^ (3 : ℕ) := by
    have hid : (1 - τ) * (1 + τ) ^ (3 : ℕ) - 1 = τ * (2 - 2 * τ ^ 2 - τ ^ 3) := by ring
    have h2 : 0 ≤ 2 - 2 * τ ^ 2 - τ ^ 3 := by nlinarith only [hτ0, hτ1]
    nlinarith only [hid, hτ0, h2]
  have hpoly : (1 : ℝ) ≤ (1 - τ) ^ (4 : ℕ) * (1 + 4 * τ) ^ (3 : ℕ) := by
    have heq : (1 - τ) ^ (4 : ℕ) * (1 + 4 * τ) ^ (3 : ℕ) =
        (1 - τ) * ((1 - τ) * (1 + 4 * τ)) ^ (3 : ℕ) := by ring
    rw [heq]
    nlinarith only [h1m, hpoly1, hcube]
  have hrpow : (1 : ℝ) ≤ ((1 - τ) ^ (4 : ℕ) * (1 + 4 * τ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
    simpa using Real.rpow_le_rpow (by norm_num) hpoly (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h1m),
      ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h1p4)] at hrpow
  norm_num at hrpow
  have hneg : (1 - τ) ^ (-(4 : ℝ) / 3) = ((1 - τ) ^ ((4 : ℝ) / 3))⁻¹ := by
    rw [show -(4 : ℝ) / 3 = -((4 : ℝ) / 3) by ring, Real.rpow_neg (le_of_lt h1m)]
  rw [hneg]
  have hpos : 0 < (1 - τ) ^ ((4 : ℝ) / 3) := by positivity
  rw [inv_le_comm₀ hpos h1p4]
  rw [inv_le_iff_one_le_mul₀' h1p4, mul_comm]
  exact hrpow

/-- Parameter optimization for Theorems 1.1(a) and 1.3(d):
whenever `γ > 0`, `k > 0`, and `γ * k ≥ 2`, there exists `β ≥ 1` such that
`γ k^2 / (16β(2β - 1)) + β k < cOpt * γ^(1/3) * k^(4/3) + k / 2`. -/
theorem param_opt_clean {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k) (hgk : 2 ≤ γ * k) :
    ∃ β : ℝ, 1 ≤ β ∧
      γ * k ^ 2 / (16 * β * (2 * β - 1)) + β * k <
        cOpt * γ ^ ((1 : ℝ) / 3) * k ^ ((4 : ℝ) / 3) + k / 2 := by
  set x0 := (γ * k / 16) ^ ((1 : ℝ) / 3) with hx0_def
  have hx0_ge : (1 : ℝ) / 2 ≤ x0 := by
    have h1 : ((1 : ℝ) / 2) ^ (3 : ℕ) ≤ γ * k / 16 := by linarith
    have h2 : (((1 : ℝ) / 2) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) ≤ x0 :=
      Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h2
    norm_num at h2
    exact h2
  have hx0_pos : 0 < x0 := by linarith
  refine ⟨1 / 2 + x0, by linarith, ?_⟩
  have hden_lt : 32 * x0 ^ 2 < 16 * (1 / 2 + x0) * (2 * (1 / 2 + x0) - 1) := by nlinarith only [hx0_pos]
  have h32_pos : 0 < 32 * x0 ^ 2 := by positivity
  have hfrac : γ * k ^ 2 / (16 * (1 / 2 + x0) * (2 * (1 / 2 + x0) - 1)) <
      γ * k ^ 2 / (32 * x0 ^ 2) :=
    div_lt_div_of_pos_left (by positivity) h32_pos hden_lt
  have h32_eq : 32 * x0 ^ 2 = (2 : ℝ) ^ ((7 : ℝ) / 3) * (γ * k) ^ ((2 : ℝ) / 3) := by
    rw [hx0_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 16)]
    have h16 : (16 : ℝ) ^ ((2 : ℝ) / 3) = (2 : ℝ) ^ ((8 : ℝ) / 3) := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h16]
    have h32 : (32 : ℝ) / (2 : ℝ) ^ ((8 : ℝ) / 3) = (2 : ℝ) ^ ((7 : ℝ) / 3) := by
      have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      norm_num
    calc 32 * ((γ * k) ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((8 : ℝ) / 3))
        = (32 / (2 : ℝ) ^ ((8 : ℝ) / 3)) * (γ * k) ^ ((2 : ℝ) / 3) := by ring
      _ = (2 : ℝ) ^ ((7 : ℝ) / 3) * (γ * k) ^ ((2 : ℝ) / 3) := by rw [h32]
  have hx0_k : x0 * k = 2 / (2 : ℝ) ^ ((7 : ℝ) / 3) * γ ^ ((1 : ℝ) / 3) * k ^ ((4 : ℝ) / 3) := by
    rw [hx0_def, Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 16),
        Real.mul_rpow (le_of_lt hγ) (le_of_lt hk)]
    have h16 : (16 : ℝ) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((4 : ℝ) / 3) := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h27 : (2 : ℝ) / (2 : ℝ) ^ ((7 : ℝ) / 3) = 1 / (2 : ℝ) ^ ((4 : ℝ) / 3) := by
      have : (7 : ℝ) / 3 = 1 + 4 / 3 := by norm_num
      rw [this, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      have hpos : (2 : ℝ) ^ ((4 : ℝ) / 3) ≠ 0 := by positivity
      field_simp
    have hk43 : k ^ ((1 : ℝ) / 3) * k = k ^ ((4 : ℝ) / 3) := by
      have : (4 : ℝ) / 3 = 1 / 3 + 1 := by norm_num
      rw [this, Real.rpow_add hk, Real.rpow_one]
    rw [h16, h27]
    calc γ ^ ((1 : ℝ) / 3) * k ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ ((4 : ℝ) / 3) * k
        = 1 / (2 : ℝ) ^ ((4 : ℝ) / 3) * γ ^ ((1 : ℝ) / 3) * (k ^ ((1 : ℝ) / 3) * k) := by ring
      _ = 1 / (2 : ℝ) ^ ((4 : ℝ) / 3) * γ ^ ((1 : ℝ) / 3) * k ^ ((4 : ℝ) / 3) := by rw [hk43]
  have hterm1 : γ * k ^ 2 / (32 * x0 ^ 2) =
      1 / (2 : ℝ) ^ ((7 : ℝ) / 3) * γ ^ ((1 : ℝ) / 3) * k ^ ((4 : ℝ) / 3) := by
    rw [h32_eq, Real.mul_rpow (le_of_lt hγ) (le_of_lt hk)]
    have hγ1 : γ / γ ^ ((2 : ℝ) / 3) = γ ^ ((1 : ℝ) / 3) := by
      conv_lhs => arg 1; rw [← Real.rpow_one γ]
      rw [← Real.rpow_sub hγ]; norm_num
    have hk1 : k ^ 2 / k ^ ((2 : ℝ) / 3) = k ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hk]; norm_num
    calc γ * k ^ 2 / ((2 : ℝ) ^ ((7 : ℝ) / 3) * (γ ^ ((2 : ℝ) / 3) * k ^ ((2 : ℝ) / 3)))
        = 1 / (2 : ℝ) ^ ((7 : ℝ) / 3) * (γ / γ ^ ((2 : ℝ) / 3)) * (k ^ 2 / k ^ ((2 : ℝ) / 3)) := by
          ring
      _ = 1 / (2 : ℝ) ^ ((7 : ℝ) / 3) * γ ^ ((1 : ℝ) / 3) * k ^ ((4 : ℝ) / 3) := by
          rw [hγ1, hk1]
  have hsum : γ * k ^ 2 / (32 * x0 ^ 2) + (1 / 2 + x0) * k =
      cOpt * γ ^ ((1 : ℝ) / 3) * k ^ ((4 : ℝ) / 3) + k / 2 := by
    rw [hterm1, add_mul, hx0_k]
    unfold cOpt
    ring
  linarith

/-- Parameter optimization for Theorem 1.1(b) (`k ≥ 16`):
there exists `β ≥ 5/4` such that
`(2β - 1) / (64 β^2 (β - 1)) * k^2 + (β - 1/2) * k ≤
 cOpt * k^(4/3) - k/4 + 46 k^(4/3) / (3 * 2^(7/3) * (2^(7/3) k^(2/3) - 46/3))`. -/
theorem param_opt_shifted {k : ℝ} (hk : 16 ≤ k) :
    ∃ β : ℝ, 5 / 4 ≤ β ∧
      (2 * β - 1) / (64 * β ^ 2 * (β - 1)) * k ^ 2 + (β - 1 / 2) * k ≤
        cOpt * k ^ ((4 : ℝ) / 3) - k / 4 +
        46 * k ^ ((4 : ℝ) / 3) /
          (3 * (2 : ℝ) ^ ((7 : ℝ) / 3) * ((2 : ℝ) ^ ((7 : ℝ) / 3) * k ^ ((2 : ℝ) / 3) - 46 / 3)) := by
  have hk_pos : 0 < k := by linarith
  set x1 := (k / 16) ^ ((1 : ℝ) / 3) with hx1_def
  have hx1_ge : 1 ≤ x1 := by
    have h1 : (1 : ℝ) ≤ k / 16 := by linarith only [hk]
    have h2 := Real.rpow_le_rpow (by norm_num) h1 (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [Real.one_rpow] at h2
  set β := 1 / 4 + x1 with hβ_def
  have hβ_ge : 5 / 4 ≤ β := by linarith
  refine ⟨β, hβ_ge, ?_⟩
  have h32_eq : 32 * x1 ^ 2 = (2 : ℝ) ^ ((7 : ℝ) / 3) * k ^ ((2 : ℝ) / 3) := by
    rw [hx1_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    rw [Real.div_rpow (le_of_lt hk_pos) (by norm_num : (0 : ℝ) ≤ 16)]
    have h16 : (16 : ℝ) ^ ((2 : ℝ) / 3) = (2 : ℝ) ^ ((8 : ℝ) / 3) := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h32 : (32 : ℝ) / (2 : ℝ) ^ ((8 : ℝ) / 3) = (2 : ℝ) ^ ((7 : ℝ) / 3) := by
      have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [h16]
    calc 32 * (k ^ ((2 : ℝ) / 3) / (2 : ℝ) ^ ((8 : ℝ) / 3))
        = (32 / (2 : ℝ) ^ ((8 : ℝ) / 3)) * k ^ ((2 : ℝ) / 3) := by ring
      _ = (2 : ℝ) ^ ((7 : ℝ) / 3) * k ^ ((2 : ℝ) / 3) := by rw [h32]
  have hD_pos : 0 < (2 : ℝ) ^ ((7 : ℝ) / 3) * k ^ ((2 : ℝ) / 3) - 46 / 3 := by
    rw [← h32_eq]; nlinarith only [hx1_ge]
  have hpoly_id : 64 * β ^ 2 * (β - 1) / (2 * β - 1) =
      32 * x1 ^ 2 - 10 - 8 / (2 * x1 - 1 / 2) := by
    have h1 : 2 * β - 1 = 2 * x1 - 1 / 2 := by rw [hβ_def]; ring
    have h2 : 2 * x1 - 1 / 2 ≠ 0 := ne_of_gt (by linarith only [hx1_ge])
    rw [h1, div_eq_iff h2, sub_mul, div_mul_cancel₀ _ h2, hβ_def]
    ring
  have hdenom_ge : (2 : ℝ) ^ ((7 : ℝ) / 3) * k ^ ((2 : ℝ) / 3) - 46 / 3 ≤
      64 * β ^ 2 * (β - 1) / (2 * β - 1) := by
    rw [hpoly_id, ← h32_eq]
    have h8 : 8 / (2 * x1 - 1 / 2) ≤ 16 / 3 := by
      rw [div_le_div_iff₀ (by linarith only [hx1_ge]) (by norm_num)]
      linarith only [hx1_ge]
    linarith only [h8]
  have hterm1 : (2 * β - 1) / (64 * β ^ 2 * (β - 1)) * k ^ 2 ≤
      k ^ 2 / ((2 : ℝ) ^ ((7 : ℝ) / 3) * k ^ ((2 : ℝ) / 3) - 46 / 3) := by
    have hrewrite : (2 * β - 1) / (64 * β ^ 2 * (β - 1)) * k ^ 2 =
        k ^ 2 / (64 * β ^ 2 * (β - 1) / (2 * β - 1)) := by
      have hβ1 : 1 < β := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 5 / 4) hβ_ge
      have h1 : 2 * β - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (by linarith only [hβ1]))
      have h2 : 64 * β ^ 2 * (β - 1) ≠ 0 :=
        ne_of_gt (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (lt_trans zero_lt_one hβ1)))
          (sub_pos.mpr hβ1))
      field_simp [h1, h2]
      ring
    rw [hrewrite]
    exact div_le_div_of_nonneg_left (by positivity) hD_pos hdenom_ge
  have hx1_k : x1 * k = 2 / (2 : ℝ) ^ ((7 : ℝ) / 3) * k ^ ((4 : ℝ) / 3) := by
    rw [hx1_def, Real.div_rpow (le_of_lt hk_pos) (by norm_num : (0 : ℝ) ≤ 16)]
    have h16 : (16 : ℝ) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((4 : ℝ) / 3) := by
      have : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have h27 : (2 : ℝ) / (2 : ℝ) ^ ((7 : ℝ) / 3) = 1 / (2 : ℝ) ^ ((4 : ℝ) / 3) := by
      have : (7 : ℝ) / 3 = 1 + 4 / 3 := by norm_num
      rw [this, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
      have hpos : (2 : ℝ) ^ ((4 : ℝ) / 3) ≠ 0 := by positivity
      field_simp
    have hk43 : k ^ ((1 : ℝ) / 3) * k = k ^ ((4 : ℝ) / 3) := by
      have : (4 : ℝ) / 3 = 1 / 3 + 1 := by norm_num
      rw [this, Real.rpow_add hk_pos, Real.rpow_one]
    rw [h16, h27]
    calc k ^ ((1 : ℝ) / 3) / (2 : ℝ) ^ ((4 : ℝ) / 3) * k
        = 1 / (2 : ℝ) ^ ((4 : ℝ) / 3) * (k ^ ((1 : ℝ) / 3) * k) := by ring
      _ = 1 / (2 : ℝ) ^ ((4 : ℝ) / 3) * k ^ ((4 : ℝ) / 3) := by rw [hk43]
  have hsplit : k ^ 2 / ((2 : ℝ) ^ ((7 : ℝ) / 3) * k ^ ((2 : ℝ) / 3) - 46 / 3) =
      1 / (2 : ℝ) ^ ((7 : ℝ) / 3) * k ^ ((4 : ℝ) / 3) +
      46 * k ^ ((4 : ℝ) / 3) /
        (3 * (2 : ℝ) ^ ((7 : ℝ) / 3) * ((2 : ℝ) ^ ((7 : ℝ) / 3) * k ^ ((2 : ℝ) / 3) - 46 / 3)) := by
    have hk2 : k ^ 2 = k ^ ((4 : ℝ) / 3) * k ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have h27ne : (2 : ℝ) ^ ((7 : ℝ) / 3) ≠ 0 := by positivity
    have hDne : (2 : ℝ) ^ ((7 : ℝ) / 3) * k ^ ((2 : ℝ) / 3) - 46 / 3 ≠ 0 := ne_of_gt hD_pos
    rw [hk2, div_eq_iff hDne]
    have hmul : 46 * k ^ ((4 : ℝ) / 3) /
        (3 * (2 : ℝ) ^ ((7 : ℝ) / 3) * ((2 : ℝ) ^ ((7 : ℝ) / 3) * k ^ ((2 : ℝ) / 3) - 46 / 3)) *
        ((2 : ℝ) ^ ((7 : ℝ) / 3) * k ^ ((2 : ℝ) / 3) - 46 / 3) =
        46 * k ^ ((4 : ℝ) / 3) / (3 * (2 : ℝ) ^ ((7 : ℝ) / 3)) := by
      rw [div_mul_eq_div_div, div_mul_cancel₀ _ hDne]
    rw [add_mul, hmul]
    field_simp [h27ne]
    ring
  have hlin : (β - 1 / 2) * k = 2 / (2 : ℝ) ^ ((7 : ℝ) / 3) * k ^ ((4 : ℝ) / 3) - k / 4 := by
    rw [hβ_def]
    linarith [hx1_k]
  have hsum3 : 1 / (2 : ℝ) ^ ((7 : ℝ) / 3) * k ^ ((4 : ℝ) / 3) +
      2 / (2 : ℝ) ^ ((7 : ℝ) / 3) * k ^ ((4 : ℝ) / 3) =
      3 / (2 : ℝ) ^ ((7 : ℝ) / 3) * k ^ ((4 : ℝ) / 3) := by ring
  unfold cOpt
  linarith only [hterm1, hsplit, hlin, hsum3]

end MagneticBrouwer
