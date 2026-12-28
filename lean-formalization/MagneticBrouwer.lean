import MagneticBrouwer.Pointwise
import MagneticBrouwer.UniversalUpper
import MagneticBrouwer.LorentzianPartite
import MagneticBrouwer.ExtremalConstructions

/-!
# Formal Verification of "Sharp Brouwer-Type Eigenvalue Sum Bounds for Signed and Magnetic Graph Laplacians"

This top-level file imports all four formalization modules and runs `#print axioms`
on every main lemma and theorem to verify that all proofs depend solely on Lean's
standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorryAx`
and zero custom axioms.
-/

-- Section 2: Pointwise Decoupling Lemmas and Parameter Optimizations
#print axioms MagneticBrouwer.pointwise_basic
#print axioms MagneticBrouwer.pointwise_shifted
#print axioms MagneticBrouwer.am_gm_four_term
#print axioms MagneticBrouwer.am_gm_four_term_c
#print axioms MagneticBrouwer.rpow_inv_neg_third_le
#print axioms MagneticBrouwer.rpow_inv_neg_four_thirds_le
#print axioms MagneticBrouwer.param_opt_clean
#print axioms MagneticBrouwer.param_opt_shifted

-- Section 3: Universal Upper Bounds (Theorems 1.1(a), 1.1(b), and 1.3(d))
#print axioms MagneticBrouwer.trace_proj_laplacian_sub_weight
#print axioms MagneticBrouwer.theorem_1_1_a_parametric_proj
#print axioms MagneticBrouwer.theorem_1_1_a_eigenvalues
#print axioms MagneticBrouwer.theorem_1_1_b_parametric_proj
#print axioms MagneticBrouwer.theorem_1_1_b_eigenvalues
#print axioms MagneticBrouwer.motzkin_straus
#print axioms MagneticBrouwer.theorem_1_3_d_kr1_free

-- Section 5: Lorentzian Trace Pinching, r-Colorable & Turan Bounds (Lemmas 5.1-5.2, Theorem 1.3(a),(c))
#print axioms MagneticBrouwer.lorentzian_reverse_cs
#print axioms MagneticBrouwer.lorentzian_offdiag_trace
#print axioms MagneticBrouwer.hermitian_r_partite_pinching
#print axioms MagneticBrouwer.turan_algebraic_bound
#print axioms MagneticBrouwer.theorem_1_3_a_r_colorable
#print axioms MagneticBrouwer.theorem_1_3_c_turan_bound

-- Sections 4, 5.3, 6: Extremal Constructions & Small-k Dichotomy (Prop. 4.1, Theorems 1.3(b), 1.4(a)-(c))
#print axioms MagneticBrouwer.prop_4_1_taylor_blowup
#print axioms MagneticBrouwer.hadamard_blowup_gram_ge
#print axioms MagneticBrouwer.theorem_1_4_a_eigenvalues
#print axioms MagneticBrouwer.theorem_1_4_a_complete_graph
#print axioms MagneticBrouwer.theorem_1_4_b_k1_bound
#print axioms MagneticBrouwer.theorem_1_4_c_k4_complex
#print axioms MagneticBrouwer.theorem_1_4_c_k4_real_upper
#print axioms MagneticBrouwer.theorem_1_4_c_separation
#print axioms MagneticBrouwer.theorem_1_4_c_k6_icosahedral
#print axioms MagneticBrouwer.remark_6_1_etf_identity
