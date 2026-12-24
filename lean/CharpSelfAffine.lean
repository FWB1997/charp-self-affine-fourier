module

public import CharpSelfAffine.FrobeniusVeronese
public import CharpSelfAffine.DualSubfieldsAndDescent
public import CharpSelfAffine.FunctionFieldCounting
public import CharpSelfAffine.ObstructionWitnesses
public import CharpSelfAffine.CartanBlockFactorization

/-!
# Anisotropic Self-Affine Fourier Decay, Minimal-Subfield Hyperplane Dichotomy,
and Fractal Diophantine Counting over Positive-Characteristic Local Fields

Root entry point aggregating all five modular Lean 4.36.0 developments:
1. `CharpSelfAffine.FrobeniusVeronese` — Inseparable/separable subfield dichotomy,
   universal degree-`p` Frobenius-truncated Veronese representation `gammaPowMat`,
   separable-branch Galois tensor representation `galoisTensorRep`, `4×4` char-2 witness,
   and `d = 4, p = 2` Steinberg off-support vs. dual-support witnesses (Theorem 2, Control C6).
2. `CharpSelfAffine.DualSubfieldsAndDescent` — Projective cross-ratio `GL_d`-invariance,
   three-line matrix-unit Schur descent, minimal-subfield hyperplane dichotomy algebra,
   power-law contraction recursion, and discrete-time Azuma–Hoeffding exponential drift tail
   (Theorem 1, Theorem 2(b)).
3. `CharpSelfAffine.FunctionFieldCounting` — `d`-dimensional residue character & Parseval,
   exact zero-tail indicator DFT, low-frequency annihilation, dual-subspace shell cardinality,
   full machine-checked Theorem 4(a) rational counting beyond `m = h`, and Corollary 3
   Davenport–Erdős–LeVeque `L²` criterion (Theorem 4(a), Corollary 3).
4. `CharpSelfAffine.ObstructionWitnesses` — General additive-subgroup unit-peak theorem,
   monomial `𝔽_q[[t^2]]` trap (Control C4), non-monomial separable `𝔽_2[[t^2+t^3]]` trap
   with exact `2^m - 2^(m-2)` primitive unit peaks for all even `m ≥ 4` (Control C5), and
   Proposition 2.1(ii) all-words Cartan-gap-20 proof and coordinate `(A_2)_(2,1)` non-monomiality.
5. `CharpSelfAffine.CartanBlockFactorization` — Exact zero-error ultrametric rank-1 Cartan
   block factorization, valuation-shell sub-probability decomposition, acyclic parameter DAG,
   Cauchy–Schwarz quotient-tree reduction & suffix-scalar cancellation, forward-backward coupled
   Chernoff escape, and direct wiring into `CharpSumProduct` (`theorem1_8`, `cor1_7a`, `cor1_7b`,
   `tree_pruning_alternating_bound`) covering all parts of Theorem 3(a)-(c).
-/

@[expose] public section

-- Section 1: FrobeniusVeronese
#print axioms CharpSelfAffine.purely_inseparable_le_frobSubfield
#print axioms CharpSelfAffine.subfield_dichotomy_inseparable_or_separable
#print axioms CharpSelfAffine.gammaPowMat_intertwines
#print axioms CharpSelfAffine.gammaPowMat_one
#print axioms CharpSelfAffine.gammaPowMat_mul
#print axioms CharpSelfAffine.gammaPowMat_pure_block
#print axioms CharpSelfAffine.frobTruncSubspace_invariant
#print axioms CharpSelfAffine.frobVeronese_ratio_mem_frobSubfield_iff
#print axioms CharpSelfAffine.exists_covector_frobVeronese_eval
#print axioms CharpSelfAffine.crossRatio_frobVeronese_factorization
#print axioms CharpSelfAffine.galoisTensorRep_one
#print axioms CharpSelfAffine.galoisTensorRep_mul
#print axioms CharpSelfAffine.galoisTensorRep_intertwines
#print axioms CharpSelfAffine.galoisTensor_ratio_fixed_iff
#print axioms CharpSelfAffine.rhoE_d2_p2_one
#print axioms CharpSelfAffine.rhoE_d2_p2_mul
#print axioms CharpSelfAffine.rhoE_d2_p2_intertwines
#print axioms CharpSelfAffine.steinberg_d4_off_support_trapped
#print axioms CharpSelfAffine.steinberg_d4_dual_support_escapes

-- Section 2: DualSubfieldsAndDescent
#print axioms CharpSelfAffine.projCrossRatio_scale_invariant
#print axioms CharpSelfAffine.projCrossRatio_gl_invariant
#print axioms CharpSelfAffine.projCrossRatio_mem_subfield_of_conjugate
#print axioms CharpSelfAffine.schur_scalar_twist_descent
#print axioms CharpSelfAffine.scalar_twist_conjugate_in_Fproj
#print axioms CharpSelfAffine.proper_F_subspace_iff_nonzero_annihilator
#print axioms CharpSelfAffine.fmin_hyperplane_obstruction_criterion
#print axioms CharpSelfAffine.f_spanning_translation_surjective
#print axioms CharpSelfAffine.power_law_contraction_recursion
#print axioms CharpSelfAffine.hoeffding_bounded_mgf_bound
#print axioms CharpSelfAffine.exponential_drift_tail_bound

-- Section 3: FunctionFieldCounting
#print axioms CharpSelfAffine.vecChar_orthogonality
#print axioms CharpSelfAffine.vecDFT_parseval_pair
#print axioms CharpSelfAffine.ratSet_indicator_dft
#print axioms CharpSelfAffine.zero_tail_low_freq_vanish
#print axioms CharpSelfAffine.zero_tail_dual_ball_card
#print axioms CharpSelfAffine.zero_tail_dual_shell_card
#print axioms CharpSelfAffine.theorem4a_single_denom_counting
#print axioms CharpSelfAffine.theorem4a_function_field_rational_counting
#print axioms CharpSelfAffine.theorem4a_function_field_rational_counting_family
#print axioms CharpSelfAffine.theorem4a_relative_error_vanishes
#print axioms CharpSelfAffine.theorem4a_family_relative_error_vanishes
#print axioms CharpSelfAffine.cor3_del_l2_mean_square_bound
#print axioms CharpSelfAffine.cor3_del_vecChar_mean_square_bound

-- Section 4: ObstructionWitnesses
#print axioms CharpSelfAffine.proper_submodule_unit_peak_on_truncPoly
#print axioms CharpSelfAffine.proper_submodule_unit_peak_on_truncPoly_vec
#print axioms CharpSelfAffine.monomial_even_subfield_unit_peaks
#print axioms CharpSelfAffine.separable_trap_f2_not_even
#print axioms CharpSelfAffine.separable_trap_f2_escapes_monomial_subring
#print axioms CharpSelfAffine.separable_trap_f2_unit_peak_exists
#print axioms CharpSelfAffine.card_sepTrap_primitive_annihilators_2d
#print axioms CharpSelfAffine.gap20_det_word
#print axioms CharpSelfAffine.gap20_top_entry_unit
#print axioms CharpSelfAffine.gap20_cartan_gap_multiple_of_20
#print axioms CharpSelfAffine.gap20_escapes_monomial_even_subring

-- Section 5: CartanBlockFactorization
#print axioms CharpSelfAffine.cartan_rank1_product_exact
#print axioms CharpSelfAffine.cartan_chain_scalar_factorization
#print axioms CharpSelfAffine.alternatingCartanProd_scalar_factorization
#print axioms CharpSelfAffine.valuation_shell_subprob_sum_le_one
#print axioms CharpSelfAffine.subprob_pushforward_preserves_bound
#print axioms CharpSelfAffine.cartan_block_expSum_eq_multiExpSum
#print axioms CharpSelfAffine.alternating_cartan_block_expSum_eq_multiExpSum
#print axioms CharpSelfAffine.acyclic_param_dag_pos
#print axioms CharpSelfAffine.theorem3_cartan_to_multilinear_decay
#print axioms CharpSelfAffine.theorem3_alternating_cartan_decay
#print axioms CharpSelfAffine.tree_pruning_to_q_power_decay
#print axioms CharpSelfAffine.theorem3_nt_tree_alternating_pruning
#print axioms CharpSelfAffine.theorem3a_superhalf_multilinear_decay
#print axioms CharpSelfAffine.theorem3a_superhalf_cartan_decay
#print axioms CharpSelfAffine.theorem3b_regular_branching_multilinear_decay
#print axioms CharpSelfAffine.theorem3b_regular_branching_cartan_decay
#print axioms CharpSelfAffine.cauchy_schwarz_product_sq_le
#print axioms CharpSelfAffine.cauchy_schwarz_quotient_tree_reduction
#print axioms CharpSelfAffine.cartan_rank1_ratio_suffix_cancellation
#print axioms CharpSelfAffine.adapted_mgf_le_pow
#print axioms CharpSelfAffine.forward_backward_coupled_escape_bound
#print axioms CharpSelfAffine.theorem3_cauchy_schwarz_coupled_cartan_decay
#print axioms CharpSelfAffine.plucker_quadric_decomposable
#print axioms CharpSelfAffine.sp4_plucker_residue_isometry
#print axioms CharpSelfAffine.steinberg_char2_rank4_plucker_residue_isometry
#print axioms CharpSelfAffine.wedge2_det_bilin_factorization
#print axioms CharpSelfAffine.burn_in_forward_backward_coupled_escape_bound
#print axioms CharpSelfAffine.theorem3_plucker_dominant_cartan_decay
