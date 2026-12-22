import DualPlaceMahler.AutomataAndKernel
import DualPlaceMahler.RegularToMahler
import DualPlaceMahler.LiftingCore
import DualPlaceMahler.Applications
import DualPlaceMahler.PadicDiskEval
import DualPlaceMahler.Theorem2Reduction
import DualPlaceMahler.PadicLiouville
import DualPlaceMahler.PadicTateAlgebra
import DualPlaceMahler.PadicBranch
import DualPlaceMahler.RelationMatrixAndDisjointness
import DualPlaceMahler.KeyLemma29
import DualPlaceMahler.Theorem1Lifting

/-!
# Dual-Place Mahler–Bernstein Value-Rigidity (Root Module & Full Axiom Audit)

This root module imports all 12 submodules of `DualPlaceMahler` and prints the exact
Lean kernel axiom footprint (`#print axioms`) of every major exported theorem — including
the complete end-to-end chain from `NishiokaAlgebraicMahler` (a plain `Prop` hypothesis,
never a global `axiom`) through Theorem 1, Theorem 2, Theorem 3, Corollaries 3.1–3.3,
and Theorem 4(a)–(b).
-/

-- Module 1: AutomataAndKernel
#print axioms DualPlaceMahler.bounded_partial_sum_kAutomatic
#print axioms DualPlaceMahler.arith_prog_kAutomatic
#print axioms DualPlaceMahler.comp_kAutomatic
#print axioms DualPlaceMahler.pi_kAutomatic
#print axioms DualPlaceMahler.tuple_kAutomatic
#print axioms DualPlaceMahler.prod_kAutomatic
#print axioms DualPlaceMahler.blockDiscrepancy_kAutomatic
#print axioms DualPlaceMahler.collatz_block_coeff_kAutomatic

-- Module 2: RegularToMahler
#print axioms DualPlaceMahler.isKAutomatic_implies_isKRegular
#print axioms DualPlaceMahler.minimal_mahler_p0_ne_zero
#print axioms DualPlaceMahler.exists_minimal_mahler_rel
#print axioms DualPlaceMahler.kRegular_exists_scalar_mahler
#print axioms DualPlaceMahler.kRegular_archimedean_poly_growth
#print axioms DualPlaceMahler.kRegular_ultrametric_poly_growth
#print axioms DualPlaceMahler.companion_matrix_det
#print axioms DualPlaceMahler.chainRulePoly_diag
#print axioms DualPlaceMahler.formal_deriv_substPow
#print axioms DualPlaceMahler.blockLowerTriangular_det
#print axioms DualPlaceMahler.derivative_mahler_det
#print axioms DualPlaceMahler.derivativeMahlerMatrix_lower
#print axioms DualPlaceMahler.derivativeMahlerMatrix_diag
#print axioms DualPlaceMahler.derivative_mahler_matrix_det_ratFunc

-- Module 3: LiftingCore
#print axioms DualPlaceMahler.subfield_descent_linear_form
#print axioms DualPlaceMahler.coeff_field_index_bound
#print axioms DualPlaceMahler.mahler_coeff_mem_subfield
#print axioms DualPlaceMahler.eventual_linearity_subspace_chain
#print axioms DualPlaceMahler.eventual_linearity_of_poly_embed
#print axioms DualPlaceMahler.multideg_doubling_bound
#print axioms DualPlaceMahler.multideg_doubling_iter
#print axioms DualPlaceMahler.column_wise_degree_bound
#print axioms DualPlaceMahler.ultrametric_branch_majorant
#print axioms DualPlaceMahler.gauss_norm_nonneg
#print axioms DualPlaceMahler.gauss_norm_cauchy
#print axioms DualPlaceMahler.gauss_norm_add_le
#print axioms DualPlaceMahler.gauss_norm_mul_le
#print axioms DualPlaceMahler.gauss_norm_xi_plus_u_pow

-- Module 4: Applications (parameterized by DualPlaceSpecializationConsistency)
#print axioms DualPlaceMahler.poly_growth_tendsto_padic
#print axioms DualPlaceMahler.poly_growth_summable_abs_real
#print axioms DualPlaceMahler.poly_growth_summable_real
#print axioms DualPlaceMahler.exists_prime_padicNorm_lt_one_of_not_dvd
#print axioms DualPlaceMahler.telescoping_pq_affine
#print axioms DualPlaceMahler.padic_hasSum_of_telescoping
#print axioms DualPlaceMahler.supercritical_affine_rigidity
#print axioms DualPlaceMahler.supercritical_affine_rigidity_int
#print axioms DualPlaceMahler.rounding_word_not_kRegular
#print axioms DualPlaceMahler.nearest_integer_rounding_not_kRegular
#print axioms DualPlaceMahler.ceilingOrbit_fixed_iff
#print axioms DualPlaceMahler.ceiling_map_not_kRegular
#print axioms DualPlaceMahler.ceiling_map_not_kAutomatic
#print axioms DualPlaceMahler.floorOrbit_fixed_iff
#print axioms DualPlaceMahler.floor_map_not_kRegular
#print axioms DualPlaceMahler.floor_map_not_kAutomatic
#print axioms DualPlaceMahler.collatz_block_telescoping
#print axioms DualPlaceMahler.generalized_collatz_rigidity_a
#print axioms DualPlaceMahler.generalized_collatz_rigidity_b

-- Module 5: PadicDiskEval
#print axioms DualPlaceMahler.deriv_convergesOnPadicDisk
#print axioms DualPlaceMahler.deriv_convergesOnRealDisk
#print axioms DualPlaceMahler.formal_leibniz_factor_eval_padic
#print axioms DualPlaceMahler.formal_leibniz_factor_eval_real

-- Module 6: Theorem2Reduction
#print axioms DualPlaceMahler.clearedCompanionMatrix_det
#print axioms DualPlaceMahler.exists_regular_shift
#print axioms DualPlaceMahler.cleared_augmented_deriv_mahler_system
#print axioms DualPlaceMahler.theorem2_from_theorem1

-- Module 7: PadicLiouville
#print axioms DualPlaceMahler.padic_liouville_denomHouse
#print axioms DualPlaceMahler.padic_liouville_log
#print axioms DualPlaceMahler.iterated_matrix_denomHouse
#print axioms DualPlaceMahler.eval_mvPoly_matrix_denomHouse
#print axioms DualPlaceMahler.eval_mvPoly_matrix_liouville_bound

-- Module 8: PadicTateAlgebra
#print axioms DualPlaceMahler.tate_neumann_inv
#print axioms DualPlaceMahler.tate_inv_xi_plus_u_pow
#print axioms DualPlaceMahler.substShiftPow_inTateAlgebra
#print axioms DualPlaceMahler.substShiftPow_gaussNorm_le
#print axioms DualPlaceMahler.padic_identity_theorem

-- Module 9: PadicBranch (Axiom-Free Lemma 2.7)
#print axioms DualPlaceMahler.padic_branch_solves_poly
#print axioms DualPlaceMahler.padic_branch_norm_bound
#print axioms DualPlaceMahler.padic_branch_inTateAlgebra
#print axioms DualPlaceMahler.padic_branch_embed_injective

-- Module 10: RelationMatrixAndDisjointness (Lemmas 2.2, 2.6, 2.8, Gauss Basis, Lemma 2.12)
#print axioms DualPlaceMahler.polyRelationIdeal_radical
#print axioms DualPlaceMahler.ratRelationIdeal_radical
#print axioms DualPlaceMahler.exists_relation_matrix_and_primitive
#print axioms DualPlaceMahler.relationIdeal_base_change_dim
#print axioms DualPlaceMahler.integral_poly_ring_free_basis
#print axioms DualPlaceMahler.mahler_field_relAlgClosed
#print axioms DualPlaceMahler.linear_indep_of_relAlgClosed_simple_ext

-- Module 11: KeyLemma29 (Key Lemma 2.9: Steps AF, UB, NV, LB)
#print axioms DualPlaceMahler.exists_coeff_number_field
#print axioms DualPlaceMahler.exists_single_disk_theta_bound
#print axioms DualPlaceMahler.exists_auxiliary_function
#print axioms DualPlaceMahler.key_lemma_F_Theta_eq_zero

-- Module 12: Theorem1Lifting (Complete End-to-End Theorems from NishiokaAlgebraicMahler)
#print axioms DualPlaceMahler.theorem1_padic_mahler_lifting
#print axioms DualPlaceMahler.theorem2_dual_place_consistency
#print axioms DualPlaceMahler.theorem3_supercritical_affine_rigidity
#print axioms DualPlaceMahler.theorem3_supercritical_affine_rigidity_int
#print axioms DualPlaceMahler.corollary3_1_rounding_word_not_kRegular
#print axioms DualPlaceMahler.corollary3_2_ceiling_map_not_kRegular
#print axioms DualPlaceMahler.corollary3_2_mahler_3_2_minimal_word_not_kRegular
#print axioms DualPlaceMahler.corollary3_3_floor_map_not_kRegular
#print axioms DualPlaceMahler.theorem4_generalized_collatz_rigidity_a
#print axioms DualPlaceMahler.theorem4_generalized_collatz_rigidity_b
