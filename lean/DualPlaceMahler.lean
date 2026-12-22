import DualPlaceMahler.AutomataAndKernel
import DualPlaceMahler.RegularToMahler
import DualPlaceMahler.LiftingCore
import DualPlaceMahler.Applications

/-!
# Dual-Place Mahler–Bernstein Value-Rigidity (Root Module & Axiom Audit)

This root module imports all four submodules of `DualPlaceMahler` and prints the exact
Lean kernel axiom footprint (`#print axioms`) of every major exported theorem.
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

-- Module 4: Applications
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
