import DualPlaceMahler.LiftingCore
import DualPlaceMahler.PadicDiskEval
import DualPlaceMahler.Theorem2Reduction
import DualPlaceMahler.PadicLiouville
import DualPlaceMahler.PadicTateAlgebra
import DualPlaceMahler.PadicBranch
import DualPlaceMahler.RelationMatrixAndDisjointness

/-!
# Key Lemma 2.9 — Vanishing of the Local Analytic Mahler Form `F(Θ_{n₀}(u), ξ + u) = 0`

This module proves Key Lemma 2.9 (`key_lemma_F_Theta_eq_zero`) of the `p`-Adic Univariate
Linear Mahler Lifting Theorem (Theorem 1), with zero `sorry`, zero custom axioms, and clean
interfaces for Stage 5 (`Theorem1Lifting.lean`).

## Structure of the Proof
1. **Section 1 — Algebraic, Ultrametric, and Substitution Helpers**:
   - Polynomial `X^v`-factorization `poly_factor_X_pow`
   - `map_evalBivarSeries`, `polyShiftSeries_comp_X_pow`, `substShiftPow_expand`, `substShiftPow_sum`
   - Finite-sum Tate closure (`inTateAlgebra_sum`) and ultrametric Gauss-norm bounds (`gauss_norm_sum_le`,
     `gauss_norm_prod_le`, `tate_inv_poly_with_gaussNorm`, `gaussNorm_matrix_mul_le`)
2. **Section 2 — Part 1 & Part 2 (`Θ_n`, Functional Invariance, Single-Disk Gauss Bound)**:
   - Iterated Mahler evaluation identity `evalPadic_iterated_mahler` and vanishing `eq:F-vanish`
   - Local analytic Mahler iteration `A_an` and `taylorShift_iterated_mahler` (`eq:local-iter`)
   - Uniform single-disk Tate membership & Gauss-norm bound `exists_single_disk_theta_bound` (`eq:Theta-bound`)
   - Construction of the single fixed finite number field `K₀ : IntermediateField ℚ Qbar`
3. **Section 3 — Part 3: Step (AF) (Eventual Linearity and Auxiliary Function over `K₀`)**
4. **Section 4 — Part 4: Steps (UB), (NV), (LB) and Main Theorem `key_lemma_F_Theta_eq_zero`**
-/

namespace DualPlaceMahler

open scoped BigOperators Polynomial PowerSeries IntermediateField

/-! ## Section 1: General Algebraic, Ultrametric, and Substitution Helpers -/

section GeneralHelpers

/-- Factor out the exact power of `X` from any nonzero polynomial over a field:
`b = X^v * btilde` with `btilde.coeff 0 ≠ 0` and `btilde.coeff r = b.coeff (r + v)`. -/
lemma poly_factor_X_pow {F : Type*} [Field F] (b : Polynomial F) (hb : b ≠ 0) :
    ∃ (v : ℕ) (btilde : Polynomial F),
      b = Polynomial.X ^ v * btilde ∧
      btilde.coeff 0 ≠ 0 ∧
      ∀ r : ℕ, btilde.coeff r = b.coeff (r + v) := by
  classical
  have hex : ∃ n : ℕ, b.coeff n ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hb (by ext n; rw [hall n, Polynomial.coeff_zero])
  let v : ℕ := Nat.find hex
  have hv_ne : b.coeff v ≠ 0 := Nat.find_spec hex
  have hv_min : ∀ n < v, b.coeff n = 0 := fun n hn => not_not.mp (Nat.find_min hex hn)
  let btilde : Polynomial F :=
    ∑ r ∈ Finset.range (b.natDegree + 1), Polynomial.monomial r (b.coeff (r + v))
  have hbtilde_coeff : ∀ r : ℕ, btilde.coeff r = b.coeff (r + v) := by
    intro r
    dsimp only [btilde]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hr : r < b.natDegree + 1
    · rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hsr; simp [hsr]
      · intro hnot; exact absurd (Finset.mem_range.mpr hr) hnot
    · have hgt : b.natDegree < r + v := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      refine Finset.sum_eq_zero fun s hs => ?_
      have hs_lt : s < b.natDegree + 1 := Finset.mem_range.mp hs
      have hne : s ≠ r := by omega
      simp [hne]
  refine ⟨v, btilde, ?_, ?_, hbtilde_coeff⟩
  · ext n
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hvn
    · rw [hbtilde_coeff (n - v), Nat.sub_add_cancel hvn]
    · exact hv_min n (Nat.lt_of_not_ge hvn)
  · rw [hbtilde_coeff 0, zero_add]
    exact hv_ne

/-- `PowerSeries.map` commutes with `evalBivarSeries`. -/
lemma map_evalBivarSeries {F S : Type*} [CommRing F] [CommRing S] (ι : F →+* S)
    (P : Polynomial (Polynomial F)) (x y : PowerSeries F) :
    (evalBivarSeries P x y).map ι =
      evalBivarSeries (P.map (Polynomial.mapRingHom ι)) (x.map ι) (y.map ι) := by
  unfold evalBivarSeries
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  ext
  · simp
  · simp

/-- `polyShiftSeries` applied to `q.comp (X^s)` equals `(q.map ι_p).comp ((C (ι_p ξ) + X)^s)`. -/
lemma polyShiftSeries_comp_X_pow {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) (ξ : F) (q : Polynomial F) (s : ℕ) :
    polyShiftSeries ι_p ξ (q.comp (Polynomial.X ^ s)) =
      (((q.map ι_p).comp ((Polynomial.C (ι_p ξ) + Polynomial.X) ^ s) : Polynomial ℂ_[p]) :
        PowerSeries ℂ_[p]) := by
  rw [polyShiftSeries_apply, polyShiftHom_apply, Polynomial.comp_assoc, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_C, Polynomial.map_X]

/-- `polyShiftSeries` applied to `Polynomial.C a` is `PowerSeries.C (ι_p a)`. -/
lemma polyShiftSeries_C {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) (ξ a : F) :
    polyShiftSeries ι_p ξ (Polynomial.C a) = PowerSeries.C (ι_p a) := by
  rw [polyShiftSeries_apply, polyShiftHom_C, Polynomial.map_C, Polynomial.coe_C]

/-- Finite-sum closure for `InTateAlgebra ρ`. -/
lemma inTateAlgebra_sum {p : ℕ} [Fact p.Prime] {ι : Type*} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (s : Finset ι) (g : ι → PowerSeries ℂ_[p]) (hg : ∀ i ∈ s, InTateAlgebra ρ (g i)) :
    InTateAlgebra ρ (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inTateAlgebra_zero (p := p) ρ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inTateAlgebra_add hρ (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

/-- Finite-product closure for `InTateAlgebra ρ`. -/
lemma inTateAlgebra_prod {p : ℕ} [Fact p.Prime] {ι : Type*} {ρ : ℝ} (hρ : 0 < ρ)
    (s : Finset ι) (g : ι → PowerSeries ℂ_[p]) (hg : ∀ i ∈ s, InTateAlgebra ρ (g i)) :
    InTateAlgebra ρ (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inTateAlgebra_one (p := p) ρ
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact inTateAlgebra_mul hρ (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

/-- Ultrametric Gauss norm bound for a finite sum. -/
lemma gauss_norm_sum_le {K : Type*} [NormedField K] [IsUltrametricDist K] {ι : Type*}
    {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B) (s : Finset ι) (g : ι → PowerSeries K)
    (hbdd : ∀ i ∈ s, IsBoundedAtRadius ρ (g i))
    (hle : ∀ i ∈ s, gaussNorm ρ (g i) ≤ B) :
    IsBoundedAtRadius ρ (∑ i ∈ s, g i) ∧ gaussNorm ρ (∑ i ∈ s, g i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨⟨0, by rintro _ ⟨n, rfl⟩; simp⟩, ?_⟩
    rw [gaussNorm_zero]
    exact hB
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨hs_bdd, hs_le⟩ := ih
      (fun i hi => hbdd i (Finset.mem_insert_of_mem hi))
      (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    have ha_bdd := hbdd a (Finset.mem_insert_self a s)
    have ha_le := hle a (Finset.mem_insert_self a s)
    exact ⟨isBoundedAtRadius_add hρ ha_bdd hs_bdd,
      le_trans (gauss_norm_add_le hρ ha_bdd hs_bdd) (max_le ha_le hs_le)⟩

/-- Ultrametric Gauss norm bound for a finite product. -/
lemma gauss_norm_prod_le {K : Type*} [NormedField K] [IsUltrametricDist K] {ι : Type*}
    {ρ : ℝ} (hρ : 0 < ρ) (s : Finset ι) (g : ι → PowerSeries K)
    (hbdd : ∀ i ∈ s, IsBoundedAtRadius ρ (g i)) :
    IsBoundedAtRadius ρ (∏ i ∈ s, g i) ∧
      gaussNorm ρ (∏ i ∈ s, g i) ≤ ∏ i ∈ s, gaussNorm ρ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    refine ⟨⟨1, by rintro _ ⟨n, rfl⟩; cases n <;> simp [PowerSeries.coeff_one]⟩, ?_⟩
    rw [gaussNorm_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    obtain ⟨hs_bdd, hs_le⟩ := ih (fun i hi => hbdd i (Finset.mem_insert_of_mem hi))
    have ha_bdd := hbdd a (Finset.mem_insert_self a s)
    refine ⟨isBoundedAtRadius_mul hρ ha_bdd hs_bdd, ?_⟩
    calc
      gaussNorm ρ (g a * ∏ i ∈ s, g i)
          ≤ gaussNorm ρ (g a) * gaussNorm ρ (∏ i ∈ s, g i) :=
            gauss_norm_mul_le hρ ha_bdd hs_bdd
      _ ≤ gaussNorm ρ (g a) * ∏ i ∈ s, gaussNorm ρ (g i) :=
            mul_le_mul_of_nonneg_left hs_le (gauss_norm_nonneg ρ (g a))

/-- Ultrametric Gauss norm bound for a polynomial evaluated at `(ξ + u)^q` when `0 < ρ < ‖ξ‖ < 1`. -/
lemma gaussNorm_poly_comp_xi_plus_u_pow_le {p : ℕ} [Fact p.Prime] {ξ : ℂ_[p]} {ρ C : ℝ}
    (hρ : 0 < ρ) (hρξ : ρ < ‖ξ‖) (hξ1 : ‖ξ‖ ≤ 1) (hC : 0 ≤ C)
    (P : Polynomial ℂ_[p]) (hP : ∀ r : ℕ, ‖P.coeff r‖ ≤ C) (q : ℕ) :
    gaussNorm ρ (((P.comp ((Polynomial.C ξ + Polynomial.X) ^ q) : Polynomial ℂ_[p]) :
      PowerSeries ℂ_[p])) ≤ C := by
  have hcomp :
      (((P.comp ((Polynomial.C ξ + Polynomial.X) ^ q) : Polynomial ℂ_[p]) : PowerSeries ℂ_[p])) =
        ∑ r ∈ Finset.range (P.natDegree + 1),
          PowerSeries.C (P.coeff r) *
            (((Polynomial.C ξ + Polynomial.X) ^ (r * q) : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) := by
    have hcomp' :
        P.comp ((Polynomial.C ξ + Polynomial.X) ^ q) =
          ∑ r ∈ Finset.range (P.natDegree + 1),
            Polynomial.C (P.coeff r) * (Polynomial.C ξ + Polynomial.X) ^ (r * q) := by
      rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← pow_mul, mul_comm q r]
    change Polynomial.coeToPowerSeries.ringHom (P.comp ((Polynomial.C ξ + Polynomial.X) ^ q)) = _
    rw [hcomp', map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [hcomp]
  refine (gauss_norm_sum_le hρ hC (Finset.range (P.natDegree + 1)) _ ?_ ?_).2
  · intro r _
    exact (inTateAlgebra_mul hρ (inTateAlgebra_C ρ _) (inTateAlgebra_poly ρ _)).isBoundedAtRadius hρ
  · intro r _
    have hbdd_pow : IsBoundedAtRadius ρ
        (((Polynomial.C ξ + Polynomial.X) ^ (r * q) : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) :=
      (inTateAlgebra_poly ρ _).isBoundedAtRadius hρ
    rw [gaussNorm_C_mul hρ (P.coeff r) hbdd_pow, gauss_norm_xi_plus_u_pow hρ hρξ (r * q)]
    calc
      ‖P.coeff r‖ * ‖ξ‖ ^ (r * q) ≤ ‖P.coeff r‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg ξ) hξ1) (norm_nonneg _)
      _ = ‖P.coeff r‖ := mul_one _
      _ ≤ C := hP r

/-- Quantitative version of `tate_inv_poly_of_eval_zero_ne`: returns both `InTateAlgebra ρ (Q⁻¹)`
and `gaussNorm ρ (Q⁻¹) ≤ ‖Q.coeff 0‖⁻¹` for all sufficiently small `ρ > 0`. -/
lemma tate_inv_poly_with_gaussNorm {p : ℕ} [Fact p.Prime] (Q : Polynomial ℂ_[p])
    (hQ0 : Q.coeff 0 ≠ 0) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      InTateAlgebra ρ ((Q : PowerSeries ℂ_[p])⁻¹) ∧
      gaussNorm ρ ((Q : PowerSeries ℂ_[p])⁻¹) ≤ ‖Q.coeff 0‖⁻¹ := by
  let c0 : ℂ_[p] := Q.coeff 0
  let H : Polynomial ℂ_[p] := Polynomial.C c0⁻¹ * Q - 1
  have hH0 : H.coeff 0 = 0 := by simp [H, c0, hQ0]
  let M : ℝ := max 1 ((Finset.range (H.natDegree + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ fun t => ‖H.coeff t‖)
  have hM_ge : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge
  have hH_le : ∀ t : ℕ, ‖H.coeff t‖ ≤ M := by
    intro t
    by_cases ht : t < H.natDegree + 1
    · exact le_trans
        (Finset.le_sup' (f := fun k => ‖H.coeff k‖) (Finset.mem_range.mpr ht))
        (le_max_right _ _)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
      exact hM_pos.le
  refine ⟨(2 * M)⁻¹, by positivity, fun ρ hρ hρ_lt => ?_⟩
  have hρ_le1 : ρ ≤ 1 := by
    have hlt1 : (2 * M)⁻¹ < 1 := by rw [inv_lt_one_iff₀]; right; linarith
    exact le_trans hρ_lt.le hlt1.le
  have hH_gauss : gaussNorm ρ (H : PowerSeries ℂ_[p]) < 1 := by
    have hle : gaussNorm ρ (H : PowerSeries ℂ_[p]) ≤ M * ρ := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      dsimp only
      rw [Polynomial.coeff_coe]
      cases t with
      | zero => rw [hH0, norm_zero, zero_mul]; positivity
      | succ t =>
        have hpow : ρ ^ (t + 1) ≤ ρ := by
          calc
            ρ ^ (t + 1) ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ.le hρ_le1 (Nat.succ_pos t)
            _ = ρ := pow_one ρ
        exact mul_le_mul (hH_le (t + 1)) hpow (pow_nonneg hρ.le _) hM_pos.le
    have hMρ_lt : M * ρ < 1 := by
      calc
        M * ρ < M * (2 * M)⁻¹ := mul_lt_mul_of_pos_left hρ_lt hM_pos
        _ = 1 / 2 := by field_simp [hM_pos.ne']
        _ < 1 := by norm_num
    exact lt_of_le_of_lt hle hMρ_lt
  obtain ⟨_, hinv_l, hinv_tate, hinv_gn⟩ :=
    tate_neumann_inv hρ (inTateAlgebra_poly ρ H) hH_gauss
  have hQ_eq : (Q : PowerSeries ℂ_[p]) = PowerSeries.C c0 * (1 + (H : PowerSeries ℂ_[p])) := by
    have hH_coe : (H : PowerSeries ℂ_[p]) = PowerSeries.C c0⁻¹ * (Q : PowerSeries ℂ_[p]) - 1 := by
      dsimp only [H]
      rw [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_one]
    rw [hH_coe, add_sub_cancel, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hQ0, map_one, one_mul]
  have hQ_c0 : PowerSeries.constantCoeff (Q : PowerSeries ℂ_[p]) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    exact hQ0
  have hQinv_eq : (Q : PowerSeries ℂ_[p])⁻¹ =
      PowerSeries.C c0⁻¹ * (1 + (H : PowerSeries ℂ_[p]))⁻¹ := by
    apply (PowerSeries.inv_eq_iff_mul_eq_one hQ_c0).mpr
    calc
      PowerSeries.C c0⁻¹ * (1 + (H : PowerSeries ℂ_[p]))⁻¹ * (Q : PowerSeries ℂ_[p])
          = PowerSeries.C c0⁻¹ * (1 + (H : PowerSeries ℂ_[p]))⁻¹ *
              (PowerSeries.C c0 * (1 + (H : PowerSeries ℂ_[p]))) := by rw [hQ_eq]
      _ = (PowerSeries.C c0⁻¹ * PowerSeries.C c0) *
            ((1 + (H : PowerSeries ℂ_[p]))⁻¹ * (1 + (H : PowerSeries ℂ_[p]))) := by ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hQ0, map_one, hinv_l, mul_one]
  rw [hQinv_eq]
  refine ⟨inTateAlgebra_mul hρ (inTateAlgebra_C ρ c0⁻¹) hinv_tate, ?_⟩
  rw [gaussNorm_C_mul hρ c0⁻¹ (hinv_tate.isBoundedAtRadius hρ), norm_inv]
  calc
    ‖c0‖⁻¹ * gaussNorm ρ (1 + (H : PowerSeries ℂ_[p]))⁻¹ ≤ ‖c0‖⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hinv_gn (inv_nonneg.mpr (norm_nonneg c0))
    _ = ‖c0‖⁻¹ := mul_one _

/-- Ultrametric matrix multiplication preserves `InTateAlgebra ρ` and is submultiplicative
for entrywise Gauss norm bounds. -/
lemma matrix_mul_tate_gaussNorm {p m : ℕ} [Fact p.Prime] {ρ A B : ℝ}
    (hρ : 0 < ρ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (U V : Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p]))
    (hUt : ∀ i j, InTateAlgebra ρ (U i j)) (hVt : ∀ i j, InTateAlgebra ρ (V i j))
    (hUg : ∀ i j, gaussNorm ρ (U i j) ≤ A) (hVg : ∀ i j, gaussNorm ρ (V i j) ≤ B) :
    (∀ i j, InTateAlgebra ρ ((U * V) i j)) ∧
    (∀ i j, gaussNorm ρ ((U * V) i j) ≤ A * B) := by
  constructor
  · intro i j
    rw [Matrix.mul_apply]
    exact inTateAlgebra_sum hρ.le Finset.univ _ fun t _ =>
      inTateAlgebra_mul hρ (hUt i t) (hVt t j)
  · intro i j
    rw [Matrix.mul_apply]
    refine (gauss_norm_sum_le hρ (mul_nonneg hA hB) Finset.univ _
      (fun t _ => (inTateAlgebra_mul hρ (hUt i t) (hVt t j)).isBoundedAtRadius hρ)
      (fun t _ => ?_)).2
    have h1 := gauss_norm_mul_le hρ ((hUt i t).isBoundedAtRadius hρ) ((hVt t j).isBoundedAtRadius hρ)
    exact le_trans h1 (mul_le_mul (hUg i t) (hVg t j) (gauss_norm_nonneg ρ _) hA)

/-- Finite-sum compatibility of `substShiftPow ξ q` on `InTateAlgebra r₁`. -/
lemma substShiftPow_sum {p : ℕ} [Fact p.Prime] {ι : Type*} {ξ : ℂ_[p]} {q : ℕ} {r₁ : ℝ}
    (hq : 1 ≤ q) (hr₁ : 0 < r₁) (hξ : ‖ξ‖ ^ q ≤ r₁)
    (s : Finset ι) (g : ι → PowerSeries ℂ_[p]) (hg : ∀ i ∈ s, InTateAlgebra r₁ (g i)) :
    substShiftPow ξ q (∑ i ∈ s, g i) = ∑ i ∈ s, substShiftPow ξ q (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using substShiftPow_zero (p := p) ξ q
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_t := hg a (Finset.mem_insert_self a s)
    have hs_t := inTateAlgebra_sum hr₁.le s g (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    rw [substShiftPow_add hq hr₁ hξ ha_t hs_t, ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))]

/-- Compatibility of `substShiftPow ξ q` with Mahler expansion `PowerSeries.expand k`:
`substShiftPow ξ q (expand k g) = substShiftPow ξ (q * k) g`. -/
lemma substShiftPow_expand {p : ℕ} [Fact p.Prime] {ξ : ℂ_[p]} {q k : ℕ} {r₁ : ℝ}
    (hq : 1 ≤ q) (hk : 1 ≤ k) (hr₁ : 0 < r₁)
    (hξ_qk : ‖ξ‖ ^ (q * k) ≤ r₁)
    {g : PowerSeries ℂ_[p]} (hg : InTateAlgebra r₁ g) :
    substShiftPow ξ q (PowerSeries.expand k (by omega) g) = substShiftPow ξ (q * k) g := by
  have hk_ne : k ≠ 0 := by omega
  have hqk : 1 ≤ q * k := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) hk_ne)
  ext m
  rw [substShiftPow_coeff, substShiftPow_coeff]
  let u : ℕ → ℂ_[p] := fun t =>
    PowerSeries.coeff t g * ((t * (q * k)).choose m : ℂ_[p]) * ξ ^ (t * (q * k) - m)
  let v : ℕ → ℂ_[p] := fun s =>
    PowerSeries.coeff s (PowerSeries.expand k hk_ne g) * ((s * q).choose m : ℂ_[p]) * ξ ^ (s * q - m)
  have hu_sum : Summable u := substShiftPow_summable hqk hr₁ hξ_qk hg m
  have hinj : Function.Injective (fun t : ℕ => k * t) := fun a b h =>
    Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) h
  have hsupp : ∀ s : ℕ, s ∉ Set.range (fun t : ℕ => k * t) → v s = 0 := by
    intro s hs
    have hndvd : ¬ k ∣ s := by
      rintro ⟨t, rfl⟩
      exact hs ⟨t, rfl⟩
    dsimp only [v]
    rw [PowerSeries.coeff_expand, ite_eq_right hndvd, zero_mul, zero_mul]
  have hv_comp : HasSum v (∑' t : ℕ, u t) := by
    rw [← Function.Injective.hasSum_iff hinj hsupp]
    refine hu_sum.hasSum.congr_fun fun t => ?_
    dsimp only [Function.comp_apply, v, u]
    rw [PowerSeries.coeff_expand_mul]
    have hmul : k * t * q = t * (q * k) := by ring
    rw [hmul]
  exact hv_comp.tsum_eq

private lemma exists_pos_forall_finset' {ι : Type*} (s : Finset ι) {P : ι → ℝ → Prop}
    (h : ∀ i ∈ s, ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → P i ρ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ i ∈ s, P i ρ := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, zero_lt_one, fun _ _ _ _ hi => absurd hi (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    obtain ⟨ρ₁, hρ₁, hP₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨ρ₂, hρ₂, hPs⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun ρ hρ hρlt i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hP₁ ρ hρ (lt_of_lt_of_le hρlt (min_le_left _ _))
    · exact hPs ρ hρ (lt_of_lt_of_le hρlt (min_le_right _ _)) i his

end GeneralHelpers

/-! ## Section 2: Parts 1 & 2 — Local Branch, `Θ_n`, Functional Invariance, and Single-Disk Bound -/

section PartsOneAndTwo

/-- Iterated `evalPadic` identity along the Mahler orbit:
`f_p(α) = A_n(α) * f_p(α^{k^n})` in `ℂ_[p]^m`. -/
lemma evalPadic_iterated_mahler {p k m : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    (ι_p : Qbar →+* ℂ_[p])
    (b : Polynomial Qbar) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar))
    (f : Fin m → PowerSeries Qbar) (R : ℝ) (α : Qbar)
    (hconv : ∀ i, ConvergesOnPadicDisk p R ((f i).map ι_p))
    (hsys : ∀ i, (b : PowerSeries Qbar) * f i =
      ∑ j : Fin m, (B i j : PowerSeries Qbar) *
        PowerSeries.expand k (by omega) (f j))
    (hα_lt : ‖ι_p α‖ < min R 1)
    (hreg : ∀ n : ℕ, b.eval (α ^ (k ^ n)) ≠ 0 ∧ B.det.eval (α ^ (k ^ n)) ≠ 0) :
    ∀ (n : ℕ) (i : Fin m),
      evalPadic ((f i).map ι_p) (ι_p α) =
        ∑ j : Fin m, ι_p (iteratedMahlerMatrix k b B α n i j) *
          evalPadic ((f j).map ι_p) (ι_p (α ^ (k ^ n))) := by
  have hk_ne : k ≠ 0 := by omega
  have hR_pos : 0 < R := lt_of_le_of_lt (norm_nonneg (ι_p α)) (lt_of_lt_of_le hα_lt (min_le_left _ _))
  have hα_lt1 : ‖ι_p α‖ < 1 := lt_of_lt_of_le hα_lt (min_le_right _ _)
  have horb_lt : ∀ n : ℕ, ‖ι_p (α ^ (k ^ n))‖ < min R 1 := by
    intro n
    rw [map_pow, norm_pow]
    have hkn : 1 ≤ k ^ n := Nat.one_le_pow n k (by omega)
    calc
      ‖ι_p α‖ ^ (k ^ n) ≤ ‖ι_p α‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hα_lt1.le hkn
      _ = ‖ι_p α‖ := pow_one _
      _ < min R 1 := hα_lt
  -- One-step evaluation identity at α^{k^n}
  have hstep : ∀ (n : ℕ) (i : Fin m),
      evalPadic ((f i).map ι_p) (ι_p (α ^ (k ^ n))) =
        ∑ j : Fin m, ι_p ((b.eval (α ^ (k ^ n)))⁻¹ * (B i j).eval (α ^ (k ^ n))) *
          evalPadic ((f j).map ι_p) (ι_p (α ^ (k ^ (n + 1)))) := by
    intro n i
    have hmap := congrArg (PowerSeries.map ι_p) (hsys i)
    rw [map_mul, powerSeries_map_coe_poly, map_sum] at hmap
    have hzn : ‖ι_p (α ^ (k ^ n))‖ < min R 1 := horb_lt n
    have hznR : ‖ι_p (α ^ (k ^ n))‖ < R := lt_of_lt_of_le hzn (min_le_left _ _)
    have hev := congrArg (fun g => evalPadic g (ι_p (α ^ (k ^ n)))) hmap
    rw [evalPadic_mul (convergesOnPadicDisk_poly hR_pos _) (hconv i) hznR, evalPadic_poly,
      Polynomial.eval_map, Polynomial.eval₂_at_apply] at hev
    have hrhs :
        evalPadic
            (∑ j : Fin m,
              (PowerSeries.map ι_p)
                ((B i j : PowerSeries Qbar) * PowerSeries.expand k hk_ne (f j)))
            (ι_p (α ^ (k ^ n))) =
          ∑ j : Fin m, ι_p ((B i j).eval (α ^ (k ^ n))) *
            evalPadic ((f j).map ι_p) (ι_p (α ^ (k ^ (n + 1)))) := by
      rw [evalPadic_sum (lt_min hR_pos zero_lt_one) Finset.univ _ (fun j _ => by
        rw [map_mul, powerSeries_map_coe_poly, PowerSeries.map_expand]
        exact convergesOnPadicDisk_mul (convergesOnPadicDisk_poly (lt_min hR_pos zero_lt_one) _)
          (convergesOnPadicDisk_expand hk_ne (hconv j))) hzn]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, powerSeries_map_coe_poly, PowerSeries.map_expand,
        evalPadic_mul (convergesOnPadicDisk_poly (lt_min hR_pos zero_lt_one) _)
          (convergesOnPadicDisk_expand hk_ne (hconv j)) hzn,
        evalPadic_poly, Polynomial.eval_map, Polynomial.eval₂_at_apply,
        evalPadic_substPow hk_ne (hconv j) hzn]
      have hpow : ι_p (α ^ (k ^ n)) ^ k = ι_p (α ^ (k ^ (n + 1))) := by
        rw [← map_pow, ← pow_mul, ← pow_succ]
      rw [hpow]
    rw [hrhs] at hev
    have hb_ne : ι_p (b.eval (α ^ (k ^ n))) ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors ι_p ι_p.injective (mem_nonZeroDivisors_of_ne_zero (hreg n).1)
    have hmul := congrArg (fun x => (ι_p (b.eval (α ^ (k ^ n))))⁻¹ * x) hev
    rw [← mul_assoc, inv_mul_cancel₀ hb_ne, one_mul, Finset.mul_sum] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_inv₀, mul_assoc]
  intro n
  induction n with
  | zero =>
    intro i
    simp [iteratedMahlerMatrix_zero, Matrix.one_apply]
  | succ n ih =>
    intro i
    rw [ih i]
    have hsub :
        ∑ j : Fin m, ι_p (iteratedMahlerMatrix k b B α n i j) *
            evalPadic ((f j).map ι_p) (ι_p (α ^ (k ^ n))) =
          ∑ j : Fin m, ∑ t : Fin m,
            ι_p (iteratedMahlerMatrix k b B α n i j) *
              ι_p ((b.eval (α ^ (k ^ n)))⁻¹ * (B j t).eval (α ^ (k ^ n))) *
              evalPadic ((f t).map ι_p) (ι_p (α ^ (k ^ (n + 1)))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hstep n j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsub, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [iteratedMahlerMatrix_succ, Matrix.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.smul_apply, smul_eq_mul, map_mul]

/-- Local analytic iterated matrix `A_an j := b_j(ξ + u)⁻¹ • B_j(ξ + u)`. -/
noncomputable def iteratedAnalyticMatrix {p m : ℕ} [Fact p.Prime] (k : ℕ)
    (ι_p : Qbar →+* ℂ_[p]) (b : Polynomial Qbar)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (ξ : Qbar) (j : ℕ) :
    Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p]) :=
  (polyShiftSeries ι_p ξ (iteratedScalarPoly k b j))⁻¹ •
    (iteratedPolyMatrixPoly k B j).map (polyShiftSeries ι_p ξ)

lemma iteratedAnalyticMatrix_zero {p m : ℕ} [Fact p.Prime] (k : ℕ)
    (ι_p : Qbar →+* ℂ_[p]) (b : Polynomial Qbar)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (ξ : Qbar) :
    iteratedAnalyticMatrix k ι_p b B ξ 0 = 1 := by
  ext i l
  simp only [iteratedAnalyticMatrix, iteratedScalarPoly, Finset.range_zero, Finset.prod_empty,
    map_one, iteratedPolyMatrixPoly, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
    smul_eq_mul]
  have h1inv : (1 : PowerSeries ℂ_[p])⁻¹ = 1 :=
    (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr (one_mul 1)
  rw [h1inv, one_mul]
  split_ifs <;> simp

lemma iteratedAnalyticMatrix_succ {p m : ℕ} [Fact p.Prime] (k : ℕ)
    (ι_p : Qbar →+* ℂ_[p]) (b : Polynomial Qbar)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (ξ : Qbar) (j : ℕ) :
    iteratedAnalyticMatrix k ι_p b B ξ (j + 1) =
      iteratedAnalyticMatrix k ι_p b B ξ j *
        ((polyShiftSeries ι_p ξ (b.comp (Polynomial.X ^ (k ^ j))))⁻¹ •
          B.map (fun q => polyShiftSeries ι_p ξ (q.comp (Polynomial.X ^ (k ^ j))))) := by
  unfold iteratedAnalyticMatrix
  have hsc : iteratedScalarPoly k b (j + 1) =
      iteratedScalarPoly k b j * b.comp (Polynomial.X ^ (k ^ j)) := by
    simp [iteratedScalarPoly, Finset.prod_range_succ]
  rw [hsc, map_mul, PowerSeries.mul_inv_rev, mul_comm, iteratedPolyMatrixPoly]
  have hmat :
      (iteratedPolyMatrixPoly k B j * B.map (fun q => q.comp (Polynomial.X ^ (k ^ j)))).map
          (polyShiftSeries ι_p ξ) =
        (iteratedPolyMatrixPoly k B j).map (polyShiftSeries ι_p ξ) *
          B.map (fun q => polyShiftSeries ι_p ξ (q.comp (Polynomial.X ^ (k ^ j)))) := by
    rw [Matrix.map_mul]
    congr 1
  rw [hmat, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

lemma iteratedAnalyticMatrix_constantCoeff {p m : ℕ} [Fact p.Prime] (k : ℕ)
    (ι_p : Qbar →+* ℂ_[p]) (b : Polynomial Qbar)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (ξ : Qbar) (j : ℕ) (a c : Fin m) :
    PowerSeries.constantCoeff (iteratedAnalyticMatrix k ι_p b B ξ j a c) =
      ι_p (iteratedMahlerMatrix k b B ξ j a c) := by
  simp only [iteratedAnalyticMatrix, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    map_mul, PowerSeries.constantCoeff_inv, polyShiftSeries_constantCoeff,
    eval_iteratedScalarPoly]
  have hB : (iteratedPolyMatrixPoly k B j a c).eval ξ = iteratedPolyMatrix k B ξ j a c := by
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) Qbar => M a c)
      (map_eval_iteratedPolyMatrixPoly k B ξ j)
    simpa [Matrix.map_apply] using h
  rw [hB]
  simp [iteratedMahlerMatrix, Matrix.smul_apply, smul_eq_mul]

/-- Local analytic Mahler iteration (**Equation `eq:local-iter`**):
`taylorShift (ι_p ξ) (f_p i) = ∑ l, A_an j i l * substShiftPow (ι_p ξ) (k ^ j) (f_p l)`. -/
lemma taylorShift_iterated_mahler {p k m : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    (ι_p : Qbar →+* ℂ_[p])
    (b : Polynomial Qbar) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar))
    (f : Fin m → PowerSeries Qbar) (R : ℝ) (ξ : Qbar)
    (hconv : ∀ i, ConvergesOnPadicDisk p R ((f i).map ι_p))
    (hsys : ∀ i, (b : PowerSeries Qbar) * f i =
      ∑ j : Fin m, (B i j : PowerSeries Qbar) *
        PowerSeries.expand k (by omega) (f j))
    (hξ_lt : ‖ι_p ξ‖ < min R 1)
    (hξ_reg : ∀ j : ℕ, b.eval (ξ ^ (k ^ j)) ≠ 0) :
    ∀ (j : ℕ) (i : Fin m),
      taylorShift (ι_p ξ) ((f i).map ι_p) =
        ∑ l : Fin m, iteratedAnalyticMatrix k ι_p b B ξ j i l *
          substShiftPow (ι_p ξ) (k ^ j) ((f l).map ι_p) := by
  have hk_ne : k ≠ 0 := by omega
  have hk1 : 1 ≤ k := by omega
  let r₁ : ℝ := (‖ι_p ξ‖ + min R 1) / 2
  have hξ_r₁ : ‖ι_p ξ‖ < r₁ := by dsimp only [r₁]; linarith
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (norm_nonneg _) hξ_r₁
  have hr₁_min : r₁ < min R 1 := by dsimp only [r₁]; linarith
  have hr₁_R : r₁ < R := lt_of_lt_of_le hr₁_min (min_le_left _ _)
  have hξ_lt1 : ‖ι_p ξ‖ < 1 := lt_of_lt_of_le hξ_lt (min_le_right _ _)
  have hf_tate : ∀ i : Fin m, InTateAlgebra r₁ ((f i).map ι_p) :=
    fun i => (hconv i).2 r₁ hr₁_pos.le hr₁_R
  have hexp_tate : ∀ i : Fin m,
      InTateAlgebra r₁ (PowerSeries.expand k hk_ne ((f i).map ι_p)) :=
    fun i => (convergesOnPadicDisk_expand hk_ne (hconv i)).2 r₁ hr₁_pos.le hr₁_min
  have hpow_le : ∀ q : ℕ, 1 ≤ q → ‖ι_p ξ‖ ^ q ≤ r₁ := by
    intro q hq
    calc
      ‖ι_p ξ‖ ^ q ≤ ‖ι_p ξ‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hξ_lt1.le hq
      _ = ‖ι_p ξ‖ := pow_one _
      _ ≤ r₁ := hξ_r₁.le
  -- One-step identity at exponent k^t
  have hstep : ∀ (t : ℕ) (i : Fin m),
      substShiftPow (ι_p ξ) (k ^ t) ((f i).map ι_p) =
        ∑ l : Fin m,
          ((polyShiftSeries ι_p ξ (b.comp (Polynomial.X ^ (k ^ t))))⁻¹ *
            polyShiftSeries ι_p ξ ((B i l).comp (Polynomial.X ^ (k ^ t)))) *
          substShiftPow (ι_p ξ) (k ^ (t + 1)) ((f l).map ι_p) := by
    intro t i
    have hkt1 : 1 ≤ k ^ t := Nat.one_le_pow t k (by omega)
    have hkt_le : ‖ι_p ξ‖ ^ (k ^ t) ≤ r₁ := hpow_le (k ^ t) hkt1
    have hktk_le : ‖ι_p ξ‖ ^ (k ^ t * k) ≤ r₁ := hpow_le (k ^ t * k) (Nat.mul_pos hkt1 (by omega))
    have hmap := congrArg (PowerSeries.map ι_p) (hsys i)
    rw [map_mul, powerSeries_map_coe_poly, map_sum] at hmap
    have hsub := congrArg (substShiftPow (ι_p ξ) (k ^ t)) hmap
    rw [substShiftPow_mul hkt1 hr₁_pos hkt_le (inTateAlgebra_poly r₁ _) (hf_tate i),
      substShiftPow_poly, ← polyShiftSeries_comp_X_pow] at hsub
    have hrhs :
        substShiftPow (ι_p ξ) (k ^ t)
            (∑ l : Fin m, (PowerSeries.map ι_p)
              ((B i l : PowerSeries Qbar) * PowerSeries.expand k hk_ne (f l))) =
          ∑ l : Fin m,
            polyShiftSeries ι_p ξ ((B i l).comp (Polynomial.X ^ (k ^ t))) *
              substShiftPow (ι_p ξ) (k ^ (t + 1)) ((f l).map ι_p) := by
      rw [substShiftPow_sum hkt1 hr₁_pos hkt_le Finset.univ _ (fun l _ => by
        rw [map_mul, powerSeries_map_coe_poly, PowerSeries.map_expand]
        exact inTateAlgebra_mul hr₁_pos (inTateAlgebra_poly r₁ _) (hexp_tate l))]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, powerSeries_map_coe_poly, PowerSeries.map_expand,
        substShiftPow_mul hkt1 hr₁_pos hkt_le (inTateAlgebra_poly r₁ _) (hexp_tate l),
        substShiftPow_poly, ← polyShiftSeries_comp_X_pow,
        substShiftPow_expand hkt1 hk1 hr₁_pos hktk_le (hf_tate l), ← pow_succ]
    rw [hrhs] at hsub
    have hb_c0 : PowerSeries.constantCoeff
        (polyShiftSeries ι_p ξ (b.comp (Polynomial.X ^ (k ^ t)))) ≠ 0 := by
      rw [polyShiftSeries_constantCoeff, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
      exact map_ne_zero_of_mem_nonZeroDivisors ι_p ι_p.injective
        (mem_nonZeroDivisors_of_ne_zero (hξ_reg t))
    have hmul := congrArg
      (fun g => (polyShiftSeries ι_p ξ (b.comp (Polynomial.X ^ (k ^ t))))⁻¹ * g) hsub
    rw [← mul_assoc, PowerSeries.inv_mul_cancel _ hb_c0, one_mul, Finset.mul_sum] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun l _ => by ring
  intro j
  induction j with
  | zero =>
    intro i
    simp [iteratedAnalyticMatrix_zero, taylorShift, Matrix.one_apply]
  | succ j ih =>
    intro i
    rw [ih i]
    have hsub :
        ∑ l : Fin m, iteratedAnalyticMatrix k ι_p b B ξ j i l *
            substShiftPow (ι_p ξ) (k ^ j) ((f l).map ι_p) =
          ∑ l : Fin m, ∑ t : Fin m,
            iteratedAnalyticMatrix k ι_p b B ξ j i l *
              ((polyShiftSeries ι_p ξ (b.comp (Polynomial.X ^ (k ^ j))))⁻¹ *
                polyShiftSeries ι_p ξ ((B l t).comp (Polynomial.X ^ (k ^ j)))) *
              substShiftPow (ι_p ξ) (k ^ (j + 1)) ((f t).map ι_p) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hstep j l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hsub, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [iteratedAnalyticMatrix_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]

/-- **Single-Disk Uniform Gauss-Norm Bound (`eq:Theta-bound`)**:
Given a fixed initial matrix `Θ₀` whose entries lie in `InTateAlgebra ρ` for all sufficiently small
`ρ > 0`, there exist a single radius `0 < ρ < ‖ι_p ξ‖` and a constant `C₁ ≥ 1` (both independent of
`j`) such that for EVERY `j : ℕ`, every entry of `Θ₀ * A_an j` belongs to `InTateAlgebra ρ` and has
`ρ`-Gauss norm bounded by `C₁ ^ (k ^ j)`. -/
lemma exists_single_disk_theta_bound {p k m : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    (ι_p : Qbar →+* ℂ_[p])
    (b : Polynomial Qbar) (hb : b ≠ 0)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (ξ : Qbar)
    (hξ0 : 0 < ‖ι_p ξ‖) (hξ1 : ‖ι_p ξ‖ < 1)
    (hξ_reg : ∀ j : ℕ, b.eval (ξ ^ (k ^ j)) ≠ 0)
    (Θ₀ : Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p]))
    (hΘ₀_tate : ∀ i l : Fin m, ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → InTateAlgebra ρ (Θ₀ i l)) :
    ∃ (ρ C₁ : ℝ), 0 < ρ ∧ ρ < ‖ι_p ξ‖ ∧ 1 ≤ C₁ ∧
      ∀ (j : ℕ) (i l : Fin m),
        InTateAlgebra ρ ((Θ₀ * iteratedAnalyticMatrix k ι_p b B ξ j) i l) ∧
        gaussNorm ρ ((Θ₀ * iteratedAnalyticMatrix k ι_p b B ξ j) i l) ≤ C₁ ^ (k ^ j) := by
  classical
  -- Step 1: Factor b = X^v * btilde with btilde.coeff 0 ≠ 0
  obtain ⟨v, btilde, hb_fac, hbtilde0, _⟩ := poly_factor_X_pow b hb
  let btilde_p : Polynomial ℂ_[p] := btilde.map ι_p
  let c₀ : ℂ_[p] := btilde_p.coeff 0
  have hc₀_ne : c₀ ≠ 0 := by
    dsimp only [c₀, btilde_p]
    rw [Polynomial.coeff_map]
    exact map_ne_zero_of_mem_nonZeroDivisors ι_p ι_p.injective (mem_nonZeroDivisors_of_ne_zero hbtilde0)
  have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀_ne
  let d_b : ℕ := btilde_p.natDegree
  -- Bound M_b on ‖c₀⁻¹ * btilde_p.coeff r‖ for r ≤ d_b
  let M_b : ℝ := max 1 ((Finset.range (d_b + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ fun r => ‖c₀⁻¹ * btilde_p.coeff r‖)
  have hMb_ge1 : 1 ≤ M_b := le_max_left _ _
  have hMb_pos : 0 < M_b := lt_of_lt_of_le zero_lt_one hMb_ge1
  have hMb_le : ∀ r ≤ d_b, ‖c₀⁻¹ * btilde_p.coeff r‖ ≤ M_b := fun r hr =>
    le_trans (Finset.le_sup' (f := fun s => ‖c₀⁻¹ * btilde_p.coeff s‖)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))) (le_max_right _ _)
  -- Choose tail threshold j₁ so M_b * ‖ι_p ξ‖ ^ (k ^ j₁) < 1
  obtain ⟨j₁, hj₁⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hMb_pos) hξ1
  have hj₁_bound : ∀ j ≥ j₁, M_b * ‖ι_p ξ‖ ^ (k ^ j) < 1 := by
    intro j hj
    have hj_le_pow : j₁ ≤ k ^ j := le_trans hj (le_trans (le_of_lt j.lt_two_pow_self)
      (Nat.pow_le_pow_left hk j))
    have hpow_le : ‖ι_p ξ‖ ^ (k ^ j) ≤ ‖ι_p ξ‖ ^ j₁ :=
      pow_le_pow_of_le_one hξ0.le hξ1.le hj_le_pow
    calc
      M_b * ‖ι_p ξ‖ ^ (k ^ j) ≤ M_b * ‖ι_p ξ‖ ^ j₁ := mul_le_mul_of_nonneg_left hpow_le hMb_pos.le
      _ < M_b * M_b⁻¹ := mul_lt_mul_of_pos_left hj₁ hMb_pos
      _ = 1 := mul_inv_cancel₀ hMb_pos.ne'
  -- Step 2: Regularity of btilde at ξ^{k^j} for all j
  have hbtilde_reg : ∀ j : ℕ, btilde.eval (ξ ^ (k ^ j)) ≠ 0 := by
    intro j h0
    apply hξ_reg j
    rw [hb_fac, Polynomial.eval_mul, h0, mul_zero]
  -- Step 3: Prefix 0 ≤ j < j₁ small-radius Neumann inversion
  have hprefix_ex : ∀ j ∈ Finset.range j₁, ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
        InTateAlgebra ρ ((polyShiftSeries ι_p ξ (btilde.comp (Polynomial.X ^ (k ^ j))))⁻¹) ∧
        gaussNorm ρ ((polyShiftSeries ι_p ξ (btilde.comp (Polynomial.X ^ (k ^ j))))⁻¹) ≤
          ‖ι_p (btilde.eval (ξ ^ (k ^ j)))‖⁻¹ := by
    intro j _
    let Q : Polynomial ℂ_[p] := (polyShiftHom ξ (btilde.comp (Polynomial.X ^ (k ^ j)))).map ι_p
    have hQ0_eq : Q.coeff 0 = ι_p (btilde.eval (ξ ^ (k ^ j))) := by
      dsimp only [Q]
      rw [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero, polyShiftHom_eval_zero,
        Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
    have hQ0_ne : Q.coeff 0 ≠ 0 := by
      rw [hQ0_eq]
      exact map_ne_zero_of_mem_nonZeroDivisors ι_p ι_p.injective
        (mem_nonZeroDivisors_of_ne_zero (hbtilde_reg j))
    obtain ⟨ρ₀, hρ₀, hinv⟩ := tate_inv_poly_with_gaussNorm Q hQ0_ne
    refine ⟨ρ₀, hρ₀, fun ρ hρ hρlt => ?_⟩
    rw [polyShiftSeries_apply]
    simpa only [Q, hQ0_eq] using hinv ρ hρ hρlt
  obtain ⟨ρ_pref, hρ_pref, hpref⟩ := exists_pos_forall_finset' (Finset.range j₁) hprefix_ex
  obtain ⟨ρ_Θ, hρ_Θ, hΘ_all⟩ := exists_pos_forall_finset' (Finset.univ : Finset (Fin m × Fin m))
    fun ij _ => hΘ₀_tate ij.1 ij.2
  -- Fix single radius ρ independent of j
  let ρ_top : ℝ := min ‖ι_p ξ‖ (min ρ_pref ρ_Θ)
  have hρ_top : 0 < ρ_top := lt_min hξ0 (lt_min hρ_pref hρ_Θ)
  let ρ : ℝ := ρ_top / 2
  have hρ_pos : 0 < ρ := half_pos hρ_top
  have hρ_lt_top : ρ < ρ_top := half_lt_self hρ_top
  have hρ_lt_ξ : ρ < ‖ι_p ξ‖ := lt_of_lt_of_le hρ_lt_top (min_le_left _ _)
  have hρ_lt_pref : ρ < ρ_pref := lt_of_lt_of_le hρ_lt_top (le_trans (min_le_right _ _) (min_le_left _ _))
  have hρ_lt_Θ : ρ < ρ_Θ := lt_of_lt_of_le hρ_lt_top (le_trans (min_le_right _ _) (min_le_right _ _))
  -- Step 4: Tail j ≥ j₁ Neumann inversion at radius ρ
  have htail : ∀ j ≥ j₁,
      InTateAlgebra ρ ((polyShiftSeries ι_p ξ (btilde.comp (Polynomial.X ^ (k ^ j))))⁻¹) ∧
      gaussNorm ρ ((polyShiftSeries ι_p ξ (btilde.comp (Polynomial.X ^ (k ^ j))))⁻¹) ≤ ‖c₀‖⁻¹ := by
    intro j hj
    let P_j : PowerSeries ℂ_[p] := polyShiftSeries ι_p ξ (btilde.comp (Polynomial.X ^ (k ^ j)))
    let h_j : PowerSeries ℂ_[p] :=
      ∑ r ∈ Finset.Icc 1 d_b,
        PowerSeries.C (c₀⁻¹ * btilde_p.coeff r) *
          (((Polynomial.C (ι_p ξ) + Polynomial.X) ^ (r * k ^ j) : Polynomial ℂ_[p]) :
            PowerSeries ℂ_[p])
    have hPj_eq : P_j = PowerSeries.C c₀ * (1 + h_j) := by
      have hcomp : P_j =
          ∑ r ∈ Finset.range (d_b + 1),
            PowerSeries.C (btilde_p.coeff r) *
              (((Polynomial.C (ι_p ξ) + Polynomial.X) ^ (r * k ^ j) : Polynomial ℂ_[p]) :
                PowerSeries ℂ_[p]) := by
        dsimp only [P_j]
        rw [polyShiftSeries_comp_X_pow]
        have hev :
            btilde_p.comp ((Polynomial.C (ι_p ξ) + Polynomial.X) ^ (k ^ j)) =
              ∑ r ∈ Finset.range (d_b + 1),
                Polynomial.C (btilde_p.coeff r) * (Polynomial.C (ι_p ξ) + Polynomial.X) ^ (r * k ^ j) := by
          rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← pow_mul, mul_comm (k ^ j) r]
        change Polynomial.coeToPowerSeries.ringHom
          (btilde_p.comp ((Polynomial.C (ι_p ξ) + Polynomial.X) ^ (k ^ j))) = _
        rw [hev, map_sum]
        refine Finset.sum_congr rfl fun r _ => by simp [Polynomial.coeToPowerSeries.ringHom_apply]
      have hrange : Finset.range (d_b + 1) = insert 0 (Finset.Icc 1 d_b) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hcomp, hrange, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 d_b)]
      simp only [zero_mul, pow_zero, Polynomial.coe_one, mul_one]
      rw [mul_add, mul_one]
      congr 1
      dsimp only [h_j]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_assoc, ← map_mul, mul_inv_cancel_left₀ hc₀_ne]
    have hhj_tate : InTateAlgebra ρ h_j :=
      inTateAlgebra_sum hρ_pos.le (Finset.Icc 1 d_b) _ fun r _ =>
        inTateAlgebra_mul hρ_pos (inTateAlgebra_C ρ _) (inTateAlgebra_poly ρ _)
    have hhj_gn : gaussNorm ρ h_j ≤ M_b * ‖ι_p ξ‖ ^ (k ^ j) := by
      refine (gauss_norm_sum_le hρ_pos (mul_nonneg hMb_pos.le (pow_nonneg hξ0.le _))
        (Finset.Icc 1 d_b) _
        (fun r _ => (inTateAlgebra_mul hρ_pos (inTateAlgebra_C ρ _) (inTateAlgebra_poly ρ _)).isBoundedAtRadius hρ_pos)
        (fun r hr => ?_)).2
      obtain ⟨hr1, hrd⟩ := Finset.mem_Icc.mp hr
      have hbdd_pow : IsBoundedAtRadius ρ
          (((Polynomial.C (ι_p ξ) + Polynomial.X) ^ (r * k ^ j) : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) :=
        (inTateAlgebra_poly ρ _).isBoundedAtRadius hρ_pos
      rw [gaussNorm_C_mul hρ_pos _ hbdd_pow, gauss_norm_xi_plus_u_pow hρ_pos hρ_lt_ξ (r * k ^ j)]
      have hpow : ‖ι_p ξ‖ ^ (r * k ^ j) ≤ ‖ι_p ξ‖ ^ (k ^ j) :=
        pow_le_pow_of_le_one hξ0.le hξ1.le (Nat.le_mul_of_pos_left (k ^ j) hr1)
      exact mul_le_mul (hMb_le r hrd) hpow (pow_nonneg hξ0.le _) hMb_pos.le
    have hhj_lt : gaussNorm ρ h_j < 1 := lt_of_le_of_lt hhj_gn (hj₁_bound j hj)
    obtain ⟨_, hinv_l, hinv_tate, hinv_gn⟩ := tate_neumann_inv hρ_pos hhj_tate hhj_lt
    have hPj_c0 : PowerSeries.constantCoeff P_j ≠ 0 := by
      dsimp only [P_j]
      rw [polyShiftSeries_constantCoeff, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
      exact map_ne_zero_of_mem_nonZeroDivisors ι_p ι_p.injective
        (mem_nonZeroDivisors_of_ne_zero (hbtilde_reg j))
    have hPj_inv : P_j⁻¹ = PowerSeries.C c₀⁻¹ * (1 + h_j)⁻¹ := by
      apply (PowerSeries.inv_eq_iff_mul_eq_one hPj_c0).mpr
      calc
        PowerSeries.C c₀⁻¹ * (1 + h_j)⁻¹ * P_j
            = PowerSeries.C c₀⁻¹ * (1 + h_j)⁻¹ * (PowerSeries.C c₀ * (1 + h_j)) := by rw [hPj_eq]
        _ = (PowerSeries.C c₀⁻¹ * PowerSeries.C c₀) * ((1 + h_j)⁻¹ * (1 + h_j)) := by ring
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc₀_ne, map_one, hinv_l, mul_one]
    change InTateAlgebra ρ P_j⁻¹ ∧ gaussNorm ρ P_j⁻¹ ≤ ‖c₀‖⁻¹
    rw [hPj_inv]
    refine ⟨inTateAlgebra_mul hρ_pos (inTateAlgebra_C ρ c₀⁻¹) hinv_tate, ?_⟩
    rw [gaussNorm_C_mul hρ_pos c₀⁻¹ (hinv_tate.isBoundedAtRadius hρ_pos), norm_inv]
    calc
      ‖c₀‖⁻¹ * gaussNorm ρ (1 + h_j)⁻¹ ≤ ‖c₀‖⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hinv_gn (inv_nonneg.mpr (norm_nonneg c₀))
      _ = ‖c₀‖⁻¹ := mul_one _
  -- Step 5: Uniform constants C_bt, C_B, C_A, C_0, C_1
  let C_bt : ℝ := 1 + ‖c₀‖⁻¹ +
    ∑ j ∈ Finset.range j₁, ‖ι_p (btilde.eval (ξ ^ (k ^ j)))‖⁻¹
  have hCbt_ge1 : 1 ≤ C_bt := by
    have h1 : 0 ≤ ‖c₀‖⁻¹ := inv_nonneg.mpr (norm_nonneg c₀)
    have h2 : 0 ≤ ∑ j ∈ Finset.range j₁, ‖ι_p (btilde.eval (ξ ^ (k ^ j)))‖⁻¹ :=
      Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
    linarith
  have hbtilde_inv : ∀ j : ℕ,
      InTateAlgebra ρ ((polyShiftSeries ι_p ξ (btilde.comp (Polynomial.X ^ (k ^ j))))⁻¹) ∧
      gaussNorm ρ ((polyShiftSeries ι_p ξ (btilde.comp (Polynomial.X ^ (k ^ j))))⁻¹) ≤ C_bt := by
    intro j
    by_cases hj : j < j₁
    · obtain ⟨ht, hg⟩ := hpref ρ hρ_pos hρ_lt_pref j (Finset.mem_range.mpr hj)
      have hle_sum : ‖ι_p (btilde.eval (ξ ^ (k ^ j)))‖⁻¹ ≤
          ∑ s ∈ Finset.range j₁, ‖ι_p (btilde.eval (ξ ^ (k ^ s)))‖⁻¹ :=
        Finset.single_le_sum (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) (Finset.mem_range.mpr hj)
      have h1 : 0 ≤ ‖c₀‖⁻¹ := inv_nonneg.mpr (norm_nonneg c₀)
      exact ⟨ht, by linarith⟩
    · obtain ⟨ht, hg⟩ := htail j (Nat.le_of_not_lt hj)
      have h2 : 0 ≤ ∑ s ∈ Finset.range j₁, ‖ι_p (btilde.eval (ξ ^ (k ^ s)))‖⁻¹ :=
        Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
      exact ⟨ht, by linarith⟩
  let d_B : ℕ := Finset.univ.sup fun ij : Fin m × Fin m => (B ij.1 ij.2).natDegree
  let C_B : ℝ := 1 + ∑ ij : Fin m × Fin m, ∑ r ∈ Finset.range (d_B + 1), ‖ι_p ((B ij.1 ij.2).coeff r)‖
  have hCB_ge1 : 1 ≤ C_B := by
    have hnn : 0 ≤ ∑ ij : Fin m × Fin m, ∑ r ∈ Finset.range (d_B + 1), ‖ι_p ((B ij.1 ij.2).coeff r)‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hB_coeff_le : ∀ (a c : Fin m) (r : ℕ), ‖((B a c).map ι_p).coeff r‖ ≤ C_B := by
    intro a c r
    rw [Polynomial.coeff_map]
    by_cases hr : r < d_B + 1
    · have h1 : ‖ι_p ((B a c).coeff r)‖ ≤
          ∑ s ∈ Finset.range (d_B + 1), ‖ι_p ((B a c).coeff s)‖ :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hr)
      have h2 : ∑ s ∈ Finset.range (d_B + 1), ‖ι_p ((B a c).coeff s)‖ ≤
          ∑ ij : Fin m × Fin m, ∑ s ∈ Finset.range (d_B + 1), ‖ι_p ((B ij.1 ij.2).coeff s)‖ :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ (a, c))
      linarith
    · have hdeg_le : (B a c).natDegree ≤ d_B :=
        Finset.le_sup (f := fun ij : Fin m × Fin m => (B ij.1 ij.2).natDegree) (Finset.mem_univ (a, c))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, norm_zero]
      linarith
  -- Step 6: One-step matrix A_step j bound
  let C_A : ℝ := (C_bt * C_B) * (‖ι_p ξ‖⁻¹) ^ v
  have hξ_inv_ge1 : 1 ≤ ‖ι_p ξ‖⁻¹ := one_le_inv₀ hξ0 |>.mpr hξ1.le
  have hCA_ge1 : 1 ≤ C_A :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hCbt_ge1 hCB_ge1)
      (one_le_pow₀ hξ_inv_ge1)
  let A_step : ℕ → Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p]) := fun j =>
    (polyShiftSeries ι_p ξ (b.comp (Polynomial.X ^ (k ^ j))))⁻¹ •
      B.map (fun q => polyShiftSeries ι_p ξ (q.comp (Polynomial.X ^ (k ^ j))))
  have hA_step : ∀ (j : ℕ) (a c : Fin m),
      InTateAlgebra ρ (A_step j a c) ∧ gaussNorm ρ (A_step j a c) ≤ C_A ^ (k ^ j) := by
    intro j a c
    have hfac_j : b.comp (Polynomial.X ^ (k ^ j)) =
        Polynomial.X ^ (v * k ^ j) * btilde.comp (Polynomial.X ^ (k ^ j)) := by
      rw [hb_fac, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul,
        mul_comm (k ^ j) v]
    have hX_inv_prop := tate_inv_xi_plus_u_pow hρ_pos hρ_lt_ξ (v * k ^ j)
    have hX_eq : polyShiftSeries ι_p ξ (Polynomial.X ^ (v * k ^ j)) =
        (((Polynomial.C (ι_p ξ) + Polynomial.X) ^ (v * k ^ j) : Polynomial ℂ_[p]) :
          PowerSeries ℂ_[p]) := by
      rw [polyShiftSeries_apply, polyShiftHom_apply, Polynomial.pow_comp, Polynomial.X_comp,
        Polynomial.map_pow, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X]
    have hX_tate : InTateAlgebra ρ ((polyShiftSeries ι_p ξ (Polynomial.X ^ (v * k ^ j)))⁻¹) := by
      rw [hX_eq]; exact hX_inv_prop.2.2.1
    have hX_gn : gaussNorm ρ ((polyShiftSeries ι_p ξ (Polynomial.X ^ (v * k ^ j)))⁻¹) ≤
        (‖ι_p ξ‖⁻¹) ^ (v * k ^ j) := by
      rw [hX_eq]
      have h := hX_inv_prop.2.2.2
      rwa [zpow_neg, zpow_natCast, ← inv_pow] at h
    obtain ⟨hbt_tate, hbt_gn⟩ := hbtilde_inv j
    have hb_inv_eq : (polyShiftSeries ι_p ξ (b.comp (Polynomial.X ^ (k ^ j))))⁻¹ =
        (polyShiftSeries ι_p ξ (btilde.comp (Polynomial.X ^ (k ^ j))))⁻¹ *
        (polyShiftSeries ι_p ξ (Polynomial.X ^ (v * k ^ j)))⁻¹ := by
      rw [hfac_j, map_mul, PowerSeries.mul_inv_rev]
    have hb_tate : InTateAlgebra ρ ((polyShiftSeries ι_p ξ (b.comp (Polynomial.X ^ (k ^ j))))⁻¹) := by
      rw [hb_inv_eq]; exact inTateAlgebra_mul hρ_pos hbt_tate hX_tate
    have hb_gn : gaussNorm ρ ((polyShiftSeries ι_p ξ (b.comp (Polynomial.X ^ (k ^ j))))⁻¹) ≤
        C_bt * (‖ι_p ξ‖⁻¹) ^ (v * k ^ j) := by
      rw [hb_inv_eq]
      exact le_trans
        (gauss_norm_mul_le hρ_pos (hbt_tate.isBoundedAtRadius hρ_pos) (hX_tate.isBoundedAtRadius hρ_pos))
        (mul_le_mul hbt_gn hX_gn (gauss_norm_nonneg ρ _) (by linarith))
    have hB_tate : InTateAlgebra ρ (polyShiftSeries ι_p ξ ((B a c).comp (Polynomial.X ^ (k ^ j)))) := by
      rw [polyShiftSeries_comp_X_pow]; exact inTateAlgebra_poly ρ _
    have hB_gn : gaussNorm ρ (polyShiftSeries ι_p ξ ((B a c).comp (Polynomial.X ^ (k ^ j)))) ≤ C_B := by
      rw [polyShiftSeries_comp_X_pow]
      exact gaussNorm_poly_comp_xi_plus_u_pow_le hρ_pos hρ_lt_ξ hξ1.le (by linarith)
        ((B a c).map ι_p) (hB_coeff_le a c) (k ^ j)
    simp only [A_step, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    refine ⟨inTateAlgebra_mul hρ_pos hb_tate hB_tate, ?_⟩
    have hmul_le := le_trans
      (gauss_norm_mul_le hρ_pos (hb_tate.isBoundedAtRadius hρ_pos) (hB_tate.isBoundedAtRadius hρ_pos))
      (mul_le_mul hb_gn hB_gn (gauss_norm_nonneg ρ _) (mul_nonneg (by linarith) (pow_nonneg (by linarith) _)))
    have hkj1 : 1 ≤ k ^ j := Nat.one_le_pow j k (by omega)
    have hCbtB_ge1 : 1 ≤ C_bt * C_B := one_le_mul_of_one_le_of_one_le hCbt_ge1 hCB_ge1
    calc
      gaussNorm ρ ((polyShiftSeries ι_p ξ (b.comp (Polynomial.X ^ (k ^ j))))⁻¹ *
          polyShiftSeries ι_p ξ ((B a c).comp (Polynomial.X ^ (k ^ j))))
          ≤ C_bt * (‖ι_p ξ‖⁻¹) ^ (v * k ^ j) * C_B := hmul_le
      _ = (C_bt * C_B) * ((‖ι_p ξ‖⁻¹) ^ v) ^ (k ^ j) := by rw [pow_mul]; ring
      _ ≤ (C_bt * C_B) ^ (k ^ j) * ((‖ι_p ξ‖⁻¹) ^ v) ^ (k ^ j) := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (pow_nonneg (by linarith) v) _)
            calc
              C_bt * C_B = (C_bt * C_B) ^ 1 := (pow_one _).symm
              _ ≤ (C_bt * C_B) ^ (k ^ j) := pow_le_pow_right₀ hCbtB_ge1 hkj1
      _ = C_A ^ (k ^ j) := by rw [← mul_pow]
  -- Step 7: Induction on j for Θ₀ * A_an j
  have hΘ₀_tate_ρ : ∀ a c : Fin m, InTateAlgebra ρ (Θ₀ a c) :=
    fun a c => hΘ_all ρ hρ_pos hρ_lt_Θ (a, c) (Finset.mem_univ (a, c))
  let C_0 : ℝ := 1 + ∑ ij : Fin m × Fin m, gaussNorm ρ (Θ₀ ij.1 ij.2)
  have hC0_ge1 : 1 ≤ C_0 := by
    have hnn : 0 ≤ ∑ ij : Fin m × Fin m, gaussNorm ρ (Θ₀ ij.1 ij.2) :=
      Finset.sum_nonneg fun _ _ => gauss_norm_nonneg ρ _
    linarith
  have hΘ₀_gn : ∀ a c : Fin m, gaussNorm ρ (Θ₀ a c) ≤ C_0 := by
    intro a c
    have hle : gaussNorm ρ (Θ₀ a c) ≤ ∑ ij : Fin m × Fin m, gaussNorm ρ (Θ₀ ij.1 ij.2) :=
      Finset.single_le_sum (fun _ _ => gauss_norm_nonneg ρ _) (Finset.mem_univ (a, c))
    linarith
  have hind : ∀ j : ℕ,
      (∀ a c : Fin m, InTateAlgebra ρ ((Θ₀ * iteratedAnalyticMatrix k ι_p b B ξ j) a c)) ∧
      (∀ a c : Fin m, gaussNorm ρ ((Θ₀ * iteratedAnalyticMatrix k ι_p b B ξ j) a c) ≤
        C_0 * C_A ^ (∑ t ∈ Finset.range j, k ^ t)) := by
    intro j
    induction j with
    | zero =>
      simp only [iteratedAnalyticMatrix_zero, Finset.range_zero, Finset.sum_empty,
        pow_zero, mul_one]
      exact ⟨hΘ₀_tate_ρ, hΘ₀_gn⟩
    | succ j ih =>
      rw [iteratedAnalyticMatrix_succ, ← Matrix.mul_assoc]
      have hmul := matrix_mul_tate_gaussNorm hρ_pos
        (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
        (pow_nonneg (by linarith) _)
        (Θ₀ * iteratedAnalyticMatrix k ι_p b B ξ j) (A_step j)
        ih.1 (fun a c => (hA_step j a c).1) ih.2 (fun a c => (hA_step j a c).2)
      refine ⟨hmul.1, fun a c => ?_⟩
      refine le_trans (hmul.2 a c) ?_
      rw [Finset.sum_range_succ, pow_add, mul_assoc]
  -- Combine into C₁ := C_0 * C_A
  let C₁ : ℝ := C_0 * C_A
  have hC1_ge1 : 1 ≤ C₁ := one_le_mul_of_one_le_of_one_le hC0_ge1 hCA_ge1
  have hsum_pow_le : ∀ j : ℕ, ∑ t ∈ Finset.range j, k ^ t ≤ k ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have h2 : 2 * k ^ j ≤ k ^ j * k := by
        rw [mul_comm (k ^ j) k]
        exact Nat.mul_le_mul_right (k ^ j) hk
      omega
  refine ⟨ρ, C₁, hρ_pos, hρ_lt_ξ, hC1_ge1, fun j a c => ⟨(hind j).1 a c, ?_⟩⟩
  refine le_trans ((hind j).2 a c) ?_
  have hkj1 : 1 ≤ k ^ j := Nat.one_le_pow j k (by omega)
  calc
    C_0 * C_A ^ (∑ t ∈ Finset.range j, k ^ t)
        ≤ C_0 ^ (k ^ j) * C_A ^ (k ^ j) := by
          refine mul_le_mul ?_ (pow_le_pow_right₀ hCA_ge1 (hsum_pow_le j))
            (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
          calc
            C_0 = C_0 ^ 1 := (pow_one C_0).symm
            _ ≤ C_0 ^ (k ^ j) := pow_le_pow_right₀ hC0_ge1 hkj1
    _ = C₁ ^ (k ^ j) := by rw [← mul_pow]

/-- Adjoining any finite set of algebraic numbers to `ℚ` inside `Qbar` yields a finite-dimensional
number field `K₀ : IntermediateField ℚ Qbar`. -/
lemma finiteDimensional_adjoin_finset (S : Finset Qbar) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set Qbar)) := by
  have hEq : IntermediateField.adjoin ℚ (S : Set Qbar) =
      ⨆ x : S, IntermediateField.adjoin ℚ ({x.1} : Set Qbar) := by
    rw [← IntermediateField.adjoin_iUnion]
    congr 1
    ext y
    simp
  have hfin_each : ∀ x : S,
      FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({x.1} : Set Qbar)) :=
    fun x => IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x.1)
  rw [hEq]
  exact IntermediateField.finiteDimensional_iSup_of_finite

/-- Lift a polynomial over `Qbar` whose coefficients all lie in `K₀` to a polynomial over `K₀`. -/
noncomputable def liftPolyToK₀ (K₀ : IntermediateField ℚ Qbar) (q : Polynomial Qbar)
    (hq : ∀ r, q.coeff r ∈ K₀) : Polynomial K₀ :=
  ∑ r ∈ Finset.range (q.natDegree + 1), Polynomial.monomial r ⟨q.coeff r, hq r⟩

lemma map_liftPolyToK₀ (K₀ : IntermediateField ℚ Qbar) (q : Polynomial Qbar)
    (hq : ∀ r, q.coeff r ∈ K₀) :
    (liftPolyToK₀ K₀ q hq).map (algebraMap K₀ Qbar) = q := by
  ext n
  dsimp only [liftPolyToK₀]
  rw [Polynomial.coeff_map, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hn : n < q.natDegree + 1
  · rw [Finset.sum_eq_single n]
    · simp
    · intro r _ hrn; simp [hrn]
    · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have h2 : (∑ x ∈ Finset.range (q.natDegree + 1),
        (Finsupp.single x (⟨q.coeff x, hq x⟩ : K₀)) n) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrlt : r < q.natDegree + 1 := Finset.mem_range.mp hr
      exact Finsupp.single_eq_of_ne (by omega : n ≠ r)
    rw [h2, map_zero]

/-- `iteratedMahlerMatrix` commutes with `algebraMap K₀ Qbar`. -/
lemma algebraMap_iteratedMahlerMatrix {k m : ℕ} (K₀ : IntermediateField ℚ Qbar)
    (b_K : Polynomial K₀) (B_K : Matrix (Fin m) (Fin m) (Polynomial K₀)) (α_K : K₀)
    (n : ℕ) (a c : Fin m) :
    algebraMap K₀ Qbar (iteratedMahlerMatrix k b_K B_K α_K n a c) =
      iteratedMahlerMatrix k (b_K.map (algebraMap K₀ Qbar))
        (B_K.map (Polynomial.map (algebraMap K₀ Qbar))) (algebraMap K₀ Qbar α_K) n a c := by
  have hsc : algebraMap K₀ Qbar (iteratedScalar k b_K α_K n) =
      iteratedScalar k (b_K.map (algebraMap K₀ Qbar)) (algebraMap K₀ Qbar α_K) n := by
    unfold iteratedScalar
    rw [map_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [Polynomial.eval_map, ← map_pow, Polynomial.eval₂_at_apply]
  have hB : ∀ j : ℕ, (iteratedPolyMatrix k B_K α_K j).map (algebraMap K₀ Qbar) =
      iteratedPolyMatrix k (B_K.map (Polynomial.map (algebraMap K₀ Qbar)))
        (algebraMap K₀ Qbar α_K) j := by
    intro j
    induction j with
    | zero =>
      ext i l
      simp [iteratedPolyMatrix, Matrix.one_apply]
    | succ j ih =>
      simp only [iteratedPolyMatrix]
      rw [Matrix.map_mul, ih]
      congr 1
      ext i l
      simp only [Matrix.map_apply]
      rw [Polynomial.eval_map, ← map_pow, Polynomial.eval₂_at_apply]
  simp only [iteratedMahlerMatrix, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀, hsc]
  congr 1
  have hent := congrArg (fun M : Matrix (Fin m) (Fin m) Qbar => M a c) (hB n)
  simpa [Matrix.map_apply] using hent

/-- Construction of the single finite number field `K₀` containing `α, η₀, τ, M`, all coefficients
of `b, B`, and ALL coefficients of `f i` (via Lemma 2.1 `mahler_coeff_mem_subfield`). -/
lemma exists_coeff_number_field {k m : ℕ} (hk : 2 ≤ k)
    (b : Polynomial Qbar) (hb : b ≠ 0)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar))
    (f : Fin m → PowerSeries Qbar) (α η₀ : Qbar) (τ : Fin m → Qbar)
    (M : Matrix (Fin m) (Fin m) Qbar)
    (hsys : ∀ i, (b : PowerSeries Qbar) * f i =
      ∑ j : Fin m, (B i j : PowerSeries Qbar) *
        PowerSeries.expand k (by omega) (f j)) :
    ∃ K₀ : IntermediateField ℚ Qbar,
      FiniteDimensional ℚ K₀ ∧
      α ∈ K₀ ∧
      η₀ ∈ K₀ ∧
      (∀ i : Fin m, τ i ∈ K₀) ∧
      (∀ i j : Fin m, M i j ∈ K₀) ∧
      (∀ r : ℕ, b.coeff r ∈ K₀) ∧
      (∀ (i j : Fin m) (r : ℕ), (B i j).coeff r ∈ K₀) ∧
      (∀ (s : ℕ) (i : Fin m), PowerSeries.coeff s (f i) ∈ K₀) := by
  classical
  obtain ⟨v, btilde, hb_fac, hbtilde0, hbtilde_coeff⟩ := poly_factor_X_pow b hb
  let d_B : ℕ := Finset.univ.sup fun ij : Fin m × Fin m => (B ij.1 ij.2).natDegree
  let S : Finset Qbar :=
    {α, η₀} ∪
    (Finset.univ.image τ) ∪
    ((Finset.univ : Finset (Fin m × Fin m)).image fun ij => M ij.1 ij.2) ∪
    ((Finset.range (b.natDegree + 1)).image fun r => b.coeff r) ∪
    (((Finset.univ : Finset (Fin m × Fin m)).biUnion fun ij =>
      (Finset.range (d_B + 1)).image fun r => (B ij.1 ij.2).coeff r)) ∪
    (((Finset.range (v / (k - 1) + 1)).biUnion fun s =>
      Finset.univ.image fun i : Fin m => PowerSeries.coeff s (f i)))
  let K₀ : IntermediateField ℚ Qbar := IntermediateField.adjoin ℚ (S : Set Qbar)
  have hS_sub : ∀ x ∈ S, x ∈ K₀ := fun x hx => IntermediateField.subset_adjoin ℚ (S : Set Qbar) hx
  have hα : α ∈ K₀ := hS_sub α (by simp [S])
  have hη₀ : η₀ ∈ K₀ := hS_sub η₀ (by simp [S])
  have hτ : ∀ i : Fin m, τ i ∈ K₀ := fun i => hS_sub (τ i) (by simp [S])
  have hM : ∀ i j : Fin m, M i j ∈ K₀ := fun i j =>
    hS_sub (M i j) (by
      simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      left; left; left; right; exact ⟨(i, j), rfl⟩)
  have hb_mem : ∀ r : ℕ, b.coeff r ∈ K₀ := by
    intro r
    by_cases hr : r < b.natDegree + 1
    · exact hS_sub (b.coeff r) (by
        simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_range]
        left; left; right; exact ⟨r, hr, rfl⟩)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact K₀.zero_mem
  have hB_mem : ∀ (i j : Fin m) (r : ℕ), (B i j).coeff r ∈ K₀ := by
    intro i j r
    by_cases hr : r < d_B + 1
    · exact hS_sub ((B i j).coeff r) (by
        simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_range]
        left; right; exact ⟨(i, j), r, hr, rfl⟩)
    · have hdeg : (B i j).natDegree ≤ d_B :=
        Finset.le_sup (f := fun ij : Fin m × Fin m => (B ij.1 ij.2).natDegree) (Finset.mem_univ (i, j))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      exact K₀.zero_mem
  have hf_base : ∀ s ≤ v / (k - 1), ∀ i : Fin m, PowerSeries.coeff s (f i) ∈ K₀ := by
    intro s hs i
    exact hS_sub (PowerSeries.coeff s (f i)) (by
      simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        Finset.mem_univ, true_and]
      right; exact ⟨s, Nat.lt_succ_of_le hs, i, rfl⟩)
  have hf_all : ∀ (s : ℕ) (i : Fin m), PowerSeries.coeff s (f i) ∈ K₀ := by
    have h := mahler_coeff_mem_subfield K₀.toSubfield hk btilde
      (fun r => by rw [hbtilde_coeff r]; exact hb_mem (r + v))
      hbtilde0 B hB_mem f
      (fun i => by
        have hi := hsys i
        rw [hb_fac] at hi
        rw [hi]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        ext n
        rw [PowerSeries.coeff_expand, PowerSeries.coeff_mk])
      hf_base
    exact h
  exact ⟨K₀, finiteDimensional_adjoin_finset S, hα, hη₀, hτ, hM, hb_mem, hB_mem, hf_all⟩

end PartsOneAndTwo

/-! ## Section 3: Part 3 — Eventual Linearity and Step (AF) Auxiliary Function over `K₀` -/

section StepAF

/-- Identification of `boundedDegQuotientDim` with `finrank` of the image of `boundedDegSubspace`
in the quotient ring `MvPolynomial (σ ⊕ Unit) F ⧸ I`. -/
lemma boundedDegQuotientDim_eq_finrank_map {F : Type*} [Field F] {σ : Type*}
    (I : Ideal (MvPolynomial (σ ⊕ Unit) F)) (δ₁ δ₂ : ℕ) :
    boundedDegQuotientDim F I δ₁ δ₂ =
      Module.finrank F ↥((boundedDegSubspace F σ δ₁ δ₂).map (Ideal.Quotient.mkₐ F I).toLinearMap) := by
  let E := boundedDegSubspace F σ δ₁ δ₂
  let π : MvPolynomial (σ ⊕ Unit) F →ₗ[F] (MvPolynomial (σ ⊕ Unit) F ⧸ I) :=
    (Ideal.Quotient.mkₐ F I).toLinearMap
  let f : E →ₗ[F] (MvPolynomial (σ ⊕ Unit) F ⧸ I) := π.comp E.subtype
  have hrange : LinearMap.range f = E.map π := by
    ext x
    simp [f, Submodule.mem_map, LinearMap.mem_range]
  have hker : LinearMap.ker f = (I.restrictScalars F).comap E.subtype := by
    ext x
    change Ideal.Quotient.mk I x.1 = 0 ↔ x.1 ∈ I
    exact Ideal.Quotient.eq_zero_iff_mem
  unfold boundedDegQuotientDim
  change Module.finrank F (E ⧸ ((I.restrictScalars F).comap E.subtype)) = Module.finrank F ↥(E.map π)
  rw [← hker, f.quotKerEquivRange.finrank_eq, hrange]

/-- Monotonicity of `boundedDegQuotientDim` in the first degree parameter `δ₁`. -/
lemma boundedDegQuotientDim_mono_left {F : Type*} [Field F] {σ : Type*} [Fintype σ]
    (I : Ideal (MvPolynomial (σ ⊕ Unit) F)) {δ₁ δ₁' δ₂ : ℕ} (h : δ₁ ≤ δ₁') :
    boundedDegQuotientDim F I δ₁ δ₂ ≤ boundedDegQuotientDim F I δ₁' δ₂ := by
  rw [boundedDegQuotientDim_eq_finrank_map, boundedDegQuotientDim_eq_finrank_map]
  let π := (Ideal.Quotient.mkₐ F I).toLinearMap
  have hsub : boundedDegSubspace F σ δ₁ δ₂ ≤ boundedDegSubspace F σ δ₁' δ₂ :=
    fun P hP => ⟨fun s => le_trans (hP.1 s) h, hP.2⟩
  have hmap : (boundedDegSubspace F σ δ₁ δ₂).map π ≤ (boundedDegSubspace F σ δ₁' δ₂).map π :=
    Submodule.map_mono hsub
  have hfin : FiniteDimensional F ↥((boundedDegSubspace F σ δ₁' δ₂).map π) := by
    let E' := boundedDegSubspace F σ δ₁' δ₂
    have hrange : LinearMap.range (π.comp E'.subtype) = E'.map π := by
      ext x; simp [Submodule.mem_map, LinearMap.mem_range]
    rw [← hrange]
    exact Module.Finite.of_surjective (π.comp E'.subtype).rangeRestrict
      (fun y => by rcases y.2 with ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩)
  exact LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hmap)

private lemma degreeOf_monomial_le' {R ι : Type*} [CommSemiring R]
    (e : ι →₀ ℕ) (c : R) (w : ι) :
    (MvPolynomial.monomial e c).degreeOf w ≤ e w := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro d hd
  have hde : d = e := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd)
  rw [hde]

private lemma degreeOf_X_le_one' {R ι : Type*} [CommSemiring R] (v w : ι) :
    (MvPolynomial.X v : MvPolynomial ι R).degreeOf w ≤ 1 := by
  classical
  rw [MvPolynomial.X]
  refine le_trans (degreeOf_monomial_le' (Finsupp.single v 1) (1 : R) w) ?_
  rw [Finsupp.single_apply]
  split_ifs <;> omega

/-- **Eventual Linearity of `d(δ₁, δ₂)` for the Relation Ideal** (application of Lemma 2.3):
For fixed `δ₁ : ℕ`, `boundedDegQuotientDim Qbar (polyRelationIdeal k b B α) δ₁ δ₂` is eventually
an affine linear function `c₁ * δ₂ + b₁` with positive integer slope `c₁ ≥ 1`. -/
lemma boundedDegQuotientDim_eventual_linear {p k m : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    (ι_p : Qbar →+* ℂ_[p])
    (b : Polynomial Qbar) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar)
    (hα0 : 0 < ‖ι_p α‖) (hα1 : ‖ι_p α‖ < 1)
    (hreg : ∀ n : ℕ, b.eval (α ^ (k ^ n)) ≠ 0 ∧ B.det.eval (α ^ (k ^ n)) ≠ 0)
    (δ₁ : ℕ) :
    ∃ (c₁ : ℕ) (b₁ : ℤ) (N₁ : ℕ), 1 ≤ c₁ ∧
      ∀ δ₂ ≥ N₁,
        (boundedDegQuotientDim Qbar (polyRelationIdeal k b B α) δ₁ δ₂ : ℤ) =
          (c₁ : ℤ) * (δ₂ : ℤ) + b₁ := by
  classical
  let I := polyRelationIdeal k b B α
  let Q := MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar ⧸ I
  let π : MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar →ₗ[Qbar] Q :=
    (Ideal.Quotient.mkₐ Qbar I).toLinearMap
  let z_q : Q := Ideal.Quotient.mk I (MvPolynomial.X (Sum.inr ()))
  let μ : Q →ₗ[Qbar] Q := LinearMap.mulLeft Qbar z_q
  let V : ℕ → Submodule Qbar Q := fun δ₂ => (boundedDegSubspace Qbar (Fin m × Fin m) δ₁ δ₂).map π
  have hfin : ∀ δ₂ : ℕ, FiniteDimensional Qbar (V δ₂) := by
    intro δ₂
    let E := boundedDegSubspace Qbar (Fin m × Fin m) δ₁ δ₂
    have hrange : LinearMap.range (π.comp E.subtype) = V δ₂ := by
      dsimp only [V, E]
      ext x
      simp [Submodule.mem_map, LinearMap.mem_range]
    rw [← hrange]
    exact Module.Finite.of_surjective (π.comp E.subtype).rangeRestrict
      (fun y => by rcases y.2 with ⟨x, hx⟩; exact ⟨x, Subtype.ext hx⟩)
  have hstep : ∀ δ₂ : ℕ, V (δ₂ + 1) = V δ₂ ⊔ (V δ₂).map μ := by
    intro δ₂
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · -- V (δ₂ + 1) ≤ V δ₂ ⊔ (V δ₂).map μ
      rintro y ⟨P, hP, rfl⟩
      let P₀ : MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar :=
        ∑ e ∈ P.support.filter (fun e => e (Sum.inr ()) = 0), MvPolynomial.monomial e (P.coeff e)
      let P₁ : MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar :=
        ∑ e ∈ P.support.filter (fun e => e (Sum.inr ()) ≠ 0),
          MvPolynomial.monomial (e - Finsupp.single (Sum.inr ()) 1) (P.coeff e)
      have hP_eq : P = P₀ + MvPolynomial.X (Sum.inr ()) * P₁ := by
        conv_lhs => rw [P.as_sum]
        rw [← Finset.sum_filter_add_sum_filter_not P.support (fun e => e (Sum.inr ()) = 0)]
        congr 1
        dsimp only [P₁]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        have hne : e (Sum.inr ()) ≠ 0 := (Finset.mem_filter.mp he).2
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        refine congrArg (fun d => MvPolynomial.monomial d (P.coeff e)) (Finsupp.ext fun w => ?_)
        cases w with
        | inl ij => simp
        | inr u =>
          rcases u with ⟨⟩
          rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          exact (Nat.add_sub_of_le (Nat.one_le_iff_ne_zero.mpr hne)).symm
      have hP₀_mem : P₀ ∈ boundedDegSubspace Qbar (Fin m × Fin m) δ₁ δ₂ := by
        refine Submodule.sum_mem _ fun e he => ?_
        have he_supp : e ∈ P.support := (Finset.mem_filter.mp he).1
        have he_z : e (Sum.inr ()) = 0 := (Finset.mem_filter.mp he).2
        refine ⟨fun s => le_trans (degreeOf_monomial_le' _ _ _)
            ((MvPolynomial.degreeOf_le_iff.mp (hP.1 s)) e he_supp),
          le_trans (degreeOf_monomial_le' _ _ _) (by omega)⟩
      have hP₁_mem : P₁ ∈ boundedDegSubspace Qbar (Fin m × Fin m) δ₁ δ₂ := by
        refine Submodule.sum_mem _ fun e he => ?_
        have he_supp : e ∈ P.support := (Finset.mem_filter.mp he).1
        have he_z : e (Sum.inr ()) ≤ δ₂ + 1 := (MvPolynomial.degreeOf_le_iff.mp hP.2) e he_supp
        refine ⟨fun s => le_trans (degreeOf_monomial_le' _ _ _) ?_,
          le_trans (degreeOf_monomial_le' _ _ _) ?_⟩
        · simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
            tsub_zero]
          exact (MvPolynomial.degreeOf_le_iff.mp (hP.1 s)) e he_supp
        · simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
          omega
      have hπ_eq : π P = π P₀ + μ (π P₁) := by
        rw [hP_eq, map_add]
        change Ideal.Quotient.mk I P₀ + Ideal.Quotient.mk I (MvPolynomial.X (Sum.inr ()) * P₁) =
          Ideal.Quotient.mk I P₀ + z_q * Ideal.Quotient.mk I P₁
        rw [map_mul]
      rw [hπ_eq]
      exact Submodule.add_mem_sup (Submodule.mem_map_of_mem hP₀_mem)
        (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hP₁_mem))
    · -- V δ₂ ≤ V (δ₂ + 1)
      exact Submodule.map_mono fun P hP => ⟨hP.1, le_trans hP.2 (Nat.le_succ δ₂)⟩
    · -- (V δ₂).map μ ≤ V (δ₂ + 1)
      rintro y ⟨x, ⟨P, hP, rfl⟩, rfl⟩
      refine ⟨MvPolynomial.X (Sum.inr ()) * P, ?_, ?_⟩
      · refine ⟨fun s => ?_, ?_⟩
        · refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
          rw [MvPolynomial.degreeOf_X_of_ne (by simp), zero_add]
          exact hP.1 s
        · refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
          have h1 := degreeOf_X_le_one' (R := Qbar) (Sum.inr ()) (Sum.inr () : (Fin m × Fin m) ⊕ Unit)
          have h2 := hP.2
          omega
      · change Ideal.Quotient.mk I (MvPolynomial.X (Sum.inr ()) * P) = z_q * Ideal.Quotient.mk I P
        rw [map_mul]
  let ι : Polynomial Qbar →ₗ[Qbar] Q :=
    π.comp (Polynomial.aeval (MvPolynomial.X (Sum.inr ()) :
      MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar)).toLinearMap
  have hι_inj : Function.Injective ι := by
    intro q₁ q₂ hq
    apply sub_eq_zero.mp
    by_contra hne
    have h0 : ι (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_self]
    have hmem : polyToMvZ (m := m) (q₁ - q₂) ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.mp h0
    exact (polyRelationIdeal_radical hk ι_p b B α hα0 hα1 hreg).2.2.1 (q₁ - q₂) hne hmem
  have hrange : Set.range ι ⊆ (↑(⨆ n, V n) : Set Q) := by
    rintro y ⟨q, rfl⟩
    have hq_mem : polyToMvZ (m := m) q ∈ boundedDegSubspace Qbar (Fin m × Fin m) δ₁ q.natDegree := by
      have hq_sum : polyToMvZ (m := m) q =
          ∑ r ∈ Finset.range (q.natDegree + 1),
            polyToMvZ (m := m) (Polynomial.C (q.coeff r) * Polynomial.X ^ r) := by
        conv_lhs => rw [q.as_sum_range_C_mul_X_pow]
        exact map_sum _ _ _
      rw [hq_sum]
      refine Submodule.sum_mem _ fun r hr => ?_
      have hr_le : r ≤ q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hterm : polyToMvZ (m := m) (Polynomial.C (q.coeff r) * Polynomial.X ^ r) =
          MvPolynomial.monomial (Finsupp.single (Sum.inr ()) r) (q.coeff r) := by
        simp only [polyToMvZ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow,
          Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
          MvPolynomial.smul_eq_C_mul, mul_one, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.C_mul_monomial, mul_one]
      rw [hterm]
      refine ⟨fun s => le_trans (degreeOf_monomial_le' _ _ _) (by simp),
        le_trans (degreeOf_monomial_le' _ _ _) (by simpa using hr_le)⟩
    have hy : ι q ∈ V q.natDegree := ⟨polyToMvZ (m := m) q, hq_mem, rfl⟩
    exact Submodule.mem_iSup_of_mem q.natDegree hy
  obtain ⟨c₁, b₁, N₁, hc₁, hlin⟩ :=
    eventual_linearity_of_poly_embed μ V hfin hstep ι hι_inj hrange
  refine ⟨c₁, b₁, N₁, hc₁, fun δ₂ hδ₂ => ?_⟩
  rw [boundedDegQuotientDim_eq_finrank_map]
  exact hlin δ₂ hδ₂

/-! ### Formal Power Series in `z` over `K₀[Y]`, Truncation, and Coefficient Slices -/

/-- Left multiplication `Y ↦ M * Y` on `MvPolynomial (Fin m × Fin m) R`. -/
noncomputable def leftMulY {R : Type*} [CommSemiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) :
    MvPolynomial (Fin m × Fin m) R →ₐ[R] MvPolynomial (Fin m × Fin m) R :=
  MvPolynomial.aeval fun ij => ∑ t : Fin m, MvPolynomial.C (M ij.1 t) * MvPolynomial.X (t, ij.2)

/-- Canonical `K₀`-algebra embedding `K₀[Y, z] →ₐ[K₀] (K₀[Y])⟦z⟧`. -/
noncomputable def mvToPS {K₀ : Type*} [CommRing K₀] {m : ℕ} :
    MvPolynomial ((Fin m × Fin m) ⊕ Unit) K₀ →ₐ[K₀]
      PowerSeries (MvPolynomial (Fin m × Fin m) K₀) :=
  MvPolynomial.aeval
    (Sum.elim (fun ij => PowerSeries.C (MvPolynomial.X ij)) (fun _ => PowerSeries.X))

private lemma algebraMap_ps_mv {K₀ : Type*} [CommRing K₀] {m : ℕ} (c : K₀) :
    algebraMap K₀ (PowerSeries (MvPolynomial (Fin m × Fin m) K₀)) c =
      PowerSeries.C (MvPolynomial.C c) := by
  rw [IsScalarTower.algebraMap_apply K₀ (MvPolynomial (Fin m × Fin m) K₀)
    (PowerSeries (MvPolynomial (Fin m × Fin m) K₀)) c]
  rfl

/-- Order-`T` truncation in `z`, viewed as a `K₀`-linear map `(K₀[Y])⟦z⟧ →ₗ[K₀] K₀[Y, z]`. -/
noncomputable def truncPS {K₀ : Type*} [CommRing K₀] {m : ℕ} (T : ℕ) :
    PowerSeries (MvPolynomial (Fin m × Fin m) K₀) →ₗ[K₀]
      MvPolynomial ((Fin m × Fin m) ⊕ Unit) K₀ where
  toFun E := ∑ s ∈ Finset.range T,
    MvPolynomial.rename Sum.inl (PowerSeries.coeff s E) * MvPolynomial.X (Sum.inr ()) ^ s
  map_add' E₁ E₂ := by
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  map_smul' c E := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hcoeff : PowerSeries.coeff s (c • E) = c • PowerSeries.coeff s E := by
      rw [Algebra.smul_def, algebraMap_ps_mv, PowerSeries.coeff_C_mul, Algebra.smul_def]
      rfl
    rw [hcoeff, map_smul, smul_mul_assoc]

lemma leftMulSubst_rename_inl {K₀ : Type*} [CommRing K₀] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K₀) (q : MvPolynomial (Fin m × Fin m) K₀) :
    leftMulSubst M (MvPolynomial.rename Sum.inl q) = MvPolynomial.rename Sum.inl (leftMulY M q) := by
  have h : (leftMulSubst M).comp (MvPolynomial.rename Sum.inl) =
      (MvPolynomial.rename Sum.inl).comp (leftMulY M) := by
    apply MvPolynomial.algHom_ext
    intro ij
    simp [leftMulSubst, leftMulY, map_sum, map_mul]
  exact congrArg (fun f => f q) h

lemma leftMulSubst_truncPS {K₀ : Type*} [CommRing K₀] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K₀) (T : ℕ)
    (E : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)) :
    leftMulSubst M (truncPS T E) = truncPS T (E.map (leftMulY M).toRingHom) := by
  simp only [truncPS, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, map_pow,
    leftMulSubst_rename_inl, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [leftMulSubst]

lemma map_leftMulY_mvToPS {K₀ : Type*} [CommRing K₀] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K₀) (Q : MvPolynomial ((Fin m × Fin m) ⊕ Unit) K₀) :
    (mvToPS Q).map (leftMulY M).toRingHom = mvToPS (leftMulSubst M Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp only [mvToPS, leftMulSubst, MvPolynomial.aeval_C, algebraMap_ps_mv, PowerSeries.map_C]
    simp [leftMulY, algebraMap_ps_mv]
  | add p q ihp ihq =>
    rw [map_add, map_add, map_add, map_add, ihp, ihq]
  | mul_X p v ih =>
    rw [map_mul, map_mul, map_mul, map_mul, ih]
    congr 1
    cases v with
    | inl ij =>
      simp only [mvToPS, leftMulSubst, MvPolynomial.aeval_X, Sum.elim_inl, PowerSeries.map_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul, MvPolynomial.aeval_C]
      dsimp only [leftMulY]
      rw [MvPolynomial.aeval_X, map_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_mul, algebraMap_ps_mv]
    | inr u =>
      rcases u with ⟨⟩
      simp [mvToPS, leftMulSubst]

lemma mvToPS_rename_inl {K₀ : Type*} [CommRing K₀] {m : ℕ}
    (q : MvPolynomial (Fin m × Fin m) K₀) :
    mvToPS (MvPolynomial.rename Sum.inl q) = PowerSeries.C q := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.rename_C]
    simp only [mvToPS, MvPolynomial.aeval_C, algebraMap_ps_mv]
  | add p q ihp ihq =>
    rw [map_add, map_add, map_add, ihp, ihq]
  | mul_X p ij ih =>
    rw [map_mul, map_mul, map_mul, ih, MvPolynomial.rename_X]
    simp [mvToPS]

lemma coeff_mvToPS_truncPS {K₀ : Type*} [CommRing K₀] {m : ℕ} (T : ℕ)
    (E : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)) (s : ℕ) :
    PowerSeries.coeff s (mvToPS (truncPS T E)) =
      if s < T then PowerSeries.coeff s E else 0 := by
  simp only [truncPS, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, map_pow,
    mvToPS_rename_inl]
  have hX : mvToPS (K₀ := K₀) (m := m) (MvPolynomial.X (Sum.inr ())) = PowerSeries.X := by
    simp [mvToPS]
  simp_rw [hX, PowerSeries.coeff_C_mul_X_pow]
  by_cases hs : s < T
  · rw [ite_eq_left hs, Finset.sum_eq_single s]
    · simp
    · intro t _ hts; simp [Ne.symm hts]
    · intro hnot; exact absurd (Finset.mem_range.mpr hs) hnot
  · rw [ite_eq_right hs]
    refine Finset.sum_eq_zero fun t ht => ?_
    have ht_lt : t < T := Finset.mem_range.mp ht
    have hne : s ≠ t := by omega
    simp [hne]

private lemma mapDomain_inl_apply {m : ℕ} (v : (Fin m × Fin m) →₀ ℕ) (ij : Fin m × Fin m) :
    Finsupp.mapDomain (Sum.inl (β := Unit)) v (Sum.inl ij) = v ij := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  rw [Finset.sum_eq_single ij]
  · simp
  · intro b _ hne
    simp [hne]
  · intro hnot
    simp [Finsupp.notMem_support_iff.mp hnot]

/-- `truncPS T E` belongs to `boundedDegSubspace K₀ (Fin m × Fin m) D (T - 1)` when `1 ≤ T` and
all `z`-coefficients of `E` have degree `≤ D` in each `Y`-variable. -/
lemma truncPS_mem_boundedDegSubspace {K₀ : Type*} [CommRing K₀] {m : ℕ} {D T : ℕ}
    (hT : 1 ≤ T) (E : PowerSeries (MvPolynomial (Fin m × Fin m) K₀))
    (hdeg : ∀ (s : ℕ) (ij : Fin m × Fin m), (PowerSeries.coeff s E).degreeOf ij ≤ D) :
    truncPS T E ∈ boundedDegSubspace K₀ (Fin m × Fin m) D (T - 1) := by
  simp only [truncPS, LinearMap.coe_mk, AddHom.coe_mk]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hs_le : s ≤ T - 1 := by
    have := Finset.mem_range.mp hs
    omega
  refine ⟨fun ij => ?_, ?_⟩
  · refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
    have h1 : (MvPolynomial.rename (Sum.inl (β := Unit)) (PowerSeries.coeff s E)).degreeOf
        (Sum.inl ij) ≤ D := by
      classical
      rw [MvPolynomial.degreeOf_le_iff]
      intro e he
      have hmem := MvPolynomial.support_rename_of_injective (Sum.inl_injective (β := Unit))
        (p := PowerSeries.coeff s E)
      rw [hmem, Finset.mem_image] at he
      obtain ⟨e', he', rfl⟩ := he
      rw [mapDomain_inl_apply]
      exact (MvPolynomial.degreeOf_le_iff.mp (hdeg s ij)) e' he'
    have h2 : (MvPolynomial.X (Sum.inr ()) ^ s :
        MvPolynomial ((Fin m × Fin m) ⊕ Unit) K₀).degreeOf (Sum.inl ij) = 0 := by
      rw [MvPolynomial.X_pow_eq_monomial]
      exact Nat.eq_zero_of_le_zero (le_trans (degreeOf_monomial_le' _ _ _) (by simp))
    omega
  · refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
    have h1 : (MvPolynomial.rename (Sum.inl (β := Unit)) (PowerSeries.coeff s E)).degreeOf
        (Sum.inr ()) = 0 := by
      classical
      refine Nat.eq_zero_of_le_zero ?_
      rw [MvPolynomial.degreeOf_le_iff]
      intro e he
      have hmem := MvPolynomial.support_rename_of_injective (Sum.inl_injective (β := Unit))
        (p := PowerSeries.coeff s E)
      rw [hmem, Finset.mem_image] at he
      obtain ⟨e', _, rfl⟩ := he
      have hnot : (Sum.inr () : (Fin m × Fin m) ⊕ Unit) ∉ Set.range Sum.inl := by
        rintro ⟨_, h⟩; cases h
      simp [Finsupp.mapDomain_of_notMem_range _ _ hnot]
    have h2 : (MvPolynomial.X (Sum.inr ()) ^ s :
        MvPolynomial ((Fin m × Fin m) ⊕ Unit) K₀).degreeOf (Sum.inr ()) ≤ s := by
      rw [MvPolynomial.X_pow_eq_monomial]
      exact le_trans (degreeOf_monomial_le' _ _ _) (by simp)
    omega

private lemma mvToPS_monomial_split {K₀ : Type*} [CommRing K₀] {m : ℕ}
    (e : ((Fin m × Fin m) ⊕ Unit) →₀ ℕ) (c : K₀) :
    mvToPS (MvPolynomial.monomial e c) =
      PowerSeries.C (MvPolynomial.monomial (e.comapDomain Sum.inl Sum.inl_injective.injOn) c) *
        PowerSeries.X ^ (e (Sum.inr ())) := by
  let e_Y : (Fin m × Fin m) →₀ ℕ := e.comapDomain Sum.inl Sum.inl_injective.injOn
  have hsplit : MvPolynomial.monomial e c =
      MvPolynomial.rename Sum.inl (MvPolynomial.monomial e_Y c) *
        MvPolynomial.X (Sum.inr ()) ^ (e (Sum.inr ())) := by
    rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun d => MvPolynomial.monomial d c) (Finsupp.ext fun w => ?_)
    cases w with
    | inl ab =>
      rw [Finsupp.add_apply, mapDomain_inl_apply]
      simp only [e_Y, Finsupp.comapDomain_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
        add_zero]
    | inr u =>
      rcases u with ⟨⟩
      have hnot : (Sum.inr () : (Fin m × Fin m) ⊕ Unit) ∉ Set.range Sum.inl := by
        rintro ⟨_, h⟩; cases h
      simp only [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hnot,
        Finsupp.single_eq_same, zero_add]
  rw [hsplit, map_mul, map_pow, mvToPS_rename_inl]
  simp [mvToPS, e_Y]

/-- Coefficient degree bound for `mvToPS P`. -/
lemma coeff_mvToPS_degreeOf_le {K₀ : Type*} [CommRing K₀] {m : ℕ}
    (P : MvPolynomial ((Fin m × Fin m) ⊕ Unit) K₀) (s : ℕ) (ij : Fin m × Fin m) :
    (PowerSeries.coeff s (mvToPS P)).degreeOf ij ≤ P.degreeOf (Sum.inl ij) := by
  classical
  have hP : P = ∑ e ∈ P.support, MvPolynomial.monomial e (P.coeff e) := P.as_sum
  conv_lhs => rw [hP, map_sum, map_sum]
  refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
  rw [Finset.sup_le_iff]
  intro e he
  rw [mvToPS_monomial_split, PowerSeries.coeff_C_mul_X_pow]
  split_ifs
  · refine le_trans (degreeOf_monomial_le' _ _ _) ?_
    change e (Sum.inl ij) ≤ P.degreeOf (Sum.inl ij)
    exact MvPolynomial.monomial_le_degreeOf (Sum.inl ij) he
  · simp

lemma coeff_mul_degreeOf_le {K₀ : Type*} [CommRing K₀] {m D₁ D₂ : ℕ}
    {A B : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)}
    (hA : ∀ s ij, (PowerSeries.coeff s A).degreeOf ij ≤ D₁)
    (hB : ∀ s ij, (PowerSeries.coeff s B).degreeOf ij ≤ D₂) :
    ∀ s ij, (PowerSeries.coeff s (A * B)).degreeOf ij ≤ D₁ + D₂ := by
  intro s ij
  rw [PowerSeries.coeff_mul]
  refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
  rw [Finset.sup_le_iff]
  intro ab _
  exact le_trans (MvPolynomial.degreeOf_mul_le _ _ _) (Nat.add_le_add (hA ab.1 ij) (hB ab.2 ij))

lemma coeff_pow_degreeOf_le {K₀ : Type*} [CommRing K₀] {m D : ℕ}
    {A : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)}
    (hA : ∀ s ij, (PowerSeries.coeff s A).degreeOf ij ≤ D) :
    ∀ (v s : ℕ) (ij : Fin m × Fin m), (PowerSeries.coeff s (A ^ v)).degreeOf ij ≤ v * D
  | 0, s, ij => by
    rw [pow_zero, zero_mul, PowerSeries.coeff_one]
    split_ifs <;> simp
  | v + 1, s, ij => by
    rw [pow_succ, Nat.add_mul, one_mul]
    exact coeff_mul_degreeOf_le (coeff_pow_degreeOf_le hA v) hA s ij

/-- Finite exponent box `{ν : (Fin m × Fin m) →₀ ℕ | ∀ ij, ν ij ≤ D}` in the `Y`-variables. -/
noncomputable def boxY (m D : ℕ) : Finset ((Fin m × Fin m) →₀ ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin m × Fin m => Finset.range (D + 1)).image
    Finsupp.equivFunOnFinite.symm

lemma mem_boxY_iff {m D : ℕ} {ν : (Fin m × Fin m) →₀ ℕ} :
    ν ∈ boxY m D ↔ ∀ ij : Fin m × Fin m, ν ij ≤ D := by
  classical
  unfold boxY
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩ ij
    rw [Fintype.mem_piFinset] at hf
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (hf ij))
  · intro h
    refine ⟨⇑ν, ?_, by simp⟩
    rw [Fintype.mem_piFinset]
    intro ij
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h ij))

lemma zero_mem_boxY (m D : ℕ) : (0 : (Fin m × Fin m) →₀ ℕ) ∈ boxY m D :=
  mem_boxY_iff.mpr fun _ => Nat.zero_le D

lemma boxY_mono {m D₁ D₂ : ℕ} (h : D₁ ≤ D₂) : boxY m D₁ ⊆ boxY m D₂ :=
  fun _ hν => mem_boxY_iff.mpr fun ij => le_trans (mem_boxY_iff.mp hν ij) h

/-- Extract the scalar power series coefficient of `Y^ν` from `E ∈ (K₀[Y])⟦z⟧`. -/
noncomputable def coeffSeries {K₀ : Type*} [CommRing K₀] {m : ℕ}
    (E : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)) (ν : (Fin m × Fin m) →₀ ℕ) :
    PowerSeries K₀ :=
  PowerSeries.mk fun s => (PowerSeries.coeff s E).coeff ν

@[simp]
lemma coeff_coeffSeries {K₀ : Type*} [CommRing K₀] {m : ℕ}
    (E : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)) (ν : (Fin m × Fin m) →₀ ℕ) (s : ℕ) :
    PowerSeries.coeff s (coeffSeries E ν) = (PowerSeries.coeff s E).coeff ν := by
  simp [coeffSeries]

lemma coeffSeries_zero {K₀ : Type*} [CommRing K₀] {m : ℕ} (ν : (Fin m × Fin m) →₀ ℕ) :
    coeffSeries (0 : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)) ν = 0 := by
  ext s; simp

lemma coeffSeries_add {K₀ : Type*} [CommRing K₀] {m : ℕ}
    (A B : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)) (ν : (Fin m × Fin m) →₀ ℕ) :
    coeffSeries (A + B) ν = coeffSeries A ν + coeffSeries B ν := by
  ext s; simp

lemma coeffSeries_sub {K₀ : Type*} [CommRing K₀] {m : ℕ}
    (A B : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)) (ν : (Fin m × Fin m) →₀ ℕ) :
    coeffSeries (A - B) ν = coeffSeries A ν - coeffSeries B ν := by
  ext s; simp

lemma coeffSeries_sum {K₀ : Type*} [CommRing K₀] {m : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → PowerSeries (MvPolynomial (Fin m × Fin m) K₀)) (ν : (Fin m × Fin m) →₀ ℕ) :
    coeffSeries (∑ i ∈ s, A i) ν = ∑ i ∈ s, coeffSeries (A i) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffSeries_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeffSeries_add, ih]

lemma coeffSeries_eq_zero_of_not_mem_boxY {K₀ : Type*} [CommRing K₀] {m D : ℕ}
    {A : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)}
    (hA : ∀ s ij, (PowerSeries.coeff s A).degreeOf ij ≤ D)
    {ν : (Fin m × Fin m) →₀ ℕ} (hν : ν ∉ boxY m D) :
    coeffSeries A ν = 0 := by
  ext s
  rw [coeff_coeffSeries, map_zero]
  by_contra hne
  have hmem : ν ∈ (PowerSeries.coeff s A).support := MvPolynomial.mem_support_iff.mpr hne
  apply hν
  rw [mem_boxY_iff]
  intro ij
  exact (MvPolynomial.degreeOf_le_iff.mp (hA s ij)) ν hmem

/-- Convolution formula for `coeffSeries (A * B) ν` over finite boxes `boxY m D₁` and `boxY m D₂`. -/
lemma coeffSeries_mul {K₀ : Type*} [CommRing K₀] {m D₁ D₂ : ℕ}
    {A B : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)}
    (hA : ∀ s ij, (PowerSeries.coeff s A).degreeOf ij ≤ D₁)
    (hB : ∀ s ij, (PowerSeries.coeff s B).degreeOf ij ≤ D₂)
    (ν : (Fin m × Fin m) →₀ ℕ) :
    coeffSeries (A * B) ν =
      ∑ ν₁ ∈ boxY m D₁, ∑ ν₂ ∈ boxY m D₂,
        if ν₁ + ν₂ = ν then coeffSeries A ν₁ * coeffSeries B ν₂ else 0 := by
  classical
  ext s
  rw [coeff_coeffSeries, PowerSeries.coeff_mul, MvPolynomial.coeff_sum]
  have hterm : ∀ ab ∈ Finset.antidiagonal s,
      (PowerSeries.coeff ab.1 A * PowerSeries.coeff ab.2 B).coeff ν =
        ∑ ν₁ ∈ boxY m D₁, ∑ ν₂ ∈ boxY m D₂,
          if ν₁ + ν₂ = ν then
            (PowerSeries.coeff ab.1 A).coeff ν₁ * (PowerSeries.coeff ab.2 B).coeff ν₂
          else 0 := by
    intro ab _
    rw [MvPolynomial.coeff_mul]
    let pA := PowerSeries.coeff ab.1 A
    let pB := PowerSeries.coeff ab.2 B
    have hsubA : pA.support ⊆ boxY m D₁ := fun e he =>
      mem_boxY_iff.mpr fun ij => (MvPolynomial.degreeOf_le_iff.mp (hA ab.1 ij)) e he
    have hsubB : pB.support ⊆ boxY m D₂ := fun e he =>
      mem_boxY_iff.mpr fun ij => (MvPolynomial.degreeOf_le_iff.mp (hB ab.2 ij)) e he
    -- Express Finsupp.antidiagonal sum as double sum over boxY m D₁ × boxY m D₂
    trans ∑ xy ∈ boxY m D₁ ×ˢ boxY m D₂,
        if xy.1 + xy.2 = ν then pA.coeff xy.1 * pB.coeff xy.2 else 0
    · rw [← Finset.sum_filter]
      symm
      refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
      · intro xy hxy
        rw [Finset.mem_filter, Finset.mem_product] at hxy
        exact Finset.mem_antidiagonal.mpr hxy.2
      · intro xy hxy
        rw [Finset.mem_sdiff, Finset.mem_antidiagonal, Finset.mem_filter, Finset.mem_product] at hxy
        by_cases h1 : xy.1 ∈ pA.support
        · by_cases h2 : xy.2 ∈ pB.support
          · exact absurd ⟨⟨hsubA h1, hsubB h2⟩, hxy.1⟩ hxy.2
          · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
        · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
    · rw [Finset.sum_product]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_comm]
  rw [map_sum]
  refine Finset.sum_congr rfl fun ν₁ _ => ?_
  rw [Finset.sum_comm, map_sum]
  refine Finset.sum_congr rfl fun ν₂ _ => ?_
  split_ifs
  · rw [PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ab _ => by simp [coeff_coeffSeries]
  · simp

/-- Evaluation of a bounded-`Y`-degree series `A ∈ (K₀[Y])⟦z⟧` at `(U, (ξ_p + u)^q)` in
`PowerSeries ℂ_[p]` by finite summation over `boxY m D`. -/
noncomputable def evalSeriesAtBox {p m : ℕ} [Fact p.Prime] {K₀ : Type*} [CommRing K₀]
    (ι : K₀ →+* ℂ_[p]) (D : ℕ)
    (U : Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p])) (ξ_p : ℂ_[p]) (q : ℕ)
    (A : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)) : PowerSeries ℂ_[p] :=
  ∑ ν ∈ boxY m D,
    (∏ ij : Fin m × Fin m, U ij.1 ij.2 ^ (ν ij)) *
      substShiftPow ξ_p q ((coeffSeries A ν).map ι)

lemma evalSeriesAtBox_congr_deg {p m : ℕ} [Fact p.Prime] {K₀ : Type*} [CommRing K₀]
    (ι : K₀ →+* ℂ_[p]) {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    (U : Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p])) (ξ_p : ℂ_[p]) (q : ℕ)
    {A : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)}
    (hA : ∀ s ij, (PowerSeries.coeff s A).degreeOf ij ≤ D₁) :
    evalSeriesAtBox ι D₂ U ξ_p q A = evalSeriesAtBox ι D₁ U ξ_p q A := by
  unfold evalSeriesAtBox
  symm
  refine Finset.sum_subset (boxY_mono hD) fun ν _ hnot => ?_
  rw [coeffSeries_eq_zero_of_not_mem_boxY hA hnot, map_zero, substShiftPow_zero, mul_zero]

lemma evalSeriesAtBox_add {p m : ℕ} [Fact p.Prime] {K₀ : Type*} [CommRing K₀]
    (ι : K₀ →+* ℂ_[p]) (D : ℕ)
    (U : Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p])) {ξ_p : ℂ_[p]} {q : ℕ} {r₁ : ℝ}
    (hq : 1 ≤ q) (hr₁ : 0 < r₁) (hξ : ‖ξ_p‖ ^ q ≤ r₁)
    {A B : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)}
    (hAt : ∀ ν ∈ boxY m D, InTateAlgebra r₁ ((coeffSeries A ν).map ι))
    (hBt : ∀ ν ∈ boxY m D, InTateAlgebra r₁ ((coeffSeries B ν).map ι)) :
    evalSeriesAtBox ι D U ξ_p q (A + B) =
      evalSeriesAtBox ι D U ξ_p q A + evalSeriesAtBox ι D U ξ_p q B := by
  unfold evalSeriesAtBox
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [coeffSeries_add, map_add, substShiftPow_add hq hr₁ hξ (hAt ν hν) (hBt ν hν), mul_add]

lemma evalSeriesAtBox_sub {p m : ℕ} [Fact p.Prime] {K₀ : Type*} [CommRing K₀]
    (ι : K₀ →+* ℂ_[p]) (D : ℕ)
    (U : Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p])) {ξ_p : ℂ_[p]} {q : ℕ} {r₁ : ℝ}
    (hq : 1 ≤ q) (hr₁ : 0 < r₁) (hξ : ‖ξ_p‖ ^ q ≤ r₁)
    {A B : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)}
    (hAt : ∀ ν ∈ boxY m D, InTateAlgebra r₁ ((coeffSeries A ν).map ι))
    (hBt : ∀ ν ∈ boxY m D, InTateAlgebra r₁ ((coeffSeries B ν).map ι)) :
    evalSeriesAtBox ι D U ξ_p q (A - B) =
      evalSeriesAtBox ι D U ξ_p q A - evalSeriesAtBox ι D U ξ_p q B := by
  unfold evalSeriesAtBox
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν hν => ?_
  rw [coeffSeries_sub, map_sub, substShiftPow_sub hq hr₁ hξ (hAt ν hν) (hBt ν hν), mul_sub]

lemma evalSeriesAtBox_sum {p m : ℕ} [Fact p.Prime] {K₀ : Type*} [CommRing K₀] {ι_idx : Type*}
    (ι : K₀ →+* ℂ_[p]) (D : ℕ)
    (U : Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p])) {ξ_p : ℂ_[p]} {q : ℕ} {r₁ : ℝ}
    (hq : 1 ≤ q) (hr₁ : 0 < r₁) (hξ : ‖ξ_p‖ ^ q ≤ r₁)
    (s : Finset ι_idx) (A : ι_idx → PowerSeries (MvPolynomial (Fin m × Fin m) K₀))
    (hAt : ∀ i ∈ s, ∀ ν ∈ boxY m D, InTateAlgebra r₁ ((coeffSeries (A i) ν).map ι)) :
    evalSeriesAtBox ι D U ξ_p q (∑ i ∈ s, A i) =
      ∑ i ∈ s, evalSeriesAtBox ι D U ξ_p q (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [evalSeriesAtBox, coeffSeries_zero, substShiftPow_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_t := hAt a (Finset.mem_insert_self a s)
    have hs_t : ∀ ν ∈ boxY m D, InTateAlgebra r₁ ((coeffSeries (∑ i ∈ s, A i) ν).map ι) := by
      intro ν hν
      rw [coeffSeries_sum, map_sum]
      exact inTateAlgebra_sum hr₁.le s _ fun i hi =>
        hAt i (Finset.mem_insert_of_mem hi) ν hν
    rw [evalSeriesAtBox_add ι D U hq hr₁ hξ ha_t hs_t,
      ih fun i hi => hAt i (Finset.mem_insert_of_mem hi)]

lemma coeffSeries_mul_inTateAlgebra {p m : ℕ} [Fact p.Prime] {K₀ : Type*} [CommRing K₀]
    (ι : K₀ →+* ℂ_[p]) {D₁ D₂ : ℕ} {r₁ : ℝ} (hr₁ : 0 < r₁)
    {A B : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)}
    (hA : ∀ s ij, (PowerSeries.coeff s A).degreeOf ij ≤ D₁)
    (hB : ∀ s ij, (PowerSeries.coeff s B).degreeOf ij ≤ D₂)
    (hAt : ∀ ν, InTateAlgebra r₁ ((coeffSeries A ν).map ι))
    (hBt : ∀ ν, InTateAlgebra r₁ ((coeffSeries B ν).map ι)) (ν : (Fin m × Fin m) →₀ ℕ) :
    InTateAlgebra r₁ ((coeffSeries (A * B) ν).map ι) := by
  rw [coeffSeries_mul hA hB ν, map_sum]
  refine inTateAlgebra_sum hr₁.le (boxY m D₁) _ fun ν₁ _ => ?_
  rw [map_sum]
  refine inTateAlgebra_sum hr₁.le (boxY m D₂) _ fun ν₂ _ => ?_
  split_ifs
  · rw [map_mul]
    exact inTateAlgebra_mul hr₁ (hAt ν₁) (hBt ν₂)
  · rw [map_zero]
    exact inTateAlgebra_zero r₁

lemma coeffSeries_pow_inTateAlgebra {p m : ℕ} [Fact p.Prime] {K₀ : Type*} [CommRing K₀]
    (ι : K₀ →+* ℂ_[p]) {D : ℕ} {r₁ : ℝ} (hr₁ : 0 < r₁)
    {A : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)}
    (hA : ∀ s ij, (PowerSeries.coeff s A).degreeOf ij ≤ D)
    (hAt : ∀ ν, InTateAlgebra r₁ ((coeffSeries A ν).map ι)) :
    ∀ (v : ℕ) (ν : (Fin m × Fin m) →₀ ℕ), InTateAlgebra r₁ ((coeffSeries (A ^ v) ν).map ι)
  | 0, ν => by
    rw [pow_zero]
    have h1 : coeffSeries (1 : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)) ν =
        if ν = 0 then 1 else 0 := by
      ext s
      rw [coeff_coeffSeries, PowerSeries.coeff_one]
      split_ifs with hs hν
      · subst hs; subst hν; simp
      · subst hs; simp [MvPolynomial.coeff_one, Ne.symm hν]
      · simp [PowerSeries.coeff_one, hs]
      · simp
    rw [h1]
    split_ifs
    · rw [map_one]; exact inTateAlgebra_one r₁
    · rw [map_zero]; exact inTateAlgebra_zero r₁
  | v + 1, ν => by
    rw [pow_succ]
    exact coeffSeries_mul_inTateAlgebra ι hr₁ (coeff_pow_degreeOf_le hA v) hA
      (coeffSeries_pow_inTateAlgebra ι hr₁ hA hAt v) hAt ν

/-- Multiplicativity of `evalSeriesAtBox` on bounded-`Y`-degree series with `InTateAlgebra r₁` slices. -/
lemma evalSeriesAtBox_mul {p m : ℕ} [Fact p.Prime] {K₀ : Type*} [CommRing K₀]
    (ι : K₀ →+* ℂ_[p]) {D₁ D₂ : ℕ}
    (U : Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p])) {ξ_p : ℂ_[p]} {q : ℕ} {r₁ : ℝ}
    (hq : 1 ≤ q) (hr₁ : 0 < r₁) (hξ : ‖ξ_p‖ ^ q ≤ r₁)
    {A B : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)}
    (hA : ∀ s ij, (PowerSeries.coeff s A).degreeOf ij ≤ D₁)
    (hB : ∀ s ij, (PowerSeries.coeff s B).degreeOf ij ≤ D₂)
    (hAt : ∀ ν, InTateAlgebra r₁ ((coeffSeries A ν).map ι))
    (hBt : ∀ ν, InTateAlgebra r₁ ((coeffSeries B ν).map ι)) :
    evalSeriesAtBox ι (D₁ + D₂) U ξ_p q (A * B) =
      evalSeriesAtBox ι D₁ U ξ_p q A * evalSeriesAtBox ι D₂ U ξ_p q B := by
  classical
  unfold evalSeriesAtBox
  have hexpand : ∀ ν ∈ boxY m (D₁ + D₂),
      (∏ ij : Fin m × Fin m, U ij.1 ij.2 ^ (ν ij)) *
          substShiftPow ξ_p q ((coeffSeries (A * B) ν).map ι) =
        ∑ ν₁ ∈ boxY m D₁, ∑ ν₂ ∈ boxY m D₂,
          if ν₁ + ν₂ = ν then
            ((∏ ij : Fin m × Fin m, U ij.1 ij.2 ^ (ν₁ ij)) *
              substShiftPow ξ_p q ((coeffSeries A ν₁).map ι)) *
            ((∏ ij : Fin m × Fin m, U ij.1 ij.2 ^ (ν₂ ij)) *
              substShiftPow ξ_p q ((coeffSeries B ν₂).map ι))
          else 0 := by
    intro ν _
    rw [coeffSeries_mul hA hB ν, map_sum,
      substShiftPow_sum hq hr₁ hξ (boxY m D₁) _ (fun ν₁ _ => by
        rw [map_sum]
        refine inTateAlgebra_sum hr₁.le (boxY m D₂) _ fun ν₂ _ => ?_
        split_ifs
        · rw [map_mul]; exact inTateAlgebra_mul hr₁ (hAt ν₁) (hBt ν₂)
        · rw [map_zero]; exact inTateAlgebra_zero r₁),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν₁ _ => ?_
    rw [map_sum, substShiftPow_sum hq hr₁ hξ (boxY m D₂) _ (fun ν₂ _ => by
        split_ifs
        · rw [map_mul]; exact inTateAlgebra_mul hr₁ (hAt ν₁) (hBt ν₂)
        · rw [map_zero]; exact inTateAlgebra_zero r₁),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν₂ _ => ?_
    split_ifs with heq
    · rw [map_mul, substShiftPow_mul hq hr₁ hξ (hAt ν₁) (hBt ν₂), ← heq]
      have hprod : (∏ ij : Fin m × Fin m, U ij.1 ij.2 ^ ((ν₁ + ν₂) ij)) =
          (∏ ij : Fin m × Fin m, U ij.1 ij.2 ^ (ν₁ ij)) *
          (∏ ij : Fin m × Fin m, U ij.1 ij.2 ^ (ν₂ ij)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun ij _ => ?_
        simp [pow_add]
      rw [hprod]
      ring
    · rw [map_zero, substShiftPow_zero, mul_zero]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ν₁ hν₁ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν₂ hν₂ => ?_
  have hmem : ν₁ + ν₂ ∈ boxY m (D₁ + D₂) :=
    mem_boxY_iff.mpr fun ij => Nat.add_le_add (mem_boxY_iff.mp hν₁ ij) (mem_boxY_iff.mp hν₂ ij)
  rw [Finset.sum_ite_eq (boxY m (D₁ + D₂)) (ν₁ + ν₂), ite_eq_left hmem]

lemma evalSeriesAtBox_pow {p m : ℕ} [Fact p.Prime] {K₀ : Type*} [CommRing K₀]
    (ι : K₀ →+* ℂ_[p]) {D : ℕ}
    (U : Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p])) {ξ_p : ℂ_[p]} {q : ℕ} {r₁ : ℝ}
    (hq : 1 ≤ q) (hr₁ : 0 < r₁) (hξ : ‖ξ_p‖ ^ q ≤ r₁)
    {A : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)}
    (hA : ∀ s ij, (PowerSeries.coeff s A).degreeOf ij ≤ D)
    (hAt : ∀ ν, InTateAlgebra r₁ ((coeffSeries A ν).map ι)) :
    ∀ v : ℕ, evalSeriesAtBox ι (v * D) U ξ_p q (A ^ v) =
      (evalSeriesAtBox ι D U ξ_p q A) ^ v
  | 0 => by
    rw [zero_mul, pow_zero, pow_zero]
    unfold evalSeriesAtBox
    rw [Finset.sum_eq_single (0 : (Fin m × Fin m) →₀ ℕ)]
    · have h1 : coeffSeries (1 : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)) 0 = 1 := by
        ext s; rw [coeff_coeffSeries, PowerSeries.coeff_one, PowerSeries.coeff_one]
        split_ifs <;> simp
      simp [h1, substShiftPow_one]
    · intro ν _ hν0
      have h0 : coeffSeries (1 : PowerSeries (MvPolynomial (Fin m × Fin m) K₀)) ν = 0 := by
        ext s; rw [coeff_coeffSeries, PowerSeries.coeff_one, map_zero]
        split_ifs
        · simp [MvPolynomial.coeff_one, Ne.symm hν0]
        · simp
      rw [h0, map_zero, substShiftPow_zero, mul_zero]
    · intro hnot; exact absurd (zero_mem_boxY m 0) hnot
  | v + 1 => by
    rw [pow_succ, pow_succ, Nat.add_mul, one_mul,
      evalSeriesAtBox_mul ι U hq hr₁ hξ (coeff_pow_degreeOf_le hA v) hA
        (coeffSeries_pow_inTateAlgebra ι hr₁ hA hAt v) hAt,
      evalSeriesAtBox_pow ι U hq hr₁ hξ hA hAt v]

/-- Every slice `coeffSeries (mvToPS Q) ν` is a polynomial, hence in `InTateAlgebra r₁`. -/
lemma coeffSeries_mvToPS_inTateAlgebra {p m : ℕ} [Fact p.Prime] {K₀ : Type*} [CommRing K₀]
    (ι : K₀ →+* ℂ_[p]) (r₁ : ℝ) (Q : MvPolynomial ((Fin m × Fin m) ⊕ Unit) K₀)
    (ν : (Fin m × Fin m) →₀ ℕ) :
    InTateAlgebra r₁ ((coeffSeries (mvToPS Q) ν).map ι) := by
  let D_z : ℕ := Q.degreeOf (Sum.inr ())
  refine tendsto_atTop_of_eventually_const (i₀ := D_z + 1) fun s hs => ?_
  have hzero : PowerSeries.coeff s (mvToPS Q) = 0 := by
    have hQ : Q = ∑ e ∈ Q.support, MvPolynomial.monomial e (Q.coeff e) := Q.as_sum
    rw [hQ, map_sum, map_sum]
    refine Finset.sum_eq_zero fun e he => ?_
    rw [mvToPS_monomial_split, PowerSeries.coeff_C_mul_X_pow]
    have hle : e (Sum.inr ()) ≤ D_z := MvPolynomial.monomial_le_degreeOf (Sum.inr ()) he
    have hne : s ≠ e (Sum.inr ()) := by omega
    simp [hne]
  rw [PowerSeries.coeff_map, coeff_coeffSeries, hzero]
  simp

/-- Evaluating `mvToPS Q` via `evalSeriesAtBox` matches direct `MvPolynomial.eval₂`. -/
lemma evalSeriesAtBox_mvToPS {p m : ℕ} [Fact p.Prime] {K₀ : Type*} [CommRing K₀]
    (ι : K₀ →+* ℂ_[p]) {D : ℕ}
    (U : Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p])) {ξ_p : ℂ_[p]} {q : ℕ} {r₁ : ℝ}
    (hq : 1 ≤ q) (hr₁ : 0 < r₁) (hξ : ‖ξ_p‖ ^ q ≤ r₁)
    (Q : MvPolynomial ((Fin m × Fin m) ⊕ Unit) K₀)
    (hQ : ∀ ij : Fin m × Fin m, Q.degreeOf (Sum.inl ij) ≤ D) :
    evalSeriesAtBox ι D U ξ_p q (mvToPS Q) =
      MvPolynomial.eval₂ (PowerSeries.C.comp ι)
        (Sum.elim (fun ij => U ij.1 ij.2)
          (fun _ => (((Polynomial.C ξ_p + Polynomial.X) ^ q : Polynomial ℂ_[p]) : PowerSeries ℂ_[p])))
        Q := by
  classical
  have hQ_sum : Q = ∑ e ∈ Q.support, MvPolynomial.monomial e (Q.coeff e) := Q.as_sum
  conv_lhs => rw [hQ_sum, map_sum]
  rw [evalSeriesAtBox_sum ι D U hq hr₁ hξ Q.support _ (fun e _ ν _ =>
    coeffSeries_mvToPS_inTateAlgebra ι r₁ _ ν)]
  conv_rhs => rw [hQ_sum, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  let e_Y : (Fin m × Fin m) →₀ ℕ := e.comapDomain Sum.inl Sum.inl_injective.injOn
  have heY_mem : e_Y ∈ boxY m D := mem_boxY_iff.mpr fun ij =>
    le_trans (MvPolynomial.monomial_le_degreeOf (Sum.inl ij) he) (hQ ij)
  unfold evalSeriesAtBox
  rw [Finset.sum_eq_single e_Y]
  · have hcs : (coeffSeries (mvToPS (MvPolynomial.monomial e (Q.coeff e))) e_Y).map ι =
        ((Polynomial.monomial (e (Sum.inr ())) (ι (Q.coeff e)) : Polynomial ℂ_[p]) :
          PowerSeries ℂ_[p]) := by
      ext s
      rw [PowerSeries.coeff_map, coeff_coeffSeries, mvToPS_monomial_split,
        PowerSeries.coeff_C_mul_X_pow, Polynomial.coeff_coe, Polynomial.coeff_monomial]
      by_cases hs : s = e (Sum.inr ())
      · subst hs; simp [e_Y, MvPolynomial.coeff_monomial]
      · simp [hs]
    rw [hcs, substShiftPow_poly, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow]
    rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
    simp only [RingHom.comp_apply, Sum.elim_inl, Sum.elim_inr]
    have hprod_eq : (∏ ij : Fin m × Fin m, U ij.1 ij.2 ^ (e_Y ij)) =
        ∏ ij : Fin m × Fin m, U ij.1 ij.2 ^ (e (Sum.inl ij)) := by
      refine Finset.prod_congr rfl fun ij _ => rfl
    rw [hprod_eq]
    ring
  · intro ν _ hν
    have h0 : coeffSeries (mvToPS (MvPolynomial.monomial e (Q.coeff e))) ν = 0 := by
      ext s
      rw [coeff_coeffSeries, mvToPS_monomial_split, PowerSeries.coeff_C_mul_X_pow, map_zero]
      split_ifs
      · simp [e_Y, MvPolynomial.coeff_monomial, Ne.symm hν]
      · simp
    rw [h0, map_zero, substShiftPow_zero, mul_zero]
  · intro hnot; exact absurd heY_mem hnot

/-- Left-multiplication substitution `leftMulSubst M` inside `MvPolynomial.eval₂` shifts the
evaluation matrix `U` to `M * U`. -/
lemma eval₂_leftMulSubst {K₀ : Type*} [CommRing K₀] {p m : ℕ} [Fact p.Prime]
    (ι : K₀ →+* ℂ_[p]) (M : Matrix (Fin m) (Fin m) K₀)
    (U : Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p])) (z : PowerSeries ℂ_[p])
    (Q : MvPolynomial ((Fin m × Fin m) ⊕ Unit) K₀) :
    MvPolynomial.eval₂ (PowerSeries.C.comp ι)
        (Sum.elim (fun ij => U ij.1 ij.2) (fun _ => z)) (leftMulSubst M Q) =
      MvPolynomial.eval₂ (PowerSeries.C.comp ι)
        (Sum.elim (fun ij => (M.map (PowerSeries.C.comp ι) * U) ij.1 ij.2) (fun _ => z)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [leftMulSubst]
  | add p q ihp ihq => rw [map_add, MvPolynomial.eval₂_add, MvPolynomial.eval₂_add, ihp, ihq]
  | mul_X p v ih =>
    rw [map_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, ih]
    congr 1
    cases v with
    | inl ij =>
      simp [leftMulSubst, Matrix.mul_apply, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul]
    | inr u =>
      rcases u with ⟨⟩
      simp [leftMulSubst]

/-- Formal auxiliary linear form `F_ps(Y, z) = ∑ a, c, τ_K a * Y_{a,c} * f_K c(z) ∈ (K₀[Y])⟦z⟧`. -/
noncomputable def formalMahlerForm {K₀ : Type*} [CommRing K₀] {m : ℕ}
    (τ_K : Fin m → K₀) (f_K : Fin m → PowerSeries K₀) :
    PowerSeries (MvPolynomial (Fin m × Fin m) K₀) :=
  ∑ a : Fin m, ∑ c : Fin m,
    PowerSeries.C (MvPolynomial.C (τ_K a) * MvPolynomial.X (a, c)) *
      (f_K c).map MvPolynomial.C

lemma formalMahlerForm_degreeOf_le {K₀ : Type*} [CommRing K₀] {m : ℕ}
    (τ_K : Fin m → K₀) (f_K : Fin m → PowerSeries K₀) (s : ℕ) (ij : Fin m × Fin m) :
    (PowerSeries.coeff s (formalMahlerForm τ_K f_K)).degreeOf ij ≤ 1 := by
  unfold formalMahlerForm
  rw [map_sum]
  refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
  rw [Finset.sup_le_iff]
  intro a _
  rw [map_sum]
  refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
  rw [Finset.sup_le_iff]
  intro c _
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map]
  have heq : MvPolynomial.C (τ_K a) * MvPolynomial.X (a, c) *
      MvPolynomial.C (PowerSeries.coeff s (f_K c)) =
      MvPolynomial.C (τ_K a * PowerSeries.coeff s (f_K c)) * MvPolynomial.X (a, c) := by
    rw [map_mul]; ring
  rw [heq]
  exact le_trans (MvPolynomial.degreeOf_C_mul_le _ _ _) (degreeOf_X_le_one' _ _)

lemma formalMahlerForm_map_leftMulY_degreeOf_le {K₀ : Type*} [CommRing K₀] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) K₀)
    (τ_K : Fin m → K₀) (f_K : Fin m → PowerSeries K₀) (s : ℕ) (ij : Fin m × Fin m) :
    (PowerSeries.coeff s ((formalMahlerForm τ_K f_K).map (leftMulY M).toRingHom)).degreeOf ij ≤ 1 := by
  rw [PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  unfold formalMahlerForm
  rw [map_sum, map_sum]
  refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
  rw [Finset.sup_le_iff]
  intro a _
  rw [map_sum, map_sum]
  refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
  rw [Finset.sup_le_iff]
  intro c _
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, map_mul, map_mul]
  simp only [leftMulY, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
    MvPolynomial.smul_eq_C_mul, mul_one]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
  rw [Finset.sup_le_iff]
  intro t _
  have heq : MvPolynomial.C (τ_K a) * (MvPolynomial.C (M a t) * MvPolynomial.X (t, c)) *
      MvPolynomial.C (PowerSeries.coeff s (f_K c)) =
      MvPolynomial.C (τ_K a * M a t * PowerSeries.coeff s (f_K c)) * MvPolynomial.X (t, c) := by
    rw [map_mul, map_mul]; ring
  rw [heq]
  exact le_trans (MvPolynomial.degreeOf_C_mul_le _ _ _) (degreeOf_X_le_one' _ _)

lemma coeffSeries_formalMahlerForm {K₀ : Type*} [CommRing K₀] {m : ℕ}
    (τ_K : Fin m → K₀) (f_K : Fin m → PowerSeries K₀) (ν : (Fin m × Fin m) →₀ ℕ) :
    coeffSeries (formalMahlerForm τ_K f_K) ν =
      ∑ a : Fin m, ∑ c : Fin m,
        if Finsupp.single (a, c) 1 = ν then PowerSeries.C (τ_K a) * f_K c else 0 := by
  ext s
  rw [coeff_coeffSeries]
  unfold formalMahlerForm
  rw [map_sum, MvPolynomial.coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, MvPolynomial.coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map]
  have heq : MvPolynomial.C (τ_K a) * MvPolynomial.X (a, c) *
      MvPolynomial.C (PowerSeries.coeff s (f_K c)) =
      MvPolynomial.monomial (Finsupp.single (a, c) 1) (τ_K a * PowerSeries.coeff s (f_K c)) := by
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_comm _ (MvPolynomial.C _),
      MvPolynomial.C_mul_monomial]
    congr 1
    ring
  rw [heq, MvPolynomial.coeff_monomial]
  split_ifs
  · rw [PowerSeries.coeff_C_mul]
  · simp

lemma coeffSeries_formalMahlerForm_inTateAlgebra {p m : ℕ} [Fact p.Prime] {K₀ : Type*} [CommRing K₀]
    (ι : K₀ →+* ℂ_[p]) {r₁ : ℝ} (hr₁ : 0 < r₁)
    (τ_K : Fin m → K₀) (f_K : Fin m → PowerSeries K₀)
    (hf_tate : ∀ c : Fin m, InTateAlgebra r₁ ((f_K c).map ι))
    (ν : (Fin m × Fin m) →₀ ℕ) :
    InTateAlgebra r₁ ((coeffSeries (formalMahlerForm τ_K f_K) ν).map ι) := by
  rw [coeffSeries_formalMahlerForm, map_sum]
  refine inTateAlgebra_sum hr₁.le Finset.univ _ fun a _ => ?_
  rw [map_sum]
  refine inTateAlgebra_sum hr₁.le Finset.univ _ fun c _ => ?_
  split_ifs
  · rw [map_mul, PowerSeries.map_C]
    exact inTateAlgebra_mul hr₁ (inTateAlgebra_C r₁ _) (hf_tate c)
  · rw [map_zero]
    exact inTateAlgebra_zero r₁

lemma evalSeriesAtBox_formalMahlerForm {p m : ℕ} [Fact p.Prime] {K₀ : Type*} [CommRing K₀]
    (ι : K₀ →+* ℂ_[p])
    (U : Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p])) {ξ_p : ℂ_[p]} {q : ℕ} {r₁ : ℝ}
    (hq : 1 ≤ q) (hr₁ : 0 < r₁) (hξ : ‖ξ_p‖ ^ q ≤ r₁)
    (τ_K : Fin m → K₀) (f_K : Fin m → PowerSeries K₀)
    (hf_tate : ∀ c : Fin m, InTateAlgebra r₁ ((f_K c).map ι)) :
    evalSeriesAtBox ι 1 U ξ_p q (formalMahlerForm τ_K f_K) =
      ∑ a : Fin m, ∑ c : Fin m,
        PowerSeries.C (ι (τ_K a)) * U a c * substShiftPow ξ_p q ((f_K c).map ι) := by
  classical
  unfold evalSeriesAtBox
  have hexp : ∀ ν ∈ boxY m 1,
      (∏ ij : Fin m × Fin m, U ij.1 ij.2 ^ (ν ij)) *
          substShiftPow ξ_p q ((coeffSeries (formalMahlerForm τ_K f_K) ν).map ι) =
        ∑ a : Fin m, ∑ c : Fin m,
          if Finsupp.single (a, c) 1 = ν then
            PowerSeries.C (ι (τ_K a)) * U a c * substShiftPow ξ_p q ((f_K c).map ι)
          else 0 := by
    intro ν _
    rw [coeffSeries_formalMahlerForm, map_sum,
      substShiftPow_sum hq hr₁ hξ Finset.univ _ (fun a _ => by
        rw [map_sum]
        refine inTateAlgebra_sum hr₁.le Finset.univ _ fun c _ => ?_
        split_ifs
        · rw [map_mul, PowerSeries.map_C]
          exact inTateAlgebra_mul hr₁ (inTateAlgebra_C r₁ _) (hf_tate c)
        · rw [map_zero]; exact inTateAlgebra_zero r₁),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, substShiftPow_sum hq hr₁ hξ Finset.univ _ (fun c _ => by
        split_ifs
        · rw [map_mul, PowerSeries.map_C]
          exact inTateAlgebra_mul hr₁ (inTateAlgebra_C r₁ _) (hf_tate c)
        · rw [map_zero]; exact inTateAlgebra_zero r₁),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with heq
    · rw [map_mul, PowerSeries.map_C, ← PowerSeries.smul_eq_C_mul, substShiftPow_smul,
        PowerSeries.smul_eq_C_mul, ← heq]
      have hprod : (∏ ij : Fin m × Fin m, U ij.1 ij.2 ^ (Finsupp.single (a, c) 1 ij)) = U a c := by
        rw [Finset.prod_eq_single (a, c)]
        · simp
        · intro ij _ hij; simp [Ne.symm hij]
        · intro hnot; exact absurd (Finset.mem_univ (a, c)) hnot
      rw [hprod]
      ring
    · rw [map_zero, substShiftPow_zero, mul_zero]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hmem : Finsupp.single (a, c) 1 ∈ boxY m 1 := mem_boxY_iff.mpr fun ij => by
    rw [Finsupp.single_apply]; split_ifs <;> omega
  rw [Finset.sum_ite_eq (boxY m 1) (Finsupp.single (a, c) 1), ite_eq_left hmem]

/-- **Step (AF) — Auxiliary Function Lemma (`lem:aux`)**:
Given `δ₁ ≥ 1`, for all sufficiently large `δ₂`, with `r := Nat.clog 2 (m + 1)`,
`K_m := 2 ^ (r * (m * m))`, and `T := (δ₁ * δ₂) / (4 * K_m)`, there exist
`P : Fin (δ₁ + 1) → MvPolynomial ((Fin m × Fin m) ⊕ Unit) K₀`, not all zero, such that:
1. Each `P v ∈ boundedDegSubspace K₀ (Fin m × Fin m) δ₁ δ₂`;
2. Every nonzero `P v` avoids `polyRelationIdealOver K₀ k b B α`;
3. For `E := ∑ v : Fin (δ₁ + 1), mvToPS (P v) * formalMahlerForm τ_K f_K ^ v.1`,
   `leftMulSubst M_K (truncPS T E) ∈ polyRelationIdealOver K₀ k b B α`. -/
lemma exists_auxiliary_function {p k m : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    (ι_p : Qbar →+* ℂ_[p])
    (b : Polynomial Qbar) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar)
    (hα0 : 0 < ‖ι_p α‖) (hα1 : ‖ι_p α‖ < 1)
    (hreg : ∀ n : ℕ, b.eval (α ^ (k ^ n)) ≠ 0 ∧ B.det.eval (α ^ (k ^ n)) ≠ 0)
    (F : Type*) [Field F] [Algebra F Qbar]
    (hdim : ∀ d₁ d₂ : ℕ,
      boundedDegQuotientDim F (polyRelationIdealOver F k b B α) d₁ d₂ =
        boundedDegQuotientDim Qbar (polyRelationIdeal k b B α) d₁ d₂)
    (τ_K : Fin m → F) (f_K : Fin m → PowerSeries F) (M_K : Matrix (Fin m) (Fin m) F)
    (δ₁ : ℕ) (hδ₁ : 1 ≤ δ₁) :
    let r : ℕ := Nat.clog 2 (m + 1)
    let K_m : ℕ := 2 ^ (r * (m * m))
    ∃ N_AF : ℕ, ∀ δ₂ ≥ N_AF,
      let T : ℕ := (δ₁ * δ₂) / (4 * K_m)
      1 ≤ T ∧
      ∃ P : Fin (δ₁ + 1) → MvPolynomial ((Fin m × Fin m) ⊕ Unit) F,
        (∃ v : Fin (δ₁ + 1), P v ≠ 0) ∧
        (∀ v : Fin (δ₁ + 1), P v ∈ boundedDegSubspace F (Fin m × Fin m) δ₁ δ₂) ∧
        (∀ v : Fin (δ₁ + 1), P v ≠ 0 → P v ∉ polyRelationIdealOver F k b B α) ∧
        leftMulSubst M_K
          (truncPS T (∑ v : Fin (δ₁ + 1), mvToPS (P v) * formalMahlerForm τ_K f_K ^ v.1)) ∈
          polyRelationIdealOver F k b B α := by
  classical
  intro r K_m
  have hKm_pos : 1 ≤ K_m := Nat.one_le_pow _ 2 (by omega)
  have hm_le : m + 1 ≤ 2 ^ r := Nat.le_pow_clog (by omega) (m + 1)
  obtain ⟨c₁, b₁, N₁, hc₁, hlin⟩ :=
    boundedDegQuotientDim_eventual_linear hk ι_p b B α hα0 hα1 hreg δ₁
  let M_thresh : ℕ := max N₁ (2 * b₁.natAbs + 1)
  let N_AF : ℕ := max M_thresh (4 * K_m * (M_thresh + 2))
  refine ⟨N_AF, fun δ₂ hδ₂ => ?_⟩
  intro T
  have hδ₂_M : M_thresh ≤ δ₂ := le_trans (le_max_left _ _) hδ₂
  have hδ₂_N₁ : N₁ ≤ δ₂ := le_trans (le_max_left _ _) hδ₂_M
  have hT_ge : M_thresh + 2 ≤ T := by
    dsimp only [T]
    have hmul : 4 * K_m * (M_thresh + 2) ≤ δ₁ * δ₂ := by
      calc
        4 * K_m * (M_thresh + 2) ≤ δ₂ := le_trans (le_max_right _ _) hδ₂
        _ = 1 * δ₂ := (one_mul δ₂).symm
        _ ≤ δ₁ * δ₂ := Nat.mul_le_mul_right δ₂ hδ₁
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 4 * K_m)).mpr (by linarith)
  have hT_pos : 1 ≤ T := by omega
  have hTm1_M : M_thresh ≤ T - 1 := by omega
  have hTm1_N₁ : N₁ ≤ T - 1 := le_trans (le_max_left _ _) hTm1_M
  refine ⟨hT_pos, ?_⟩
  -- Set up direct-sum complement W' of I_F(δ₁, δ₂) in E_F(δ₁, δ₂)
  let E_dom := boundedDegSubspace F (Fin m × Fin m) δ₁ δ₂
  let I_dom : Submodule F E_dom := polyRelationIdealSubspace F k b B α δ₁ δ₂
  obtain ⟨W', hW'_compl⟩ := Submodule.exists_isCompl I_dom
  let E_cod := boundedDegSubspace F (Fin m × Fin m) ((m + 1) * δ₁) (T - 1)
  let I_cod : Submodule F E_cod := polyRelationIdealSubspace F k b B α ((m + 1) * δ₁) (T - 1)
  let F_ps := formalMahlerForm τ_K f_K
  -- Build the F-linear map Φ : (Fin (δ₁ + 1) → W') →ₗ[F] (E_cod ⧸ I_cod)
  have hmem_cod : ∀ g : Fin (δ₁ + 1) → W',
      leftMulSubst M_K (truncPS T (∑ v : Fin (δ₁ + 1), mvToPS (g v).1.1 * F_ps ^ v.1)) ∈ E_cod := by
    intro g
    rw [leftMulSubst_truncPS]
    refine truncPS_mem_boundedDegSubspace hT_pos _ fun s ij => ?_
    rw [map_sum, map_sum]
    refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
    rw [Finset.sup_le_iff]
    intro v _
    rw [map_mul, map_pow, map_leftMulY_mvToPS]
    have h1 : ∀ t ab, (PowerSeries.coeff t (mvToPS (leftMulSubst M_K (g v).1.1))).degreeOf ab ≤ m * δ₁ := by
      intro t ab
      refine le_trans (coeff_mvToPS_degreeOf_le _ t ab) ?_
      exact (column_wise_degree_bound M_K (g v).1.1
        (fun a c => (g v).1.2.1 (a, c)) (g v).1.2.2).1 ab.1 ab.2
    have h2 : ∀ t ab, (PowerSeries.coeff t ((F_ps.map (leftMulY M_K).toRingHom) ^ v.1)).degreeOf ab ≤ δ₁ := by
      intro t ab
      dsimp only [F_ps]
      have hpow := coeff_pow_degreeOf_le (formalMahlerForm_map_leftMulY_degreeOf_le M_K τ_K f_K) v.1 t ab
      have hv_le : v.1 ≤ δ₁ := Nat.lt_succ_iff.mp v.2
      omega
    have hmul := coeff_mul_degreeOf_le h1 h2 s ij
    calc
      (PowerSeries.coeff s (mvToPS (leftMulSubst M_K (g v).1.1) *
          (F_ps.map (leftMulY M_K).toRingHom) ^ v.1)).degreeOf ij
          ≤ m * δ₁ + δ₁ := hmul
      _ = (m + 1) * δ₁ := by ring
  let Φ_raw : (Fin (δ₁ + 1) → W') →ₗ[F] E_cod :=
    { toFun := fun g =>
        ⟨leftMulSubst M_K (truncPS T (∑ v : Fin (δ₁ + 1), mvToPS (g v).1.1 * F_ps ^ v.1)),
          hmem_cod g⟩
      map_add' := fun g₁ g₂ => by
        apply Subtype.ext
        change leftMulSubst M_K (truncPS T (∑ v : Fin (δ₁ + 1),
            mvToPS ((g₁ v).1.1 + (g₂ v).1.1) * F_ps ^ v.1)) =
          leftMulSubst M_K (truncPS T (∑ v : Fin (δ₁ + 1), mvToPS (g₁ v).1.1 * F_ps ^ v.1)) +
          leftMulSubst M_K (truncPS T (∑ v : Fin (δ₁ + 1), mvToPS (g₂ v).1.1 * F_ps ^ v.1))
        simp only [map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        apply Subtype.ext
        change leftMulSubst M_K (truncPS T (∑ v : Fin (δ₁ + 1),
            mvToPS (c • (g v).1.1) * F_ps ^ v.1)) =
          c • leftMulSubst M_K (truncPS T (∑ v : Fin (δ₁ + 1), mvToPS (g v).1.1 * F_ps ^ v.1))
        have hsum : (∑ v : Fin (δ₁ + 1), mvToPS (c • (g v).1.1) * F_ps ^ v.1) =
            c • (∑ v : Fin (δ₁ + 1), mvToPS (g v).1.1 * F_ps ^ v.1) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun v _ => by rw [map_smul, smul_mul_assoc]
        rw [hsum, map_smul, map_smul] }
  let Φ : (Fin (δ₁ + 1) → W') →ₗ[F] (E_cod ⧸ I_cod) := I_cod.mkQ.comp Φ_raw
  -- Compare dimensions of domain and codomain of Φ
  let d_fun : ℕ → ℕ → ℕ := boundedDegQuotientDim Qbar (polyRelationIdeal k b B α)
  have hW'_finrank : Module.finrank F W' = d_fun δ₁ δ₂ := by
    have hadd_W : Module.finrank F I_dom + Module.finrank F W' = Module.finrank F E_dom := by
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq I_dom W'
      rw [hW'_compl.sup_eq_top, hW'_compl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
      exact h1.symm
    have hadd_Q : Module.finrank F (E_dom ⧸ I_dom) + Module.finrank F I_dom =
        Module.finrank F E_dom := Submodule.finrank_quotient_add_finrank I_dom
    have hbase := hdim δ₁ δ₂
    change Module.finrank F (E_dom ⧸ I_dom) = d_fun δ₁ δ₂ at hbase
    omega
  have hdom_fr : Module.finrank F (Fin (δ₁ + 1) → W') = (δ₁ + 1) * d_fun δ₁ δ₂ := by
    have : Module.Free F W' := Module.Free.of_divisionRing F W'
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hW'_finrank]
  have hcod_fr : Module.finrank F (E_cod ⧸ I_cod) = d_fun ((m + 1) * δ₁) (T - 1) :=
    hdim ((m + 1) * δ₁) (T - 1)
  have hlt_fr : Module.finrank F (E_cod ⧸ I_cod) < Module.finrank F (Fin (δ₁ + 1) → W') := by
    rw [hcod_fr, hdom_fr]
    have hd_dom : (d_fun δ₁ δ₂ : ℤ) = (c₁ : ℤ) * (δ₂ : ℤ) + b₁ := hlin δ₂ hδ₂_N₁
    have hd_T : (d_fun δ₁ (T - 1) : ℤ) = (c₁ : ℤ) * ((T - 1 : ℕ) : ℤ) + b₁ := hlin (T - 1) hTm1_N₁
    have hdouble : d_fun ((m + 1) * δ₁) (T - 1) ≤ K_m * d_fun δ₁ (T - 1) := by
      have h1 : d_fun ((m + 1) * δ₁) (T - 1) ≤ d_fun (2 ^ r * δ₁) (T - 1) :=
        boundedDegQuotientDim_mono_left _ (Nat.mul_le_mul_right δ₁ hm_le)
      have h2 := multideg_doubling_iter (polyRelationIdeal k b B α) r δ₁ (T - 1)
      have hcard : Fintype.card (Fin m × Fin m) = m * m := by simp [Fintype.card_prod]
      rw [hcard] at h2
      exact le_trans h1 h2
    have h4KT : 4 * K_m * T ≤ δ₁ * δ₂ := by
      dsimp only [T]
      exact Nat.mul_div_le (δ₁ * δ₂) (4 * K_m)
    have h2b : 2 * b₁.natAbs + 1 ≤ δ₂ := le_trans (le_max_right _ _) hδ₂_M
    have h2bT : 2 * b₁.natAbs + 1 ≤ T - 1 := le_trans (le_max_right _ _) hTm1_M
    have hdom_lower : (c₁ : ℤ) * (δ₂ : ℤ) ≤ 2 * (d_fun δ₁ δ₂ : ℤ) := by
      have hb_ge : -(b₁.natAbs : ℤ) ≤ b₁ := neg_abs_le b₁ |> fun h => by
        simpa [Int.natCast_natAbs] using h
      have hc1_ge : (1 : ℤ) ≤ (c₁ : ℤ) := by exact_mod_cast hc₁
      have hδ2_ge : (2 * b₁.natAbs + 1 : ℤ) ≤ (δ₂ : ℤ) := by exact_mod_cast h2b
      nlinarith
    have hT_upper : (d_fun δ₁ (T - 1) : ℤ) ≤ 2 * (c₁ : ℤ) * (T : ℤ) := by
      have hb_le : b₁ ≤ (b₁.natAbs : ℤ) := le_abs_self b₁ |> fun h => by
        simpa [Int.natCast_natAbs] using h
      have hc1_ge : (1 : ℤ) ≤ (c₁ : ℤ) := by exact_mod_cast hc₁
      have hTm1_cast : ((T - 1 : ℕ) : ℤ) = (T : ℤ) - 1 := by omega
      have hT_ge : (2 * b₁.natAbs + 1 : ℤ) ≤ (T : ℤ) - 1 := by
        have : (2 * b₁.natAbs + 1 : ℤ) ≤ ((T - 1 : ℕ) : ℤ) := by exact_mod_cast h2bT
        omega
      nlinarith
    have hstrict : (2 : ℤ) * (d_fun ((m + 1) * δ₁) (T - 1) : ℤ) <
        (2 : ℤ) * (((δ₁ + 1) * d_fun δ₁ δ₂ : ℕ) : ℤ) := by
      have hdouble_z : (d_fun ((m + 1) * δ₁) (T - 1) : ℤ) ≤ (K_m : ℤ) * (d_fun δ₁ (T - 1) : ℤ) := by
        exact_mod_cast hdouble
      have h4KT_z : 4 * (K_m : ℤ) * (T : ℤ) ≤ (δ₁ : ℤ) * (δ₂ : ℤ) := by exact_mod_cast h4KT
      have hc1_pos : (0 : ℤ) < (c₁ : ℤ) := by exact_mod_cast hc₁
      have hδ2_pos : (0 : ℤ) < (δ₂ : ℤ) := by omega
      have hKm_nn : (0 : ℤ) ≤ (K_m : ℤ) := Nat.cast_nonneg _
      have h1 : (2 : ℤ) * (d_fun ((m + 1) * δ₁) (T - 1) : ℤ) ≤ (c₁ : ℤ) * (δ₁ : ℤ) * (δ₂ : ℤ) := by
        nlinarith
      have h2 : (c₁ : ℤ) * (δ₁ : ℤ) * (δ₂ : ℤ) < (c₁ : ℤ) * ((δ₁ : ℤ) + 1) * (δ₂ : ℤ) := by
        nlinarith
      have h3 : (c₁ : ℤ) * ((δ₁ : ℤ) + 1) * (δ₂ : ℤ) ≤
          (2 : ℤ) * (((δ₁ + 1) * d_fun δ₁ δ₂ : ℕ) : ℤ) := by
        push_cast
        nlinarith
      linarith
    omega
  -- Non-trivial kernel of Φ by rank-nullity
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective Φ := by
      intro x y hxy
      have hsub : x - y ∈ LinearMap.ker Φ := by
        rw [LinearMap.mem_ker]
        have hxy0 : x - y + y = x := by
          funext v; apply Subtype.ext; apply Subtype.ext
          exact sub_add_cancel (x v).1.1 (y v).1.1
        have hxy' : Φ (x - y) + Φ y = Φ x := by
          rw [← Φ.map_add, hxy0]
        rw [hxy] at hxy'
        exact add_right_cancel (hxy'.trans (zero_add (Φ y)).symm)
      rw [hbot, Submodule.mem_bot] at hsub
      funext v; apply Subtype.ext; apply Subtype.ext
      exact sub_eq_zero.mp (congrArg (fun g : Fin (δ₁ + 1) → W' => (g v).1.1) hsub)
    have : FiniteDimensional F (E_cod ⧸ I_cod) :=
      Module.Finite.of_surjective I_cod.mkQ (Submodule.mkQ_surjective I_cod)
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨g, hg_ker, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  refine ⟨fun v => (g v).1.1, ?_, fun v => (g v).1.2, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hg_ne
    funext v
    exact Subtype.ext (Subtype.ext (hall v))
  · intro v hv_ne hv_mem
    have hmem_I : (g v).1 ∈ I_dom := hv_mem
    have hmem_W : (g v).1 ∈ W' := (g v).2
    have hbot : (g v).1 ∈ I_dom ⊓ W' := ⟨hmem_I, hmem_W⟩
    rw [hW'_compl.inf_eq_bot, Submodule.mem_bot] at hbot
    exact hv_ne (congrArg Subtype.val hbot)
  · rw [LinearMap.mem_ker] at hg_ker
    have hmem : Φ_raw g ∈ I_cod := (Submodule.Quotient.mk_eq_zero I_cod).mp hg_ker
    exact hmem

end StepAF

/-! ## Section 4: Part 4 — Steps (UB), (NV), (LB) and Main Theorem `key_lemma_F_Theta_eq_zero` -/

section MainTheorem

/-- Helper: a `Qbar →+* ℂ_[p]` ring homomorphism restricts to a `ℚ`-algebra homomorphism
`K₀ →ₐ[ℚ] ℂ_[p]` on any `K₀ : IntermediateField ℚ Qbar`. -/
noncomputable def restrictToRatAlgHom {p : ℕ} [Fact p.Prime] (ι_p : Qbar →+* ℂ_[p])
    (K₀ : IntermediateField ℚ Qbar) : K₀ →ₐ[ℚ] ℂ_[p] :=
  { toRingHom := ι_p.comp (algebraMap K₀ Qbar)
    commutes' := fun q => by
      change ι_p (algebraMap K₀ Qbar (algebraMap ℚ K₀ q)) = algebraMap ℚ ℂ_[p] q
      rw [← IsScalarTower.algebraMap_apply ℚ K₀ Qbar q]
      exact map_ratCast ι_p q }

/-- Part 1 + Part 2 packaged cleanly: constructs the relation matrix local analytic realization
`ϕ_an`, normalization `M`, shifted matrices `Θ_shift`, functional invariance, shift-invariant
relation vanishing, and single-disk uniform Gauss-norm bound. -/
private lemma exists_local_branch_and_theta
    {p k m : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (hm : 1 ≤ m)
    (ι_p : Qbar →+* ℂ_[p])
    (b : Polynomial Qbar) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar))
    (f : Fin m → PowerSeries Qbar) (R : ℝ) (α : Qbar) (τ : Fin m → Qbar)
    (hb : b ≠ 0)
    (hconv : ∀ i, ConvergesOnPadicDisk p R ((f i).map ι_p))
    (hsys : ∀ i, (b : PowerSeries Qbar) * f i =
      ∑ j : Fin m, (B i j : PowerSeries Qbar) *
        PowerSeries.expand k (by omega) (f j))
    (hα_ne : α ≠ 0) (hα_lt : ‖ι_p α‖ < min R 1)
    (hreg : ∀ n : ℕ, b.eval (α ^ (k ^ n)) ≠ 0 ∧ B.det.eval (α ^ (k ^ n)) ≠ 0)
    (hval : ∑ i : Fin m, ι_p (τ i) * evalPadic ((f i).map ι_p) (ι_p α) = 0) :
    ∃ (n₀ d : ℕ) (P : Polynomial (Polynomial Qbar))
      (q_ϕ : Polynomial Qbar)
      (c_ϕ : Fin m → Fin m → Fin d → Polynomial Qbar)
      (η₀ : Qbar)
      (M : Matrix (Fin m) (Fin m) Qbar)
      (φtilde : PowerSeries ℂ_[p])
      (ϕ_an : Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p]))
      (ρ C₁ : ℝ),
      let ξ : Qbar := α ^ (k ^ n₀)
      let Θ₀ : Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p]) := M.map (PowerSeries.C.comp ι_p) * ϕ_an
      let Θ_shift : ℕ → Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p]) :=
        fun j => Θ₀ * iteratedAnalyticMatrix k ι_p b B ξ j
      let F₀ : PowerSeries ℂ_[p] :=
        ∑ i : Fin m, ∑ j : Fin m,
          PowerSeries.C (ι_p (τ i)) * Θ₀ i j * taylorShift (ι_p ξ) ((f j).map ι_p)
      1 ≤ d ∧
      P.Monic ∧
      q_ϕ.eval ξ ≠ 0 ∧
      φtilde = (branchSeries P ξ η₀).map ι_p ∧
      PowerSeries.constantCoeff φtilde = ι_p η₀ ∧
      evalBivarSeries (P.map (Polynomial.mapRingHom ι_p))
        ((Polynomial.C (ι_p ξ) + Polynomial.X : Polynomial ℂ_[p]) : PowerSeries ℂ_[p])
        φtilde = 0 ∧
      (∀ i j : Fin m,
        (((q_ϕ.comp (Polynomial.C ξ + Polynomial.X)).map ι_p : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) *
          ϕ_an i j =
        ∑ r : Fin d,
          ((((c_ϕ i j r).comp (Polynomial.C ξ + Polynomial.X)).map ι_p : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) *
            φtilde ^ r.1) ∧
      (∀ i j : Fin m,
        PowerSeries.constantCoeff (Θ₀ i j) = ι_p (iteratedMahlerMatrix k b B α n₀ i j)) ∧
      (∀ (j : ℕ) (a c : Fin m),
        PowerSeries.constantCoeff (Θ_shift j a c) = ι_p (iteratedMahlerMatrix k b B α (n₀ + j) a c)) ∧
      (∀ j : ℕ,
        ∑ a : Fin m, ∑ c : Fin m,
          PowerSeries.C (ι_p (τ a)) * Θ_shift j a c *
            substShiftPow (ι_p ξ) (k ^ j) ((f c).map ι_p) = F₀) ∧
      PowerSeries.constantCoeff F₀ = 0 ∧
      (∀ P_rel ∈ polyRelationIdeal k b B α, ∀ j : ℕ,
        MvPolynomial.eval₂ (PowerSeries.C.comp ι_p)
          (Sum.elim
            (fun ij : Fin m × Fin m => (ϕ_an * iteratedAnalyticMatrix k ι_p b B ξ j) ij.1 ij.2)
            (fun _ : Unit =>
              (((Polynomial.C (ι_p ξ) + Polynomial.X) ^ (k ^ j) : Polynomial ℂ_[p]) :
                PowerSeries ℂ_[p])))
          P_rel = 0) ∧
      0 < ρ ∧ ρ < ‖ι_p ξ‖ ∧ 1 ≤ C₁ ∧
      (∀ (j : ℕ) (a c : Fin m),
        InTateAlgebra ρ (Θ_shift j a c) ∧ gaussNorm ρ (Θ_shift j a c) ≤ C₁ ^ (k ^ j)) := by
  classical
  have hα_ι_ne : ι_p α ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors ι_p ι_p.injective (mem_nonZeroDivisors_of_ne_zero hα_ne)
  have hα0 : 0 < ‖ι_p α‖ := norm_pos_iff.mpr hα_ι_ne
  have hα1 : ‖ι_p α‖ < 1 := lt_of_lt_of_le hα_lt (min_le_right _ _)
  obtain ⟨ϕ, φ, d, P, Δ_P, q_ϕ, q_det, c_ϕ, c_det, n₀,
    hϕ_det, hshift, _, hP_monic, hP_irred, _, hd_pos, _, hP_eval_φ,
    _, _, _, hspec_sep, hc_ϕ, hc_det, hΔ_ξ, hq_ϕ_ξ, hq_det_ξ⟩ :=
    exists_relation_matrix_and_primitive hk hm ι_p b B α hα0 hα1 hreg
  let ξ : Qbar := α ^ (k ^ n₀)
  have hξ_norm_le_α : ‖ι_p ξ‖ ≤ ‖ι_p α‖ := by
    dsimp only [ξ]
    rw [map_pow, norm_pow]
    calc
      ‖ι_p α‖ ^ (k ^ n₀) ≤ ‖ι_p α‖ ^ 1 :=
        pow_le_pow_of_le_one hα0.le hα1.le (Nat.one_le_pow n₀ k (by omega))
      _ = ‖ι_p α‖ := pow_one _
  have hξ0 : 0 < ‖ι_p ξ‖ := by
    dsimp only [ξ]; rw [map_pow, norm_pow]; exact pow_pos hα0 _
  have hξ_lt : ‖ι_p ξ‖ < min R 1 := lt_of_le_of_lt hξ_norm_le_α hα_lt
  have hξ1 : ‖ι_p ξ‖ < 1 := lt_of_lt_of_le hξ_lt (min_le_right _ _)
  have hξ_reg : ∀ j : ℕ, b.eval (ξ ^ (k ^ j)) ≠ 0 := by
    intro j
    have hpow : ξ ^ (k ^ j) = α ^ (k ^ (n₀ + j)) := by
      dsimp only [ξ]; rw [← pow_mul, ← pow_add]
    rw [hpow]
    exact (hreg (n₀ + j)).1
  have hξ_scal : ∀ j : ℕ, (iteratedScalarPoly k b j).eval ξ ≠ 0 := by
    intro j
    rw [eval_iteratedScalarPoly, iteratedScalar, Finset.prod_ne_zero_iff]
    intro t _
    exact hξ_reg t
  -- Obtain simple root η₀ of P(ξ, T) and local analytic embedding σ : Oξ[φ] ↪ PowerSeries ℂ_[p]
  obtain ⟨_, η₀, hroot, hsimple⟩ := hspec_sep ξ hΔ_ξ
  have hP_irred_rat : Irreducible (P.map (algebraMap (Polynomial Qbar) (RatFunc Qbar))) :=
    (hP_monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc Qbar)).mp hP_irred
  have hP_root_rat :
      Polynomial.aeval φ (P.map (algebraMap (Polynomial Qbar) (RatFunc Qbar))) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.eval₂_eq_eval_map]
    exact hP_eval_φ
  let Oξ := localRingAt Qbar ξ
  let Oξφ := Algebra.adjoin Oξ ({φ} : Set RatQbarAlgClos)
  obtain ⟨(σ : Oξφ →+* PowerSeries ℂ_[p]), _, hσ_Oξ, hσ_X, hσ_φ, _, hconst_φ, hσ_tate⟩ :=
    padic_branch_embed_injective ι_p P φ hP_monic hP_irred_rat hP_root_rat ξ η₀ hroot hsimple
  let φtilde : PowerSeries ℂ_[p] := (branchSeries P ξ η₀).map ι_p
  -- Helper: clear-denominator element in Oξφ
  have hq_rat_ne : ∀ q : Polynomial Qbar, q.eval ξ ≠ 0 →
      polyToRatQbarAlgClos q ≠ 0 := by
    intro q hq h0
    have hq0 : q = 0 := polyToRatQbarAlgClos_injective (by simpa using h0)
    rw [hq0, Polynomial.eval_zero] at hq
    exact hq rfl
  let mkDivOξφ : ∀ (g h : Polynomial Qbar) (_hh : h.eval ξ ≠ 0), Oξφ :=
    fun g h hh =>
      ⟨algebraMap Oξ RatQbarAlgClos
        ⟨algebraMap (Polynomial Qbar) (RatFunc Qbar) g /
          algebraMap (Polynomial Qbar) (RatFunc Qbar) h, div_mem_localRingAt g h hh⟩,
        Subalgebra.algebraMap_mem Oξφ _⟩
  let φ_Oξφ : Oξφ := ⟨φ, Algebra.subset_adjoin (Set.mem_singleton φ)⟩
  have hσ_φ' : σ φ_Oξφ = φtilde := hσ_φ
  have hσ_Oξ' : ∀ r : Oξ,
      σ ⟨algebraMap Oξ RatQbarAlgClos r, Subalgebra.algebraMap_mem Oξφ r⟩ =
        localEmbed ι_p ξ r := hσ_Oξ
  let ϕ_Oξφ : Matrix (Fin m) (Fin m) Oξφ :=
    Matrix.of fun i j => ∑ r : Fin d, mkDivOξφ (c_ϕ i j r) q_ϕ hq_ϕ_ξ * φ_Oξφ ^ r.1
  have hϕ_Oξφ_val : ∀ i j : Fin m, (ϕ_Oξφ i j).1 = ϕ i j := by
    intro i j
    apply mul_left_cancel₀ (hq_rat_ne q_ϕ hq_ϕ_ξ)
    rw [hc_ϕ i j]
    have hval_ent : (ϕ_Oξφ i j).1 =
        ∑ r : Fin d,
          (polyToRatQbarAlgClos (c_ϕ i j r) / polyToRatQbarAlgClos q_ϕ) * φ ^ r.1 := by
      change Oξφ.val (∑ r : Fin d, mkDivOξφ (c_ϕ i j r) q_ϕ hq_ϕ_ξ * φ_Oξφ ^ r.1) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, map_pow]
      congr 1
      change algebraMap (RatFunc Qbar) RatQbarAlgClos
        (algebraMap (Polynomial Qbar) (RatFunc Qbar) (c_ϕ i j r) /
          algebraMap (Polynomial Qbar) (RatFunc Qbar) q_ϕ) = _
      rw [map_div₀]
      rfl
    rw [hval_ent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_assoc, mul_div_cancel₀ _ (hq_rat_ne q_ϕ hq_ϕ_ξ)]
  let ϕ_an : Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p]) := Matrix.of fun i j => σ (ϕ_Oξφ i j)
  -- Polynomial representation identity for ϕ_an
  have hϕ_an_rep : ∀ i j : Fin m,
      polyShiftSeries ι_p ξ q_ϕ * ϕ_an i j =
        ∑ r : Fin d, polyShiftSeries ι_p ξ (c_ϕ i j r) * φtilde ^ r.1 := by
    intro i j
    have hσ_ent : ϕ_an i j =
        ∑ r : Fin d,
          polyShiftSeries ι_p ξ (c_ϕ i j r) * (polyShiftSeries ι_p ξ q_ϕ)⁻¹ * φtilde ^ r.1 := by
      change σ (∑ r : Fin d, mkDivOξφ (c_ϕ i j r) q_ϕ hq_ϕ_ξ * φ_Oξφ ^ r.1) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, map_pow, hσ_φ']
      congr 1
      exact (hσ_Oξ' _).trans (localEmbed_div ι_p (c_ϕ i j r) q_ϕ hq_ϕ_ξ)
    have hq_c0 : PowerSeries.constantCoeff (polyShiftSeries ι_p ξ q_ϕ) ≠ 0 := by
      rw [polyShiftSeries_constantCoeff]
      exact map_ne_zero_of_mem_nonZeroDivisors ι_p ι_p.injective
        (mem_nonZeroDivisors_of_ne_zero hq_ϕ_ξ)
    rw [hσ_ent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    calc
      polyShiftSeries ι_p ξ q_ϕ *
          (polyShiftSeries ι_p ξ (c_ϕ i j r) * (polyShiftSeries ι_p ξ q_ϕ)⁻¹ * φtilde ^ r.1)
          = polyShiftSeries ι_p ξ (c_ϕ i j r) *
              (polyShiftSeries ι_p ξ q_ϕ * (polyShiftSeries ι_p ξ q_ϕ)⁻¹) * φtilde ^ r.1 := by ring
      _ = polyShiftSeries ι_p ξ (c_ϕ i j r) * φtilde ^ r.1 := by
            rw [PowerSeries.mul_inv_cancel _ hq_c0, mul_one]
  -- Evaluate ϕ_an at u = 0 to get ϕ_ξ ∈ GL_m(Qbar) and define M := A_{n₀}(α) * ϕ_ξ⁻¹
  let ϕ_ξ : Matrix (Fin m) (Fin m) Qbar :=
    Matrix.of fun i j => (q_ϕ.eval ξ)⁻¹ * ∑ r : Fin d, (c_ϕ i j r).eval ξ * η₀ ^ r.1
  have hϕ_an_const : ∀ i j : Fin m, PowerSeries.constantCoeff (ϕ_an i j) = ι_p (ϕ_ξ i j) := by
    intro i j
    have hq_ne : ι_p (q_ϕ.eval ξ) ≠ 0 :=
      map_ne_zero_of_mem_nonZeroDivisors ι_p ι_p.injective (mem_nonZeroDivisors_of_ne_zero hq_ϕ_ξ)
    have h0 := congrArg PowerSeries.constantCoeff (hϕ_an_rep i j)
    rw [map_mul, polyShiftSeries_constantCoeff, map_sum] at h0
    have hsum : (∑ r : Fin d,
        PowerSeries.constantCoeff (polyShiftSeries ι_p ξ (c_ϕ i j r) * φtilde ^ r.1)) =
        ι_p (∑ r : Fin d, (c_ϕ i j r).eval ξ * η₀ ^ r.1) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, map_pow, polyShiftSeries_constantCoeff]
      have hφ0 : PowerSeries.constantCoeff φtilde = ι_p η₀ := by
        simpa only [φtilde, ← hσ_φ] using hconst_φ
      rw [hφ0, map_mul, map_pow]
    rw [hsum] at h0
    apply mul_left_cancel₀ hq_ne
    dsimp only [ϕ_ξ]
    rw [h0, Matrix.of_apply, map_mul, map_inv₀, mul_inv_cancel_left₀ hq_ne]
  have hϕ_ξ_det_ne : ϕ_ξ.det ≠ 0 := by
    let det_inv_Oξφ : Oξφ :=
      ∑ r : Fin d, mkDivOξφ (c_det r) q_det hq_det_ξ * φ_Oξφ ^ r.1
    have hdet_inv_val : det_inv_Oξφ.1 = (ϕ.det)⁻¹ := by
      apply mul_left_cancel₀ (hq_rat_ne q_det hq_det_ξ)
      rw [hc_det]
      have hval_det : det_inv_Oξφ.1 =
          ∑ r : Fin d,
            (polyToRatQbarAlgClos (c_det r) / polyToRatQbarAlgClos q_det) * φ ^ r.1 := by
        change Oξφ.val (∑ r : Fin d, mkDivOξφ (c_det r) q_det hq_det_ξ * φ_Oξφ ^ r.1) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_mul, map_pow]
        congr 1
        change algebraMap (RatFunc Qbar) RatQbarAlgClos
          (algebraMap (Polynomial Qbar) (RatFunc Qbar) (c_det r) /
            algebraMap (Polynomial Qbar) (RatFunc Qbar) q_det) = _
        rw [map_div₀]
        rfl
      rw [hval_det, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_assoc, mul_div_cancel₀ _ (hq_rat_ne q_det hq_det_ξ)]
    have hprod_one : ϕ_Oξφ.det * det_inv_Oξφ = 1 := by
      apply Subtype.ext
      change Oξφ.val (ϕ_Oξφ.det * det_inv_Oξφ) = 1
      rw [map_mul, AlgHom.map_det]
      change (ϕ_Oξφ.map Oξφ.val).det * det_inv_Oξφ.1 = 1
      rw [hdet_inv_val]
      have hmat : ϕ_Oξφ.map Oξφ.val = ϕ := by
        ext i j; exact hϕ_Oξφ_val i j
      rw [hmat, mul_inv_cancel₀ hϕ_det]
    have hconst_one := congrArg (PowerSeries.constantCoeff.comp σ) hprod_one
    rw [map_mul, map_one] at hconst_one
    have hdet_lhs : (PowerSeries.constantCoeff.comp σ) ϕ_Oξφ.det = ι_p ϕ_ξ.det := by
      rw [RingHom.map_det, RingHom.map_det]
      congr 1
      ext i j
      exact hϕ_an_const i j
    rw [hdet_lhs] at hconst_one
    intro h0
    rw [h0, map_zero, zero_mul] at hconst_one
    exact zero_ne_one hconst_one
  let M : Matrix (Fin m) (Fin m) Qbar := iteratedMahlerMatrix k b B α n₀ * ϕ_ξ⁻¹
  let Θ₀ : Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p]) := M.map (PowerSeries.C.comp ι_p) * ϕ_an
  have hΘ₀_const : ∀ i j : Fin m,
      PowerSeries.constantCoeff (Θ₀ i j) = ι_p (iteratedMahlerMatrix k b B α n₀ i j) := by
    intro i j
    have hmul_inv : M * ϕ_ξ = iteratedMahlerMatrix k b B α n₀ := by
      dsimp only [M]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hϕ_ξ_det_ne),
        Matrix.mul_one]
    have hM_c : (M.map (PowerSeries.C.comp ι_p)).map PowerSeries.constantCoeff = M.map ι_p := by
      ext a c; simp
    have hϕ_c : ϕ_an.map PowerSeries.constantCoeff = ϕ_ξ.map ι_p := by
      ext a c; exact hϕ_an_const a c
    have hc : Θ₀.map PowerSeries.constantCoeff = (M * ϕ_ξ).map ι_p := by
      dsimp only [Θ₀]
      rw [Matrix.map_mul, hM_c, hϕ_c, ← Matrix.map_mul]
    have hent := congrArg (fun W : Matrix (Fin m) (Fin m) ℂ_[p] => W i j) hc
    rw [hmul_inv] at hent
    simpa [Matrix.map_apply] using hent
  have hφtilde_const : PowerSeries.constantCoeff φtilde = ι_p η₀ := by
    simpa only [φtilde, ← hσ_φ] using hconst_φ
  have hφtilde_solves :
      evalBivarSeries (P.map (Polynomial.mapRingHom ι_p))
        ((Polynomial.C (ι_p ξ) + Polynomial.X : Polynomial ℂ_[p]) : PowerSeries ℂ_[p])
        φtilde = 0 := by
    have h0 := congrArg (PowerSeries.map ι_p) (padic_branch_solves_poly P ξ η₀ hroot hsimple)
    rw [map_zero, map_evalBivarSeries] at h0
    have hx : (((Polynomial.C ξ + Polynomial.X : Polynomial Qbar) : PowerSeries Qbar)).map ι_p =
        ((Polynomial.C (ι_p ξ) + Polynomial.X : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) := by
      rw [powerSeries_map_coe_poly, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X]
    rwa [hx] at h0
  have hϕ_an_rep_target : ∀ i j : Fin m,
      (((q_ϕ.comp (Polynomial.C ξ + Polynomial.X)).map ι_p : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) *
        ϕ_an i j =
      ∑ r : Fin d,
        ((((c_ϕ i j r).comp (Polynomial.C ξ + Polynomial.X)).map ι_p : Polynomial ℂ_[p]) :
          PowerSeries ℂ_[p]) *
          φtilde ^ r.1 := by
    intro i j
    simpa only [polyShiftSeries_apply, polyShiftHom_apply] using hϕ_an_rep i j
  let F₀ : PowerSeries ℂ_[p] :=
    ∑ i : Fin m, ∑ j : Fin m,
      PowerSeries.C (ι_p (τ i)) * Θ₀ i j * taylorShift (ι_p ξ) ((f j).map ι_p)
  let Θ_shift : ℕ → Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p]) :=
    fun j => Θ₀ * iteratedAnalyticMatrix k ι_p b B ξ j
  have hΘ_const : ∀ (j : ℕ) (a c : Fin m),
      PowerSeries.constantCoeff (Θ_shift j a c) = ι_p (iteratedMahlerMatrix k b B α (n₀ + j) a c) := by
    intro j a c
    have hΘ₀_c : Θ₀.map PowerSeries.constantCoeff = (iteratedMahlerMatrix k b B α n₀).map ι_p := by
      ext x y; exact hΘ₀_const x y
    have hA_c : (iteratedAnalyticMatrix k ι_p b B ξ j).map PowerSeries.constantCoeff =
        (iteratedMahlerMatrix k b B ξ j).map ι_p := by
      ext x y; exact iteratedAnalyticMatrix_constantCoeff k ι_p b B ξ j x y
    have hmap : (Θ_shift j).map PowerSeries.constantCoeff =
        (iteratedMahlerMatrix k b B α (n₀ + j)).map ι_p := by
      dsimp only [Θ_shift]
      rw [Matrix.map_mul, hΘ₀_c, hA_c, ← Matrix.map_mul, ← iteratedMahlerMatrix_add]
    have hent := congrArg (fun W : Matrix (Fin m) (Fin m) ℂ_[p] => W a c) hmap
    simpa [Matrix.map_apply] using hent
  have hF_inv : ∀ j : ℕ,
      ∑ a : Fin m, ∑ c : Fin m,
        PowerSeries.C (ι_p (τ a)) * Θ_shift j a c *
          substShiftPow (ι_p ξ) (k ^ j) ((f c).map ι_p) = F₀ := by
    intro j
    have hiter := taylorShift_iterated_mahler hk ι_p b B f R ξ hconv hsys hξ_lt hξ_reg j
    dsimp only [F₀]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hlhs :
        ∑ c : Fin m, PowerSeries.C (ι_p (τ a)) * Θ_shift j a c *
            substShiftPow (ι_p ξ) (k ^ j) ((f c).map ι_p) =
          ∑ c : Fin m, ∑ l : Fin m,
            PowerSeries.C (ι_p (τ a)) * Θ₀ a l *
              (iteratedAnalyticMatrix k ι_p b B ξ j l c *
                substShiftPow (ι_p ξ) (k ^ j) ((f c).map ι_p)) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Θ_shift, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum, ← hiter l]
  have hF₀_const : PowerSeries.constantCoeff F₀ = 0 := by
    dsimp only [F₀]
    rw [map_sum]
    have hsum :
        (∑ a : Fin m, PowerSeries.constantCoeff
          (∑ c : Fin m, PowerSeries.C (ι_p (τ a)) * Θ₀ a c *
            taylorShift (ι_p ξ) ((f c).map ι_p))) =
        ∑ a : Fin m, ι_p (τ a) * evalPadic ((f a).map ι_p) (ι_p α) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_sum, evalPadic_iterated_mahler hk ι_p b B f R α hconv hsys hα_lt hreg n₀ a,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, map_mul, PowerSeries.constantCoeff_C, hΘ₀_const a c,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, taylorShift, substShiftPow_coeff_zero]
      simp only [pow_one]
      rw [mul_assoc]
      rfl
    rw [hsum, hval]
  have hrel_an : ∀ P_rel ∈ polyRelationIdeal k b B α, ∀ j : ℕ,
      MvPolynomial.eval₂ (PowerSeries.C.comp ι_p)
        (Sum.elim
          (fun ij : Fin m × Fin m => (ϕ_an * iteratedAnalyticMatrix k ι_p b B ξ j) ij.1 ij.2)
          (fun _ : Unit =>
            (((Polynomial.C (ι_p ξ) + Polynomial.X) ^ (k ^ j) : Polynomial ℂ_[p]) :
              PowerSeries ℂ_[p])))
        P_rel = 0 := by
    intro P_rel hP_rel j
    let cToOξφ : Qbar →+* Oξφ :=
      { toFun := fun c =>
          ⟨algebraMap Oξ RatQbarAlgClos (polyToLocalRingAt Qbar ξ (Polynomial.C c)),
            Subalgebra.algebraMap_mem Oξφ _⟩
        map_one' := by apply Subtype.ext; simp
        map_zero' := by apply Subtype.ext; simp
        map_add' := fun x y => by apply Subtype.ext; simp
        map_mul' := fun x y => by apply Subtype.ext; simp }
    let X_Oξφ : Oξφ :=
      ⟨algebraMap (RatFunc Qbar) RatQbarAlgClos RatFunc.X,
        Subalgebra.algebraMap_mem Oξφ (⟨RatFunc.X, X_mem_localRingAt ξ⟩ : Oξ)⟩
    let A_Oξφ : Matrix (Fin m) (Fin m) Oξφ :=
      Matrix.of fun a c =>
        mkDivOξφ (iteratedPolyMatrixPoly k B j a c) (iteratedScalarPoly k b j) (hξ_scal j)
    let Ψ_Oξφ : Matrix (Fin m) (Fin m) Oξφ := ϕ_Oξφ * A_Oξφ
    have hval_zero :
        MvPolynomial.eval₂ cToOξφ
          (Sum.elim (fun ij => Ψ_Oξφ ij.1 ij.2) (fun _ => X_Oξφ ^ (k ^ j))) P_rel = 0 := by
      apply Subtype.ext
      change Oξφ.val.toRingHom (MvPolynomial.eval₂ cToOξφ
        (Sum.elim (fun ij => Ψ_Oξφ ij.1 ij.2) (fun _ => X_Oξφ ^ (k ^ j))) P_rel) = 0
      rw [MvPolynomial.hom_eval₂, ← hshift P_rel hP_rel j]
      refine congrArg₂ (fun g v => MvPolynomial.eval₂ g v P_rel)
        (RingHom.ext fun _ => rfl) (funext fun w => ?_)
      cases w with
      | inl ij =>
        simp only [Sum.elim_inl, Ψ_Oξφ, Matrix.mul_apply, map_sum, map_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        · exact hϕ_Oξφ_val ij.1 t
        · change algebraMap (RatFunc Qbar) RatQbarAlgClos
            (algebraMap (Polynomial Qbar) (RatFunc Qbar) (iteratedPolyMatrixPoly k B j t ij.2) /
              algebraMap (Polynomial Qbar) (RatFunc Qbar) (iteratedScalarPoly k b j)) = _
          simp only [iteratedRatMahlerMatrix, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
            div_eq_mul_inv, mul_comm]
      | inr u =>
        rcases u with ⟨⟩
        simp [X_Oξφ]
    have hσ_zero := congrArg σ hval_zero
    rw [map_zero, MvPolynomial.hom_eval₂] at hσ_zero
    rw [← hσ_zero]
    refine congrArg₂ (fun g v => MvPolynomial.eval₂ g v P_rel) ?_ (funext fun w => ?_)
    · apply RingHom.ext
      intro c
      change PowerSeries.C (ι_p c) =
        σ ⟨algebraMap Oξ RatQbarAlgClos (polyToLocalRingAt Qbar ξ (Polynomial.C c)),
          Subalgebra.algebraMap_mem Oξφ _⟩
      rw [hσ_Oξ']
      exact ((localEmbed_algebraMap ι_p ξ (Polynomial.C c)).trans (polyShiftSeries_C ι_p ξ c)).symm
    · cases w with
      | inl ij =>
        simp only [Sum.elim_inl, Ψ_Oξφ, Matrix.mul_apply, map_sum, map_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        have hA_ent : σ (A_Oξφ t ij.2) = iteratedAnalyticMatrix k ι_p b B ξ j t ij.2 := by
          change σ (mkDivOξφ (iteratedPolyMatrixPoly k B j t ij.2) (iteratedScalarPoly k b j)
            (hξ_scal j)) = _
          rw [hσ_Oξ', localEmbed_div ι_p (iteratedPolyMatrixPoly k B j t ij.2)
            (iteratedScalarPoly k b j) (hξ_scal j)]
          simp [iteratedAnalyticMatrix, mul_comm]
        exact hA_ent.symm
      | inr u =>
        rcases u with ⟨⟩
        simp only [Sum.elim_inr, map_pow]
        have hσ_X' : σ X_Oξφ = PowerSeries.C (ι_p ξ) + PowerSeries.X := hσ_X
        have hX_eq : σ X_Oξφ =
            ((Polynomial.C (ι_p ξ) + Polynomial.X : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) := by
          rw [hσ_X', Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X]
        rw [hX_eq, Polynomial.coe_pow]
  have hΘ₀_tate : ∀ a c : Fin m, ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → InTateAlgebra ρ (Θ₀ a c) := by
    intro a c
    have hex : ∀ t ∈ (Finset.univ : Finset (Fin m)), ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
        ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → InTateAlgebra ρ (ϕ_an t c) :=
      fun t _ => hσ_tate (ϕ_Oξφ t c)
    obtain ⟨ρ₀, hρ₀, hall⟩ := exists_pos_forall_finset' Finset.univ hex
    refine ⟨ρ₀, hρ₀, fun ρ hρ hρlt => ?_⟩
    simp only [Θ₀, Matrix.mul_apply, Matrix.map_apply, RingHom.comp_apply]
    exact inTateAlgebra_sum hρ.le Finset.univ _ fun t _ =>
      inTateAlgebra_mul hρ (inTateAlgebra_C ρ _) (hall ρ hρ hρlt t (Finset.mem_univ t))
  obtain ⟨ρ, C₁, hρ_pos, hρ_lt_ξ, hC1_ge1, hΘ_bound⟩ :=
    exists_single_disk_theta_bound hk ι_p b hb B ξ hξ0 hξ1 hξ_reg Θ₀ hΘ₀_tate
  exact ⟨n₀, d, P, q_ϕ, c_ϕ, η₀, M, φtilde, ϕ_an, ρ, C₁,
    hd_pos, hP_monic, hq_ϕ_ξ, rfl, hφtilde_const, hφtilde_solves,
    hϕ_an_rep_target, hΘ₀_const, hΘ_const, hF_inv, hF₀_const, hrel_an,
    hρ_pos, hρ_lt_ξ, hC1_ge1, hΘ_bound⟩

/-- Part 3 + Part 4: given the local analytic realization and single-disk uniform Gauss-norm bound
from `exists_local_branch_and_theta`, proves that `F₀ = 0` via Steps (AF), (UB), (NV), (LB). -/
private lemma key_lemma_F₀_eq_zero
    {p k m : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (hm : 1 ≤ m)
    (ι_p : Qbar →+* ℂ_[p])
    (b : Polynomial Qbar) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar))
    (f : Fin m → PowerSeries Qbar) (R : ℝ) (α : Qbar) (τ : Fin m → Qbar)
    (hb : b ≠ 0)
    (hconv : ∀ i, ConvergesOnPadicDisk p R ((f i).map ι_p))
    (hsys : ∀ i, (b : PowerSeries Qbar) * f i =
      ∑ j : Fin m, (B i j : PowerSeries Qbar) *
        PowerSeries.expand k (by omega) (f j))
    (hα_ne : α ≠ 0) (hα_lt : ‖ι_p α‖ < min R 1)
    (hreg : ∀ n : ℕ, b.eval (α ^ (k ^ n)) ≠ 0 ∧ B.det.eval (α ^ (k ^ n)) ≠ 0)
    (n₀ : ℕ) (η₀ : Qbar) (M : Matrix (Fin m) (Fin m) Qbar)
    (ϕ_an : Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p])) (ρ C₁ : ℝ)
    (hΘ_const : ∀ (j : ℕ) (a c : Fin m),
      PowerSeries.constantCoeff
        ((M.map (PowerSeries.C.comp ι_p) * ϕ_an *
          iteratedAnalyticMatrix k ι_p b B (α ^ (k ^ n₀)) j) a c) =
        ι_p (iteratedMahlerMatrix k b B α (n₀ + j) a c))
    (hF_inv : ∀ j : ℕ,
      ∑ a : Fin m, ∑ c : Fin m,
        PowerSeries.C (ι_p (τ a)) *
          (M.map (PowerSeries.C.comp ι_p) * ϕ_an *
            iteratedAnalyticMatrix k ι_p b B (α ^ (k ^ n₀)) j) a c *
          substShiftPow (ι_p (α ^ (k ^ n₀))) (k ^ j) ((f c).map ι_p) =
        ∑ i : Fin m, ∑ l : Fin m,
          PowerSeries.C (ι_p (τ i)) *
            (M.map (PowerSeries.C.comp ι_p) * ϕ_an) i l *
            taylorShift (ι_p (α ^ (k ^ n₀))) ((f l).map ι_p))
    (hF₀_const : PowerSeries.constantCoeff
      (∑ i : Fin m, ∑ l : Fin m,
        PowerSeries.C (ι_p (τ i)) *
          (M.map (PowerSeries.C.comp ι_p) * ϕ_an) i l *
          taylorShift (ι_p (α ^ (k ^ n₀))) ((f l).map ι_p)) = 0)
    (hrel_an : ∀ P_rel ∈ polyRelationIdeal k b B α, ∀ j : ℕ,
      MvPolynomial.eval₂ (PowerSeries.C.comp ι_p)
        (Sum.elim
          (fun ij : Fin m × Fin m =>
            (ϕ_an * iteratedAnalyticMatrix k ι_p b B (α ^ (k ^ n₀)) j) ij.1 ij.2)
          (fun _ : Unit =>
            (((Polynomial.C (ι_p (α ^ (k ^ n₀))) + Polynomial.X) ^ (k ^ j) : Polynomial ℂ_[p]) :
              PowerSeries ℂ_[p])))
        P_rel = 0)
    (hρ_pos : 0 < ρ) (hρ_lt_ξ : ρ < ‖ι_p (α ^ (k ^ n₀))‖) (hC1_ge1 : 1 ≤ C₁)
    (hΘ_bound : ∀ (j : ℕ) (a c : Fin m),
      InTateAlgebra ρ
        ((M.map (PowerSeries.C.comp ι_p) * ϕ_an *
          iteratedAnalyticMatrix k ι_p b B (α ^ (k ^ n₀)) j) a c) ∧
      gaussNorm ρ
        ((M.map (PowerSeries.C.comp ι_p) * ϕ_an *
          iteratedAnalyticMatrix k ι_p b B (α ^ (k ^ n₀)) j) a c) ≤ C₁ ^ (k ^ j)) :
    ∑ i : Fin m, ∑ j : Fin m,
      PowerSeries.C (ι_p (τ i)) *
        (M.map (PowerSeries.C.comp ι_p) * ϕ_an) i j *
        taylorShift (ι_p (α ^ (k ^ n₀))) ((f j).map ι_p) = 0 := by
  classical
  let ξ : Qbar := α ^ (k ^ n₀)
  let Θ₀ : Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p]) := M.map (PowerSeries.C.comp ι_p) * ϕ_an
  let Θ_shift : ℕ → Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p]) :=
    fun j => Θ₀ * iteratedAnalyticMatrix k ι_p b B ξ j
  let F₀ : PowerSeries ℂ_[p] :=
    ∑ i : Fin m, ∑ j : Fin m,
      PowerSeries.C (ι_p (τ i)) * Θ₀ i j * taylorShift (ι_p ξ) ((f j).map ι_p)
  change F₀ = 0
  by_contra hF₀_ne
  have hα_ι_ne : ι_p α ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors ι_p ι_p.injective (mem_nonZeroDivisors_of_ne_zero hα_ne)
  have hα0 : 0 < ‖ι_p α‖ := norm_pos_iff.mpr hα_ι_ne
  have hα1 : ‖ι_p α‖ < 1 := lt_of_lt_of_le hα_lt (min_le_right _ _)
  have hξ_norm_le_α : ‖ι_p ξ‖ ≤ ‖ι_p α‖ := by
    dsimp only [ξ]
    rw [map_pow, norm_pow]
    calc
      ‖ι_p α‖ ^ (k ^ n₀) ≤ ‖ι_p α‖ ^ 1 :=
        pow_le_pow_of_le_one hα0.le hα1.le (Nat.one_le_pow n₀ k (by omega))
      _ = ‖ι_p α‖ := pow_one _
  have hξ0 : 0 < ‖ι_p ξ‖ := by
    dsimp only [ξ]; rw [map_pow, norm_pow]; exact pow_pos hα0 _
  have hξ_lt : ‖ι_p ξ‖ < min R 1 := lt_of_le_of_lt hξ_norm_le_α hα_lt
  have hξ1 : ‖ι_p ξ‖ < 1 := lt_of_lt_of_le hξ_lt (min_le_right _ _)
  -- Single fixed finite number field K₀
  obtain ⟨K₀, hK₀_fin, hα_K, _, hτ_K, hM_K, hb_K, hB_K, hf_K⟩ :=
    exists_coeff_number_field hk b hb B f α η₀ τ M hsys
  have : FiniteDimensional ℚ K₀ := hK₀_fin
  let ι_p_K : K₀ →ₐ[ℚ] ℂ_[p] := restrictToRatAlgHom ι_p K₀
  let α_K : K₀ := ⟨α, hα_K⟩
  let τ_K : Fin m → K₀ := fun i => ⟨τ i, hτ_K i⟩
  let M_K : Matrix (Fin m) (Fin m) K₀ := Matrix.of fun i j => ⟨M i j, hM_K i j⟩
  let b_K : Polynomial K₀ := liftPolyToK₀ K₀ b hb_K
  let B_K : Matrix (Fin m) (Fin m) (Polynomial K₀) :=
    Matrix.of fun i j => liftPolyToK₀ K₀ (B i j) (hB_K i j)
  let f_K : Fin m → PowerSeries K₀ := fun i =>
    PowerSeries.mk fun s => ⟨PowerSeries.coeff s (f i), hf_K s i⟩
  have hb_K_map : b_K.map (algebraMap K₀ Qbar) = b := map_liftPolyToK₀ K₀ b hb_K
  have hB_K_map : B_K.map (Polynomial.map (algebraMap K₀ Qbar)) = B :=
    Matrix.ext fun i j => map_liftPolyToK₀ K₀ (B i j) (hB_K i j)
  have hf_K_map : ∀ i : Fin m, (f_K i).map ι_p_K.toRingHom = (f i).map ι_p := by
    intro i; ext s; simp [f_K, ι_p_K, restrictToRatAlgHom]
  have hM_K_map : M_K.map (PowerSeries.C.comp ι_p_K.toRingHom) = M.map (PowerSeries.C.comp ι_p) := by
    ext i j; rfl
  have hb_K_reg : ∀ n : ℕ, b_K.eval (α_K ^ (k ^ n)) ≠ 0 := by
    intro n h0
    apply (hreg n).1
    have hmap := congrArg (algebraMap K₀ Qbar) h0
    rw [map_zero] at hmap
    have hα_pow : α ^ (k ^ n) = algebraMap K₀ Qbar (α_K ^ (k ^ n)) := by
      rw [map_pow]; rfl
    have hev : algebraMap K₀ Qbar (b_K.eval (α_K ^ (k ^ n))) = b.eval (α ^ (k ^ n)) := by
      rw [← hb_K_map, hα_pow, Polynomial.eval_map_apply]
    rwa [hev] at hmap
  -- =========================================================================
  -- Part 4 Setup: Uniform Constants c₂ (Step UB) and c₃ (Step LB)
  -- =========================================================================
  let r₁ : ℝ := (‖ι_p ξ‖ + min R 1) / 2
  have hξ_lt_r₁ : ‖ι_p ξ‖ < r₁ := by dsimp only [r₁]; linarith
  have hr₁_pos : 0 < r₁ := lt_trans hξ0 hξ_lt_r₁
  have hr₁_lt_min : r₁ < min R 1 := by dsimp only [r₁]; linarith
  have hr₁_lt_R : r₁ < R := lt_of_lt_of_le hr₁_lt_min (min_le_left _ _)
  have hr₁_le_one : r₁ ≤ 1 := (lt_of_lt_of_le hr₁_lt_min (min_le_right _ _)).le
  have hfK_tate : ∀ c : Fin m, InTateAlgebra r₁ ((f_K c).map ι_p_K.toRingHom) := fun c => by
    rw [hf_K_map c]
    exact (hconv c).2 r₁ hr₁_pos.le hr₁_lt_R
  have hpow_le_r₁ : ∀ j : ℕ, ‖ι_p ξ‖ ^ (k ^ j) ≤ r₁ := fun j => by
    calc
      ‖ι_p ξ‖ ^ (k ^ j) ≤ ‖ι_p ξ‖ ^ 1 :=
        pow_le_pow_of_le_one hξ0.le hξ1.le (Nat.one_le_pow j k (by omega))
      _ = ‖ι_p ξ‖ := pow_one _
      _ ≤ r₁ := hξ_lt_r₁.le
  -- Step (LB) constant c₃ independent of δ₁, δ₂, P, n
  obtain ⟨c₃, hc₃_pos, hLB⟩ := eval_mvPoly_matrix_liouville_bound ι_p_K hk hm b_K B_K α_K hb_K_reg
  -- Step (UB) constant c₂ independent of δ₁, δ₂, n
  let r_clog : ℕ := Nat.clog 2 (m + 1)
  let K_m : ℕ := 2 ^ (r_clog * (m * m))
  have hKm_pos : 1 ≤ K_m := Nat.one_le_pow _ 2 (by omega)
  have hKm_rpos : (0 : ℝ) < (K_m : ℝ) := by exact_mod_cast hKm_pos
  let κ : ℝ := Real.log (r₁ / ‖ι_p ξ‖)
  have hκ_pos : 0 < κ := Real.log_pos ((one_lt_div hξ0).mpr hξ_lt_r₁)
  let κ₁ : ℝ := (2 * (m * m) : ℝ) * Real.log C₁
  have hκ₁_nn : 0 ≤ κ₁ := mul_nonneg (by positivity) (Real.log_nonneg hC1_ge1)
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let c₂ : ℝ := κ / (32 * (K_m : ℝ) * (k : ℝ) ^ n₀)
  have hc₂_pos : 0 < c₂ := div_pos hκ_pos (by positivity)
  -- =========================================================================
  -- Choose δ₁ > c₃ / c₂, then δ₂ ≫ δ₁, and invoke Step (AF)
  -- =========================================================================
  let δ₁ : ℕ := Nat.floor (c₃ / c₂) + 1
  have hδ₁_ge1 : 1 ≤ δ₁ := Nat.le_add_left 1 _
  have hδ₁_gt : c₃ < c₂ * (δ₁ : ℝ) := by
    have hlt : c₃ / c₂ < (δ₁ : ℝ) := by
      dsimp only [δ₁]
      push_cast
      exact Nat.lt_floor_add_one (c₃ / c₂)
    rw [mul_comm]
    exact (div_lt_iff₀ hc₂_pos).mp hlt
  obtain ⟨N_AF, hAF⟩ :=
    exists_auxiliary_function hk ι_p b B α hα0 hα1 hreg (↥K₀)
      (fun d₁ d₂ => relationIdeal_base_change_dim b B α K₀ hα_K hb_K hB_K d₁ d₂)
      τ_K f_K M_K δ₁ hδ₁_ge1
  let N_UB_δ₂ : ℕ := Nat.ceil ((16 * (K_m : ℝ) * κ₁) / κ) + 1
  let δ₂ : ℕ := max (max δ₁ N_AF) (max (8 * K_m) N_UB_δ₂)
  have hδ₁_le_δ₂ : δ₁ ≤ δ₂ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hδ₂_AF : N_AF ≤ δ₂ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hδ₂_8K : 8 * K_m ≤ δ₂ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hδ₂_UB : N_UB_δ₂ ≤ δ₂ := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨hT_pos, P_aux, hP_ne, hP_deg, hP_notI, hET_mem⟩ := hAF δ₂ hδ₂_AF
  let T : ℕ := (δ₁ * δ₂) / (4 * K_m)
  let F_ps := formalMahlerForm τ_K f_K
  let E_ps : PowerSeries (MvPolynomial (Fin m × Fin m) K₀) :=
    ∑ v : Fin (δ₁ + 1), mvToPS (P_aux v) * F_ps ^ v.1
  -- =========================================================================
  -- Minimal nonzero index v₀ and factorization E_ps = 𝔈_ps * F_ps ^ v₀
  -- =========================================================================
  have hex_nat : ∃ w : ℕ, ∃ hw : w < δ₁ + 1, P_aux ⟨w, hw⟩ ≠ 0 := by
    rcases hP_ne with ⟨v, hv⟩
    exact ⟨v.1, v.2, hv⟩
  let v₀_nat : ℕ := Nat.find hex_nat
  have hv₀_spec : ∃ hw : v₀_nat < δ₁ + 1, P_aux ⟨v₀_nat, hw⟩ ≠ 0 := Nat.find_spec hex_nat
  let v₀ : Fin (δ₁ + 1) := ⟨v₀_nat, hv₀_spec.1⟩
  have hPv₀_ne : P_aux v₀ ≠ 0 := hv₀_spec.2
  have hPv₀_min : ∀ v : Fin (δ₁ + 1), v.1 < v₀.1 → P_aux v = 0 := by
    intro v hv
    by_contra hne
    exact Nat.find_min hex_nat hv ⟨v.2, hne⟩
  let 𝔈_ps : PowerSeries (MvPolynomial (Fin m × Fin m) K₀) :=
    ∑ v : Fin (δ₁ + 1), if v₀.1 ≤ v.1 then mvToPS (P_aux v) * F_ps ^ (v.1 - v₀.1) else 0
  have hE_fac : E_ps = 𝔈_ps * F_ps ^ v₀.1 := by
    dsimp only [E_ps, 𝔈_ps]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hv]
    · rw [zero_mul, hPv₀_min v (Nat.lt_of_not_ge hv), map_zero, zero_mul]
  -- Degree bounds and Tate membership for E_ps, 𝔈_ps, F_ps, and E_T
  have hF_deg : ∀ s ij, (PowerSeries.coeff s F_ps).degreeOf ij ≤ 1 :=
    formalMahlerForm_degreeOf_le τ_K f_K
  have hF_tate : ∀ ν, InTateAlgebra r₁ ((coeffSeries F_ps ν).map ι_p_K.toRingHom) :=
    coeffSeries_formalMahlerForm_inTateAlgebra ι_p_K.toRingHom hr₁_pos τ_K f_K hfK_tate
  have h𝔈_deg : ∀ s ij, (PowerSeries.coeff s 𝔈_ps).degreeOf ij ≤ 2 * δ₁ := by
    intro s ij
    dsimp only [𝔈_ps]
    rw [map_sum]
    refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
    rw [Finset.sup_le_iff]
    intro v _
    split_ifs
    · have h1 : ∀ t ab, (PowerSeries.coeff t (mvToPS (P_aux v))).degreeOf ab ≤ δ₁ := fun t ab =>
        le_trans (coeff_mvToPS_degreeOf_le _ t ab) ((hP_deg v).1 ab)
      have h2 : ∀ t ab, (PowerSeries.coeff t (F_ps ^ (v.1 - v₀.1))).degreeOf ab ≤ δ₁ := fun t ab => by
        have h := coeff_pow_degreeOf_le hF_deg (v.1 - v₀.1) t ab
        have hv_le : v.1 ≤ δ₁ := Nat.lt_succ_iff.mp v.2
        omega
      exact le_trans (coeff_mul_degreeOf_le h1 h2 s ij) (by omega)
    · simp
  have h𝔈_tate : ∀ ν, InTateAlgebra r₁ ((coeffSeries 𝔈_ps ν).map ι_p_K.toRingHom) := by
    intro ν
    dsimp only [𝔈_ps]
    rw [coeffSeries_sum, map_sum]
    refine inTateAlgebra_sum hr₁_pos.le Finset.univ _ fun v _ => ?_
    split_ifs
    · exact coeffSeries_mul_inTateAlgebra ι_p_K.toRingHom hr₁_pos
        (fun t ab => le_trans (coeff_mvToPS_degreeOf_le _ t ab) ((hP_deg v).1 ab))
        (coeff_pow_degreeOf_le hF_deg (v.1 - v₀.1))
        (coeffSeries_mvToPS_inTateAlgebra ι_p_K.toRingHom r₁ (P_aux v))
        (coeffSeries_pow_inTateAlgebra ι_p_K.toRingHom hr₁_pos hF_deg hF_tate (v.1 - v₀.1)) ν
    · rw [coeffSeries_zero, map_zero]; exact inTateAlgebra_zero r₁
  have hE_deg : ∀ s ij, (PowerSeries.coeff s E_ps).degreeOf ij ≤ 2 * δ₁ := by
    intro s ij
    dsimp only [E_ps]
    rw [map_sum]
    refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
    rw [Finset.sup_le_iff]
    intro v _
    have h1 : ∀ t ab, (PowerSeries.coeff t (mvToPS (P_aux v))).degreeOf ab ≤ δ₁ := fun t ab =>
      le_trans (coeff_mvToPS_degreeOf_le _ t ab) ((hP_deg v).1 ab)
    have h2 : ∀ t ab, (PowerSeries.coeff t (F_ps ^ v.1)).degreeOf ab ≤ δ₁ := fun t ab => by
      have h := coeff_pow_degreeOf_le hF_deg v.1 t ab
      have hv_le : v.1 ≤ δ₁ := Nat.lt_succ_iff.mp v.2
      omega
    exact le_trans (coeff_mul_degreeOf_le h1 h2 s ij) (by omega)
  have hE_tate : ∀ ν, InTateAlgebra r₁ ((coeffSeries E_ps ν).map ι_p_K.toRingHom) := by
    intro ν
    dsimp only [E_ps]
    rw [coeffSeries_sum, map_sum]
    refine inTateAlgebra_sum hr₁_pos.le Finset.univ _ fun v _ =>
      coeffSeries_mul_inTateAlgebra ι_p_K.toRingHom hr₁_pos
        (fun t ab => le_trans (coeff_mvToPS_degreeOf_le _ t ab) ((hP_deg v).1 ab))
        (coeff_pow_degreeOf_le hF_deg v.1)
        (coeffSeries_mvToPS_inTateAlgebra ι_p_K.toRingHom r₁ (P_aux v))
        (coeffSeries_pow_inTateAlgebra ι_p_K.toRingHom hr₁_pos hF_deg hF_tate v.1) ν
  let E_T : MvPolynomial ((Fin m × Fin m) ⊕ Unit) K₀ := truncPS T E_ps
  have hET_deg : ∀ ij : Fin m × Fin m, E_T.degreeOf (Sum.inl ij) ≤ 2 * δ₁ :=
    (truncPS_mem_boundedDegSubspace hT_pos E_ps hE_deg).1
  let G_ps : PowerSeries (MvPolynomial (Fin m × Fin m) K₀) := E_ps - mvToPS E_T
  -- =========================================================================
  -- Step (UB): Single-Disk Gauss Norm Upper Bound
  -- =========================================================================
  -- Tail vanishing and Tate membership for G_ps slices
  have hG_tate : ∀ ν, InTateAlgebra r₁ ((coeffSeries G_ps ν).map ι_p_K.toRingHom) := fun ν => by
    dsimp only [G_ps]
    rw [coeffSeries_sub, map_sub]
    exact inTateAlgebra_sub hr₁_pos.le (hE_tate ν)
      (coeffSeries_mvToPS_inTateAlgebra ι_p_K.toRingHom r₁ E_T ν)
  have hG_vanish : ∀ (ν : (Fin m × Fin m) →₀ ℕ) (s : ℕ), s < T →
      PowerSeries.coeff s ((coeffSeries G_ps ν).map ι_p_K.toRingHom) = 0 := by
    intro ν s hs
    rw [PowerSeries.coeff_map, coeff_coeffSeries]
    dsimp only [G_ps, E_T]
    rw [map_sub, coeff_mvToPS_truncPS T E_ps s, ite_eq_left hs, sub_self]
    simp
  -- Vanishing of E_T at (Θ_shift j, (ξ + u)^{k^j}) (`eq:ET-vanish`)
  have hET_vanish : ∀ j : ℕ,
      evalSeriesAtBox ι_p_K.toRingHom (2 * δ₁) (Θ_shift j) (ι_p ξ) (k ^ j) (mvToPS E_T) = 0 := by
    intro j
    have hkj1 : 1 ≤ k ^ j := Nat.one_le_pow j k (by omega)
    rw [evalSeriesAtBox_mvToPS ι_p_K.toRingHom (Θ_shift j) hkj1 hr₁_pos (hpow_le_r₁ j) E_T hET_deg]
    have hΘ_eq : Θ_shift j =
        M_K.map (PowerSeries.C.comp ι_p_K.toRingHom) *
          (ϕ_an * iteratedAnalyticMatrix k ι_p b B ξ j) := by
      dsimp only [Θ_shift, Θ₀]
      rw [hM_K_map, Matrix.mul_assoc]
    rw [hΘ_eq, ← eval₂_leftMulSubst ι_p_K.toRingHom M_K]
    -- Rewrite eval₂ on K₀ polynomial in terms of mapped Qbar polynomial
    have hmap_eval :
        MvPolynomial.eval₂ (PowerSeries.C.comp ι_p_K.toRingHom)
          (Sum.elim
            (fun ij => (ϕ_an * iteratedAnalyticMatrix k ι_p b B ξ j) ij.1 ij.2)
            (fun _ => (((Polynomial.C (ι_p ξ) + Polynomial.X) ^ (k ^ j) : Polynomial ℂ_[p]) :
              PowerSeries ℂ_[p])))
          (leftMulSubst M_K E_T) =
        MvPolynomial.eval₂ (PowerSeries.C.comp ι_p)
          (Sum.elim
            (fun ij => (ϕ_an * iteratedAnalyticMatrix k ι_p b B ξ j) ij.1 ij.2)
            (fun _ => (((Polynomial.C (ι_p ξ) + Polynomial.X) ^ (k ^ j) : Polynomial ℂ_[p]) :
              PowerSeries ℂ_[p])))
          ((leftMulSubst M_K E_T).map (algebraMap K₀ Qbar)) := by
      rw [MvPolynomial.eval₂_map]
      rfl
    rw [hmap_eval]
    exact hrel_an ((leftMulSubst M_K E_T).map (algebraMap K₀ Qbar)) hET_mem j
  -- Define γ₁ := 1 + ∑_{ν ∈ boxY m (2*δ₁)} gaussNorm r₁ (G_ν)
  let γ₁ : ℝ := 1 + ∑ ν ∈ boxY m (2 * δ₁),
    gaussNorm r₁ ((coeffSeries G_ps ν).map ι_p_K.toRingHom)
  have hγ₁_ge1 : 1 ≤ γ₁ := by
    have hnn : 0 ≤ ∑ ν ∈ boxY m (2 * δ₁),
        gaussNorm r₁ ((coeffSeries G_ps ν).map ι_p_K.toRingHom) :=
      Finset.sum_nonneg fun _ _ => gauss_norm_nonneg r₁ _
    linarith
  have hγ₁_le : ∀ ν ∈ boxY m (2 * δ₁),
      gaussNorm r₁ ((coeffSeries G_ps ν).map ι_p_K.toRingHom) ≤ γ₁ := by
    intro ν hν
    have h1 := Finset.single_le_sum (f := fun μ => gaussNorm r₁ ((coeffSeries G_ps μ).map ι_p_K.toRingHom))
      (fun _ _ => gauss_norm_nonneg r₁ _) hν
    linarith
  -- Gauss norm bound `eq:E-bound` for E_eval j
  let E_eval : ℕ → PowerSeries ℂ_[p] :=
    fun j => evalSeriesAtBox ι_p_K.toRingHom (2 * δ₁) (Θ_shift j) (ι_p ξ) (k ^ j) E_ps
  have hE_bound : ∀ j : ℕ,
      IsBoundedAtRadius ρ (E_eval j) ∧
      gaussNorm ρ (E_eval j) ≤
        γ₁ * C₁ ^ (2 * (m * m) * δ₁ * k ^ j) * (‖ι_p ξ‖ / r₁) ^ (T * k ^ j) := by
    intro j
    have hkj1 : 1 ≤ k ^ j := Nat.one_le_pow j k (by omega)
    have hE_eq_G : E_eval j =
        evalSeriesAtBox ι_p_K.toRingHom (2 * δ₁) (Θ_shift j) (ι_p ξ) (k ^ j) G_ps := by
      dsimp only [E_eval, G_ps]
      rw [evalSeriesAtBox_sub ι_p_K.toRingHom (2 * δ₁) (Θ_shift j) hkj1 hr₁_pos (hpow_le_r₁ j)
        (fun ν _ => hE_tate ν) (fun ν _ => coeffSeries_mvToPS_inTateAlgebra ι_p_K.toRingHom r₁ E_T ν),
        hET_vanish j, sub_zero]
    rw [hE_eq_G]
    unfold evalSeriesAtBox
    have hB_nn : 0 ≤ γ₁ * C₁ ^ (2 * (m * m) * δ₁ * k ^ j) * (‖ι_p ξ‖ / r₁) ^ (T * k ^ j) := by
      positivity
    have hM_le : (max ‖ι_p ξ‖ ρ) ^ (k ^ j) ≤ r₁ := by
      rw [max_eq_left hρ_lt_ξ.le]
      exact hpow_le_r₁ j
    refine gauss_norm_sum_le hρ_pos hB_nn (boxY m (2 * δ₁)) _ ?_ ?_
    · intro ν _
      have hprod_tate : InTateAlgebra ρ (∏ ij : Fin m × Fin m, (Θ_shift j ij.1 ij.2) ^ (ν ij)) :=
        inTateAlgebra_prod hρ_pos Finset.univ _ fun ij _ =>
          inTateAlgebra_pow hρ_pos (hΘ_bound j ij.1 ij.2).1 (ν ij)
      have hG_sub_tate : InTateAlgebra ρ
          (substShiftPow (ι_p ξ) (k ^ j) ((coeffSeries G_ps ν).map ι_p_K.toRingHom)) :=
        substShiftPow_inTateAlgebra hρ_pos hkj1 hM_le (hG_tate ν)
      exact (inTateAlgebra_mul hρ_pos hprod_tate hG_sub_tate).isBoundedAtRadius hρ_pos
    · intro ν hν
      have hprod_tate : InTateAlgebra ρ (∏ ij : Fin m × Fin m, (Θ_shift j ij.1 ij.2) ^ (ν ij)) :=
        inTateAlgebra_prod hρ_pos Finset.univ _ fun ij _ =>
          inTateAlgebra_pow hρ_pos (hΘ_bound j ij.1 ij.2).1 (ν ij)
      have hG_sub_tate : InTateAlgebra ρ
          (substShiftPow (ι_p ξ) (k ^ j) ((coeffSeries G_ps ν).map ι_p_K.toRingHom)) :=
        substShiftPow_inTateAlgebra hρ_pos hkj1 hM_le (hG_tate ν)
      have hprod_gn :
          gaussNorm ρ (∏ ij : Fin m × Fin m, (Θ_shift j ij.1 ij.2) ^ (ν ij)) ≤
            C₁ ^ (2 * (m * m) * δ₁ * k ^ j) := by
        have h1 := (gauss_norm_prod_le hρ_pos Finset.univ
          (fun ij : Fin m × Fin m => (Θ_shift j ij.1 ij.2) ^ (ν ij))
          (fun ij _ => (inTateAlgebra_pow hρ_pos (hΘ_bound j ij.1 ij.2).1 (ν ij)).isBoundedAtRadius hρ_pos)).2
        refine le_trans h1 ?_
        calc
          ∏ ij : Fin m × Fin m, gaussNorm ρ ((Θ_shift j ij.1 ij.2) ^ (ν ij))
              ≤ ∏ ij : Fin m × Fin m, (C₁ ^ (k ^ j)) ^ (ν ij) := by
                refine Finset.prod_le_prod₀ (fun _ _ => gauss_norm_nonneg ρ _) fun ij _ => ?_
                exact le_trans
                  (gaussNorm_pow_le hρ_pos ((hΘ_bound j ij.1 ij.2).1.isBoundedAtRadius hρ_pos) (ν ij))
                  (pow_le_pow_left₀ (gauss_norm_nonneg ρ _) (hΘ_bound j ij.1 ij.2).2 (ν ij))
          _ = (C₁ ^ (k ^ j)) ^ (∑ ij : Fin m × Fin m, ν ij) := by
                rw [Finset.prod_pow_eq_pow_sum]
          _ = C₁ ^ (k ^ j * ∑ ij : Fin m × Fin m, ν ij) := by rw [← pow_mul]
          _ ≤ C₁ ^ (2 * (m * m) * δ₁ * k ^ j) := by
                refine pow_le_pow_right₀ hC1_ge1 ?_
                have hsum_le : ∑ ij : Fin m × Fin m, ν ij ≤ 2 * (m * m) * δ₁ := by
                  calc
                    ∑ ij : Fin m × Fin m, ν ij ≤ ∑ _ij : Fin m × Fin m, (2 * δ₁) :=
                      Finset.sum_le_sum fun ij _ => mem_boxY_iff.mp hν ij
                    _ = m * m * (2 * δ₁) := by
                      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                        smul_eq_mul]
                    _ = 2 * (m * m) * δ₁ := by ring
                rw [mul_comm (k ^ j)]
                exact Nat.mul_le_mul_right (k ^ j) hsum_le
      have hG_gn :
          gaussNorm ρ (substShiftPow (ι_p ξ) (k ^ j) ((coeffSeries G_ps ν).map ι_p_K.toRingHom)) ≤
            γ₁ * (‖ι_p ξ‖ / r₁) ^ (T * k ^ j) := by
        have h1 := substShiftPow_gaussNorm_le hρ_pos hρ_lt_ξ.le hξ_lt_r₁ hr₁_le_one hkj1
          (hG_tate ν) (hG_vanish ν)
        exact le_trans h1 (mul_le_mul_of_nonneg_right (hγ₁_le ν hν)
          (pow_nonneg (div_nonneg hξ0.le hr₁_pos.le) _))
      calc
        gaussNorm ρ ((∏ ij : Fin m × Fin m, (Θ_shift j ij.1 ij.2) ^ (ν ij)) *
            substShiftPow (ι_p ξ) (k ^ j) ((coeffSeries G_ps ν).map ι_p_K.toRingHom))
            ≤ gaussNorm ρ (∏ ij : Fin m × Fin m, (Θ_shift j ij.1 ij.2) ^ (ν ij)) *
              gaussNorm ρ (substShiftPow (ι_p ξ) (k ^ j) ((coeffSeries G_ps ν).map ι_p_K.toRingHom)) :=
              gauss_norm_mul_le hρ_pos (hprod_tate.isBoundedAtRadius hρ_pos)
                (hG_sub_tate.isBoundedAtRadius hρ_pos)
        _ ≤ C₁ ^ (2 * (m * m) * δ₁ * k ^ j) * (γ₁ * (‖ι_p ξ‖ / r₁) ^ (T * k ^ j)) :=
              mul_le_mul hprod_gn hG_gn (gauss_norm_nonneg ρ _) (pow_nonneg (by linarith) _)
        _ = γ₁ * C₁ ^ (2 * (m * m) * δ₁ * k ^ j) * (‖ι_p ξ‖ / r₁) ^ (T * k ^ j) := by ring
  -- Factorization E_eval j = 𝔈_eval j * F₀ ^ v₀.1 and constant term of 𝔈_eval j
  let 𝔈_eval : ℕ → PowerSeries ℂ_[p] :=
    fun j => evalSeriesAtBox ι_p_K.toRingHom (2 * δ₁) (Θ_shift j) (ι_p ξ) (k ^ j) 𝔈_ps
  have hE_eval_fac : ∀ j : ℕ, E_eval j = 𝔈_eval j * F₀ ^ v₀.1 := by
    intro j
    have hkj1 : 1 ≤ k ^ j := Nat.one_le_pow j k (by omega)
    have hF_eval : evalSeriesAtBox ι_p_K.toRingHom 1 (Θ_shift j) (ι_p ξ) (k ^ j) F_ps = F₀ := by
      rw [evalSeriesAtBox_formalMahlerForm ι_p_K.toRingHom (Θ_shift j) hkj1 hr₁_pos (hpow_le_r₁ j)
        τ_K f_K hfK_tate]
      convert hF_inv j using 2 with a
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hf_K_map c]
      rfl
    have hE_eq : E_eval j =
        evalSeriesAtBox ι_p_K.toRingHom (2 * δ₁ + v₀.1 * 1) (Θ_shift j) (ι_p ξ) (k ^ j) E_ps :=
      (evalSeriesAtBox_congr_deg ι_p_K.toRingHom (Nat.le_add_right _ _) (Θ_shift j) (ι_p ξ) (k ^ j)
        hE_deg).symm
    rw [hE_eq, hE_fac,
      evalSeriesAtBox_mul ι_p_K.toRingHom (Θ_shift j) hkj1 hr₁_pos (hpow_le_r₁ j)
        h𝔈_deg (coeff_pow_degreeOf_le hF_deg v₀.1) h𝔈_tate
        (coeffSeries_pow_inTateAlgebra ι_p_K.toRingHom hr₁_pos hF_deg hF_tate v₀.1),
      evalSeriesAtBox_pow ι_p_K.toRingHom (Θ_shift j) hkj1 hr₁_pos (hpow_le_r₁ j)
        hF_deg hF_tate v₀.1, hF_eval]
  have h𝔈_const : ∀ j : ℕ,
      PowerSeries.constantCoeff (𝔈_eval j) =
        ι_p_K (MvPolynomial.eval
          (Sum.elim (fun ij : Fin m × Fin m => iteratedMahlerMatrix k b_K B_K α_K (n₀ + j) ij.1 ij.2)
            (fun _ : Unit => α_K ^ (k ^ (n₀ + j))))
          (P_aux v₀)) := by
    intro j
    have hkj1 : 1 ≤ k ^ j := Nat.one_le_pow j k (by omega)
    have hF_eval : evalSeriesAtBox ι_p_K.toRingHom 1 (Θ_shift j) (ι_p ξ) (k ^ j) F_ps = F₀ := by
      rw [evalSeriesAtBox_formalMahlerForm ι_p_K.toRingHom (Θ_shift j) hkj1 hr₁_pos (hpow_le_r₁ j)
        τ_K f_K hfK_tate]
      convert hF_inv j using 2 with a
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hf_K_map c]
      rfl
    dsimp only [𝔈_eval, 𝔈_ps]
    rw [evalSeriesAtBox_sum ι_p_K.toRingHom (2 * δ₁) (Θ_shift j) hkj1 hr₁_pos (hpow_le_r₁ j)
      Finset.univ _ (fun v _ ν _ => by
        split_ifs
        · exact coeffSeries_mul_inTateAlgebra ι_p_K.toRingHom hr₁_pos
            (fun t ab => le_trans (coeff_mvToPS_degreeOf_le _ t ab) ((hP_deg v).1 ab))
            (coeff_pow_degreeOf_le hF_deg (v.1 - v₀.1))
            (coeffSeries_mvToPS_inTateAlgebra ι_p_K.toRingHom r₁ (P_aux v))
            (coeffSeries_pow_inTateAlgebra ι_p_K.toRingHom hr₁_pos hF_deg hF_tate (v.1 - v₀.1)) ν
        · rw [coeffSeries_zero, map_zero]; exact inTateAlgebra_zero r₁),
      map_sum]
    rw [Finset.sum_eq_single v₀]
    · simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, mul_one]
      rw [evalSeriesAtBox_mvToPS ι_p_K.toRingHom (Θ_shift j) hkj1 hr₁_pos (hpow_le_r₁ j) (P_aux v₀)
        (fun ij => le_trans ((hP_deg v₀).1 ij) (by omega)),
        MvPolynomial.hom_eval₂]
      change MvPolynomial.eval₂ _ _ (P_aux v₀) =
        ι_p_K.toRingHom (MvPolynomial.eval₂ (RingHom.id (↥K₀)) _ (P_aux v₀))
      rw [MvPolynomial.hom_eval₂]
      refine congrArg₂ (fun g v => MvPolynomial.eval₂ g v (P_aux v₀)) ?_ (funext fun w => ?_)
      · ext x; simp
      · cases w with
        | inl ij =>
          simp only [Sum.elim_inl]
          rw [hΘ_const j ij.1 ij.2]
          change ι_p (iteratedMahlerMatrix k b B α (n₀ + j) ij.1 ij.2) =
            ι_p (algebraMap K₀ Qbar (iteratedMahlerMatrix k b_K B_K α_K (n₀ + j) ij.1 ij.2))
          rw [algebraMap_iteratedMahlerMatrix, hb_K_map, hB_K_map]
          rfl
        | inr u =>
          rcases u with ⟨⟩
          simp only [Sum.elim_inr]
          rw [Polynomial.coe_pow, map_pow, Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X,
            map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
          change (ι_p (α ^ (k ^ n₀))) ^ (k ^ j) = ι_p (algebraMap K₀ Qbar (α_K ^ (k ^ (n₀ + j))))
          rw [← map_pow ι_p, ← pow_mul, ← pow_add, map_pow (algebraMap K₀ Qbar)]
          rfl
    · intro v _ hv_ne
      split_ifs with hv_ge
      · have hpos : v.1 - v₀.1 ≠ 0 := by
          have hne_val : v.1 ≠ v₀.1 := fun h => hv_ne (Fin.ext h)
          omega
        have hle2 : δ₁ + (v.1 - v₀.1) * 1 ≤ 2 * δ₁ := by
          have := Nat.lt_succ_iff.mp v.2
          omega
        have hdeg_term : ∀ s ij,
            (PowerSeries.coeff s (mvToPS (P_aux v) * F_ps ^ (v.1 - v₀.1))).degreeOf ij ≤
              δ₁ + (v.1 - v₀.1) * 1 :=
          coeff_mul_degreeOf_le
            (fun t ab => le_trans (coeff_mvToPS_degreeOf_le _ t ab) ((hP_deg v).1 ab))
            (coeff_pow_degreeOf_le hF_deg (v.1 - v₀.1))
        rw [evalSeriesAtBox_congr_deg ι_p_K.toRingHom hle2 (Θ_shift j) (ι_p ξ) (k ^ j) hdeg_term,
          evalSeriesAtBox_mul ι_p_K.toRingHom (Θ_shift j) hkj1 hr₁_pos (hpow_le_r₁ j)
            (fun t ab => le_trans (coeff_mvToPS_degreeOf_le _ t ab) ((hP_deg v).1 ab))
            (coeff_pow_degreeOf_le hF_deg (v.1 - v₀.1))
            (coeffSeries_mvToPS_inTateAlgebra ι_p_K.toRingHom r₁ (P_aux v))
            (coeffSeries_pow_inTateAlgebra ι_p_K.toRingHom hr₁_pos hF_deg hF_tate (v.1 - v₀.1)),
          evalSeriesAtBox_pow ι_p_K.toRingHom (Θ_shift j) hkj1 hr₁_pos (hpow_le_r₁ j)
            hF_deg hF_tate (v.1 - v₀.1),
          hF_eval, map_mul, map_pow PowerSeries.constantCoeff, hF₀_const, zero_pow hpos, mul_zero]
      · simp [evalSeriesAtBox, coeffSeries_zero, substShiftPow_zero]
    · intro hnot; exact absurd (Finset.mem_univ v₀) hnot
  -- Extract least nonzero coefficient a₀ = [u^{lam₀}] (F₀ ^ v₀.1)
  have hFpow_ne : F₀ ^ v₀.1 ≠ 0 := pow_ne_zero v₀.1 hF₀_ne
  have hex_lam : ∃ s : ℕ, PowerSeries.coeff s (F₀ ^ v₀.1) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hFpow_ne (PowerSeries.ext fun s => by rw [hall s, map_zero])
  let lam₀ : ℕ := Nat.find hex_lam
  let a₀ : ℂ_[p] := PowerSeries.coeff lam₀ (F₀ ^ v₀.1)
  have ha₀_ne : a₀ ≠ 0 := Nat.find_spec hex_lam
  have ha₀_pos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀_ne
  have hlam₀_min : ∀ s < lam₀, PowerSeries.coeff s (F₀ ^ v₀.1) = 0 :=
    fun s hs => not_not.mp (Nat.find_min hex_lam hs)
  -- Compare [u^{lam₀}] in E_eval j = 𝔈_eval j * F₀ ^ v₀.1
  have hcoeff_lam₀ : ∀ j : ℕ,
      PowerSeries.coeff lam₀ (E_eval j) = PowerSeries.constantCoeff (𝔈_eval j) * a₀ := by
    intro j
    rw [hE_eval_fac j, PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (0, lam₀)]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    · intro ab hab hab_ne
      have hsum : ab.1 + ab.2 = lam₀ := Finset.mem_antidiagonal.mp hab
      have hlt : ab.2 < lam₀ := by
        by_contra hge
        have h2 : ab.2 = lam₀ := by omega
        have h1 : ab.1 = 0 := by omega
        exact hab_ne (Prod.ext h1 h2)
      rw [hlam₀_min ab.2 hlt, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (zero_add lam₀)) hnot
  -- Exponential upper bound for all sufficiently large n ≥ n₀ (`eq:UB`)
  let Pref : ℝ := γ₁ / (‖a₀‖ * ρ ^ lam₀)
  have hPref_pos : 0 < Pref := div_pos (by linarith) (mul_pos ha₀_pos (pow_pos hρ_pos lam₀))
  have hT_real : ((δ₁ : ℝ) * (δ₂ : ℝ)) / (8 * (K_m : ℝ)) ≤ (T : ℝ) := by
    have hnat : δ₁ * δ₂ ≤ 8 * K_m * T := by
      have h1 : δ₁ * δ₂ < 4 * K_m * (T + 1) := by
        dsimp only [T]
        have hmod := Nat.div_add_mod (δ₁ * δ₂) (4 * K_m)
        have hlt := Nat.mod_lt (δ₁ * δ₂) (by omega : 0 < 4 * K_m)
        linarith
      have hT1 : 1 ≤ T := hT_pos
      have h2 : T + 1 ≤ 2 * T := by omega
      have h3 : 4 * K_m * (T + 1) ≤ 8 * K_m * T := by nlinarith
      omega
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * (K_m : ℝ))]
    have hnat_r : (δ₁ : ℝ) * (δ₂ : ℝ) ≤ 8 * (K_m : ℝ) * (T : ℝ) := by exact_mod_cast hnat
    linarith
  have hexp_margin : (κ / (16 * (K_m : ℝ))) * (δ₁ : ℝ) * (δ₂ : ℝ) ≤ κ * (T : ℝ) - κ₁ * (δ₁ : ℝ) := by
    have h1 : (κ / (8 * (K_m : ℝ))) * (δ₁ : ℝ) * (δ₂ : ℝ) ≤ κ * (T : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hT_real hκ_pos.le
      calc
        (κ / (8 * (K_m : ℝ))) * (δ₁ : ℝ) * (δ₂ : ℝ)
            = κ * (((δ₁ : ℝ) * (δ₂ : ℝ)) / (8 * (K_m : ℝ))) := by ring
        _ ≤ κ * (T : ℝ) := h
    have h2 : κ₁ * (δ₁ : ℝ) ≤ (κ / (16 * (K_m : ℝ))) * (δ₁ : ℝ) * (δ₂ : ℝ) := by
      have hδ₂_r : (16 * (K_m : ℝ) * κ₁) / κ ≤ (δ₂ : ℝ) := by
        have hceil : (16 * (K_m : ℝ) * κ₁) / κ ≤ (Nat.ceil ((16 * (K_m : ℝ) * κ₁) / κ) : ℝ) :=
          Nat.le_ceil _
        have hle : (Nat.ceil ((16 * (K_m : ℝ) * κ₁) / κ) : ℝ) ≤ (δ₂ : ℝ) := by
          have : Nat.ceil ((16 * (K_m : ℝ) * κ₁) / κ) ≤ δ₂ := by omega
          exact_mod_cast this
        exact le_trans hceil hle
      have hmul : 16 * (K_m : ℝ) * κ₁ ≤ κ * (δ₂ : ℝ) := by
        rw [mul_comm κ (δ₂ : ℝ)]
        exact (div_le_iff₀ hκ_pos).mp hδ₂_r
      have hdiv : κ₁ ≤ (κ / (16 * (K_m : ℝ))) * (δ₂ : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (K_m : ℝ))]
        linarith
      have hmulδ₁ := mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg δ₁)
      linarith
    have hhalf : (κ / (8 * (K_m : ℝ))) * (δ₁ : ℝ) * (δ₂ : ℝ) =
        2 * ((κ / (16 * (K_m : ℝ))) * (δ₁ : ℝ) * (δ₂ : ℝ)) := by ring
    linarith
  let N_UB : ℕ := max n₀ (Nat.ceil (Real.log (max 1 Pref) / (c₂ * (δ₁ : ℝ) * (δ₂ : ℝ))) + 1)
  have hUB : ∀ n ≥ N_UB,
      ‖ι_p_K (MvPolynomial.eval
        (Sum.elim (fun ij : Fin m × Fin m => iteratedMahlerMatrix k b_K B_K α_K n ij.1 ij.2)
          (fun _ : Unit => α_K ^ (k ^ n)))
        (P_aux v₀))‖ ≤ Real.exp (-c₂ * (δ₁ : ℝ) * (δ₂ : ℝ) * (k : ℝ) ^ n) := by
    intro n hn
    have hn₀_le : n₀ ≤ n := le_trans (le_max_left _ _) hn
    let j : ℕ := n - n₀
    have hnj : n₀ + j = n := Nat.add_sub_of_le hn₀_le
    have hnorm_eq :
        ‖ι_p_K (MvPolynomial.eval
          (Sum.elim (fun ij : Fin m × Fin m => iteratedMahlerMatrix k b_K B_K α_K n ij.1 ij.2)
            (fun _ : Unit => α_K ^ (k ^ n)))
          (P_aux v₀))‖ = ‖PowerSeries.constantCoeff (𝔈_eval j)‖ := by
      rw [h𝔈_const j, hnj]
    rw [hnorm_eq]
    have hcauchy : ‖PowerSeries.coeff lam₀ (E_eval j)‖ * ρ ^ lam₀ ≤ gaussNorm ρ (E_eval j) :=
      gauss_norm_cauchy (hE_bound j).1 lam₀
    rw [hcoeff_lam₀ j, norm_mul] at hcauchy
    have hdiv_le :
        ‖PowerSeries.constantCoeff (𝔈_eval j)‖ ≤
          Pref * (C₁ ^ (2 * (m * m) * δ₁ * k ^ j) * (‖ι_p ξ‖ / r₁) ^ (T * k ^ j)) := by
      have hden_pos : 0 < ‖a₀‖ * ρ ^ lam₀ := mul_pos ha₀_pos (pow_pos hρ_pos lam₀)
      have h1 : ‖PowerSeries.constantCoeff (𝔈_eval j)‖ * (‖a₀‖ * ρ ^ lam₀) ≤
          γ₁ * C₁ ^ (2 * (m * m) * δ₁ * k ^ j) * (‖ι_p ξ‖ / r₁) ^ (T * k ^ j) := by
        calc
          ‖PowerSeries.constantCoeff (𝔈_eval j)‖ * (‖a₀‖ * ρ ^ lam₀)
              = ‖PowerSeries.constantCoeff (𝔈_eval j)‖ * ‖a₀‖ * ρ ^ lam₀ := by ring
          _ ≤ gaussNorm ρ (E_eval j) := hcauchy
          _ ≤ γ₁ * C₁ ^ (2 * (m * m) * δ₁ * k ^ j) * (‖ι_p ξ‖ / r₁) ^ (T * k ^ j) :=
              (hE_bound j).2
      rw [← le_div_iff₀ hden_pos] at h1
      calc
        ‖PowerSeries.constantCoeff (𝔈_eval j)‖
            ≤ (γ₁ * C₁ ^ (2 * (m * m) * δ₁ * k ^ j) * (‖ι_p ξ‖ / r₁) ^ (T * k ^ j)) /
                (‖a₀‖ * ρ ^ lam₀) := h1
        _ = Pref * (C₁ ^ (2 * (m * m) * δ₁ * k ^ j) * (‖ι_p ξ‖ / r₁) ^ (T * k ^ j)) := by
              dsimp only [Pref]; ring
    have hexp_eq :
        C₁ ^ (2 * (m * m) * δ₁ * k ^ j) * (‖ι_p ξ‖ / r₁) ^ (T * k ^ j) =
          Real.exp (-((κ * (T : ℝ) - κ₁ * (δ₁ : ℝ)) * (k : ℝ) ^ j)) := by
      have hC1_pos : 0 < C₁ := by linarith
      have hratio_pos : 0 < ‖ι_p ξ‖ / r₁ := div_pos hξ0 hr₁_pos
      have hlog_ratio : Real.log (‖ι_p ξ‖ / r₁) = -κ := by
        dsimp only [κ]
        rw [← Real.log_inv, inv_div]
      rw [← Real.exp_log hC1_pos, ← Real.exp_log hratio_pos, ← Real.exp_nat_mul,
        ← Real.exp_nat_mul, ← Real.exp_add, hlog_ratio]
      congr 1
      dsimp only [κ₁]
      push_cast
      ring
    have hexp_le :
        Real.exp (-((κ * (T : ℝ) - κ₁ * (δ₁ : ℝ)) * (k : ℝ) ^ j)) ≤
          Real.exp (-2 * c₂ * (δ₁ : ℝ) * (δ₂ : ℝ) * (k : ℝ) ^ n) := by
      apply Real.exp_le_exp.mpr
      have hkn_eq : (k : ℝ) ^ n = (k : ℝ) ^ n₀ * (k : ℝ) ^ j := by
        rw [← pow_add, hnj]
      have h2c2 : 2 * c₂ * (δ₁ : ℝ) * (δ₂ : ℝ) * (k : ℝ) ^ n =
          (κ / (16 * (K_m : ℝ))) * (δ₁ : ℝ) * (δ₂ : ℝ) * (k : ℝ) ^ j := by
        rw [hkn_eq]
        dsimp only [c₂]
        have hkn0_ne : (k : ℝ) ^ n₀ ≠ 0 := (pow_pos hk_rpos n₀).ne'
        have hKm_ne : (K_m : ℝ) ≠ 0 := hKm_rpos.ne'
        field_simp [hkn0_ne, hKm_ne]
        ring
      have hmul_kj := mul_le_mul_of_nonneg_right hexp_margin (pow_nonneg hk_rpos.le j)
      linarith
    have hPref_le : Pref ≤ Real.exp (c₂ * (δ₁ : ℝ) * (δ₂ : ℝ) * (k : ℝ) ^ n) := by
      have hδ₁_rpos : (0 : ℝ) < (δ₁ : ℝ) := by exact_mod_cast hδ₁_ge1
      have hδ₂_rpos : (0 : ℝ) < (δ₂ : ℝ) := by
        have : 1 ≤ δ₂ := le_trans hδ₁_ge1 hδ₁_le_δ₂
        exact_mod_cast this
      have hden_pos : 0 < c₂ * (δ₁ : ℝ) * (δ₂ : ℝ) := by positivity
      have hn_ge : Real.log (max 1 Pref) / (c₂ * (δ₁ : ℝ) * (δ₂ : ℝ)) ≤ (k : ℝ) ^ n := by
        have h1 : Real.log (max 1 Pref) / (c₂ * (δ₁ : ℝ) * (δ₂ : ℝ)) ≤
            (Nat.ceil (Real.log (max 1 Pref) / (c₂ * (δ₁ : ℝ) * (δ₂ : ℝ))) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (Real.log (max 1 Pref) / (c₂ * (δ₁ : ℝ) * (δ₂ : ℝ))) : ℝ) ≤ (n : ℝ) := by
          have : Nat.ceil (Real.log (max 1 Pref) / (c₂ * (δ₁ : ℝ) * (δ₂ : ℝ))) ≤ n := by
            have := le_trans (le_max_right _ _) hn
            omega
          exact_mod_cast this
        have h3 : (n : ℝ) ≤ (k : ℝ) ^ n := by
          have : n ≤ k ^ n := le_trans (le_of_lt n.lt_two_pow_self) (Nat.pow_le_pow_left hk n)
          exact_mod_cast this
        linarith
      have hlog_le : Real.log (max 1 Pref) ≤ c₂ * (δ₁ : ℝ) * (δ₂ : ℝ) * (k : ℝ) ^ n := by
        rw [mul_comm (c₂ * (δ₁ : ℝ) * (δ₂ : ℝ)) ((k : ℝ) ^ n)]
        exact (div_le_iff₀ hden_pos).mp hn_ge
      calc
        Pref ≤ max 1 Pref := le_max_right _ _
        _ = Real.exp (Real.log (max 1 Pref)) := (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).symm
        _ ≤ Real.exp (c₂ * (δ₁ : ℝ) * (δ₂ : ℝ) * (k : ℝ) ^ n) := Real.exp_le_exp.mpr hlog_le
    calc
      ‖PowerSeries.constantCoeff (𝔈_eval j)‖
          ≤ Pref * Real.exp (-((κ * (T : ℝ) - κ₁ * (δ₁ : ℝ)) * (k : ℝ) ^ j)) := by
            rwa [hexp_eq] at hdiv_le
      _ ≤ Pref * Real.exp (-2 * c₂ * (δ₁ : ℝ) * (δ₂ : ℝ) * (k : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hexp_le hPref_pos.le
      _ ≤ Real.exp (c₂ * (δ₁ : ℝ) * (δ₂ : ℝ) * (k : ℝ) ^ n) *
            Real.exp (-2 * c₂ * (δ₁ : ℝ) * (δ₂ : ℝ) * (k : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_right hPref_le (Real.exp_pos _).le
      _ = Real.exp (-c₂ * (δ₁ : ℝ) * (δ₂ : ℝ) * (k : ℝ) ^ n) := by
            rw [← Real.exp_add]; congr 1; ring
  -- =========================================================================
  -- Step (NV) & Step (LB): Non-vanishing on an infinite set + Liouville Lower Bound
  -- =========================================================================
  obtain ⟨N_LB, hLB_P⟩ := hLB δ₁ δ₂ hδ₁_ge1 hδ₁_le_δ₂ (P_aux v₀)
    (fun i j => (hP_deg v₀).1 (i, j)) (hP_deg v₀).2
  have hnot_ideal : (P_aux v₀).map (algebraMap K₀ Qbar) ∉ polyRelationIdeal k b B α :=
    hP_notI v₀ hPv₀_ne
  change ¬ ∃ N : ℕ, ∀ n ≥ N,
    MvPolynomial.eval
      (Sum.elim (fun ij => iteratedMahlerMatrix k b B α n ij.1 ij.2) (fun _ => α ^ (k ^ n)))
      ((P_aux v₀).map (algebraMap K₀ Qbar)) = 0 at hnot_ideal
  push Not at hnot_ideal
  obtain ⟨n, hn_ge, hne_Qbar⟩ := hnot_ideal (max N_UB N_LB)
  have hne_K₀ :
      MvPolynomial.eval
        (Sum.elim (fun ij : Fin m × Fin m => iteratedMahlerMatrix k b_K B_K α_K n ij.1 ij.2)
          (fun _ : Unit => α_K ^ (k ^ n)))
        (P_aux v₀) ≠ 0 := by
    intro h0
    apply hne_Qbar
    have hmap : algebraMap K₀ Qbar (MvPolynomial.eval₂ (RingHom.id (↥K₀))
        (Sum.elim (fun ij : Fin m × Fin m => iteratedMahlerMatrix k b_K B_K α_K n ij.1 ij.2)
          (fun _ : Unit => α_K ^ (k ^ n)))
        (P_aux v₀)) = 0 := by
      change algebraMap K₀ Qbar (MvPolynomial.eval _ (P_aux v₀)) = 0
      rw [h0, map_zero]
    rw [MvPolynomial.hom_eval₂] at hmap
    rw [MvPolynomial.eval_map, ← hmap]
    refine congrArg₂ (fun g v => MvPolynomial.eval₂ g v (P_aux v₀))
      (RingHom.ext fun _ => rfl) (funext fun w => ?_)
    cases w with
    | inl ij =>
      simp only [Sum.elim_inl]
      rw [algebraMap_iteratedMahlerMatrix, hb_K_map, hB_K_map]
      rfl
    | inr u =>
      rcases u with ⟨⟩
      simp only [Sum.elim_inr, map_pow]
      rfl
  -- Combine Step (LB) and Step (UB) for contradiction
  have hlow := hLB_P n (le_trans (le_max_right _ _) hn_ge) hne_K₀
  have hupp := hUB n (le_trans (le_max_left _ _) hn_ge)
  have hexp_contra :
      Real.exp (-c₃ * (δ₂ : ℝ) * (k : ℝ) ^ n) ≤
        Real.exp (-c₂ * (δ₁ : ℝ) * (δ₂ : ℝ) * (k : ℝ) ^ n) :=
    le_trans hlow hupp
  have hlin_contra := Real.exp_le_exp.mp hexp_contra
  have hδ₂_kn_pos : 0 < (δ₂ : ℝ) * (k : ℝ) ^ n := by
    have hδ₂_pos : (0 : ℝ) < (δ₂ : ℝ) := by
      have : 1 ≤ δ₂ := le_trans hδ₁_ge1 hδ₁_le_δ₂
      exact_mod_cast this
    exact mul_pos hδ₂_pos (pow_pos hk_rpos n)
  have hc2_le_c3 : c₂ * (δ₁ : ℝ) ≤ c₃ := by nlinarith
  linarith

/-- **Key Lemma 2.9 (`key_lemma_F_Theta_eq_zero`)**:
Given a regular `k`-Mahler system `b(z) f(z) = B(z) f(z^k)` over `Qbar` converging on `D_p(0, R)`,
an evaluation point `α ≠ 0` with `‖ι_p α‖ < min R 1`, and a linear relation
`∑ τ_i f_i(α) = 0` in `ℂ_[p]`, there exist a regular shift `n₀`, a monic polynomial
`P(z, T) ∈ Qbar[z][T]` of degree `d ≥ 1` (constructed internally as irreducible and separable in
`exists_local_branch_and_theta`), denominator `q_ϕ` nonvanishing at `ξ = α^{k^{n₀}}`, numerators
`c_ϕ`, a root `η₀` at `ξ` (constructed internally as simple), a matrix `M ∈ M_m(Qbar)`, the local
`p`-adic analytic branch `φtilde`, and the local analytic relation matrix `ϕ_an` such that
`M * ϕ_an` evaluates at `u = 0` to `A_{n₀}(α)` and the local analytic Mahler form vanishes
identically:
`∑ i j, C (ι_p (τ i)) * (M * ϕ_an) i j * taylorShift (ι_p ξ) ((f j).map ι_p) = 0`. -/
theorem key_lemma_F_Theta_eq_zero
    {p k m : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (hm : 1 ≤ m)
    (ι_p : Qbar →+* ℂ_[p])
    (b : Polynomial Qbar) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar))
    (f : Fin m → PowerSeries Qbar) (R : ℝ) (α : Qbar) (τ : Fin m → Qbar)
    (hb : b ≠ 0) (hB : B.det ≠ 0)
    (hconv : ∀ i, ConvergesOnPadicDisk p R ((f i).map ι_p))
    (hsys : ∀ i, (b : PowerSeries Qbar) * f i =
      ∑ j : Fin m, (B i j : PowerSeries Qbar) *
        PowerSeries.expand k (by omega) (f j))
    (hα_ne : α ≠ 0) (hα_lt : ‖ι_p α‖ < min R 1)
    (hreg : ∀ n : ℕ, b.eval (α ^ (k ^ n)) ≠ 0 ∧ B.det.eval (α ^ (k ^ n)) ≠ 0)
    (hval : ∑ i : Fin m, ι_p (τ i) * evalPadic ((f i).map ι_p) (ι_p α) = 0) :
    ∃ (n₀ d : ℕ) (P : Polynomial (Polynomial Qbar))
      (q_ϕ : Polynomial Qbar)
      (c_ϕ : Fin m → Fin m → Fin d → Polynomial Qbar)
      (η₀ : Qbar)
      (M : Matrix (Fin m) (Fin m) Qbar)
      (φtilde : PowerSeries ℂ_[p])
      (ϕ_an : Matrix (Fin m) (Fin m) (PowerSeries ℂ_[p])),
      let ξ : Qbar := α ^ (k ^ n₀)
      1 ≤ d ∧
      P.Monic ∧
      q_ϕ.eval ξ ≠ 0 ∧
      φtilde = (branchSeries P ξ η₀).map ι_p ∧
      PowerSeries.constantCoeff φtilde = ι_p η₀ ∧
      evalBivarSeries (P.map (Polynomial.mapRingHom ι_p))
        ((Polynomial.C (ι_p ξ) + Polynomial.X : Polynomial ℂ_[p]) : PowerSeries ℂ_[p])
        φtilde = 0 ∧
      (∀ i j : Fin m,
        (((q_ϕ.comp (Polynomial.C ξ + Polynomial.X)).map ι_p : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) *
          ϕ_an i j =
        ∑ r : Fin d,
          ((((c_ϕ i j r).comp (Polynomial.C ξ + Polynomial.X)).map ι_p : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) *
            φtilde ^ r.1) ∧
      (∀ i j : Fin m,
        PowerSeries.constantCoeff ((M.map (PowerSeries.C.comp ι_p) * ϕ_an) i j) =
          ι_p (iteratedMahlerMatrix k b B α n₀ i j)) ∧
      (∑ i : Fin m, ∑ j : Fin m,
        PowerSeries.C (ι_p (τ i)) *
          (M.map (PowerSeries.C.comp ι_p) * ϕ_an) i j *
          taylorShift (ι_p ξ) ((f j).map ι_p) = 0) := by
  have _ := hB
  obtain ⟨n₀, d, P, q_ϕ, c_ϕ, η₀, M, φtilde, ϕ_an, ρ, C₁,
    hd_pos, hP_monic, hq_ϕ_ξ, hφtilde_eq, hφtilde_const, hφtilde_solves,
    hϕ_an_rep, hΘ₀_const, hΘ_const, hF_inv, hF₀_const, hrel_an,
    hρ_pos, hρ_lt_ξ, hC1_ge1, hΘ_bound⟩ :=
    exists_local_branch_and_theta hk hm ι_p b B f R α τ hb hconv hsys hα_ne hα_lt hreg hval
  have hF₀_zero :=
    key_lemma_F₀_eq_zero hk hm ι_p b B f R α τ hb hconv hsys hα_ne hα_lt hreg
      n₀ η₀ M ϕ_an ρ C₁ hΘ_const hF_inv hF₀_const hrel_an hρ_pos hρ_lt_ξ hC1_ge1 hΘ_bound
  exact ⟨n₀, d, P, q_ϕ, c_ϕ, η₀, M, φtilde, ϕ_an,
    hd_pos, hP_monic, hq_ϕ_ξ, hφtilde_eq, hφtilde_const, hφtilde_solves,
    hϕ_an_rep, hΘ₀_const, hF₀_zero⟩

end MainTheorem

end DualPlaceMahler


