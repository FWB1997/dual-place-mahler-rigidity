import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Elementary $p$-Adic Liouville Inequality and Step (LB) Height Bounds

This module formalizes the $p$-adic Liouville lower bound and height estimates needed for
Step (LB) of Theorem 1 ($p$-Adic Univariate Linear Mahler Lifting Theorem) using an elementary
`DenomHouse` + `Algebra.norm ℚ` architecture (completely avoiding adelic height machinery).

## Main Contents

1. **Elementary Denominator-House Witness (`DenomHouse`)**:
   - `DenomHouse`, `denomHouse_zero`, `denomHouse_one`, `denomHouse_neg`, `denomHouse_mono`,
     `denomHouse_mul_pos_denom`, `denomHouse_add`, `denomHouse_add_same`, `denomHouse_mul`,
     `denomHouse_pow`, `denomHouse_sum_same`, `denomHouse_prod`, `denomHouse_exists_of_K₀`,
     `denomHouse_exists_finset`, `denomHouse_poly_eval`, `denomHouse_matrix_mul`.
2. **$p$-Adic Liouville Inequality**:
   - `isIntegral_norm_le_one_padic`, `int_padic_norm_ge_inv_abs`,
     `algebra_norm_int_of_isIntegral`, `padic_liouville_denomHouse`, `padic_liouville_log`.
3. **Inversion & Complete Step (LB) Height Bounds**:
   - `denomHouse_inv_with_norm`, `denomHouse_inv`,
   - `iteratedScalar`, `iteratedPolyMatrix`, `iteratedMahlerMatrix`,
   - `iterated_matrix_denomHouse`,
   - `eval_mvPoly_matrix_denomHouse`, `eval_mvPoly_matrix_liouville_bound`.
-/

namespace DualPlaceMahler

open scoped BigOperators IntermediateField

private lemma charZero_of_rat_algebra {K₀ : Type*} [Field K₀] [Algebra ℚ K₀] : CharZero K₀ :=
  (RingHom.charZero_iff (algebraMap ℚ K₀).injective).mp inferInstance

private lemma isIntegral_finset_sum {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (s : Finset ι) (f : ι → A) (hf : ∀ i ∈ s, IsIntegral R (f i)) :
    IsIntegral R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (isIntegral_zero : IsIntegral R (0 : A))
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma natAbs_cast_eq_abs_real (N : ℤ) : (N.natAbs : ℝ) = |(N : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-! ### 1. Elementary Denominator-House Witness (`DenomHouse`) -/

section DenomHouse

/-- An elementary denominator-house witness for an element `x` of a number field `K₀`:
a positive integer denominator `q` clearing `x` to an algebraic integer (`IsIntegral ℤ (q * x)`),
together with an archimedean house bound `M ≥ 1` bounding `‖σ x‖` across all embeddings
`σ : K₀ →ₐ[ℚ] ℂ`. -/
def DenomHouse {K₀ : Type*} [Field K₀] [Algebra ℚ K₀] (x : K₀) (q : ℕ) (M : ℝ) : Prop :=
  0 < q ∧ 1 ≤ M ∧ IsIntegral ℤ ((q : K₀) * x) ∧ ∀ σ : K₀ →ₐ[ℚ] ℂ, ‖σ x‖ ≤ M

variable {K₀ : Type*} [Field K₀] [Algebra ℚ K₀]

theorem denomHouse_zero : DenomHouse (0 : K₀) 1 1 := by
  refine ⟨Nat.one_pos, le_rfl, ?_, fun σ => ?_⟩
  · simpa using (isIntegral_zero : IsIntegral ℤ (0 : K₀))
  · simp

theorem denomHouse_one : DenomHouse (1 : K₀) 1 1 := by
  refine ⟨Nat.one_pos, le_rfl, ?_, fun σ => ?_⟩
  · simpa using (isIntegral_one : IsIntegral ℤ (1 : K₀))
  · simp

theorem denomHouse_neg {x : K₀} {q : ℕ} {M : ℝ} (h : DenomHouse x q M) :
    DenomHouse (-x) q M := by
  rcases h with ⟨hq, hM, hint, hσ⟩
  refine ⟨hq, hM, ?_, fun σ => ?_⟩
  · rw [mul_neg]
    exact hint.neg
  · rw [map_neg, norm_neg]
    exact hσ σ

theorem denomHouse_mono {x : K₀} {q q' : ℕ} {M M' : ℝ}
    (hdvd : q ∣ q') (hq' : 0 < q') (hMM' : M ≤ M') (h : DenomHouse x q M) :
    DenomHouse x q' M' := by
  rcases h with ⟨_, hM, hint, hσ⟩
  rcases hdvd with ⟨d, rfl⟩
  refine ⟨hq', le_trans hM hMM', ?_, fun σ => le_trans (hσ σ) hMM'⟩
  have hcast : ((q * d : ℕ) : K₀) * x = (d : K₀) * ((q : K₀) * x) := by
    push_cast
    ring
  rw [hcast]
  exact (isIntegral_natCast (R := ℤ) d).mul hint

theorem denomHouse_mul_pos_denom {x : K₀} {q d : ℕ} {M : ℝ}
    (hd : 0 < d) (h : DenomHouse x q M) :
    DenomHouse x (d * q) M :=
  denomHouse_mono (dvd_mul_left q d) (Nat.mul_pos hd h.1) le_rfl h

theorem denomHouse_add {x y : K₀} {q₁ q₂ : ℕ} {M₁ M₂ : ℝ}
    (hx : DenomHouse x q₁ M₁) (hy : DenomHouse y q₂ M₂) :
    DenomHouse (x + y) (q₁ * q₂) (M₁ + M₂) := by
  rcases hx with ⟨hq₁, hM₁, hint₁, hσ₁⟩
  rcases hy with ⟨hq₂, hM₂, hint₂, hσ₂⟩
  refine ⟨Nat.mul_pos hq₁ hq₂, by linarith, ?_, fun σ => ?_⟩
  · have hEq : ((q₁ * q₂ : ℕ) : K₀) * (x + y) =
        (q₂ : K₀) * ((q₁ : K₀) * x) + (q₁ : K₀) * ((q₂ : K₀) * y) := by
      push_cast
      ring
    rw [hEq]
    exact ((isIntegral_natCast (R := ℤ) q₂).mul hint₁).add
      ((isIntegral_natCast (R := ℤ) q₁).mul hint₂)
  · rw [map_add]
    exact le_trans (norm_add_le _ _) (add_le_add (hσ₁ σ) (hσ₂ σ))

theorem denomHouse_add_same {x y : K₀} {q : ℕ} {M₁ M₂ : ℝ}
    (hx : DenomHouse x q M₁) (hy : DenomHouse y q M₂) :
    DenomHouse (x + y) q (M₁ + M₂) := by
  rcases hx with ⟨hq, hM₁, hint₁, hσ₁⟩
  rcases hy with ⟨_, hM₂, hint₂, hσ₂⟩
  refine ⟨hq, by linarith, ?_, fun σ => ?_⟩
  · rw [mul_add]
    exact hint₁.add hint₂
  · rw [map_add]
    exact le_trans (norm_add_le _ _) (add_le_add (hσ₁ σ) (hσ₂ σ))

theorem denomHouse_mul {x y : K₀} {q₁ q₂ : ℕ} {M₁ M₂ : ℝ}
    (hx : DenomHouse x q₁ M₁) (hy : DenomHouse y q₂ M₂) :
    DenomHouse (x * y) (q₁ * q₂) (M₁ * M₂) := by
  rcases hx with ⟨hq₁, hM₁, hint₁, hσ₁⟩
  rcases hy with ⟨hq₂, hM₂, hint₂, hσ₂⟩
  refine ⟨Nat.mul_pos hq₁ hq₂, one_le_mul_of_one_le_of_one_le hM₁ hM₂, ?_, fun σ => ?_⟩
  · have hEq : ((q₁ * q₂ : ℕ) : K₀) * (x * y) = ((q₁ : K₀) * x) * ((q₂ : K₀) * y) := by
      push_cast
      ring
    rw [hEq]
    exact hint₁.mul hint₂
  · rw [map_mul, norm_mul]
    exact mul_le_mul (hσ₁ σ) (hσ₂ σ) (norm_nonneg _) (by linarith)

theorem denomHouse_pow {x : K₀} {q : ℕ} {M : ℝ} (h : DenomHouse x q M) :
    ∀ n : ℕ, DenomHouse (x ^ n) (q ^ n) (M ^ n)
  | 0 => by simpa using (denomHouse_one (K₀ := K₀))
  | n + 1 => by
    rw [pow_succ, pow_succ, pow_succ]
    exact denomHouse_mul (denomHouse_pow h n) h

theorem denomHouse_sum_same {ι : Type*} (s : Finset ι) (f : ι → K₀) (q : ℕ) (M : ι → ℝ)
    (hq : 0 < q) (hf : ∀ i ∈ s, DenomHouse (f i) q (M i)) :
    DenomHouse (∑ i ∈ s, f i) q (max 1 (∑ i ∈ s, M i)) := by
  refine ⟨hq, le_max_left _ _, ?_, fun σ => ?_⟩
  · rw [Finset.mul_sum]
    exact isIntegral_finset_sum s (fun i => (q : K₀) * f i) (fun i hi => (hf i hi).2.2.1)
  · rw [map_sum]
    refine le_trans (norm_sum_le s _) ?_
    refine le_trans (Finset.sum_le_sum fun i hi => (hf i hi).2.2.2 σ) (le_max_right _ _)

theorem denomHouse_prod {ι : Type*} (s : Finset ι) (f : ι → K₀) (q : ι → ℕ) (M : ι → ℝ)
    (hf : ∀ i ∈ s, DenomHouse (f i) (q i) (M i)) :
    DenomHouse (∏ i ∈ s, f i) (∏ i ∈ s, q i) (∏ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (denomHouse_one (K₀ := K₀))
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact denomHouse_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [Algebra ℚ K₀] in
private lemma isIntegral_int_cast_mul_iff_natAbs (m : ℤ) (x : K₀) :
    IsIntegral ℤ ((m.natAbs : K₀) * x) ↔ IsIntegral ℤ ((m : K₀) * x) := by
  rcases Int.natAbs_eq m with hm | hm
  · have hcast : (m : K₀) = (m.natAbs : K₀) := by
      conv_lhs => rw [hm]
      simp
    rw [hcast]
  · have hcast : (m : K₀) = -((m.natAbs : K₀)) := by
      conv_lhs => rw [hm]
      simp
    rw [hcast, neg_mul]
    exact ⟨fun h => h.neg, fun h => by simpa using h.neg⟩

theorem denomHouse_exists_of_K₀ [FiniteDimensional ℚ K₀] (x : K₀) :
    ∃ (q : ℕ) (M : ℝ), DenomHouse x q M := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  obtain ⟨⟨m, hm⟩, hmx⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (R := ℤ) (Rₘ := ℚ)
      (nonZeroDivisors ℤ) x hx
  have hm_ne : m ≠ 0 := nonZeroDivisors.ne_zero hm
  have hq_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm_ne
  have hmx' : IsIntegral ℤ ((m : K₀) * x) := by
    simpa [Submonoid.smul_def, zsmul_eq_mul] using hmx
  have hint : IsIntegral ℤ ((m.natAbs : K₀) * x) :=
    (isIntegral_int_cast_mul_iff_natAbs m x).mpr hmx'
  let M : ℝ := 1 + ∑ σ : K₀ →ₐ[ℚ] ℂ, ‖σ x‖
  refine ⟨m.natAbs, M, hq_pos, ?_, hint, fun σ => ?_⟩
  · have hnonneg : 0 ≤ ∑ τ : K₀ →ₐ[ℚ] ℂ, ‖τ x‖ :=
      Finset.sum_nonneg fun τ _ => norm_nonneg _
    linarith
  · have hle : ‖σ x‖ ≤ ∑ τ : K₀ →ₐ[ℚ] ℂ, ‖τ x‖ :=
      Finset.single_le_sum (fun τ _ => norm_nonneg _) (Finset.mem_univ σ)
    linarith

theorem denomHouse_exists_finset [FiniteDimensional ℚ K₀] (S : Finset K₀) :
    ∃ (q : ℕ) (M : ℝ), 0 < q ∧ 1 ≤ M ∧ ∀ x ∈ S, DenomHouse x q M := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1, 1, Nat.one_pos, le_rfl, fun x hx => (Finset.notMem_empty x hx).elim⟩
  | @insert a s ha ih =>
    obtain ⟨q₁, M₁, hq₁, hM₁, hs⟩ := ih
    obtain ⟨q₂, M₂, haDH⟩ := denomHouse_exists_of_K₀ a
    refine ⟨q₁ * q₂, max M₁ M₂, Nat.mul_pos hq₁ haDH.1, le_trans hM₁ (le_max_left _ _), ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact denomHouse_mono (dvd_mul_left q₂ q₁) (Nat.mul_pos hq₁ haDH.1) (le_max_right _ _) haDH
    · exact denomHouse_mono (dvd_mul_right q₁ q₂) (Nat.mul_pos hq₁ haDH.1) (le_max_left _ _)
        (hs x hxs)

theorem denomHouse_poly_eval {f : Polynomial K₀} {x : K₀}
    {q_f q_x d : ℕ} {M_f M_x : ℝ}
    (hd : f.natDegree ≤ d)
    (hf : ∀ r ≤ d, DenomHouse (f.coeff r) q_f M_f)
    (hx : DenomHouse x q_x M_x) :
    DenomHouse (f.eval x) (q_f * q_x ^ d) (((d : ℝ) + 1) * M_f * M_x ^ d) := by
  have h0 := hf 0 (Nat.zero_le d)
  have hqf_pos : 0 < q_f := h0.1
  have hMf_ge : 1 ≤ M_f := h0.2.1
  have hMx_ge : 1 ≤ M_x := hx.2.1
  have hq_pos : 0 < q_f * q_x ^ d := Nat.mul_pos hqf_pos (pow_pos hx.1 d)
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  have hterm : ∀ r ∈ Finset.range (d + 1),
      DenomHouse (f.coeff r * x ^ r) (q_f * q_x ^ d) (M_f * M_x ^ d) := by
    intro r hr
    have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hxr : DenomHouse (x ^ r) (q_x ^ d) (M_x ^ d) :=
      denomHouse_mono (pow_dvd_pow q_x hrd) (pow_pos hx.1 d)
        (pow_le_pow_right₀ hMx_ge hrd) (denomHouse_pow hx r)
    exact denomHouse_mul (hf r hrd) hxr
  have hsum := denomHouse_sum_same (Finset.range (d + 1)) (fun r => f.coeff r * x ^ r)
    (q_f * q_x ^ d) (fun _ => M_f * M_x ^ d) hq_pos hterm
  have hM_eq : max 1 (∑ _r ∈ Finset.range (d + 1), M_f * M_x ^ d) =
      ((d : ℝ) + 1) * M_f * M_x ^ d := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hge : 1 ≤ ((d : ℝ) + 1) * (M_f * M_x ^ d) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      have hMx_pow : 1 ≤ M_x ^ d := one_le_pow₀ hMx_ge
      exact one_le_mul_of_one_le_of_one_le hd1 (one_le_mul_of_one_le_of_one_le hMf_ge hMx_pow)
    rw [max_eq_right hge]
    ring
  rwa [hM_eq] at hsum

theorem denomHouse_matrix_mul {m : ℕ} (hm : 1 ≤ m)
    {U V : Matrix (Fin m) (Fin m) K₀} {q₁ q₂ : ℕ} {M₁ M₂ : ℝ}
    (hU : ∀ i j : Fin m, DenomHouse (U i j) q₁ M₁)
    (hV : ∀ i j : Fin m, DenomHouse (V i j) q₂ M₂) :
    ∀ i j : Fin m, DenomHouse ((U * V) i j) (q₁ * q₂) ((m : ℝ) * M₁ * M₂) := by
  intro i j
  have hi0 : Fin m := ⟨0, hm⟩
  have hq₁ : 0 < q₁ := (hU hi0 hi0).1
  have hq₂ : 0 < q₂ := (hV hi0 hi0).1
  have hM₁ : 1 ≤ M₁ := (hU hi0 hi0).2.1
  have hM₂ : 1 ≤ M₂ := (hV hi0 hi0).2.1
  rw [Matrix.mul_apply]
  have hsum := denomHouse_sum_same (Finset.univ : Finset (Fin m))
    (fun t => U i t * V t j) (q₁ * q₂) (fun _ => M₁ * M₂) (Nat.mul_pos hq₁ hq₂)
    (fun t _ => denomHouse_mul (hU i t) (hV t j))
  have hM_eq : max 1 (∑ _t : Fin m, M₁ * M₂) = (m : ℝ) * M₁ * M₂ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hge : 1 ≤ (m : ℝ) * (M₁ * M₂) :=
      one_le_mul_of_one_le_of_one_le hm1 (one_le_mul_of_one_le_of_one_le hM₁ hM₂)
    rw [max_eq_right hge]
    ring
  rwa [hM_eq] at hsum

end DenomHouse

/-! ### 2. $p$-Adic Liouville Inequality (`padic_liouville_denomHouse`) -/

section PadicLiouville

variable {K₀ : Type*} [Field K₀] [Algebra ℚ K₀] [FiniteDimensional ℚ K₀]

private lemma padicComplex_norm_intCast {p : ℕ} [Fact p.Prime] (c : ℤ) :
    ‖(c : ℂ_[p])‖ = ‖(c : ℚ_[p])‖ := by
  have h : (c : ℂ_[p]) = ((c : ℚ_[p]) : ℂ_[p]) := by
    rw [PadicComplex.coe_eq, ← map_intCast (algebraMap ℚ_[p] ℂ_[p]) c]
    rfl
  rw [h, PadicComplex.norm_extends']

private lemma padicComplex_norm_int_le_one {p : ℕ} [Fact p.Prime] (c : ℤ) :
    ‖(c : ℂ_[p])‖ ≤ 1 := by
  rw [padicComplex_norm_intCast]
  exact Padic.norm_int_le_one c

private lemma padicComplex_norm_nat_le_one {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ‖(n : ℂ_[p])‖ ≤ 1 := by
  simpa using padicComplex_norm_int_le_one (p := p) (n : ℤ)

private lemma padicComplex_norm_sum_lt {p : ℕ} [Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℂ_[p]) {R : ℝ} (hR : 0 < R) (hf : ∀ i ∈ s, ‖f i‖ < R) :
    ‖∑ i ∈ s, f i‖ < R := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hR
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine lt_of_le_of_lt (PadicComplex.isNonarchimedean p (f a) (∑ i ∈ s, f i)) ?_
    exact max_lt (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit [FiniteDimensional ℚ K₀] in
/-- Any element `x : K₀` that is integral over `ℤ` has `p`-adic norm `≤ 1` under every
`ℚ`-embedding `τ : K₀ →ₐ[ℚ] ℂ_[p]`. -/
theorem isIntegral_norm_le_one_padic {p : ℕ} [Fact p.Prime]
    {x : K₀} (hx : IsIntegral ℤ x) (τ : K₀ →ₐ[ℚ] ℂ_[p]) :
    ‖τ x‖ ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨P, hP_monic, hP_eval⟩ := hx
  set d := P.natDegree
  have hτ_eval : P.eval₂ (Int.castRingHom ℂ_[p]) (τ x) = 0 := by
    have hmap : τ.toRingHom (P.eval₂ (algebraMap ℤ K₀) x) = 0 := by
      change τ (P.eval₂ (algebraMap ℤ K₀) x) = 0
      rw [hP_eval, map_zero]
    rw [Polynomial.hom_eval₂] at hmap
    have hcomp : τ.toRingHom.comp (algebraMap ℤ K₀) = Int.castRingHom ℂ_[p] := by
      ext
      simp
    rwa [hcomp] at hmap
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hτ_eval
  have hlead : P.coeff d = 1 := hP_monic.coeff_natDegree
  simp only [d, hlead, eq_intCast, Int.cast_one, one_mul] at hτ_eval
  have hpow : (τ x) ^ d = -(∑ i ∈ Finset.range d, (P.coeff i : ℂ_[p]) * (τ x) ^ i) := by
    exact eq_neg_of_add_eq_zero_right hτ_eval
  have hnorm_eq : ‖τ x‖ ^ d = ‖∑ i ∈ Finset.range d, (P.coeff i : ℂ_[p]) * (τ x) ^ i‖ := by
    rw [← norm_pow, hpow, norm_neg]
  have hR_pos : 0 < ‖τ x‖ ^ d := pow_pos (by linarith) d
  have hlt : ‖∑ i ∈ Finset.range d, (P.coeff i : ℂ_[p]) * (τ x) ^ i‖ < ‖τ x‖ ^ d := by
    refine padicComplex_norm_sum_lt (Finset.range d) _ hR_pos fun i hi => ?_
    have hid : i < d := Finset.mem_range.mp hi
    rw [norm_mul, norm_pow]
    have hc : ‖(P.coeff i : ℂ_[p])‖ ≤ 1 := padicComplex_norm_int_le_one (P.coeff i)
    calc
      ‖(P.coeff i : ℂ_[p])‖ * ‖τ x‖ ^ i ≤ 1 * ‖τ x‖ ^ i :=
        mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg _) i)
      _ = ‖τ x‖ ^ i := one_mul _
      _ < ‖τ x‖ ^ d := pow_lt_pow_right₀ hgt hid
  linarith

/-- For any nonzero rational integer `N : ℤ`, its `p`-adic norm in `ℂ_[p]` satisfies
`|N|⁻¹ ≤ ‖(N : ℂ_[p])‖`. -/
theorem int_padic_norm_ge_inv_abs {p : ℕ} [Fact p.Prime] {N : ℤ} (hN : N ≠ 0) :
    (|(N : ℝ)|)⁻¹ ≤ ‖(N : ℂ_[p])‖ := by
  have hp : Nat.Prime p := Fact.out
  rw [padicComplex_norm_intCast]
  have hNq : (N : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr hN
  rw [Padic.norm_eq_zpow_neg_valuation hNq, Padic.valuation_intCast, zpow_neg, zpow_natCast]
  have hdiv : p ^ padicValInt p N ∣ N.natAbs := by
    simp [padicValInt]
  have hnat_le : p ^ padicValInt p N ≤ N.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hN) hdiv
  have hreal_le : (p : ℝ) ^ padicValInt p N ≤ |(N : ℝ)| := by
    have h1 : ((p ^ padicValInt p N : ℕ) : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast hnat_le
    simpa [natAbs_cast_eq_abs_real] using h1
  have hpos : 0 < (p : ℝ) ^ padicValInt p N := pow_pos (by exact_mod_cast hp.pos) _
  exact inv_anti₀ hpos hreal_le

/-- The `ℚ`-algebra norm of any nonzero algebraic integer `x : K₀` is a nonzero rational
integer. -/
theorem algebra_norm_int_of_isIntegral {x : K₀} (hx : IsIntegral ℤ x) (hx0 : x ≠ 0) :
    ∃ N : ℤ, N ≠ 0 ∧ Algebra.norm ℚ x = (N : ℚ) := by
  have hnorm_int : IsIntegral ℤ (Algebra.norm ℚ x) := Algebra.isIntegral_norm ℚ hx
  obtain ⟨N, hN_eq⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).mp hnorm_int
  have hN_ne : N ≠ 0 := by
    intro h0
    subst h0
    have hnorm0 : Algebra.norm ℚ x = 0 := by simpa using hN_eq.symm
    exact (Algebra.norm_ne_zero_iff.mpr hx0) hnorm0
  exact ⟨N, hN_ne, by simpa using hN_eq.symm⟩

/-- Archimedean upper bound on `|N|` when `N = Algebra.norm ℚ (q * β)` and `DenomHouse β q M`. -/
private lemma norm_int_abs_le_denomHouse {β : K₀} {q : ℕ} {M : ℝ} {N : ℤ}
    (h : DenomHouse β q M) (hN_eq : Algebra.norm ℚ ((q : K₀) * β) = (N : ℚ)) :
    |(N : ℝ)| ≤ ((q : ℝ) * M) ^ Module.finrank ℚ K₀ := by
  rcases h with ⟨hq, hM, _, hσ⟩
  have hprod : (N : ℂ) = ∏ σ : K₀ →ₐ[ℚ] ℂ, σ ((q : K₀) * β) := by
    have h1 := Algebra.norm_eq_prod_embeddings (K := ℚ) (L := K₀) (E := ℂ) ((q : K₀) * β)
    rw [hN_eq] at h1
    simpa using h1
  have hnorm : |(N : ℝ)| = ∏ σ : K₀ →ₐ[ℚ] ℂ, ‖σ ((q : K₀) * β)‖ := by
    have := congrArg norm hprod
    simpa [Complex.norm_intCast, norm_prod] using this
  rw [hnorm]
  calc
    ∏ σ : K₀ →ₐ[ℚ] ℂ, ‖σ ((q : K₀) * β)‖
        ≤ ∏ _σ : K₀ →ₐ[ℚ] ℂ, ((q : ℝ) * M) := by
      refine Finset.prod_le_prod₀ (fun σ _ => norm_nonneg _) fun σ _ => ?_
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hσ σ) (Nat.cast_nonneg q)
    _ = ((q : ℝ) * M) ^ Fintype.card (K₀ →ₐ[ℚ] ℂ) := by
      rw [Finset.prod_const, Finset.card_univ]
    _ = ((q : ℝ) * M) ^ Module.finrank ℚ K₀ := by
      rw [AlgHom.card ℚ K₀ ℂ]

/-- **$p$-Adic Liouville Inequality (`DenomHouse` form)**:
For any nonzero `β : K₀` with `DenomHouse β q M`, any prime `p`, and any `ℚ`-embedding
`ι_p : K₀ →ₐ[ℚ] ℂ_[p]`, we have
`(((q : ℝ) * M) ^ [K₀ : ℚ])⁻¹ ≤ ‖ι_p β‖`. -/
theorem padic_liouville_denomHouse {p : ℕ} [Fact p.Prime] (ι_p : K₀ →ₐ[ℚ] ℂ_[p])
    {β : K₀} {q : ℕ} {M : ℝ} (hβ : β ≠ 0) (h : DenomHouse β q M) :
    (((q : ℝ) * M) ^ Module.finrank ℚ K₀)⁻¹ ≤ ‖ι_p β‖ := by
  have : CharZero K₀ := charZero_of_rat_algebra
  have hq : 0 < q := h.1
  have hM : 1 ≤ M := h.2.1
  have hx_int : IsIntegral ℤ ((q : K₀) * β) := h.2.2.1
  have hx0 : (q : K₀) * β ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne') hβ
  obtain ⟨N, hN_ne, hN_eq⟩ := algebra_norm_int_of_isIntegral hx_int hx0
  have hN_abs_le : |(N : ℝ)| ≤ ((q : ℝ) * M) ^ Module.finrank ℚ K₀ :=
    norm_int_abs_le_denomHouse h hN_eq
  have hN_abs_pos : 0 < |(N : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hN_ne)
  have hprod_p : (N : ℂ_[p]) = ∏ τ : K₀ →ₐ[ℚ] ℂ_[p], τ ((q : K₀) * β) := by
    have h1 := Algebra.norm_eq_prod_embeddings (K := ℚ) (L := K₀) (E := ℂ_[p]) ((q : K₀) * β)
    rw [hN_eq] at h1
    simpa using h1
  have hnorm_p : ‖(N : ℂ_[p])‖ = ∏ τ : K₀ →ₐ[ℚ] ℂ_[p], ‖τ ((q : K₀) * β)‖ := by
    have := congrArg norm hprod_p
    simpa [norm_prod] using this
  have hprod_le : ‖(N : ℂ_[p])‖ ≤ ‖ι_p ((q : K₀) * β)‖ := by
    classical
    rw [hnorm_p, ← Finset.mul_prod_erase Finset.univ (fun τ : K₀ →ₐ[ℚ] ℂ_[p] => ‖τ ((q : K₀) * β)‖)
      (Finset.mem_univ ι_p)]
    have herase : ∏ τ ∈ Finset.univ.erase ι_p, ‖τ ((q : K₀) * β)‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun τ _ => norm_nonneg _)
        (fun τ _ => isIntegral_norm_le_one_padic hx_int τ)
    calc
      ‖ι_p ((q : K₀) * β)‖ * ∏ τ ∈ Finset.univ.erase ι_p, ‖τ ((q : K₀) * β)‖
          ≤ ‖ι_p ((q : K₀) * β)‖ * 1 :=
        mul_le_mul_of_nonneg_left herase (norm_nonneg _)
      _ = ‖ι_p ((q : K₀) * β)‖ := mul_one _
  have hq_norm : ‖ι_p ((q : K₀) * β)‖ ≤ ‖ι_p β‖ := by
    rw [map_mul, map_natCast, norm_mul]
    calc
      ‖(q : ℂ_[p])‖ * ‖ι_p β‖ ≤ 1 * ‖ι_p β‖ :=
        mul_le_mul_of_nonneg_right (padicComplex_norm_nat_le_one q) (norm_nonneg _)
      _ = ‖ι_p β‖ := one_mul _
  calc
    (((q : ℝ) * M) ^ Module.finrank ℚ K₀)⁻¹ ≤ (|(N : ℝ)|)⁻¹ := inv_anti₀ hN_abs_pos hN_abs_le
    _ ≤ ‖(N : ℂ_[p])‖ := int_padic_norm_ge_inv_abs hN_ne
    _ ≤ ‖ι_p ((q : K₀) * β)‖ := hprod_le
    _ ≤ ‖ι_p β‖ := hq_norm

/-- **$p$-Adic Liouville Inequality (logarithmic form)**:
`-[K₀ : ℚ] * (log q + log M) ≤ log ‖ι_p β‖`. -/
theorem padic_liouville_log {p : ℕ} [Fact p.Prime] (ι_p : K₀ →ₐ[ℚ] ℂ_[p])
    {β : K₀} {q : ℕ} {M : ℝ} (hβ : β ≠ 0) (h : DenomHouse β q M) :
    -(Module.finrank ℚ K₀ : ℝ) * (Real.log q + Real.log M) ≤ Real.log ‖ι_p β‖ := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr h.1
  have hM_pos : (0 : ℝ) < M := by linarith [h.2.1]
  have hqM_pos : (0 : ℝ) < (q : ℝ) * M := mul_pos hq_pos hM_pos
  have hinv_pos : 0 < (((q : ℝ) * M) ^ Module.finrank ℚ K₀)⁻¹ :=
    inv_pos.mpr (pow_pos hqM_pos _)
  have hlog_le := Real.log_le_log hinv_pos (padic_liouville_denomHouse ι_p hβ h)
  rw [Real.log_inv, Real.log_pow, Real.log_mul hq_pos.ne' hM_pos.ne'] at hlog_le
  linarith

end PadicLiouville

/-! ### 3. Inversion & Complete Step (LB) Height Bounds -/

section InversionAndStepLB

variable {K₀ : Type*} [Field K₀] [Algebra ℚ K₀] [FiniteDimensional ℚ K₀]

/-- For an algebraic integer `x : K₀` (`x ≠ 0`) with `Algebra.norm ℚ x = N`,
`(N.natAbs : K₀) * x⁻¹` is an algebraic integer (proved via `minpoly ℤ x` and `divX`). -/
private lemma isIntegral_norm_natAbs_mul_inv {x : K₀} {N : ℤ}
    (hx : IsIntegral ℤ x) (hx0 : x ≠ 0) (hN : Algebra.norm ℚ x = (N : ℚ)) :
    IsIntegral ℤ ((N.natAbs : K₀) * x⁻¹) := by
  set f : Polynomial ℤ := minpoly ℤ x
  have hf_map : minpoly ℚ x = f.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (K := ℚ) hx
  have hf_monic : f.Monic := minpoly.monic hx
  have hnorm_formula : Algebra.norm ℚ x =
      ((-1) ^ (minpoly ℚ x).natDegree * (minpoly ℚ x).coeff 0) ^
        Module.finrank ℚ⟮x⟯ K₀ := by
    have hx_q : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    rw [Algebra.norm_eq_norm_adjoin ℚ x]
    congr 1
    let pb := IntermediateField.adjoin.powerBasis hx_q
    have hgen : pb.gen = IntermediateField.AdjoinSimple.gen ℚ x :=
      IntermediateField.adjoin.powerBasis_gen hx_q
    have hmin : minpoly ℚ pb.gen = minpoly ℚ x := by
      rw [← minpoly.algebraMap_eq (algebraMap ℚ⟮x⟯ K₀).injective, hgen,
        IntermediateField.AdjoinSimple.algebraMap_gen]
    have hdim : pb.dim = (minpoly ℚ x).natDegree := by
      rw [IntermediateField.adjoin.powerBasis_dim]
    rw [← hgen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb, hdim, hmin]
  have hnatDeg : (minpoly ℚ x).natDegree = f.natDegree := by
    rw [hf_map, hf_monic.natDegree_map]
  have hcoeff0 : (minpoly ℚ x).coeff 0 = (f.coeff 0 : ℚ) := by
    rw [hf_map, Polynomial.coeff_map]
    rfl
  set r : ℕ := Module.finrank ℚ⟮x⟯ K₀
  have hr_pos : 0 < r := Module.finrank_pos
  have hN_eq_int : N = ((-1 : ℤ) ^ f.natDegree * f.coeff 0) ^ r := by
    have hq_eq : (N : ℚ) = (((-1 : ℤ) ^ f.natDegree * f.coeff 0) ^ r : ℤ) := by
      rw [← hN, hnorm_formula, hnatDeg, hcoeff0]
      push_cast
      rfl
    exact Int.cast_injective hq_eq
  have hdvd_N : f.coeff 0 ∣ N := by
    rw [hN_eq_int]
    have hr_succ : r = (r - 1) + 1 := (Nat.sub_add_cancel hr_pos).symm
    rw [hr_succ, pow_succ]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  have hdvd_natAbs : f.coeff 0 ∣ (N.natAbs : ℤ) := Int.dvd_natAbs.mpr hdvd_N
  obtain ⟨s, hs⟩ := hdvd_natAbs
  have hdivX : Polynomial.X * f.divX + Polynomial.C (f.coeff 0) = f :=
    Polynomial.X_mul_divX_add f
  have haeval : x * Polynomial.aeval x f.divX + (f.coeff 0 : K₀) = 0 := by
    have h := congrArg (Polynomial.aeval (R := ℤ) x) hdivX
    simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at h
    have hmin0 : Polynomial.aeval x f = 0 := minpoly.aeval ℤ x
    rw [hmin0] at h
    simpa using h
  have hc0_inv : (f.coeff 0 : K₀) * x⁻¹ = -Polynomial.aeval x f.divX := by
    have h1 : (f.coeff 0 : K₀) = -(x * Polynomial.aeval x f.divX) :=
      eq_neg_of_add_eq_zero_right haeval
    rw [h1, neg_mul, mul_comm x, mul_assoc, mul_inv_cancel₀ hx0, mul_one]
  have hmul : (N.natAbs : K₀) * x⁻¹ = (s : K₀) * (-Polynomial.aeval x f.divX) := by
    have hs_cast : (N.natAbs : K₀) = (f.coeff 0 : K₀) * (s : K₀) := by
      have h1 := congrArg (Int.cast (R := K₀)) hs
      simpa using h1
    rw [hs_cast, mul_comm (f.coeff 0 : K₀), mul_assoc, hc0_inv]
  rw [hmul]
  have haeval_int : IsIntegral ℤ (Polynomial.aeval x f.divX) := by
    rw [Polynomial.aeval_eq_sum_range]
    refine isIntegral_finset_sum _ _ fun i _ => ?_
    simpa [Algebra.smul_def] using (isIntegral_intCast (R := ℤ) (f.divX.coeff i)).mul (hx.pow i)
  exact (isIntegral_intCast (R := ℤ) s).mul haeval_int.neg

/-- **Denominator-House Inversion (explicit norm version)**:
If `γ ≠ 0`, `DenomHouse γ q M`, and `Algebra.norm ℚ (q * γ) = N`, then `N.natAbs > 0`,
`N.natAbs ≤ (q * M) ^ [K₀ : ℚ]`, and
`DenomHouse γ⁻¹ N.natAbs (max 1 (q * (q * M) ^ ([K₀ : ℚ] - 1)))`. -/
theorem denomHouse_inv_with_norm {γ : K₀} {q : ℕ} {M : ℝ} {N : ℤ}
    (hγ : γ ≠ 0) (h : DenomHouse γ q M) (hN : Algebra.norm ℚ ((q : K₀) * γ) = (N : ℚ)) :
    0 < N.natAbs ∧
    (N.natAbs : ℝ) ≤ ((q : ℝ) * M) ^ Module.finrank ℚ K₀ ∧
    DenomHouse γ⁻¹ N.natAbs (max 1 ((q : ℝ) * ((q : ℝ) * M) ^ (Module.finrank ℚ K₀ - 1))) := by
  have : CharZero K₀ := charZero_of_rat_algebra
  have hq : 0 < q := h.1
  have hM : 1 ≤ M := h.2.1
  have hx_int : IsIntegral ℤ ((q : K₀) * γ) := h.2.2.1
  have hx0 : (q : K₀) * γ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hq.ne') hγ
  have hN_ne : N ≠ 0 := by
    intro h0
    subst h0
    have hnorm0 : Algebra.norm ℚ ((q : K₀) * γ) = 0 := by
      rw [hN, Int.cast_zero]
    exact (Algebra.norm_ne_zero_iff.mpr hx0) hnorm0
  have hN_pos : 0 < N.natAbs := Int.natAbs_pos.mpr hN_ne
  have hN_le : (N.natAbs : ℝ) ≤ ((q : ℝ) * M) ^ Module.finrank ℚ K₀ := by
    have h1 := norm_int_abs_le_denomHouse h hN
    simpa [natAbs_cast_eq_abs_real] using h1
  refine ⟨hN_pos, hN_le, hN_pos, le_max_left _ _, ?_, fun σ => ?_⟩
  · have hinv_int : IsIntegral ℤ ((N.natAbs : K₀) * ((q : K₀) * γ)⁻¹) :=
      isIntegral_norm_natAbs_mul_inv hx_int hx0 hN
    have hEq : (N.natAbs : K₀) * γ⁻¹ = (q : K₀) * ((N.natAbs : K₀) * ((q : K₀) * γ)⁻¹) := by
      rw [mul_inv, ← mul_assoc, mul_comm (q : K₀) (N.natAbs : K₀), mul_assoc (N.natAbs : K₀),
        ← mul_assoc (q : K₀), mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.ne'), one_mul]
    rw [hEq]
    exact (isIntegral_natCast (R := ℤ) q).mul hinv_int
  · classical
    refine le_trans ?_ (le_max_right 1 _)
    have hprod : (N : ℂ) = ∏ τ : K₀ →ₐ[ℚ] ℂ, τ ((q : K₀) * γ) := by
      have h1 := Algebra.norm_eq_prod_embeddings (K := ℚ) (L := K₀) (E := ℂ) ((q : K₀) * γ)
      rw [hN] at h1
      simpa using h1
    have hnorm_N : |(N : ℝ)| =
        ‖σ ((q : K₀) * γ)‖ * ∏ τ ∈ Finset.univ.erase σ, ‖τ ((q : K₀) * γ)‖ := by
      have h1 := congrArg norm hprod
      simp only [Complex.norm_intCast, norm_prod] at h1
      rw [h1, Finset.mul_prod_erase Finset.univ (fun τ : K₀ →ₐ[ℚ] ℂ => ‖τ ((q : K₀) * γ)‖)
        (Finset.mem_univ σ)]
    have hN_ge_one : (1 : ℝ) ≤ |(N : ℝ)| := by
      have h1 : (1 : ℕ) ≤ N.natAbs := hN_pos
      have h2 : (1 : ℝ) ≤ (N.natAbs : ℝ) := by exact_mod_cast h1
      simpa [natAbs_cast_eq_abs_real] using h2
    have hσx_pos : 0 < ‖σ ((q : K₀) * γ)‖ := norm_pos_iff.mpr (map_ne_zero_iff σ σ.injective |>.mpr hx0)
    have herase_le : ∏ τ ∈ Finset.univ.erase σ, ‖τ ((q : K₀) * γ)‖ ≤
        ((q : ℝ) * M) ^ (Module.finrank ℚ K₀ - 1) := by
      calc
        ∏ τ ∈ Finset.univ.erase σ, ‖τ ((q : K₀) * γ)‖
            ≤ ∏ _τ ∈ Finset.univ.erase σ, ((q : ℝ) * M) := by
          refine Finset.prod_le_prod₀ (fun τ _ => norm_nonneg _) fun τ _ => ?_
          rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_left (h.2.2.2 τ) (Nat.cast_nonneg q)
        _ = ((q : ℝ) * M) ^ (Finset.univ.erase σ).card := Finset.prod_const _
        _ = ((q : ℝ) * M) ^ (Module.finrank ℚ K₀ - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ σ), Finset.card_univ, AlgHom.card ℚ K₀ ℂ]
    have hσγ_inv : ‖σ γ⁻¹‖ = (q : ℝ) * (‖σ ((q : K₀) * γ)‖)⁻¹ := by
      rw [map_inv₀, norm_inv, map_mul, map_natCast, norm_mul, Complex.norm_natCast, mul_inv,
        ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hq.ne'), one_mul]
    rw [hσγ_inv]
    have hinv_le : (‖σ ((q : K₀) * γ)‖)⁻¹ ≤ ∏ τ ∈ Finset.univ.erase σ, ‖τ ((q : K₀) * γ)‖ := by
      rw [inv_le_iff_one_le_mul₀' hσx_pos, ← hnorm_N]
      exact hN_ge_one
    exact mul_le_mul_of_nonneg_left (le_trans hinv_le herase_le) (Nat.cast_nonneg q)

/-- **Denominator-House Inversion**:
If `γ ≠ 0` and `DenomHouse γ q M`, then `γ⁻¹` admits a denominator-house witness
`(q', (q * (q * M) ^ ([K₀ : ℚ] - 1)))` with `q' ≤ (q * M) ^ [K₀ : ℚ]`. -/
theorem denomHouse_inv {γ : K₀} {q : ℕ} {M : ℝ} (hγ : γ ≠ 0) (h : DenomHouse γ q M) :
    ∃ q' : ℕ, (q' : ℝ) ≤ ((q : ℝ) * M) ^ Module.finrank ℚ K₀ ∧
      DenomHouse γ⁻¹ q' ((q : ℝ) * ((q : ℝ) * M) ^ (Module.finrank ℚ K₀ - 1)) := by
  have : CharZero K₀ := charZero_of_rat_algebra
  have hx0 : (q : K₀) * γ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr h.1.ne') hγ
  obtain ⟨N, _, hN_eq⟩ := algebra_norm_int_of_isIntegral h.2.2.1 hx0
  obtain ⟨_, hN_le, hDH⟩ := denomHouse_inv_with_norm hγ h hN_eq
  have hge1 : 1 ≤ (q : ℝ) * ((q : ℝ) * M) ^ (Module.finrank ℚ K₀ - 1) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h.1
    have hqM1 : (1 : ℝ) ≤ (q : ℝ) * M := one_le_mul_of_one_le_of_one_le hq1 h.2.1
    exact one_le_mul_of_one_le_of_one_le hq1 (one_le_pow₀ hqM1)
  rw [max_eq_right hge1] at hDH
  exact ⟨N.natAbs, hN_le, hDH⟩

/-! #### Iterated Mahler Matrix Definitions and Height Bounds -/

/-- Scalar denominator product `b_n(α) = ∏_{j < n} b(α^{k^j})`. -/
noncomputable def iteratedScalar {R : Type*} [CommRing R]
    (k : ℕ) (b : Polynomial R) (α : R) (n : ℕ) : R :=
  ∏ j ∈ Finset.range n, b.eval (α ^ (k ^ j))

/-- Iterated polynomial matrix `B_n(α) = B(α) B(α^k) ⋯ B(α^{k^{n-1}})`. -/
noncomputable def iteratedPolyMatrix {R : Type*} [CommRing R] {m : ℕ}
    (k : ℕ) (B : Matrix (Fin m) (Fin m) (Polynomial R)) (α : R) :
    ℕ → Matrix (Fin m) (Fin m) R
  | 0 => 1
  | n + 1 => iteratedPolyMatrix k B α n * B.map (Polynomial.eval (α ^ (k ^ n)))

/-- Iterated Mahler matrix `A_n(α) = b_n(α)⁻¹ • B_n(α) = ∏_{j < n} b(α^{k^j})⁻¹ B(α^{k^j})`. -/
noncomputable def iteratedMahlerMatrix {F : Type*} [Field F] {m : ℕ}
    (k : ℕ) (b : Polynomial F) (B : Matrix (Fin m) (Fin m) (Polynomial F))
    (α : F) (n : ℕ) : Matrix (Fin m) (Fin m) F :=
  (iteratedScalar k b α n)⁻¹ • iteratedPolyMatrix k B α n

theorem iteratedMahlerMatrix_zero {F : Type*} [Field F] {m : ℕ}
    (k : ℕ) (b : Polynomial F) (B : Matrix (Fin m) (Fin m) (Polynomial F)) (α : F) :
    iteratedMahlerMatrix k b B α 0 = 1 := by
  simp [iteratedMahlerMatrix, iteratedScalar, iteratedPolyMatrix]

theorem iteratedMahlerMatrix_succ {F : Type*} [Field F] {m : ℕ}
    (k : ℕ) (b : Polynomial F) (B : Matrix (Fin m) (Fin m) (Polynomial F)) (α : F) (n : ℕ) :
    iteratedMahlerMatrix k b B α (n + 1) =
      iteratedMahlerMatrix k b B α n *
        ((b.eval (α ^ (k ^ n)))⁻¹ • B.map (Polynomial.eval (α ^ (k ^ n)))) := by
  simp only [iteratedMahlerMatrix, iteratedScalar, iteratedPolyMatrix, Finset.prod_range_succ,
    mul_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm]

private lemma sum_pow_range_le_pow {k : ℕ} (hk : 2 ≤ k) :
    ∀ n : ℕ, ∑ j ∈ Finset.range n, k ^ j ≤ k ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, pow_succ]
    have ih := sum_pow_range_le_pow hk n
    have h2 : k ^ n + k ^ n ≤ k ^ n * k := by
      have : 2 * k ^ n ≤ k * k ^ n := Nat.mul_le_mul_right (k ^ n) hk
      linarith
    omega

private lemma nat_le_pow_of_two_le {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : n ≤ k ^ n :=
  le_trans (le_of_lt n.lt_two_pow_self) (Nat.pow_le_pow_left hk n)

/-- **Uniform Denominator-House Bound for the Iterated Mahler Matrix `A_n(α)`**:
There exists a constant `C_A ≥ 1` (depending only on `K₀, m, b, B, α`) such that for every
`n : ℕ`, there exist a shared denominator `q_n` and house `M_n` with
`∀ i j, DenomHouse ((iteratedMahlerMatrix k b B α n) i j) q_n M_n` and
`(q_n : ℝ) * M_n ≤ C_A ^ (k ^ n)`. -/
theorem iterated_matrix_denomHouse {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (b : Polynomial K₀) (B : Matrix (Fin m) (Fin m) (Polynomial K₀)) (α : K₀)
    (hb : ∀ j : ℕ, b.eval (α ^ (k ^ j)) ≠ 0) :
    ∃ C_A : ℝ, 1 ≤ C_A ∧
      ∀ n : ℕ, ∃ (q_n : ℕ) (M_n : ℝ),
        (∀ i j : Fin m, DenomHouse (iteratedMahlerMatrix k b B α n i j) q_n M_n) ∧
        (q_n : ℝ) * M_n ≤ C_A ^ (k ^ n) := by
  classical
  -- Collect α and all coefficients of b and B i j into one Finset
  set d : ℕ := max b.natDegree
    (Finset.univ.sup fun ij : Fin m × Fin m => (B ij.1 ij.2).natDegree)
  have hb_deg : b.natDegree ≤ d := le_max_left _ _
  have hB_deg : ∀ i j : Fin m, (B i j).natDegree ≤ d := fun i j =>
    le_trans (Finset.le_sup (f := fun ij : Fin m × Fin m => (B ij.1 ij.2).natDegree)
      (Finset.mem_univ (i, j))) (le_max_right _ _)
  let S : Finset K₀ :=
    insert α
      (((Finset.range (d + 1)).image fun r => b.coeff r) ∪
        ((Finset.univ : Finset (Fin m × Fin m)).biUnion fun ij =>
          (Finset.range (d + 1)).image fun r => (B ij.1 ij.2).coeff r))
  obtain ⟨q₀, M₀, hq₀, hM₀, hS⟩ := denomHouse_exists_finset S
  have hα : DenomHouse α q₀ M₀ := hS α (Finset.mem_insert_self _ _)
  have hb_coeff : ∀ r ≤ d, DenomHouse (b.coeff r) q₀ M₀ := by
    intro r hr
    apply hS
    refine Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_)
    exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hr), rfl⟩
  have hB_coeff : ∀ (i j : Fin m) (r : ℕ), r ≤ d → DenomHouse ((B i j).coeff r) q₀ M₀ := by
    intro i j r hr
    apply hS
    refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
    refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _, ?_⟩
    exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le hr), rfl⟩
  -- For each j, bound b(α^{k^j}) and B(α^{k^j})
  have hstep_b : ∀ j : ℕ,
      DenomHouse (b.eval (α ^ (k ^ j)))
        (q₀ ^ (1 + d * k ^ j)) (((d : ℝ) + 1) * M₀ ^ (1 + d * k ^ j)) := by
    intro j
    have h1 := denomHouse_poly_eval hb_deg hb_coeff (denomHouse_pow hα (k ^ j))
    have hq_eq : q₀ * (q₀ ^ (k ^ j)) ^ d = q₀ ^ (1 + d * k ^ j) := by
      rw [← pow_mul, mul_comm (k ^ j) d, pow_add, pow_one]
    have hM_eq : ((d : ℝ) + 1) * M₀ * (M₀ ^ (k ^ j)) ^ d =
        ((d : ℝ) + 1) * M₀ ^ (1 + d * k ^ j) := by
      rw [← pow_mul, mul_comm (k ^ j) d, mul_assoc, ← pow_succ']
      congr 2
      omega
    rwa [hq_eq, hM_eq] at h1
  have hstep_B : ∀ (j : ℕ) (i₁ i₂ : Fin m),
      DenomHouse ((B.map (Polynomial.eval (α ^ (k ^ j)))) i₁ i₂)
        (q₀ ^ (1 + d * k ^ j)) (((d : ℝ) + 1) * M₀ ^ (1 + d * k ^ j)) := by
    intro j i₁ i₂
    simp only [Matrix.map_apply]
    have h1 := denomHouse_poly_eval (hB_deg i₁ i₂) (hB_coeff i₁ i₂) (denomHouse_pow hα (k ^ j))
    have hq_eq : q₀ * (q₀ ^ (k ^ j)) ^ d = q₀ ^ (1 + d * k ^ j) := by
      rw [← pow_mul, mul_comm (k ^ j) d, pow_add, pow_one]
    have hM_eq : ((d : ℝ) + 1) * M₀ * (M₀ ^ (k ^ j)) ^ d =
        ((d : ℝ) + 1) * M₀ ^ (1 + d * k ^ j) := by
      rw [← pow_mul, mul_comm (k ^ j) d, mul_assoc, ← pow_succ']
      congr 2
      omega
    rwa [hq_eq, hM_eq] at h1
  -- Exponent sum S_exp n = ∑_{j < n} (1 + d * k ^ j)
  let S_exp : ℕ → ℕ := fun n => ∑ j ∈ Finset.range n, (1 + d * k ^ j)
  have hS_exp_le : ∀ n : ℕ, S_exp n ≤ (d + 1) * k ^ n := by
    intro n
    simp only [S_exp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one, ← Finset.mul_sum]
    have h1 : n ≤ k ^ n := nat_le_pow_of_two_le hk n
    have h2 : ∑ j ∈ Finset.range n, k ^ j ≤ k ^ n := sum_pow_range_le_pow hk n
    have h3 : d * ∑ j ∈ Finset.range n, k ^ j ≤ d * k ^ n := Nat.mul_le_mul_left d h2
    linarith
  -- DenomHouse for b_n(α)
  have hbn_DH : ∀ n : ℕ,
      DenomHouse (iteratedScalar k b α n)
        (q₀ ^ S_exp n) (((d : ℝ) + 1) ^ n * M₀ ^ S_exp n) := by
    intro n
    have hprod := denomHouse_prod (Finset.range n)
      (fun j => b.eval (α ^ (k ^ j)))
      (fun j => q₀ ^ (1 + d * k ^ j))
      (fun j => ((d : ℝ) + 1) * M₀ ^ (1 + d * k ^ j))
      (fun j _ => hstep_b j)
    have hq_eq : ∏ j ∈ Finset.range n, q₀ ^ (1 + d * k ^ j) = q₀ ^ S_exp n := by
      rw [← Finset.prod_pow_eq_pow_sum]
    have hM_eq : ∏ j ∈ Finset.range n, (((d : ℝ) + 1) * M₀ ^ (1 + d * k ^ j)) =
        ((d : ℝ) + 1) ^ n * M₀ ^ S_exp n := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← Finset.prod_pow_eq_pow_sum]
    rw [hq_eq, hM_eq] at hprod
    exact hprod
  -- DenomHouse for B_n(α) by induction on n
  have hBn_DH : ∀ (n : ℕ) (i j : Fin m),
      DenomHouse (iteratedPolyMatrix k B α n i j)
        (q₀ ^ S_exp n) (((m : ℝ) * ((d : ℝ) + 1)) ^ n * M₀ ^ S_exp n) := by
    intro n
    induction n with
    | zero =>
      intro i j
      simp only [iteratedPolyMatrix, S_exp, Finset.range_zero, Finset.sum_empty, pow_zero,
        mul_one, Matrix.one_apply]
      split_ifs
      · exact denomHouse_one
      · exact denomHouse_zero
    | succ n ih =>
      intro i j
      have hmul := denomHouse_matrix_mul hm ih (hstep_B n) i j
      have hS_succ : S_exp (n + 1) = S_exp n + (1 + d * k ^ n) := by
        simp [S_exp, Finset.sum_range_succ]
      have hq_eq : q₀ ^ S_exp n * q₀ ^ (1 + d * k ^ n) = q₀ ^ S_exp (n + 1) := by
        rw [← pow_add, ← hS_succ]
      have hM_eq : (m : ℝ) * (((m : ℝ) * ((d : ℝ) + 1)) ^ n * M₀ ^ S_exp n) *
          (((d : ℝ) + 1) * M₀ ^ (1 + d * k ^ n)) =
          ((m : ℝ) * ((d : ℝ) + 1)) ^ (n + 1) * M₀ ^ S_exp (n + 1) := by
        rw [hS_succ, pow_add, pow_succ]
        ring
      rw [hq_eq, hM_eq] at hmul
      exact hmul
  -- Construct uniform base constant C_A
  set D : ℕ := Module.finrank ℚ K₀
  have hD_pos : 1 ≤ D := Module.finrank_pos
  set R₀ : ℝ := ((m : ℝ) * ((d : ℝ) + 1)) * ((q₀ : ℝ) * M₀) ^ (d + 1)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hd1_ge1 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hq0_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀
  have hq0M0_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) * M₀ := one_le_mul_of_one_le_of_one_le hq0_ge1 hM₀
  have hmd1_ge1 : (1 : ℝ) ≤ (m : ℝ) * ((d : ℝ) + 1) :=
    one_le_mul_of_one_le_of_one_le hm_ge1 hd1_ge1
  have hR₀_ge1 : 1 ≤ R₀ :=
    one_le_mul_of_one_le_of_one_le hmd1_ge1 (one_le_pow₀ hq0M0_ge1)
  refine ⟨R₀ ^ (2 * D + 1), one_le_pow₀ hR₀_ge1, fun n => ?_⟩
  have hbn_ne : iteratedScalar k b α n ≠ 0 := by
    rw [iteratedScalar, Finset.prod_ne_zero_iff]
    intro j _
    exact hb j
  obtain ⟨q_inv, hq_inv_le, hinv_DH⟩ := denomHouse_inv hbn_ne (hbn_DH n)
  let M_inv : ℝ := ((q₀ ^ S_exp n : ℕ) : ℝ) *
    (((q₀ ^ S_exp n : ℕ) : ℝ) * (((d : ℝ) + 1) ^ n * M₀ ^ S_exp n)) ^ (D - 1)
  let q_n : ℕ := q_inv * q₀ ^ S_exp n
  let M_n : ℝ := M_inv * (((m : ℝ) * ((d : ℝ) + 1)) ^ n * M₀ ^ S_exp n)
  refine ⟨q_n, M_n, fun i j => ?_, ?_⟩
  · simpa [iteratedMahlerMatrix, Matrix.smul_apply, smul_eq_mul, q_n, M_n, M_inv] using
      denomHouse_mul hinv_DH (hBn_DH n i j)
  · -- Bound (q_n : ℝ) * M_n ≤ (R₀ ^ (2 * D + 1)) ^ (k ^ n)
    have hB_prod_le : ((q₀ ^ S_exp n : ℕ) : ℝ) *
        (((m : ℝ) * ((d : ℝ) + 1)) ^ n * M₀ ^ S_exp n) ≤ R₀ ^ (k ^ n) := by
      have hrewrite : ((q₀ ^ S_exp n : ℕ) : ℝ) *
          (((m : ℝ) * ((d : ℝ) + 1)) ^ n * M₀ ^ S_exp n) =
          ((m : ℝ) * ((d : ℝ) + 1)) ^ n * ((q₀ : ℝ) * M₀) ^ S_exp n := by
        rw [Nat.cast_pow, mul_pow]
        ring
      rw [hrewrite]
      calc
        ((m : ℝ) * ((d : ℝ) + 1)) ^ n * ((q₀ : ℝ) * M₀) ^ S_exp n
            ≤ ((m : ℝ) * ((d : ℝ) + 1)) ^ (k ^ n) * ((q₀ : ℝ) * M₀) ^ ((d + 1) * k ^ n) :=
          mul_le_mul (pow_le_pow_right₀ hmd1_ge1 (nat_le_pow_of_two_le hk n))
            (pow_le_pow_right₀ hq0M0_ge1 (hS_exp_le n))
            (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
        _ = R₀ ^ (k ^ n) := by
          simp only [R₀, mul_pow, pow_mul]
    have hb_prod_le : ((q₀ ^ S_exp n : ℕ) : ℝ) *
        (((d : ℝ) + 1) ^ n * M₀ ^ S_exp n) ≤ R₀ ^ (k ^ n) := by
      refine le_trans ?_ hB_prod_le
      have h1 : ((d : ℝ) + 1) ^ n ≤ ((m : ℝ) * ((d : ℝ) + 1)) ^ n := by
        refine pow_le_pow_left₀ (by linarith) ?_ n
        calc
          (d : ℝ) + 1 = 1 * ((d : ℝ) + 1) := (one_mul _).symm
          _ ≤ (m : ℝ) * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_right hm_ge1 (by linarith)
      have h2 : 0 ≤ ((q₀ ^ S_exp n : ℕ) : ℝ) := Nat.cast_nonneg _
      have h3 : 0 ≤ M₀ ^ S_exp n := pow_nonneg (by linarith) _
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 h3) h2
    have hM_inv_le : M_inv ≤
        (((q₀ ^ S_exp n : ℕ) : ℝ) * (((d : ℝ) + 1) ^ n * M₀ ^ S_exp n)) ^ D := by
      have hMb_ge1 : (1 : ℝ) ≤ ((d : ℝ) + 1) ^ n * M₀ ^ S_exp n :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd1_ge1) (one_le_pow₀ hM₀)
      have hqb_nonneg : (0 : ℝ) ≤ ((q₀ ^ S_exp n : ℕ) : ℝ) := Nat.cast_nonneg _
      have hqb_le : ((q₀ ^ S_exp n : ℕ) : ℝ) ≤
          ((q₀ ^ S_exp n : ℕ) : ℝ) * (((d : ℝ) + 1) ^ n * M₀ ^ S_exp n) :=
        le_mul_of_one_le_right hqb_nonneg hMb_ge1
      have hD_split : D = (D - 1) + 1 := (Nat.sub_add_cancel hD_pos).symm
      calc
        M_inv ≤ (((q₀ ^ S_exp n : ℕ) : ℝ) * (((d : ℝ) + 1) ^ n * M₀ ^ S_exp n)) *
            (((q₀ ^ S_exp n : ℕ) : ℝ) * (((d : ℝ) + 1) ^ n * M₀ ^ S_exp n)) ^ (D - 1) :=
          mul_le_mul_of_nonneg_right hqb_le (pow_nonneg (mul_nonneg hqb_nonneg (by linarith)) _)
        _ = (((q₀ ^ S_exp n : ℕ) : ℝ) * (((d : ℝ) + 1) ^ n * M₀ ^ S_exp n)) ^ D := by
          conv_rhs => rw [hD_split, pow_succ']
    have hinv_prod_le : (q_inv : ℝ) * M_inv ≤ (R₀ ^ (2 * D)) ^ (k ^ n) := by
      have hbase_nonneg : 0 ≤ ((q₀ ^ S_exp n : ℕ) : ℝ) * (((d : ℝ) + 1) ^ n * M₀ ^ S_exp n) :=
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (by linarith) _)
          (pow_nonneg (by linarith) _))
      have hM_inv_nonneg : 0 ≤ M_inv :=
        mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hbase_nonneg _)
      calc
        (q_inv : ℝ) * M_inv
            ≤ (((q₀ ^ S_exp n : ℕ) : ℝ) * (((d : ℝ) + 1) ^ n * M₀ ^ S_exp n)) ^ D *
              (((q₀ ^ S_exp n : ℕ) : ℝ) * (((d : ℝ) + 1) ^ n * M₀ ^ S_exp n)) ^ D :=
          mul_le_mul hq_inv_le hM_inv_le hM_inv_nonneg (pow_nonneg hbase_nonneg _)
        _ ≤ (R₀ ^ (k ^ n)) ^ D * (R₀ ^ (k ^ n)) ^ D := by
          have hpow := pow_le_pow_left₀ hbase_nonneg hb_prod_le D
          exact mul_le_mul hpow hpow (pow_nonneg hbase_nonneg _) (pow_nonneg (pow_nonneg (by linarith) _) _)
        _ = (R₀ ^ (2 * D)) ^ (k ^ n) := by
          rw [← pow_add, ← pow_mul, ← pow_mul]
          congr 1
          ring
    have hq_n_cast : (q_n : ℝ) * M_n =
        ((q_inv : ℝ) * M_inv) *
          (((q₀ ^ S_exp n : ℕ) : ℝ) * (((m : ℝ) * ((d : ℝ) + 1)) ^ n * M₀ ^ S_exp n)) := by
      simp only [q_n, M_n, Nat.cast_mul]
      ring
    rw [hq_n_cast]
    calc
      ((q_inv : ℝ) * M_inv) *
          (((q₀ ^ S_exp n : ℕ) : ℝ) * (((m : ℝ) * ((d : ℝ) + 1)) ^ n * M₀ ^ S_exp n))
          ≤ (R₀ ^ (2 * D)) ^ (k ^ n) * R₀ ^ (k ^ n) :=
        mul_le_mul hinv_prod_le hB_prod_le
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg (by linarith) _)
            (pow_nonneg (by linarith) _)))
          (pow_nonneg (pow_nonneg (by linarith) _) _)
      _ = (R₀ ^ (2 * D + 1)) ^ (k ^ n) := by
        rw [← mul_pow, pow_succ]

/-- **Height Bound for `P(A_n(α), α^{k^n})`**:
There exists a base constant `C_E ≥ 1` (depending only on `K₀, m, b, B, α`) such that for any
`1 ≤ δ₁ ≤ δ₂` and any `P : MvPolynomial ((Fin m × Fin m) ⊕ Unit) K₀` with degree `≤ δ₁` in each
matrix variable and `≤ δ₂` in the scalar variable, there exists `C_P ≥ 1` (depending only on `P`)
such that for every `n : ℕ`, `P(A_n(α), α^{k^n})` admits a denominator-house witness `(Q, M)` with
`(Q : ℝ) * M ≤ C_P * C_E ^ (δ₂ * k ^ n)`. -/
theorem eval_mvPoly_matrix_denomHouse {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (b : Polynomial K₀) (B : Matrix (Fin m) (Fin m) (Polynomial K₀)) (α : K₀)
    (hb : ∀ j : ℕ, b.eval (α ^ (k ^ j)) ≠ 0) :
    ∃ C_E : ℝ, 1 ≤ C_E ∧
      ∀ (δ₁ δ₂ : ℕ), δ₁ ≤ δ₂ →
        ∀ (P : MvPolynomial ((Fin m × Fin m) ⊕ Unit) K₀),
          (∀ i j : Fin m, P.degreeOf (Sum.inl (i, j)) ≤ δ₁) →
          P.degreeOf (Sum.inr ()) ≤ δ₂ →
          ∃ C_P : ℝ, 1 ≤ C_P ∧
            ∀ n : ℕ, ∃ (Q : ℕ) (M : ℝ),
              DenomHouse
                (MvPolynomial.eval
                  (Sum.elim (fun ij : Fin m × Fin m => iteratedMahlerMatrix k b B α n ij.1 ij.2)
                    (fun _ : Unit => α ^ (k ^ n))) P)
                Q M ∧
              (Q : ℝ) * M ≤ C_P * C_E ^ (δ₂ * k ^ n) := by
  classical
  obtain ⟨C_A, hCA_ge1, hA_bound⟩ := iterated_matrix_denomHouse hk hm b B α hb
  obtain ⟨q_α, M_α, hα⟩ := denomHouse_exists_of_K₀ α
  set C_α : ℝ := (q_α : ℝ) * M_α
  have hCα_ge1 : 1 ≤ C_α :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hα.1) hα.2.1
  set C_E : ℝ := C_A ^ (m * m) * C_α
  have hCE_ge1 : 1 ≤ C_E :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCA_ge1) hCα_ge1
  refine ⟨C_E, hCE_ge1, fun δ₁ δ₂ hδ₁₂ P hP_Y hP_z => ?_⟩
  -- Common DenomHouse for all coefficients of P
  obtain ⟨q_P, M_P, hqP, hMP, hP_coeffs⟩ :=
    denomHouse_exists_finset (P.support.image fun e => P.coeff e)
  set S_P : ℝ := max 1 (P.support.card : ℝ)
  have hSP_ge1 : 1 ≤ S_P := le_max_left _ _
  set C_P : ℝ := (q_P : ℝ) * S_P * M_P
  have hCP_ge1 : 1 ≤ C_P :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hqP) hSP_ge1) hMP
  refine ⟨C_P, hCP_ge1, fun n => ?_⟩
  obtain ⟨q_n, M_n, hAn, hAn_prod⟩ := hA_bound n
  have hi0 : Fin m := ⟨0, hm⟩
  have hqn_pos : 0 < q_n := (hAn hi0 hi0).1
  have hMn_ge1 : 1 ≤ M_n := (hAn hi0 hi0).2.1
  have hαn : DenomHouse (α ^ (k ^ n)) (q_α ^ (k ^ n)) (M_α ^ (k ^ n)) :=
    denomHouse_pow hα (k ^ n)
  let v_n : (Fin m × Fin m) ⊕ Unit → K₀ :=
    Sum.elim (fun ij => iteratedMahlerMatrix k b B α n ij.1 ij.2) (fun _ => α ^ (k ^ n))
  let Q_tot : ℕ := q_P * q_n ^ (m * m * δ₁) * q_α ^ (δ₂ * k ^ n)
  let M_tot : ℝ := M_P * M_n ^ (m * m * δ₁) * M_α ^ (δ₂ * k ^ n)
  have hQ_pos : 0 < Q_tot :=
    Nat.mul_pos (Nat.mul_pos hqP (pow_pos hqn_pos _)) (pow_pos hα.1 _)
  have hM_tot_ge1 : 1 ≤ M_tot :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hMP (one_le_pow₀ hMn_ge1)) (one_le_pow₀ hα.2.1)
  -- Bound each monomial term in MvPolynomial.eval v_n P
  have hterm : ∀ e ∈ P.support,
      DenomHouse (P.coeff e * ∏ w : (Fin m × Fin m) ⊕ Unit, v_n w ^ e w) Q_tot M_tot := by
    intro e he
    have hc_DH : DenomHouse (P.coeff e) q_P M_P :=
      hP_coeffs (P.coeff e) (Finset.mem_image.mpr ⟨e, he, rfl⟩)
    -- Split product over (Fin m × Fin m) ⊕ Unit
    have hprod_eq : (∏ w : (Fin m × Fin m) ⊕ Unit, v_n w ^ e w) =
        (∏ ij : Fin m × Fin m, (iteratedMahlerMatrix k b B α n ij.1 ij.2) ^ (e (Sum.inl ij))) *
          (α ^ (k ^ n)) ^ (e (Sum.inr ())) := by
      rw [Fintype.prod_sum_type]
      simp [v_n]
    rw [hprod_eq]
    have hY_prod :
        DenomHouse
          (∏ ij : Fin m × Fin m, (iteratedMahlerMatrix k b B α n ij.1 ij.2) ^ (e (Sum.inl ij)))
          (q_n ^ (m * m * δ₁)) (M_n ^ (m * m * δ₁)) := by
      have h1 := denomHouse_prod (Finset.univ : Finset (Fin m × Fin m))
        (fun ij => (iteratedMahlerMatrix k b B α n ij.1 ij.2) ^ (e (Sum.inl ij)))
        (fun _ => q_n ^ δ₁) (fun _ => M_n ^ δ₁) fun ij _ => by
          have hdeg : e (Sum.inl ij) ≤ δ₁ :=
            le_trans (MvPolynomial.monomial_le_degreeOf (Sum.inl ij) he) (hP_Y ij.1 ij.2)
          exact denomHouse_mono (pow_dvd_pow q_n hdeg) (pow_pos hqn_pos δ₁)
            (pow_le_pow_right₀ hMn_ge1 hdeg) (denomHouse_pow (hAn ij.1 ij.2) _)
      have hcard : (Finset.univ : Finset (Fin m × Fin m)).card = m * m := by
        simp [Fintype.card_prod]
      have hq_eq : ∏ _ij : Fin m × Fin m, q_n ^ δ₁ = q_n ^ (m * m * δ₁) := by
        rw [Finset.prod_const, hcard, ← pow_mul, mul_comm δ₁]
      have hM_eq : ∏ _ij : Fin m × Fin m, M_n ^ δ₁ = M_n ^ (m * m * δ₁) := by
        rw [Finset.prod_const, hcard, ← pow_mul, mul_comm δ₁]
      rwa [hq_eq, hM_eq] at h1
    have hz_pow :
        DenomHouse ((α ^ (k ^ n)) ^ (e (Sum.inr ())))
          (q_α ^ (δ₂ * k ^ n)) (M_α ^ (δ₂ * k ^ n)) := by
      have hdeg : e (Sum.inr ()) ≤ δ₂ :=
        le_trans (MvPolynomial.monomial_le_degreeOf (Sum.inr ()) he) hP_z
      have h1 := denomHouse_mono (pow_dvd_pow (q_α ^ (k ^ n)) hdeg)
        (pow_pos (pow_pos hα.1 _) δ₂)
        (pow_le_pow_right₀ (one_le_pow₀ hα.2.1) hdeg)
        (denomHouse_pow hαn (e (Sum.inr ())))
      have hq_eq : (q_α ^ (k ^ n)) ^ δ₂ = q_α ^ (δ₂ * k ^ n) := by
        rw [← pow_mul, mul_comm]
      have hM_eq : (M_α ^ (k ^ n)) ^ δ₂ = M_α ^ (δ₂ * k ^ n) := by
        rw [← pow_mul, mul_comm]
      rwa [hq_eq, hM_eq] at h1
    have hmul := denomHouse_mul (denomHouse_mul hc_DH hY_prod) hz_pow
    simpa only [mul_assoc, Q_tot, M_tot] using hmul
  -- Sum over P.support
  have heval_eq : MvPolynomial.eval v_n P =
      ∑ e ∈ P.support, P.coeff e * ∏ w : (Fin m × Fin m) ⊕ Unit, v_n w ^ e w := by
    rw [MvPolynomial.eval_eq']
  have hsum := denomHouse_sum_same P.support
    (fun e => P.coeff e * ∏ w : (Fin m × Fin m) ⊕ Unit, v_n w ^ e w)
    Q_tot (fun _ => M_tot) hQ_pos hterm
  have hM_sum_le : max 1 (∑ _e ∈ P.support, M_tot) ≤ S_P * M_tot := by
    rw [Finset.sum_const, nsmul_eq_mul]
    refine max_le (one_le_mul_of_one_le_of_one_le hSP_ge1 hM_tot_ge1) ?_
    exact mul_le_mul_of_nonneg_right (le_max_right 1 _) (by linarith)
  have hDH_final : DenomHouse (MvPolynomial.eval v_n P) Q_tot (S_P * M_tot) := by
    rw [heval_eq]
    exact denomHouse_mono dvd_rfl hQ_pos hM_sum_le hsum
  refine ⟨Q_tot, S_P * M_tot, hDH_final, ?_⟩
  -- Bound (Q_tot : ℝ) * (S_P * M_tot) ≤ C_P * C_E ^ (δ₂ * k ^ n)
  have hprod_split : (Q_tot : ℝ) * (S_P * M_tot) =
      C_P * ((q_n : ℝ) * M_n) ^ (m * m * δ₁) * C_α ^ (δ₂ * k ^ n) := by
    simp only [Q_tot, M_tot, C_P, C_α, Nat.cast_mul, Nat.cast_pow, mul_pow]
    ring
  rw [hprod_split]
  have hAn_pow : ((q_n : ℝ) * M_n) ^ (m * m * δ₁) ≤ (C_A ^ (m * m)) ^ (δ₂ * k ^ n) := by
    have h1 : ((q_n : ℝ) * M_n) ^ (m * m * δ₁) ≤ (C_A ^ (k ^ n)) ^ (m * m * δ₁) :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hAn_prod _
    refine le_trans h1 ?_
    rw [← pow_mul, ← pow_mul]
    refine pow_le_pow_right₀ hCA_ge1 ?_
    have hmul_le : m * m * δ₁ ≤ m * m * δ₂ := Nat.mul_le_mul_left (m * m) hδ₁₂
    calc
      k ^ n * (m * m * δ₁) = m * m * δ₁ * k ^ n := by ring
      _ ≤ m * m * δ₂ * k ^ n := Nat.mul_le_mul_right (k ^ n) hmul_le
      _ = m * m * (δ₂ * k ^ n) := by ring
  calc
    C_P * ((q_n : ℝ) * M_n) ^ (m * m * δ₁) * C_α ^ (δ₂ * k ^ n)
        ≤ C_P * (C_A ^ (m * m)) ^ (δ₂ * k ^ n) * C_α ^ (δ₂ * k ^ n) := by
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith) _)
      exact mul_le_mul_of_nonneg_left hAn_pow (by linarith)
    _ = C_P * C_E ^ (δ₂ * k ^ n) := by
      rw [mul_assoc, ← mul_pow]

/-- **Complete Step (LB) of Theorem 1 ($p$-Adic Liouville Lower Bound for `P(A_n(α), α^{k^n})`)**:
There exists a constant `c₃ > 0` depending ONLY on `K₀, m, b, B, α` (completely independent of
`δ₁, δ₂, P, n`) such that for any `1 ≤ δ₁ ≤ δ₂` and any multivariate polynomial
`P : MvPolynomial ((Fin m × Fin m) ⊕ Unit) K₀` of degree `≤ δ₁` in each matrix entry and `≤ δ₂`
in the scalar variable, for all sufficiently large `n` (depending on `P`), if
`P(A_n(α), α^{k^n}) ≠ 0`, then
`exp(-c₃ * δ₂ * k^n) ≤ ‖ι_p (P(A_n(α), α^{k^n}))‖`. -/
theorem eval_mvPoly_matrix_liouville_bound
    {p : ℕ} [Fact p.Prime] (ι_p : K₀ →ₐ[ℚ] ℂ_[p])
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (b : Polynomial K₀) (B : Matrix (Fin m) (Fin m) (Polynomial K₀)) (α : K₀)
    (hb : ∀ j : ℕ, b.eval (α ^ (k ^ j)) ≠ 0) :
    ∃ c₃ : ℝ, 0 < c₃ ∧
      ∀ (δ₁ δ₂ : ℕ), 1 ≤ δ₁ → δ₁ ≤ δ₂ →
        ∀ (P : MvPolynomial ((Fin m × Fin m) ⊕ Unit) K₀),
          (∀ i j : Fin m, P.degreeOf (Sum.inl (i, j)) ≤ δ₁) →
          P.degreeOf (Sum.inr ()) ≤ δ₂ →
          ∃ N₀ : ℕ, ∀ n ≥ N₀,
            MvPolynomial.eval
              (Sum.elim (fun ij : Fin m × Fin m => iteratedMahlerMatrix k b B α n ij.1 ij.2)
                (fun _ : Unit => α ^ (k ^ n))) P ≠ 0 →
            Real.exp (-c₃ * (δ₂ : ℝ) * (k : ℝ) ^ n) ≤
              ‖ι_p (MvPolynomial.eval
                (Sum.elim (fun ij : Fin m × Fin m => iteratedMahlerMatrix k b B α n ij.1 ij.2)
                  (fun _ : Unit => α ^ (k ^ n))) P)‖ := by
  obtain ⟨C_E, hCE_ge1, hDH_eval⟩ := eval_mvPoly_matrix_denomHouse hk hm b B α hb
  set D : ℕ := Module.finrank ℚ K₀
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  set L : ℝ := Real.log C_E
  have hL_nonneg : 0 ≤ L := Real.log_nonneg hCE_ge1
  set c₃ : ℝ := (D : ℝ) * (L + 1)
  have hc₃_pos : 0 < c₃ := mul_pos hD_pos (by linarith)
  refine ⟨c₃, hc₃_pos, fun δ₁ δ₂ hδ₁ hδ₁₂ P hP_Y hP_z => ?_⟩
  obtain ⟨C_P, hCP_ge1, hP_n⟩ := hDH_eval δ₁ δ₂ hδ₁₂ P hP_Y hP_z
  refine ⟨Nat.ceil C_P, fun n hn hne => ?_⟩
  obtain ⟨Q, M, hDH, hQM_le⟩ := hP_n n
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hDH.1
  have hM_pos : (0 : ℝ) < M := by linarith [hDH.2.1]
  have hQM_pos : (0 : ℝ) < (Q : ℝ) * M := mul_pos hQ_pos hM_pos
  have hδ₂_ge1 : (1 : ℝ) ≤ (δ₂ : ℝ) := by
    have : 1 ≤ δ₂ := le_trans hδ₁ hδ₁₂
    exact_mod_cast this
  -- C_P ≤ exp(δ₂ * k^n) since n ≥ ⌈C_P⌉ and n ≤ k^n ≤ δ₂ * k^n
  have hCP_le_exp : C_P ≤ Real.exp ((δ₂ : ℝ) * (k : ℝ) ^ n) := by
    have h1 : C_P ≤ (Nat.ceil C_P : ℝ) := Nat.le_ceil C_P
    have h2 : (Nat.ceil C_P : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h3 : (n : ℝ) ≤ (k : ℝ) ^ n := by
      have : n ≤ k ^ n := nat_le_pow_of_two_le hk n
      exact_mod_cast this
    have h4 : (k : ℝ) ^ n ≤ (δ₂ : ℝ) * (k : ℝ) ^ n :=
      le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg k) n) hδ₂_ge1
    have h5 := Real.add_one_le_exp ((δ₂ : ℝ) * (k : ℝ) ^ n)
    linarith
  have hCE_pow_eq : C_E ^ (δ₂ * k ^ n) = Real.exp (L * ((δ₂ : ℝ) * (k : ℝ) ^ n)) := by
    have hCE_pos : 0 < C_E := by linarith
    have hnat_cast : ((δ₂ * k ^ n : ℕ) : ℝ) = (δ₂ : ℝ) * (k : ℝ) ^ n := by
      push_cast
      rfl
    rw [← Real.exp_log hCE_pos, ← Real.exp_nat_mul, hnat_cast]
    congr 1
    ring
  have hQM_le_exp : (Q : ℝ) * M ≤ Real.exp ((L + 1) * (δ₂ : ℝ) * (k : ℝ) ^ n) := by
    calc
      (Q : ℝ) * M ≤ C_P * C_E ^ (δ₂ * k ^ n) := hQM_le
      _ = C_P * Real.exp (L * ((δ₂ : ℝ) * (k : ℝ) ^ n)) := by rw [hCE_pow_eq]
      _ ≤ Real.exp ((δ₂ : ℝ) * (k : ℝ) ^ n) * Real.exp (L * ((δ₂ : ℝ) * (k : ℝ) ^ n)) :=
        mul_le_mul_of_nonneg_right hCP_le_exp (Real.exp_pos _).le
      _ = Real.exp ((L + 1) * (δ₂ : ℝ) * (k : ℝ) ^ n) := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hpow_le : ((Q : ℝ) * M) ^ D ≤ Real.exp (c₃ * (δ₂ : ℝ) * (k : ℝ) ^ n) := by
    calc
      ((Q : ℝ) * M) ^ D ≤ (Real.exp ((L + 1) * (δ₂ : ℝ) * (k : ℝ) ^ n)) ^ D :=
        pow_le_pow_left₀ hQM_pos.le hQM_le_exp D
      _ = Real.exp (c₃ * (δ₂ : ℝ) * (k : ℝ) ^ n) := by
        rw [← Real.exp_nat_mul]
        congr 1
        simp only [c₃]
        ring
  have hliouv := padic_liouville_denomHouse ι_p hne hDH
  have hexp_inv : Real.exp (-c₃ * (δ₂ : ℝ) * (k : ℝ) ^ n) =
      (Real.exp (c₃ * (δ₂ : ℝ) * (k : ℝ) ^ n))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hexp_inv]
  exact le_trans (inv_anti₀ (pow_pos hQM_pos D) hpow_le) hliouv

end InversionAndStepLB

end DualPlaceMahler
