import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Tactic
import DualPlaceMahler.LiftingCore

/-!
# p-Adic Tate Algebras, Neumann Inversion, Substitution, and Identity Theorem

This module builds the ultrametric analytic toolkit on `PowerSeries ℂ_[p]` required for
Theorem 1 (the `p`-Adic Univariate Linear Mahler Lifting Theorem):

1. **Tate Algebra `InTateAlgebra ρ g`**:
   Membership predicate `‖coeff s g‖ * ρ ^ s → 0`, subalgebra closure (`0`, `1`, `C`,
   polynomials, `+`, `-`, `*`, powers), monotonicity in `ρ`, and compatibility with
   `IsBoundedAtRadius` and `gaussNorm` from `DualPlaceMahler.LiftingCore`.
2. **Neumann Inversion (`tate_neumann_inv`, `tate_inv_xi_plus_u_pow`)**:
   Every `1 + h` with `h ∈ 𝒜_ρ` and `‖h‖_ρ < 1` has inverse `(1 + h)⁻¹ ∈ 𝒜_ρ` with
   `‖(1 + h)⁻¹‖_ρ ≤ 1`; in particular, for `0 < ρ < ‖ξ‖`, `(ξ + u)^{-s} ∈ 𝒜_ρ` with
   `‖(ξ + u)^{-s}‖_ρ ≤ ‖ξ‖^{-s}` (Equation (2.7)).
3. **Coefficient-Wise Substitution (`substShiftPow`) and Taylor Shift (`taylorShift`)**:
   Direct ultrametric definition of `g((ξ + u)^q)` and `g(α + v)` avoiding `PowerSeries.subst`
   at nonzero constant terms, together with Tate membership, the Step (UB) Gauss-norm upper
   bound (Equation (2.9)), ring-homomorphism properties (`+`, `*`, polynomials), evaluation
   at `u = 0`, and ultrametric Fubini evaluation compatibility.
4. **Lemma 2.11 (`padic_identity_theorem`)**:
   Direct ultrametric proof of the `p`-adic identity theorem on `PowerSeries ℂ_[p]`.
-/

namespace DualPlaceMahler

open scoped BigOperators Topology

/-! ### 0. Ultrametric Nonarchimedean Summability Helpers on `ℂ_[p]` -/

section UltrametricSummability

private theorem padicComplexNonarchimedeanRing (p : ℕ) [Fact p.Prime] :
    NonarchimedeanRing ℂ_[p] :=
  ⟨IsUltrametricDist.nonarchimedeanAddGroup.is_nonarchimedean⟩

/-- In `ℂ_[p]`, a sequence is unconditionally summable iff its norms tend to `0`. -/
theorem padic_summable_iff_tendsto_zero {p : ℕ} [Fact p.Prime] (f : ℕ → ℂ_[p]) :
    Summable f ↔ Filter.Tendsto (fun n : ℕ => ‖f n‖) Filter.atTop (nhds 0) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]

/-- In `ℂ_[p]`, a family indexed by an arbitrary type is summable iff its norms tend to `0`
along the cofinite filter. -/
theorem padic_summable_iff_tendsto_cofinite_norm_zero {p : ℕ} [Fact p.Prime] {α : Type*}
    (f : α → ℂ_[p]) :
    Summable f ↔ Filter.Tendsto (fun a : α => ‖f a‖) Filter.cofinite (nhds 0) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,
    tendsto_zero_iff_norm_tendsto_zero]

/-- Coefficient formula for `(C ξ + X)^s` over any commutative semiring. -/
theorem coeff_C_add_X_pow_eq {R : Type*} [CommSemiring R] (ξ : R) (s m : ℕ) :
    ((Polynomial.C ξ + Polynomial.X) ^ s).coeff m =
      (s.choose m : R) * ξ ^ (s - m) := by
  rw [add_comm (Polynomial.C ξ) Polynomial.X, add_pow, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hterm : ∀ k ∈ Finset.range (s + 1),
      (Polynomial.X ^ k * Polynomial.C ξ ^ (s - k) * ((s.choose k : ℕ) : Polynomial R)).coeff m =
        if m = k then (s.choose k : R) * ξ ^ (s - k) else 0 := by
    intro k _
    rw [← map_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ k),
      Polynomial.coeff_C_mul_X_pow, mul_comm (ξ ^ (s - k))]
  rw [Finset.sum_congr rfl hterm]
  by_cases hms : m ≤ s
  · rw [Finset.sum_ite_eq (Finset.range (s + 1)) m]
    simp [Nat.lt_succ_of_le hms]
  · have hchoose : s.choose m = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hms)
    rw [hchoose, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hklt : k < s + 1 := Finset.mem_range.mp hk
    have hne : m ≠ k := by omega
    simp [hne]

/-- The `p`-adic norm of `(p : ℂ_[p])` is `p⁻¹`. -/
theorem padicComplex_norm_p (p : ℕ) [Fact p.Prime] :
    ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have hcast : (p : ℂ_[p]) = ((p : ℚ_[p]) : ℂ_[p]) := by
    simp [PadicComplex.coe_eq]
  rw [hcast, PadicComplex.norm_extends', Padic.norm_p]

end UltrametricSummability

/-! ### 1. The Tate Algebra `InTateAlgebra ρ g` on `PowerSeries ℂ_[p]` -/

section TateAlgebra

/-- Membership in the `p`-adic Tate algebra `𝒜_ρ = {g ∈ ℂ_[p]⟦u⟧ : ‖g_s‖ * ρ^s → 0}`. -/
def InTateAlgebra {p : ℕ} [Fact p.Prime] (ρ : ℝ) (g : PowerSeries ℂ_[p]) : Prop :=
  Filter.Tendsto (fun s : ℕ => ‖PowerSeries.coeff s g‖ * ρ ^ s) Filter.atTop (nhds 0)

theorem InTateAlgebra.isBoundedAtRadius {p : ℕ} [Fact p.Prime] {ρ : ℝ} {g : PowerSeries ℂ_[p]}
    (_hρ : 0 < ρ) (hg : InTateAlgebra ρ g) :
    IsBoundedAtRadius ρ g := by
  have hg' : Filter.Tendsto (fun s : ℕ => ‖PowerSeries.coeff s g‖ * ρ ^ s)
      Filter.cofinite (nhds 0) := by
    rwa [Nat.cofinite_eq_atTop]
  exact hg'.bddAbove_range_of_cofinite

theorem inTateAlgebra_zero {p : ℕ} [Fact p.Prime] (ρ : ℝ) :
    InTateAlgebra ρ (0 : PowerSeries ℂ_[p]) := by
  simp [InTateAlgebra]

theorem inTateAlgebra_C {p : ℕ} [Fact p.Prime] (ρ : ℝ) (c : ℂ_[p]) :
    InTateAlgebra ρ (PowerSeries.C c) := by
  refine tendsto_atTop_of_eventually_const (i₀ := 1) fun s hs => ?_
  have hs0 : s ≠ 0 := by omega
  simp [PowerSeries.coeff_C, hs0]

theorem inTateAlgebra_one {p : ℕ} [Fact p.Prime] (ρ : ℝ) :
    InTateAlgebra ρ (1 : PowerSeries ℂ_[p]) := by
  simpa only [map_one] using inTateAlgebra_C (p := p) ρ 1

theorem inTateAlgebra_poly {p : ℕ} [Fact p.Prime] (ρ : ℝ) (P : Polynomial ℂ_[p]) :
    InTateAlgebra ρ (P : PowerSeries ℂ_[p]) := by
  refine tendsto_atTop_of_eventually_const (i₀ := P.natDegree + 1) fun s hs => ?_
  rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), norm_zero, zero_mul]

theorem inTateAlgebra_neg {p : ℕ} [Fact p.Prime] {ρ : ℝ} {g : PowerSeries ℂ_[p]}
    (hg : InTateAlgebra ρ g) :
    InTateAlgebra ρ (-g) := by
  simpa only [InTateAlgebra, map_neg, norm_neg] using hg

theorem inTateAlgebra_smul {p : ℕ} [Fact p.Prime] {ρ : ℝ} {g : PowerSeries ℂ_[p]}
    (c : ℂ_[p]) (hg : InTateAlgebra ρ g) :
    InTateAlgebra ρ (c • g) := by
  have hmul : Filter.Tendsto (fun s : ℕ => ‖c‖ * (‖PowerSeries.coeff s g‖ * ρ ^ s))
      Filter.atTop (nhds (‖c‖ * 0)) :=
    hg.const_mul ‖c‖
  rw [mul_zero] at hmul
  refine hmul.congr fun s => ?_
  simp only [map_smul, smul_eq_mul, norm_mul, mul_assoc]

theorem inTateAlgebra_add {p : ℕ} [Fact p.Prime] {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g h : PowerSeries ℂ_[p]} (hg : InTateAlgebra ρ g) (hh : InTateAlgebra ρ h) :
    InTateAlgebra ρ (g + h) := by
  have hsum : Filter.Tendsto
      (fun s : ℕ => ‖PowerSeries.coeff s g‖ * ρ ^ s + ‖PowerSeries.coeff s h‖ * ρ ^ s)
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using hg.add hh
  refine squeeze_zero
    (fun s => mul_nonneg (norm_nonneg _) (pow_nonneg hρ s))
    (fun s => ?_) hsum
  rw [map_add]
  have hρs : 0 ≤ ρ ^ s := pow_nonneg hρ s
  calc
    ‖PowerSeries.coeff s g + PowerSeries.coeff s h‖ * ρ ^ s
        ≤ max ‖PowerSeries.coeff s g‖ ‖PowerSeries.coeff s h‖ * ρ ^ s :=
          mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hρs
    _ ≤ (‖PowerSeries.coeff s g‖ + ‖PowerSeries.coeff s h‖) * ρ ^ s := by
          refine mul_le_mul_of_nonneg_right ?_ hρs
          exact max_le (le_add_of_nonneg_right (norm_nonneg _))
            (le_add_of_nonneg_left (norm_nonneg _))
    _ = ‖PowerSeries.coeff s g‖ * ρ ^ s + ‖PowerSeries.coeff s h‖ * ρ ^ s := add_mul _ _ _

theorem inTateAlgebra_sub {p : ℕ} [Fact p.Prime] {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g h : PowerSeries ℂ_[p]} (hg : InTateAlgebra ρ g) (hh : InTateAlgebra ρ h) :
    InTateAlgebra ρ (g - h) := by
  rw [sub_eq_add_neg]
  exact inTateAlgebra_add hρ hg (inTateAlgebra_neg hh)

theorem inTateAlgebra_mul {p : ℕ} [Fact p.Prime] {ρ : ℝ} (hρ : 0 < ρ)
    {g h : PowerSeries ℂ_[p]} (hg : InTateAlgebra ρ g) (hh : InTateAlgebra ρ h) :
    InTateAlgebra ρ (g * h) := by
  have hg_bdd : IsBoundedAtRadius ρ g := hg.isBoundedAtRadius hρ
  have hh_bdd : IsBoundedAtRadius ρ h := hh.isBoundedAtRadius hρ
  let Mg : ℝ := max 1 (gaussNorm ρ g)
  let Mh : ℝ := max 1 (gaussNorm ρ h)
  have hMg_pos : 0 < Mg := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMh_pos : 0 < Mh := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg_le : ∀ a : ℕ, ‖PowerSeries.coeff a g‖ * ρ ^ a ≤ Mg :=
    fun a => le_trans (gauss_norm_cauchy hg_bdd a) (le_max_right _ _)
  have hh_le : ∀ b : ℕ, ‖PowerSeries.coeff b h‖ * ρ ^ b ≤ Mh :=
    fun b => le_trans (gauss_norm_cauchy hh_bdd b) (le_max_right _ _)
  rw [InTateAlgebra, Metric.tendsto_atTop]
  intro ε hε
  have hε1 : 0 < ε / (2 * Mh) := div_pos hε (by positivity)
  have hε2 : 0 < ε / (2 * Mg) := div_pos hε (by positivity)
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hg) (ε / (2 * Mh)) hε1
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hh) (ε / (2 * Mg)) hε2
  refine ⟨N₁ + N₂, fun s hs => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le s))]
  have hρs_pos : 0 < ρ ^ s := pow_pos hρ s
  have hbound : ‖PowerSeries.coeff s (g * h)‖ * ρ ^ s ≤ ε / 2 := by
    rw [PowerSeries.coeff_mul, ← le_div_iff₀ hρs_pos]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun ab hab => ?_
    rw [le_div_iff₀ hρs_pos, norm_mul]
    have hsum : ab.1 + ab.2 = s := Finset.mem_antidiagonal.mp hab
    rw [← hsum, pow_add]
    have hrew : ‖PowerSeries.coeff ab.1 g‖ * ‖PowerSeries.coeff ab.2 h‖ * (ρ ^ ab.1 * ρ ^ ab.2) =
        (‖PowerSeries.coeff ab.1 g‖ * ρ ^ ab.1) * (‖PowerSeries.coeff ab.2 h‖ * ρ ^ ab.2) := by
      ring
    rw [hrew]
    by_cases h1 : N₁ ≤ ab.1
    · have hga := hN₁ ab.1 h1
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le ab.1))] at hga
      calc
        (‖PowerSeries.coeff ab.1 g‖ * ρ ^ ab.1) * (‖PowerSeries.coeff ab.2 h‖ * ρ ^ ab.2)
            ≤ (ε / (2 * Mh)) * Mh :=
              mul_le_mul hga.le (hh_le ab.2) (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le ab.2))
                (by positivity)
        _ = ε / 2 := by field_simp [hMh_pos.ne']
    · have h2 : N₂ ≤ ab.2 := by omega
      have hhb := hN₂ ab.2 h2
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le ab.2))] at hhb
      calc
        (‖PowerSeries.coeff ab.1 g‖ * ρ ^ ab.1) * (‖PowerSeries.coeff ab.2 h‖ * ρ ^ ab.2)
            ≤ Mg * (ε / (2 * Mg)) :=
              mul_le_mul (hg_le ab.1) hhb.le (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le ab.2))
                hMg_pos.le
        _ = ε / 2 := by field_simp [hMg_pos.ne']
  linarith

theorem inTateAlgebra_pow {p : ℕ} [Fact p.Prime] {ρ : ℝ} (hρ : 0 < ρ)
    {g : PowerSeries ℂ_[p]} (hg : InTateAlgebra ρ g) (n : ℕ) :
    InTateAlgebra ρ (g ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact inTateAlgebra_one ρ
  | succ n ih =>
    rw [pow_succ]
    exact inTateAlgebra_mul hρ ih hg

theorem inTateAlgebra_mono {p : ℕ} [Fact p.Prime] {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hle : ρ₁ ≤ ρ₂)
    {g : PowerSeries ℂ_[p]} (hg : InTateAlgebra ρ₂ g) :
    InTateAlgebra ρ₁ g := by
  refine squeeze_zero
    (fun s => mul_nonneg (norm_nonneg _) (pow_nonneg hρ₁.le s))
    (fun s => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁.le hle s) (norm_nonneg _))
    hg

theorem gaussNorm_mono {K : Type*} [NormedField K] {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hle : ρ₁ ≤ ρ₂)
    {g : PowerSeries K} (hg : IsBoundedAtRadius ρ₂ g) :
    gaussNorm ρ₁ g ≤ gaussNorm ρ₂ g := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨s, rfl⟩
  exact le_trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁.le hle s) (norm_nonneg _))
    (gauss_norm_cauchy hg s)

theorem gaussNorm_zero {K : Type*} [NormedField K] (ρ : ℝ) :
    gaussNorm ρ (0 : PowerSeries K) = 0 := by
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨s, rfl⟩
    simp
  · exact gauss_norm_nonneg ρ 0

theorem gaussNorm_C {K : Type*} [NormedField K] (ρ : ℝ) (c : K) :
    gaussNorm ρ (PowerSeries.C c) = ‖c‖ := by
  have hterm : ∀ s : ℕ, ‖PowerSeries.coeff s (PowerSeries.C c)‖ * ρ ^ s ≤ ‖c‖ := by
    intro s
    cases s with
    | zero => simp
    | succ s => simp
  have hbdd : IsBoundedAtRadius ρ (PowerSeries.C c) := by
    refine ⟨‖c‖, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact hterm s
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨s, rfl⟩
    exact hterm s
  · have h0 : ‖PowerSeries.coeff 0 (PowerSeries.C c)‖ * ρ ^ 0 = ‖c‖ := by simp
    rw [← h0]
    exact le_csSup hbdd ⟨0, rfl⟩

theorem gaussNorm_one {K : Type*} [NormedField K] (ρ : ℝ) :
    gaussNorm ρ (1 : PowerSeries K) = 1 := by
  rw [← map_one PowerSeries.C, gaussNorm_C, norm_one]

theorem gaussNorm_neg {K : Type*} [NormedField K] (ρ : ℝ) (g : PowerSeries K) :
    gaussNorm ρ (-g) = gaussNorm ρ g := by
  simp only [gaussNorm, map_neg, norm_neg]

theorem gaussNorm_sub_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ρ : ℝ} (hρ : 0 < ρ) {g h : PowerSeries K}
    (hg : IsBoundedAtRadius ρ g) (hh : IsBoundedAtRadius ρ h) :
    gaussNorm ρ (g - h) ≤ max (gaussNorm ρ g) (gaussNorm ρ h) := by
  rw [sub_eq_add_neg]
  have hneg : IsBoundedAtRadius ρ (-h) := by
    simpa only [IsBoundedAtRadius, map_neg, norm_neg] using hh
  simpa only [gaussNorm_neg] using gauss_norm_add_le hρ hg hneg

theorem gaussNorm_smul {K : Type*} [NormedField K] {ρ : ℝ} (_hρ : 0 < ρ)
    (c : K) {g : PowerSeries K} (hg : IsBoundedAtRadius ρ g) :
    gaussNorm ρ (c • g) = ‖c‖ * gaussNorm ρ g := by
  have hbdd : IsBoundedAtRadius ρ (c • g) := by
    refine ⟨‖c‖ * gaussNorm ρ g, ?_⟩
    rintro _ ⟨s, rfl⟩
    simp only [map_smul, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (gauss_norm_cauchy hg s) (norm_nonneg c)
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨s, rfl⟩
    simp only [map_smul, smul_eq_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (gauss_norm_cauchy hg s) (norm_nonneg c)
  · by_cases hc : c = 0
    · subst hc
      simp [gaussNorm_zero]
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rw [← le_div_iff₀' hc_pos]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨s, rfl⟩
      rw [le_div_iff₀' hc_pos]
      have hterm : ‖c‖ * (‖PowerSeries.coeff s g‖ * ρ ^ s) =
          ‖PowerSeries.coeff s (c • g)‖ * ρ ^ s := by
        simp only [map_smul, smul_eq_mul, norm_mul, mul_assoc]
      rw [hterm]
      exact gauss_norm_cauchy hbdd s

theorem gaussNorm_C_mul {K : Type*} [NormedField K] {ρ : ℝ} (hρ : 0 < ρ)
    (c : K) {g : PowerSeries K} (hg : IsBoundedAtRadius ρ g) :
    gaussNorm ρ (PowerSeries.C c * g) = ‖c‖ * gaussNorm ρ g := by
  rw [← PowerSeries.smul_eq_C_mul]
  exact gaussNorm_smul hρ c hg

theorem gaussNorm_pow_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ρ : ℝ} (hρ : 0 < ρ) {g : PowerSeries K} (hg : IsBoundedAtRadius ρ g) (n : ℕ) :
    gaussNorm ρ (g ^ n) ≤ gaussNorm ρ g ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, gaussNorm_one]
  | succ n ih =>
    have hbdd_pow : ∀ k : ℕ, IsBoundedAtRadius ρ (g ^ k) := by
      intro k
      induction k with
      | zero =>
        rw [pow_zero]
        exact ⟨1, by rintro _ ⟨s, rfl⟩; cases s <;> simp [PowerSeries.coeff_one]⟩
      | succ k ihk =>
        rw [pow_succ]
        exact isBoundedAtRadius_mul hρ ihk hg
    rw [pow_succ, pow_succ]
    calc
      gaussNorm ρ (g ^ n * g) ≤ gaussNorm ρ (g ^ n) * gaussNorm ρ g :=
        gauss_norm_mul_le hρ (hbdd_pow n) hg
      _ ≤ gaussNorm ρ g ^ n * gaussNorm ρ g :=
        mul_le_mul_of_nonneg_right ih (gauss_norm_nonneg ρ g)

end TateAlgebra

/-! ### 2. Neumann Inversion in `InTateAlgebra ρ` -/

section NeumannInversion

private lemma constantCoeff_one_add_norm_eq_one {p : ℕ} [Fact p.Prime] {ρ : ℝ} (_hρ : 0 < ρ)
    {h : PowerSeries ℂ_[p]} (hh_bdd : IsBoundedAtRadius ρ h) (hh_lt : gaussNorm ρ h < 1) :
    ‖PowerSeries.constantCoeff (1 + h)‖ = 1 := by
  have h0 : ‖PowerSeries.coeff 0 h‖ < 1 := by
    have hle := gauss_norm_cauchy hh_bdd 0
    rw [pow_zero, mul_one] at hle
    exact lt_of_le_of_lt hle hh_lt
  rw [map_add, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hne : ‖(1 : ℂ_[p])‖ ≠ ‖PowerSeries.coeff 0 h‖ := by
    rw [norm_one]
    exact ne_of_gt h0
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one, max_eq_left h0.le]

/-- **Neumann Inversion (Unit Property, Gauss-Norm Bound, and Tate Membership)**:
If `h ∈ 𝒜_ρ` satisfies `‖h‖_ρ < 1`, then `1 + h` is invertible in `PowerSeries ℂ_[p]`,
its inverse `(1 + h)⁻¹` belongs to `𝒜_ρ`, and `‖(1 + h)⁻¹‖_ρ ≤ 1`. -/
theorem tate_neumann_inv {p : ℕ} [Fact p.Prime] {ρ : ℝ} (hρ : 0 < ρ)
    {h : PowerSeries ℂ_[p]} (hh : InTateAlgebra ρ h) (hh_lt : gaussNorm ρ h < 1) :
    (1 + h) * (1 + h)⁻¹ = 1 ∧
    (1 + h)⁻¹ * (1 + h) = 1 ∧
    InTateAlgebra ρ (1 + h)⁻¹ ∧
    gaussNorm ρ (1 + h)⁻¹ ≤ 1 := by
  have hh_bdd : IsBoundedAtRadius ρ h := hh.isBoundedAtRadius hρ
  have hc0_norm : ‖PowerSeries.constantCoeff (1 + h)‖ = 1 :=
    constantCoeff_one_add_norm_eq_one hρ hh_bdd hh_lt
  have hc0_ne : PowerSeries.constantCoeff (1 + h) ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hc0_norm
    norm_num at hc0_norm
  have hmul : (1 + h) * (1 + h)⁻¹ = 1 := PowerSeries.mul_inv_cancel (1 + h) hc0_ne
  have hmul' : (1 + h)⁻¹ * (1 + h) = 1 := PowerSeries.inv_mul_cancel (1 + h) hc0_ne
  let u : PowerSeries ℂ_[p] := (1 + h)⁻¹
  let q : ℝ := gaussNorm ρ h
  have hq_nonneg : 0 ≤ q := gauss_norm_nonneg ρ h
  have hq_lt : q < 1 := hh_lt
  -- Key one-step recurrence bound for ‖coeff n u‖ * ρ^n when n ≥ 1
  have hstep : ∀ (n : ℕ), 1 ≤ n → ∀ B : ℝ, 0 ≤ B →
      (∀ ab ∈ Finset.antidiagonal n, ab.2 < n →
        (‖PowerSeries.coeff ab.1 h‖ * ρ ^ ab.1) * (‖PowerSeries.coeff ab.2 u‖ * ρ ^ ab.2) ≤ B) →
      ‖PowerSeries.coeff n u‖ * ρ ^ n ≤ B := by
    intro n hn B hB hterm
    have hn0 : n ≠ 0 := by omega
    have hρn_pos : 0 < ρ ^ n := pow_pos hρ n
    dsimp only [u]
    rw [PowerSeries.coeff_inv, ite_eq_right_iff.mpr (fun h => absurd h hn0), norm_mul, norm_neg,
      norm_inv, hc0_norm, inv_one, one_mul, ← le_div_iff₀ hρn_pos]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hB hρn_pos.le)
      fun ab hab => ?_
    split_ifs with hlt
    · rw [le_div_iff₀ hρn_pos, norm_mul]
      have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
      have hab1_ne : ab.1 ≠ 0 := by omega
      have hcoeff1 : PowerSeries.coeff ab.1 (1 + h) = PowerSeries.coeff ab.1 h := by
        rw [map_add, PowerSeries.coeff_one]
        simp [hab1_ne]
      rw [hcoeff1, ← hsum, pow_add]
      have hrew : ‖PowerSeries.coeff ab.1 h‖ * ‖PowerSeries.coeff ab.2 (1 + h)⁻¹‖ *
          (ρ ^ ab.1 * ρ ^ ab.2) =
          (‖PowerSeries.coeff ab.1 h‖ * ρ ^ ab.1) *
          (‖PowerSeries.coeff ab.2 u‖ * ρ ^ ab.2) := by
        dsimp only [u]
        ring
      rw [hrew]
      exact hterm ab hab hlt
    · rw [norm_zero]
      exact div_nonneg hB hρn_pos.le
  -- Step 1: By strong induction, ‖coeff n u‖ * ρ^n ≤ 1 for all n
  have hu_le_one : ∀ n : ℕ, ‖PowerSeries.coeff n u‖ * ρ ^ n ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · dsimp only [u]
        rw [PowerSeries.coeff_inv]
        simp only [↓reduceIte, norm_inv, hc0_norm, inv_one, pow_zero, mul_one, le_rfl]
      · refine hstep n hn 1 zero_le_one fun ab hab hlt => ?_
        have h1 : ‖PowerSeries.coeff ab.1 h‖ * ρ ^ ab.1 ≤ 1 :=
          le_trans (gauss_norm_cauchy hh_bdd ab.1) hq_lt.le
        have h2 : ‖PowerSeries.coeff ab.2 u‖ * ρ ^ ab.2 ≤ 1 := ih ab.2 hlt
        calc
          (‖PowerSeries.coeff ab.1 h‖ * ρ ^ ab.1) * (‖PowerSeries.coeff ab.2 u‖ * ρ ^ ab.2)
              ≤ 1 * 1 := mul_le_mul h1 h2
                (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le ab.2)) zero_le_one
          _ = 1 := one_mul 1
  have hgauss : gaussNorm ρ u ≤ 1 := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨n, rfl⟩
    exact hu_le_one n
  -- Step 2: Prove InTateAlgebra ρ u by iterated contraction bound U n ≤ max δ (q^m) for n ≥ m * N
  have hu_tate : InTateAlgebra ρ u := by
    rw [InTateAlgebra, Metric.tendsto_atTop]
    intro ε hε
    let δ : ℝ := ε / 2
    have hδ_pos : 0 < δ := half_pos hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ_pos hq_lt
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hh) δ hδ_pos
    let N : ℕ := max 1 N₀
    have hN_pos : 1 ≤ N := le_max_left 1 N₀
    have hN_small : ∀ i ≥ N, ‖PowerSeries.coeff i h‖ * ρ ^ i ≤ δ := by
      intro i hi
      have hi' : N₀ ≤ i := le_trans (le_max_right 1 N₀) hi
      have hdist := hN₀ i hi'
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le i))] at hdist
      exact hdist.le
    have hiter : ∀ m : ℕ, ∀ n ≥ m * N, ‖PowerSeries.coeff n u‖ * ρ ^ n ≤ max δ (q ^ m) := by
      intro m
      induction m with
      | zero =>
        intro n _
        rw [pow_zero]
        exact le_trans (hu_le_one n) (le_max_right δ 1)
      | succ m ihm =>
        intro n hn
        have hn_pos : 1 ≤ n := by
          have : N ≤ (m + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos m)
          omega
        refine hstep n hn_pos (max δ (q ^ (m + 1))) (le_trans hδ_pos.le (le_max_left _ _))
          fun ab hab _hlt => ?_
        have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
        by_cases hbig : N ≤ ab.1
        · have h1 : ‖PowerSeries.coeff ab.1 h‖ * ρ ^ ab.1 ≤ δ := hN_small ab.1 hbig
          have h2 : ‖PowerSeries.coeff ab.2 u‖ * ρ ^ ab.2 ≤ 1 := hu_le_one ab.2
          calc
            (‖PowerSeries.coeff ab.1 h‖ * ρ ^ ab.1) * (‖PowerSeries.coeff ab.2 u‖ * ρ ^ ab.2)
                ≤ δ * 1 := mul_le_mul h1 h2
                  (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le ab.2)) hδ_pos.le
            _ = δ := mul_one δ
            _ ≤ max δ (q ^ (m + 1)) := le_max_left _ _
        · have hab2_ge : m * N ≤ ab.2 := by
            have hltN : ab.1 < N := Nat.lt_of_not_ge hbig
            have hmul_add : (m + 1) * N = m * N + N := by ring
            omega
          have h1 : ‖PowerSeries.coeff ab.1 h‖ * ρ ^ ab.1 ≤ q := gauss_norm_cauchy hh_bdd ab.1
          have h2 : ‖PowerSeries.coeff ab.2 u‖ * ρ ^ ab.2 ≤ max δ (q ^ m) := ihm ab.2 hab2_ge
          calc
            (‖PowerSeries.coeff ab.1 h‖ * ρ ^ ab.1) * (‖PowerSeries.coeff ab.2 u‖ * ρ ^ ab.2)
                ≤ q * max δ (q ^ m) := mul_le_mul h1 h2
                  (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le ab.2)) hq_nonneg
            _ = max (q * δ) (q * q ^ m) := mul_max_of_nonneg _ _ hq_nonneg
            _ ≤ max δ (q ^ (m + 1)) := by
                  rw [← pow_succ']
                  refine max_le_max ?_ le_rfl
                  calc
                    q * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right hq_lt.le hδ_pos.le
                    _ = δ := one_mul δ
    refine ⟨k * N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le n))]
    have hle : ‖PowerSeries.coeff n u‖ * ρ ^ n ≤ max δ (q ^ k) := hiter k n hn
    have hmax : max δ (q ^ k) = δ := max_eq_left hk.le
    rw [hmax] at hle
    dsimp only [δ] at hle
    linarith
  exact ⟨hmul, hmul', hu_tate, hgauss⟩

/-- **Equation (2.7) — Inversion of `(ξ + u)^s` in `𝒜_ρ`**:
For `0 < ρ < ‖ξ‖` and any `s : ℕ`, `(ξ + u)^s` is invertible in `𝒜_ρ` with Gauss norm
`‖(ξ + u)^{-s}‖_ρ ≤ ‖ξ‖^{-s}`. -/
theorem tate_inv_xi_plus_u_pow {p : ℕ} [Fact p.Prime] {ξ : ℂ_[p]} {ρ : ℝ}
    (hρ : 0 < ρ) (hξ : ρ < ‖ξ‖) (s : ℕ) :
    let f : PowerSeries ℂ_[p] := (((Polynomial.C ξ + Polynomial.X) ^ s : Polynomial ℂ_[p]) : PowerSeries ℂ_[p])
    f * f⁻¹ = 1 ∧
    f⁻¹ * f = 1 ∧
    InTateAlgebra ρ f⁻¹ ∧
    gaussNorm ρ f⁻¹ ≤ ‖ξ‖ ^ (-(s : ℤ)) := by
  intro f
  have hξ_pos : 0 < ‖ξ‖ := lt_trans hρ hξ
  have hξ_ne : ξ ≠ 0 := norm_pos_iff.mp hξ_pos
  have hξs_ne : ξ ^ s ≠ 0 := pow_ne_zero s hξ_ne
  let h : PowerSeries ℂ_[p] := PowerSeries.C ((ξ ^ s)⁻¹) * f - 1
  have hf_eq : f = PowerSeries.C (ξ ^ s) * (1 + h) := by
    dsimp only [h]
    rw [add_sub_cancel, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hξs_ne, map_one, one_mul]
  have hh_tate : InTateAlgebra ρ h := by
    have hf_tate : InTateAlgebra ρ f := inTateAlgebra_poly ρ _
    have hmul_tate : InTateAlgebra ρ (PowerSeries.C ((ξ ^ s)⁻¹) * f) :=
      inTateAlgebra_mul hρ (inTateAlgebra_C ρ _) hf_tate
    exact inTateAlgebra_sub hρ.le hmul_tate (inTateAlgebra_one ρ)
  have hh_norm : gaussNorm ρ h ≤ ρ / ‖ξ‖ := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    dsimp only [h, f]
    rw [map_sub, ← PowerSeries.smul_eq_C_mul, map_smul, smul_eq_mul, Polynomial.coeff_coe,
      coeff_C_add_X_pow_eq]
    cases t with
    | zero =>
      simp [hξs_ne]
      exact div_nonneg hρ.le hξ_pos.le
    | succ t =>
      rw [PowerSeries.coeff_one]
      simp only [Nat.succ_ne_zero, ↓reduceIte, sub_zero]
      by_cases hts : t + 1 ≤ s
      · rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_pow]
        have hchoose : ‖(s.choose (t + 1) : ℂ_[p])‖ ≤ 1 :=
          IsUltrametricDist.norm_natCast_le_one ℂ_[p] _
        have hstep1 : (‖ξ‖ ^ s)⁻¹ * (‖(s.choose (t + 1) : ℂ_[p])‖ * ‖ξ‖ ^ (s - (t + 1))) *
            ρ ^ (t + 1) ≤ (‖ξ‖ ^ s)⁻¹ * (1 * ‖ξ‖ ^ (s - (t + 1))) * ρ ^ (t + 1) := by
          gcongr
        have hpow_eq : (‖ξ‖ ^ s)⁻¹ * (1 * ‖ξ‖ ^ (s - (t + 1))) * ρ ^ (t + 1) =
            (ρ / ‖ξ‖) ^ (t + 1) := by
          have hs_split : ‖ξ‖ ^ s = ‖ξ‖ ^ (s - (t + 1)) * ‖ξ‖ ^ (t + 1) := by
            rw [← pow_add, Nat.sub_add_cancel hts]
          rw [one_mul, hs_split, div_pow]
          field_simp [hξ_pos.ne']
        have hdiv_le : (ρ / ‖ξ‖) ^ (t + 1) ≤ ρ / ‖ξ‖ := by
          have hle1 : ρ / ‖ξ‖ ≤ 1 := (div_le_one hξ_pos).mpr hξ.le
          have hnn : 0 ≤ ρ / ‖ξ‖ := div_nonneg hρ.le hξ_pos.le
          calc
            (ρ / ‖ξ‖) ^ (t + 1) ≤ (ρ / ‖ξ‖) ^ 1 :=
              pow_le_pow_of_le_one hnn hle1 (Nat.succ_pos t)
            _ = ρ / ‖ξ‖ := pow_one _
        exact le_trans (le_trans hstep1 (le_of_eq hpow_eq)) hdiv_le
      · have hch0 : s.choose (t + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hts)
        rw [hch0, Nat.cast_zero, zero_mul, mul_zero, norm_zero, zero_mul]
        exact div_nonneg hρ.le hξ_pos.le
  have hh_lt : gaussNorm ρ h < 1 := lt_of_le_of_lt hh_norm ((div_lt_one hξ_pos).mpr hξ)
  obtain ⟨hinv_r, hinv_l, hinv_tate, hinv_gauss⟩ := tate_neumann_inv hρ hh_tate hh_lt
  have hf_c0 : PowerSeries.constantCoeff f ≠ 0 := by
    dsimp only [f]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_C_add_X_pow_eq]
    simpa using hξs_ne
  have hfinv_eq : f⁻¹ = PowerSeries.C ((ξ ^ s)⁻¹) * (1 + h)⁻¹ := by
    apply (PowerSeries.inv_eq_iff_mul_eq_one hf_c0).mpr
    calc
      PowerSeries.C ((ξ ^ s)⁻¹) * (1 + h)⁻¹ * f
          = PowerSeries.C ((ξ ^ s)⁻¹) * (1 + h)⁻¹ * (PowerSeries.C (ξ ^ s) * (1 + h)) := by
            rw [hf_eq]
      _ = (PowerSeries.C ((ξ ^ s)⁻¹) * PowerSeries.C (ξ ^ s)) * ((1 + h)⁻¹ * (1 + h)) := by
            ring
      _ = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hξs_ne, map_one, hinv_l, mul_one]
  refine ⟨PowerSeries.mul_inv_cancel f hf_c0, PowerSeries.inv_mul_cancel f hf_c0, ?_, ?_⟩
  · rw [hfinv_eq]
    exact inTateAlgebra_mul hρ (inTateAlgebra_C ρ _) hinv_tate
  · rw [hfinv_eq, gaussNorm_C_mul hρ _ (hinv_tate.isBoundedAtRadius hρ), norm_inv, norm_pow,
      zpow_neg, zpow_natCast]
    calc
      (‖ξ‖ ^ s)⁻¹ * gaussNorm ρ (1 + h)⁻¹ ≤ (‖ξ‖ ^ s)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hinv_gauss (inv_nonneg.mpr (pow_nonneg hξ_pos.le s))
      _ = (‖ξ‖ ^ s)⁻¹ := mul_one _

/-- Any polynomial `Q ∈ ℂ_[p][u]` with `Q(0) ≠ 0` has its formal power-series inverse in `𝒜_ρ`
for all sufficiently small `ρ > 0`. -/
theorem tate_inv_poly_of_eval_zero_ne {p : ℕ} [Fact p.Prime] (Q : Polynomial ℂ_[p])
    (hQ0 : Q.coeff 0 ≠ 0) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ →
      InTateAlgebra ρ ((Q : PowerSeries ℂ_[p])⁻¹) := by
  let c0 : ℂ_[p] := Q.coeff 0
  let H : Polynomial ℂ_[p] := Polynomial.C c0⁻¹ * Q - 1
  have hH0 : H.coeff 0 = 0 := by
    simp [H, c0, hQ0]
  -- Bound max_{1 ≤ t ≤ H.natDegree} ‖H.coeff t‖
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
    have hlt1 : (2 * M)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]
      right
      linarith
    exact le_trans hρ_lt.le hlt1.le
  have hH_gauss : gaussNorm ρ (H : PowerSeries ℂ_[p]) < 1 := by
    have hle : gaussNorm ρ (H : PowerSeries ℂ_[p]) ≤ M * ρ := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨t, rfl⟩
      dsimp only
      rw [Polynomial.coeff_coe]
      cases t with
      | zero =>
        rw [hH0, norm_zero, zero_mul]
        positivity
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
  obtain ⟨_, hinv_l, hinv_tate, _⟩ :=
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
  exact inTateAlgebra_mul hρ (inTateAlgebra_C ρ c0⁻¹) hinv_tate

end NeumannInversion

/-! ### 3. Coefficient-Wise Substitution `substShiftPow` and Taylor Shift `taylorShift` -/

section Substitution

/-- Coefficient-wise substitution `g(z) ↦ g((ξ + u)^q)` on `PowerSeries ℂ_[p]`:
the `m`-th coefficient is `∑' s, coeff s g * C(s * q, m) * ξ^(s * q - m)`. -/
noncomputable def substShiftPow {p : ℕ} [Fact p.Prime] (ξ : ℂ_[p]) (q : ℕ)
    (g : PowerSeries ℂ_[p]) : PowerSeries ℂ_[p] :=
  PowerSeries.mk fun m =>
    ∑' s : ℕ, PowerSeries.coeff s g * ((s * q).choose m : ℂ_[p]) * ξ ^ (s * q - m)

/-- Taylor re-expansion `g_α(v) := g(α + v)` around `α ∈ ℂ_[p]`. -/
noncomputable def taylorShift {p : ℕ} [Fact p.Prime] (α : ℂ_[p])
    (g : PowerSeries ℂ_[p]) : PowerSeries ℂ_[p] :=
  substShiftPow α 1 g

theorem substShiftPow_coeff {p : ℕ} [Fact p.Prime] (ξ : ℂ_[p]) (q : ℕ)
    (g : PowerSeries ℂ_[p]) (m : ℕ) :
    PowerSeries.coeff m (substShiftPow ξ q g) =
      ∑' s : ℕ, PowerSeries.coeff s g * ((s * q).choose m : ℂ_[p]) * ξ ^ (s * q - m) := by
  simp [substShiftPow]

theorem substShiftPow_coeff_zero {p : ℕ} [Fact p.Prime] (ξ : ℂ_[p]) (q : ℕ)
    (g : PowerSeries ℂ_[p]) :
    PowerSeries.coeff 0 (substShiftPow ξ q g) =
      ∑' s : ℕ, PowerSeries.coeff s g * (ξ ^ q) ^ s := by
  rw [substShiftPow_coeff]
  refine tsum_congr fun s => ?_
  rw [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, pow_mul']

/-- Summability of the `s`-series defining the `m`-th coefficient of `substShiftPow ξ q g`. -/
theorem substShiftPow_summable {p : ℕ} [Fact p.Prime] {ξ : ℂ_[p]} {q : ℕ} {r₁ : ℝ}
    (hq : 1 ≤ q) (hr₁ : 0 < r₁) (hξ : ‖ξ‖ ^ q ≤ r₁)
    {g : PowerSeries ℂ_[p]} (hg : InTateAlgebra r₁ g) (m : ℕ) :
    Summable fun s : ℕ =>
      PowerSeries.coeff s g * ((s * q).choose m : ℂ_[p]) * ξ ^ (s * q - m) := by
  rw [padic_summable_iff_tendsto_zero]
  by_cases hξ0 : ξ = 0
  · subst hξ0
    refine tendsto_atTop_of_eventually_const (i₀ := m + 1) fun s hs => ?_
    have hgt : m < s * q := by
      have : s ≤ s * q := Nat.le_mul_of_pos_right s hq
      omega
    have hne : s * q - m ≠ 0 := by omega
    rw [zero_pow hne, mul_zero, norm_zero]
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ0
    have hξm_pos : 0 < ‖ξ‖ ^ m := pow_pos hξ_pos m
    have hupper : Filter.Tendsto
        (fun s : ℕ => (‖PowerSeries.coeff s g‖ * r₁ ^ s) * (‖ξ‖ ^ m)⁻¹)
        Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using hg.mul_const (‖ξ‖ ^ m)⁻¹
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) hupper
    by_cases hms : m ≤ s * q
    · rw [norm_mul, norm_mul, norm_pow]
      have hch : ‖((s * q).choose m : ℂ_[p])‖ ≤ 1 :=
        IsUltrametricDist.norm_natCast_le_one ℂ_[p] _
      have hpow_eq : ‖ξ‖ ^ (s * q - m) = (‖ξ‖ ^ q) ^ s * (‖ξ‖ ^ m)⁻¹ := by
        rw [← pow_mul', eq_mul_inv_iff_mul_eq₀ hξm_pos.ne', ← pow_add, Nat.sub_add_cancel hms]
      have hpow_le : (‖ξ‖ ^ q) ^ s ≤ r₁ ^ s :=
        pow_le_pow_left₀ (pow_nonneg hξ_pos.le q) hξ s
      calc
        ‖PowerSeries.coeff s g‖ * ‖((s * q).choose m : ℂ_[p])‖ * ‖ξ‖ ^ (s * q - m)
            ≤ ‖PowerSeries.coeff s g‖ * 1 * ‖ξ‖ ^ (s * q - m) := by gcongr
        _ = ‖PowerSeries.coeff s g‖ * ((‖ξ‖ ^ q) ^ s * (‖ξ‖ ^ m)⁻¹) := by
              rw [mul_one, hpow_eq]
        _ ≤ ‖PowerSeries.coeff s g‖ * (r₁ ^ s * (‖ξ‖ ^ m)⁻¹) := by gcongr
        _ = (‖PowerSeries.coeff s g‖ * r₁ ^ s) * (‖ξ‖ ^ m)⁻¹ := by ring
    · have hch0 : (s * q).choose m = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hms)
      rw [hch0, Nat.cast_zero, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr₁.le s))
        (inv_nonneg.mpr hξm_pos.le)

/-- Termwise bound for `substShiftPow ξ q g` at radius `ρ` when `(max ‖ξ‖ ρ)^q ≤ r₁`. -/
private lemma substShiftPow_term_norm_mul_pow_le {p : ℕ} [Fact p.Prime] {ξ : ℂ_[p]} {q : ℕ}
    {ρ r₁ : ℝ} (hρ : 0 ≤ ρ) (hM : (max ‖ξ‖ ρ) ^ q ≤ r₁)
    (g : PowerSeries ℂ_[p]) (s m : ℕ) :
    ‖PowerSeries.coeff s g * ((s * q).choose m : ℂ_[p]) * ξ ^ (s * q - m)‖ * ρ ^ m ≤
      ‖PowerSeries.coeff s g‖ * r₁ ^ s := by
  let M : ℝ := max ‖ξ‖ ρ
  have hM_nn : 0 ≤ M := le_trans hρ (le_max_right _ _)
  by_cases hms : m ≤ s * q
  · rw [norm_mul, norm_mul, norm_pow]
    have hch : ‖((s * q).choose m : ℂ_[p])‖ ≤ 1 :=
      IsUltrametricDist.norm_natCast_le_one ℂ_[p] _
    have h1 : ‖ξ‖ ^ (s * q - m) * ρ ^ m ≤ M ^ (s * q) := by
      calc
        ‖ξ‖ ^ (s * q - m) * ρ ^ m
            ≤ M ^ (s * q - m) * M ^ m :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg ξ) (le_max_left _ _) _)
                (pow_le_pow_left₀ hρ (le_max_right _ _) _) (pow_nonneg hρ m)
                (pow_nonneg hM_nn _)
        _ = M ^ (s * q - m + m) := (pow_add M _ _).symm
        _ = M ^ (s * q) := by rw [Nat.sub_add_cancel hms]
    have h2 : M ^ (s * q) ≤ r₁ ^ s := by
      rw [pow_mul']
      exact pow_le_pow_left₀ (pow_nonneg hM_nn q) hM s
    calc
      ‖PowerSeries.coeff s g‖ * ‖((s * q).choose m : ℂ_[p])‖ * ‖ξ‖ ^ (s * q - m) * ρ ^ m
          ≤ ‖PowerSeries.coeff s g‖ * 1 * ‖ξ‖ ^ (s * q - m) * ρ ^ m := by gcongr
      _ = ‖PowerSeries.coeff s g‖ * (‖ξ‖ ^ (s * q - m) * ρ ^ m) := by ring
      _ ≤ ‖PowerSeries.coeff s g‖ * r₁ ^ s :=
            mul_le_mul_of_nonneg_left (le_trans h1 h2) (norm_nonneg _)
  · have hch0 : (s * q).choose m = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hms)
    rw [hch0, Nat.cast_zero, mul_zero, zero_mul, norm_zero, zero_mul]
    have hr₁_nn : 0 ≤ r₁ := le_trans (pow_nonneg hM_nn q) hM
    exact mul_nonneg (norm_nonneg _) (pow_nonneg hr₁_nn s)

/-- `substShiftPow ξ q` maps `𝒜_{r₁}` into `𝒜_ρ` whenever `0 < ρ`, `1 ≤ q`, and
`(max ‖ξ‖ ρ)^q ≤ r₁` (which holds both for `0 < ρ < ‖ξ‖ < r₁ ≤ 1` and for `q = 1`, `‖ξ‖, ρ ≤ r₁`). -/
theorem substShiftPow_inTateAlgebra {p : ℕ} [Fact p.Prime] {ξ : ℂ_[p]} {q : ℕ}
    {ρ r₁ : ℝ} (hρ : 0 < ρ) (hq : 1 ≤ q) (hM : (max ‖ξ‖ ρ) ^ q ≤ r₁)
    {g : PowerSeries ℂ_[p]} (hg : InTateAlgebra r₁ g) :
    InTateAlgebra ρ (substShiftPow ξ q g) := by
  rw [InTateAlgebra, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S, hS⟩ := (Metric.tendsto_atTop.mp hg) (ε / 2) (half_pos hε)
  refine ⟨S * q, fun m hm => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le m))]
  have hρm_pos : 0 < ρ ^ m := pow_pos hρ m
  have hle : ‖PowerSeries.coeff m (substShiftPow ξ q g)‖ * ρ ^ m ≤ ε / 2 := by
    rw [substShiftPow_coeff, ← le_div_iff₀ hρm_pos]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun s => ?_
    rw [le_div_iff₀ hρm_pos]
    by_cases hms : m ≤ s * q
    · have hsS : S ≤ s := by
        have hmul : S * q ≤ s * q := le_trans hm hms
        exact Nat.le_of_mul_le_mul_right hmul hq
      have hgs := hS s hsS
      have hr₁_nn : 0 ≤ r₁ :=
        le_trans (pow_nonneg (le_trans hρ.le (le_max_right _ _)) q) hM
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr₁_nn s))] at hgs
      exact le_trans (substShiftPow_term_norm_mul_pow_le hρ.le hM g s m) hgs.le
    · have hch0 : (s * q).choose m = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hms)
      rw [hch0, Nat.cast_zero, mul_zero, zero_mul, norm_zero, zero_mul]
      linarith
  linarith

/-- Norm-contraction bound: `‖g((ξ + u)^q)‖_ρ ≤ ‖g‖_{r₁}` whenever `(max ‖ξ‖ ρ)^q ≤ r₁`. -/
theorem substShiftPow_gaussNorm_contraction {p : ℕ} [Fact p.Prime] {ξ : ℂ_[p]} {q : ℕ}
    {ρ r₁ : ℝ} (hρ : 0 < ρ) (hr₁ : 0 < r₁) (hM : (max ‖ξ‖ ρ) ^ q ≤ r₁)
    {g : PowerSeries ℂ_[p]} (hg : InTateAlgebra r₁ g) :
    gaussNorm ρ (substShiftPow ξ q g) ≤ gaussNorm r₁ g := by
  have hg_bdd : IsBoundedAtRadius r₁ g := hg.isBoundedAtRadius hr₁
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨m, rfl⟩
  dsimp only
  have hρm_pos : 0 < ρ ^ m := pow_pos hρ m
  rw [substShiftPow_coeff, ← le_div_iff₀ hρm_pos]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (div_nonneg (gauss_norm_nonneg r₁ g) hρm_pos.le) fun s => ?_
  rw [le_div_iff₀ hρm_pos]
  exact le_trans (substShiftPow_term_norm_mul_pow_le hρ.le hM g s m) (gauss_norm_cauchy hg_bdd s)

/-- **Step (UB) Equation (2.9) — Sharp Tail Gauss-Norm Upper Bound**:
If `0 < ρ ≤ ‖ξ‖ < r₁ ≤ 1`, `1 ≤ q`, `g ∈ 𝒜_{r₁}`, and `coeff s g = 0` for all `s < T`, then
`gaussNorm ρ (substShiftPow ξ q g) ≤ gaussNorm r₁ g * (‖ξ‖ / r₁) ^ (T * q)`. -/
theorem substShiftPow_gaussNorm_le {p : ℕ} [Fact p.Prime] {ξ : ℂ_[p]} {q T : ℕ}
    {ρ r₁ : ℝ} (hρ : 0 < ρ) (hρξ : ρ ≤ ‖ξ‖) (hξr₁ : ‖ξ‖ < r₁) (hr₁_le : r₁ ≤ 1)
    (hq : 1 ≤ q) {g : PowerSeries ℂ_[p]} (hg : InTateAlgebra r₁ g)
    (hvanish : ∀ s < T, PowerSeries.coeff s g = 0) :
    gaussNorm ρ (substShiftPow ξ q g) ≤ gaussNorm r₁ g * (‖ξ‖ / r₁) ^ (T * q) := by
  have hr₁_pos : 0 < r₁ := lt_of_le_of_lt (le_trans hρ.le hρξ) hξr₁
  have hg_bdd : IsBoundedAtRadius r₁ g := hg.isBoundedAtRadius hr₁_pos
  have hB_nn : 0 ≤ gaussNorm r₁ g * (‖ξ‖ / r₁) ^ (T * q) :=
    mul_nonneg (gauss_norm_nonneg r₁ g) (pow_nonneg (div_nonneg (norm_nonneg ξ) hr₁_pos.le) _)
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨m, rfl⟩
  dsimp only
  have hρm_pos : 0 < ρ ^ m := pow_pos hρ m
  rw [substShiftPow_coeff, ← le_div_iff₀ hρm_pos]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (div_nonneg hB_nn hρm_pos.le)
    fun s => ?_
  rw [le_div_iff₀ hρm_pos]
  by_cases hsT : s < T
  · rw [hvanish s hsT, zero_mul, zero_mul, norm_zero, zero_mul]
    exact hB_nn
  · have hTs : T ≤ s := Nat.le_of_not_lt hsT
    by_cases hms : m ≤ s * q
    · rw [norm_mul, norm_mul, norm_pow]
      have hch : ‖((s * q).choose m : ℂ_[p])‖ ≤ 1 :=
        IsUltrametricDist.norm_natCast_le_one ℂ_[p] _
      have hξm : ‖ξ‖ ^ (s * q - m) * ρ ^ m ≤ ‖ξ‖ ^ (s * q) := by
        calc
          ‖ξ‖ ^ (s * q - m) * ρ ^ m
              ≤ ‖ξ‖ ^ (s * q - m) * ‖ξ‖ ^ m :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρξ m) (pow_nonneg (norm_nonneg ξ) _)
          _ = ‖ξ‖ ^ (s * q - m + m) := (pow_add _ _ _).symm
          _ = ‖ξ‖ ^ (s * q) := by rw [Nat.sub_add_cancel hms]
      have hstep1 : ‖PowerSeries.coeff s g‖ * ‖((s * q).choose m : ℂ_[p])‖ *
          ‖ξ‖ ^ (s * q - m) * ρ ^ m ≤ ‖PowerSeries.coeff s g‖ * ‖ξ‖ ^ (s * q) := by
        calc
          ‖PowerSeries.coeff s g‖ * ‖((s * q).choose m : ℂ_[p])‖ * ‖ξ‖ ^ (s * q - m) * ρ ^ m
              ≤ ‖PowerSeries.coeff s g‖ * 1 * ‖ξ‖ ^ (s * q - m) * ρ ^ m := by gcongr
          _ = ‖PowerSeries.coeff s g‖ * (‖ξ‖ ^ (s * q - m) * ρ ^ m) := by ring
          _ ≤ ‖PowerSeries.coeff s g‖ * ‖ξ‖ ^ (s * q) :=
                mul_le_mul_of_nonneg_left hξm (norm_nonneg _)
      -- Use r₁^(s*q) ≤ r₁^s (since 0 < r₁ ≤ 1 and s ≤ s*q) and (‖ξ‖/r₁)^(s*q) ≤ (‖ξ‖/r₁)^(T*q)
      have hr₁_pow_le : r₁ ^ (s * q) ≤ r₁ ^ s :=
        pow_le_pow_of_le_one hr₁_pos.le hr₁_le (Nat.le_mul_of_pos_right s hq)
      have hr₁_sq_pos : 0 < r₁ ^ (s * q) := pow_pos hr₁_pos _
      have hr₁_s_pos : 0 < r₁ ^ s := pow_pos hr₁_pos s
      have hdiv_le : ‖ξ‖ ^ (s * q) / r₁ ^ s ≤ (‖ξ‖ / r₁) ^ (T * q) := by
        calc
          ‖ξ‖ ^ (s * q) / r₁ ^ s
              ≤ ‖ξ‖ ^ (s * q) / r₁ ^ (s * q) :=
                div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg ξ) _) hr₁_sq_pos hr₁_pow_le
          _ = (‖ξ‖ / r₁) ^ (s * q) := (div_pow _ _ _).symm
          _ ≤ (‖ξ‖ / r₁) ^ (T * q) :=
                pow_le_pow_of_le_one (div_nonneg (norm_nonneg ξ) hr₁_pos.le)
                  ((div_le_one hr₁_pos).mpr hξr₁.le) (Nat.mul_le_mul_right q hTs)
      calc
        ‖PowerSeries.coeff s g‖ * ‖((s * q).choose m : ℂ_[p])‖ * ‖ξ‖ ^ (s * q - m) * ρ ^ m
            ≤ ‖PowerSeries.coeff s g‖ * ‖ξ‖ ^ (s * q) := hstep1
        _ = (‖PowerSeries.coeff s g‖ * r₁ ^ s) * (‖ξ‖ ^ (s * q) / r₁ ^ s) := by
              field_simp [hr₁_s_pos.ne']
        _ ≤ gaussNorm r₁ g * (‖ξ‖ / r₁) ^ (T * q) :=
              mul_le_mul (gauss_norm_cauchy hg_bdd s) hdiv_le
                (div_nonneg (pow_nonneg (norm_nonneg ξ) _) hr₁_s_pos.le)
                (gauss_norm_nonneg r₁ g)
    · have hch0 : (s * q).choose m = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hms)
      rw [hch0, Nat.cast_zero, mul_zero, zero_mul, norm_zero, zero_mul]
      exact hB_nn

theorem substShiftPow_zero {p : ℕ} [Fact p.Prime] (ξ : ℂ_[p]) (q : ℕ) :
    substShiftPow ξ q (0 : PowerSeries ℂ_[p]) = 0 := by
  ext m
  simp [substShiftPow_coeff]

theorem substShiftPow_poly {p : ℕ} [Fact p.Prime] (ξ : ℂ_[p]) (q : ℕ) (P : Polynomial ℂ_[p]) :
    substShiftPow ξ q (P : PowerSeries ℂ_[p]) =
      ((P.comp ((Polynomial.C ξ + Polynomial.X) ^ q) : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) := by
  ext m
  rw [substShiftPow_coeff, Polynomial.coeff_coe]
  rw [tsum_eq_sum (s := P.support)]
  · rw [Polynomial.comp, Polynomial.eval₂_eq_sum, Polynomial.sum_def, ← Polynomial.lcoeff_apply,
      map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Polynomial.lcoeff_apply, ← pow_mul', Polynomial.coeff_C_mul, Polynomial.coeff_coe,
      coeff_C_add_X_pow_eq, mul_assoc]
  · intro s hs
    rw [Polynomial.coeff_coe, Polynomial.notMem_support_iff.mp hs, zero_mul, zero_mul]

theorem substShiftPow_C {p : ℕ} [Fact p.Prime] (ξ : ℂ_[p]) (q : ℕ) (c : ℂ_[p]) :
    substShiftPow ξ q (PowerSeries.C c) = PowerSeries.C c := by
  rw [← Polynomial.coe_C, substShiftPow_poly, Polynomial.C_comp, Polynomial.coe_C]

theorem substShiftPow_one {p : ℕ} [Fact p.Prime] (ξ : ℂ_[p]) (q : ℕ) :
    substShiftPow ξ q (1 : PowerSeries ℂ_[p]) = 1 := by
  simpa only [map_one] using substShiftPow_C (p := p) ξ q 1

theorem substShiftPow_add {p : ℕ} [Fact p.Prime] {ξ : ℂ_[p]} {q : ℕ} {r₁ : ℝ}
    (hq : 1 ≤ q) (hr₁ : 0 < r₁) (hξ : ‖ξ‖ ^ q ≤ r₁)
    {g h : PowerSeries ℂ_[p]} (hg : InTateAlgebra r₁ g) (hh : InTateAlgebra r₁ h) :
    substShiftPow ξ q (g + h) = substShiftPow ξ q g + substShiftPow ξ q h := by
  ext m
  rw [map_add, substShiftPow_coeff, substShiftPow_coeff, substShiftPow_coeff]
  have hsg := substShiftPow_summable hq hr₁ hξ hg m
  have hsh := substShiftPow_summable hq hr₁ hξ hh m
  rw [← hsg.tsum_add hsh]
  refine tsum_congr fun s => ?_
  rw [map_add]
  ring

theorem substShiftPow_neg {p : ℕ} [Fact p.Prime] (ξ : ℂ_[p]) (q : ℕ) (g : PowerSeries ℂ_[p]) :
    substShiftPow ξ q (-g) = -substShiftPow ξ q g := by
  ext m
  rw [map_neg, substShiftPow_coeff, substShiftPow_coeff, ← tsum_neg]
  refine tsum_congr fun s => ?_
  rw [map_neg]
  ring

theorem substShiftPow_sub {p : ℕ} [Fact p.Prime] {ξ : ℂ_[p]} {q : ℕ} {r₁ : ℝ}
    (hq : 1 ≤ q) (hr₁ : 0 < r₁) (hξ : ‖ξ‖ ^ q ≤ r₁)
    {g h : PowerSeries ℂ_[p]} (hg : InTateAlgebra r₁ g) (hh : InTateAlgebra r₁ h) :
    substShiftPow ξ q (g - h) = substShiftPow ξ q g - substShiftPow ξ q h := by
  rw [sub_eq_add_neg, substShiftPow_add hq hr₁ hξ hg (inTateAlgebra_neg hh),
    substShiftPow_neg, sub_eq_add_neg]

theorem substShiftPow_smul {p : ℕ} [Fact p.Prime] (ξ : ℂ_[p]) (q : ℕ) (c : ℂ_[p])
    (g : PowerSeries ℂ_[p]) :
    substShiftPow ξ q (c • g) = c • substShiftPow ξ q g := by
  ext m
  rw [map_smul, smul_eq_mul, substShiftPow_coeff, substShiftPow_coeff, ← tsum_mul_left]
  refine tsum_congr fun s => ?_
  rw [map_smul, smul_eq_mul]
  ring

/-- Polynomial Vandermonde identity extracted from `(ξ + X)^{a} * (ξ + X)^{b} = (ξ + X)^{a + b}`. -/
private lemma vandermonde_shift_sum {R : Type*} [CommRing R] (ξ : R) (a b m : ℕ) :
    ∑ ij ∈ Finset.antidiagonal m,
      ((a.choose ij.1 : R) * ξ ^ (a - ij.1)) * ((b.choose ij.2 : R) * ξ ^ (b - ij.2)) =
    (((a + b).choose m : R) * ξ ^ (a + b - m)) := by
  have hpow : ((Polynomial.C ξ + Polynomial.X) ^ a) * ((Polynomial.C ξ + Polynomial.X) ^ b) =
      (Polynomial.C ξ + Polynomial.X) ^ (a + b) := (pow_add _ a b).symm
  have hcoeff := congr_arg (fun P : Polynomial R => P.coeff m) hpow
  rw [Polynomial.coeff_mul, coeff_C_add_X_pow_eq] at hcoeff
  simpa only [coeff_C_add_X_pow_eq] using hcoeff

/-- `substShiftPow ξ q` is multiplicative on `𝒜_{r₁}` whenever `1 ≤ q` and `‖ξ‖^q ≤ r₁`. -/
theorem substShiftPow_mul {p : ℕ} [Fact p.Prime] {ξ : ℂ_[p]} {q : ℕ} {r₁ : ℝ}
    (hq : 1 ≤ q) (hr₁ : 0 < r₁) (hξ : ‖ξ‖ ^ q ≤ r₁)
    {g h : PowerSeries ℂ_[p]} (hg : InTateAlgebra r₁ g) (hh : InTateAlgebra r₁ h) :
    substShiftPow ξ q (g * h) = substShiftPow ξ q g * substShiftPow ξ q h := by
  have : NonarchimedeanRing ℂ_[p] := padicComplexNonarchimedeanRing p
  ext m
  rw [substShiftPow_coeff, PowerSeries.coeff_mul]
  let F : ℕ → ℕ → ℂ_[p] := fun k s =>
    PowerSeries.coeff s g * ((s * q).choose k : ℂ_[p]) * ξ ^ (s * q - k)
  let G : ℕ → ℕ → ℂ_[p] := fun k t =>
    PowerSeries.coeff t h * ((t * q).choose k : ℂ_[p]) * ξ ^ (t * q - k)
  have hF : ∀ k, Summable (F k) := fun k => substShiftPow_summable hq hr₁ hξ hg k
  have hG : ∀ k, Summable (G k) := fun k => substShiftPow_summable hq hr₁ hξ hh k
  -- Step 1: Rewrite RHS as a single double sum over ℕ × ℕ using nonarchimedean product distribution
  have hrhs1 :
      ∑ ab ∈ Finset.antidiagonal m,
        PowerSeries.coeff ab.1 (substShiftPow ξ q g) *
        PowerSeries.coeff ab.2 (substShiftPow ξ q h) =
      ∑ ab ∈ Finset.antidiagonal m, ∑' st : ℕ × ℕ, F ab.1 st.1 * G ab.2 st.2 := by
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [substShiftPow_coeff, substShiftPow_coeff]
    exact tsum_mul_tsum_of_nonarchimedean (hF ab.1) (hG ab.2)
  have hFG_summable : ∀ ab ∈ Finset.antidiagonal m,
      Summable (fun st : ℕ × ℕ => F ab.1 st.1 * G ab.2 st.2) :=
    fun ab _ => (hF ab.1).mul_of_nonarchimedean (hG ab.2)
  have hrhs2 :
      ∑ ab ∈ Finset.antidiagonal m, ∑' st : ℕ × ℕ, F ab.1 st.1 * G ab.2 st.2 =
      ∑' st : ℕ × ℕ, ∑ ab ∈ Finset.antidiagonal m, F ab.1 st.1 * G ab.2 st.2 :=
    (Summable.tsum_finsetSum hFG_summable).symm
  -- Step 2: Simplify the inner sum over antidiagonal m by Vandermonde
  let Φ : ℕ × ℕ → ℂ_[p] := fun st =>
    PowerSeries.coeff st.1 g * PowerSeries.coeff st.2 h *
      (((st.1 + st.2) * q).choose m : ℂ_[p]) * ξ ^ ((st.1 + st.2) * q - m)
  have hΦ_eq : ∀ st : ℕ × ℕ,
      ∑ ab ∈ Finset.antidiagonal m, F ab.1 st.1 * G ab.2 st.2 = Φ st := by
    intro st
    dsimp only [F, G, Φ]
    have hfactor :
        ∑ ab ∈ Finset.antidiagonal m,
          PowerSeries.coeff st.1 g * ((st.1 * q).choose ab.1 : ℂ_[p]) * ξ ^ (st.1 * q - ab.1) *
          (PowerSeries.coeff st.2 h * ((st.2 * q).choose ab.2 : ℂ_[p]) * ξ ^ (st.2 * q - ab.2)) =
        (PowerSeries.coeff st.1 g * PowerSeries.coeff st.2 h) *
          ∑ ab ∈ Finset.antidiagonal m,
            (((st.1 * q).choose ab.1 : ℂ_[p]) * ξ ^ (st.1 * q - ab.1)) *
            (((st.2 * q).choose ab.2 : ℂ_[p]) * ξ ^ (st.2 * q - ab.2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab _ => by ring
    rw [hfactor, vandermonde_shift_sum, ← Nat.add_mul]
    ring
  have hΦ_summable : Summable Φ := by
    have hsum : Summable (fun st : ℕ × ℕ => ∑ ab ∈ Finset.antidiagonal m, F ab.1 st.1 * G ab.2 st.2) :=
      summable_sum hFG_summable
    exact hsum.congr hΦ_eq
  -- Step 3: Fiberwise summation of Φ over n = st.1 + st.2 matches LHS
  have hfib : (∑' st : ℕ × ℕ, Φ st) =
      ∑' n : ℕ, ∑' st : ((fun st : ℕ × ℕ => st.1 + st.2) ⁻¹' {n}), Φ st.1 :=
    (hΦ_summable.hasSum.tsum_fiberwise (fun st : ℕ × ℕ => st.1 + st.2)).tsum_eq.symm
  rw [hrhs1, hrhs2]
  simp_rw [hΦ_eq]
  rw [hfib]
  refine tsum_congr fun n => ?_
  -- Identify the finite subtype sum with the Finset.antidiagonal n sum
  have hsub :
      (∑' st : ((fun st : ℕ × ℕ => st.1 + st.2) ⁻¹' {n}), Φ st.1) =
      ∑ st ∈ Finset.antidiagonal n, Φ st := by
    let e : ((fun st : ℕ × ℕ => st.1 + st.2) ⁻¹' {n}) ≃ {st // st ∈ Finset.antidiagonal n} :=
      Equiv.subtypeEquivRight fun st => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_antidiagonal]
    calc
      (∑' st : ((fun st : ℕ × ℕ => st.1 + st.2) ⁻¹' {n}), Φ st.1)
          = ∑' st : {st // st ∈ Finset.antidiagonal n}, Φ st.1 :=
            Equiv.tsum_eq e (fun st => Φ st.1)
      _ = ∑ st ∈ Finset.antidiagonal n, Φ st := by
            rw [tsum_fintype, Finset.sum_coe_sort (Finset.antidiagonal n) Φ]
  rw [hsub, PowerSeries.coeff_mul, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun st hst => ?_
  have hsum : st.1 + st.2 = n := Finset.mem_antidiagonal.mp hst
  dsimp only [Φ]
  rw [hsum]

theorem substShiftPow_pow {p : ℕ} [Fact p.Prime] {ξ : ℂ_[p]} {q : ℕ} {r₁ : ℝ}
    (hq : 1 ≤ q) (hr₁ : 0 < r₁) (hξ : ‖ξ‖ ^ q ≤ r₁)
    {g : PowerSeries ℂ_[p]} (hg : InTateAlgebra r₁ g) (n : ℕ) :
    substShiftPow ξ q (g ^ n) = (substShiftPow ξ q g) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, substShiftPow_one]
  | succ n ih =>
    rw [pow_succ, pow_succ, substShiftPow_mul hq hr₁ hξ (inTateAlgebra_pow hr₁ hg n) hg, ih]

/-- **Ultrametric Fubini Evaluation Compatibility for `substShiftPow`**:
If `1 ≤ q`, `0 < r₁`, `g ∈ 𝒜_{r₁}`, and `(max ‖ξ‖ ‖u‖)^q ≤ r₁`, then evaluating the
re-expanded series `substShiftPow ξ q g` at `u` equals evaluating `g` at `(ξ + u)^q`. -/
theorem substShiftPow_eval {p : ℕ} [Fact p.Prime] {ξ u : ℂ_[p]} {q : ℕ} {r₁ : ℝ}
    (_hq : 1 ≤ q) (hr₁ : 0 < r₁) (hM : (max ‖ξ‖ ‖u‖) ^ q ≤ r₁)
    {g : PowerSeries ℂ_[p]} (hg : InTateAlgebra r₁ g) :
    ∑' m : ℕ, PowerSeries.coeff m (substShiftPow ξ q g) * u ^ m =
      ∑' s : ℕ, PowerSeries.coeff s g * ((ξ + u) ^ q) ^ s := by
  let Ψ : ℕ → ℕ → ℂ_[p] := fun s m =>
    PowerSeries.coeff s g * ((s * q).choose m : ℂ_[p]) * ξ ^ (s * q - m) * u ^ m
  have hΨ_summable : Summable (Function.uncurry Ψ) := by
    rw [padic_summable_iff_tendsto_cofinite_norm_zero, Metric.tendsto_nhds]
    intro ε hε
    rw [Filter.Eventually, Filter.mem_cofinite]
    obtain ⟨S, hS⟩ := (Metric.tendsto_atTop.mp hg) ε hε
    have hsub : {sm : ℕ × ℕ | ¬ dist ‖Function.uncurry Ψ sm‖ 0 < ε} ⊆
        ↑(Finset.range S ×ˢ Finset.range (S * q + 1)) := by
      intro ⟨s, m⟩ hsm
      simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _),
        not_lt] at hsm
      have hms : m ≤ s * q := by
        by_contra hnot
        have hch0 : (s * q).choose m = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hnot)
        have h0 : ‖Function.uncurry Ψ (s, m)‖ = 0 := by
          simp [Function.uncurry, Ψ, hch0]
        linarith
      have hsS : s < S := by
        by_contra hge
        have hs' : S ≤ s := Nat.le_of_not_lt hge
        have hgs := hS s hs'
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hr₁.le s))] at hgs
        have hle : ‖Function.uncurry Ψ (s, m)‖ ≤ ‖PowerSeries.coeff s g‖ * r₁ ^ s := by
          dsimp only [Function.uncurry, Ψ]
          rw [norm_mul, norm_pow]
          exact substShiftPow_term_norm_mul_pow_le (norm_nonneg u) hM g s m
        linarith
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
      exact ⟨hsS, Nat.lt_succ_of_le (le_trans hms (Nat.mul_le_mul_right q hsS.le))⟩
    exact (Finset.finite_toSet _).subset hsub
  have hcomm : (∑' m : ℕ, ∑' s : ℕ, Ψ s m) = ∑' s : ℕ, ∑' m : ℕ, Ψ s m :=
    hΨ_summable.tsum_comm
  have hlhs :
      (∑' m : ℕ, PowerSeries.coeff m (substShiftPow ξ q g) * u ^ m) =
      ∑' m : ℕ, ∑' s : ℕ, Ψ s m := by
    refine tsum_congr fun m => ?_
    rw [substShiftPow_coeff, ← tsum_mul_right]
  have hrhs :
      (∑' s : ℕ, ∑' m : ℕ, Ψ s m) =
      ∑' s : ℕ, PowerSeries.coeff s g * ((ξ + u) ^ q) ^ s := by
    refine tsum_congr fun s => ?_
    rw [tsum_eq_sum (s := Finset.range (s * q + 1))]
    · rw [← pow_mul', add_comm ξ u, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [Ψ]
      ring
    · intro m hm
      rw [Finset.mem_range] at hm
      have hch0 : (s * q).choose m = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [Ψ, hch0]
  rw [hlhs, hcomm, hrhs]

/-- Taylor shift evaluation compatibility: if `0 < r₁`, `g ∈ 𝒜_{r₁}`, `‖α‖ ≤ r₁`, and `‖v‖ ≤ r₁`,
then `∑' m, coeff m (taylorShift α g) * v^m = ∑' s, coeff s g * (α + v)^s`. -/
theorem taylorShift_eval {p : ℕ} [Fact p.Prime] {α v : ℂ_[p]} {r₁ : ℝ}
    (hr₁ : 0 < r₁) (hα : ‖α‖ ≤ r₁) (hv : ‖v‖ ≤ r₁)
    {g : PowerSeries ℂ_[p]} (hg : InTateAlgebra r₁ g) :
    ∑' m : ℕ, PowerSeries.coeff m (taylorShift α g) * v ^ m =
      ∑' s : ℕ, PowerSeries.coeff s g * (α + v) ^ s := by
  have hM : (max ‖α‖ ‖v‖) ^ 1 ≤ r₁ := by
    rw [pow_one]
    exact max_le hα hv
  simpa only [taylorShift, pow_one] using substShiftPow_eval (q := 1) le_rfl hr₁ hM hg

end Substitution

/-! ### 4. Lemma 2.11 — p-Adic Identity Theorem -/

section PadicIdentityTheorem

/-- **Lemma 2.11 (`p`-Adic Identity Theorem)**:
If `g ∈ ℂ_[p]⟦z⟧` belongs to `𝒜_r` for every `0 ≤ r < R`, and its Taylor re-expansion
`taylorShift α g` at a point `α ∈ D_p(0, R)` vanishes identically in `PowerSeries ℂ_[p]`,
then `g = 0`. -/
theorem padic_identity_theorem {p : ℕ} [Fact p.Prime] {R : ℝ} (hR : 0 < R)
    {α : ℂ_[p]} (hα : ‖α‖ < R) {g : PowerSeries ℂ_[p]}
    (hg : ∀ r : ℝ, 0 ≤ r → r < R → InTateAlgebra r g)
    (htaylor : taylorShift α g = 0) :
    g = 0 := by
  by_contra hg_ne
  -- Pick r₁ strictly between ‖α‖ and R
  let r₁ : ℝ := (‖α‖ + R) / 2
  have hr₁_pos : 0 < r₁ := by
    have : 0 ≤ ‖α‖ := norm_nonneg α
    dsimp only [r₁]
    linarith
  have hα_lt : ‖α‖ < r₁ := by dsimp only [r₁]; linarith
  have hr₁_lt : r₁ < R := by dsimp only [r₁]; linarith
  have hg₁ : InTateAlgebra r₁ g := hg r₁ hr₁_pos.le hr₁_lt
  have hbdd : IsBoundedAtRadius r₁ g := hg₁.isBoundedAtRadius hr₁_pos
  -- Step 1: Every z with ‖z‖ ≤ r₁ satisfies ∑' s, coeff s g * z^s = 0
  have heval_zero : ∀ z : ℂ_[p], ‖z‖ ≤ r₁ →
      (∑' s : ℕ, PowerSeries.coeff s g * z ^ s) = 0 := by
    intro z hz
    have hza : ‖z - α‖ ≤ r₁ := by
      calc
        ‖z - α‖ = ‖z + (-α)‖ := by rw [sub_eq_add_neg]
        _ ≤ max ‖z‖ ‖-α‖ := IsUltrametricDist.norm_add_le_max _ _
        _ = max ‖z‖ ‖α‖ := by rw [norm_neg]
        _ ≤ r₁ := max_le hz hα_lt.le
    have heq := taylorShift_eval hr₁_pos hα_lt.le hza hg₁
    rw [add_sub_cancel, htaylor] at heq
    rw [← heq]
    simp
  -- Step 2: Pick minimal s₀ with coeff s₀ g ≠ 0
  have hex : ∃ s : ℕ, PowerSeries.coeff s g ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hg_ne (PowerSeries.ext fun s => by rw [hall s, map_zero])
  classical
  let s₀ : ℕ := Nat.find hex
  have hs₀_ne : PowerSeries.coeff s₀ g ≠ 0 := Nat.find_spec hex
  have hs₀_min : ∀ s < s₀, PowerSeries.coeff s g = 0 := fun s hs =>
    not_not.mp (Nat.find_min hex hs)
  have hc_pos : 0 < ‖PowerSeries.coeff s₀ g‖ := norm_pos_iff.mpr hs₀_ne
  -- Step 3: Pick z = p^N small enough that the s₀-term strictly dominates the tail
  let C : ℝ := max 1 (gaussNorm r₁ g)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hcoeff_le : ∀ s : ℕ, ‖PowerSeries.coeff s g‖ * r₁ ^ s ≤ C :=
    fun s => le_trans (gauss_norm_cauchy hbdd s) (le_max_right _ _)
  let η : ℝ := min (r₁ / 2) ((‖PowerSeries.coeff s₀ g‖ * r₁ ^ (s₀ + 1)) / (2 * C))
  have hη_pos : 0 < η := lt_min (half_pos hr₁_pos) (by positivity)
  have hp_prime : p.Prime := Fact.out
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
  have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hη_pos hpinv_lt
  let z : ℂ_[p] := (p : ℂ_[p]) ^ N
  have hz_norm : ‖z‖ = ((p : ℝ)⁻¹) ^ N := by
    dsimp only [z]
    rw [norm_pow, padicComplex_norm_p]
  have hz_pos : 0 < ‖z‖ := by
    rw [hz_norm]
    positivity
  have hz_lt_η : ‖z‖ < η := hz_norm.symm ▸ hN
  have hz_lt_r₁ : ‖z‖ < r₁ := by
    have : η ≤ r₁ / 2 := min_le_left _ _
    linarith
  have hz_le_bound : ‖z‖ ≤ (‖PowerSeries.coeff s₀ g‖ * r₁ ^ (s₀ + 1)) / (2 * C) :=
    le_trans hz_lt_η.le (min_le_right _ _)
  -- Step 4: Summability and split at s₀ + 1
  have hsumm : Summable fun s : ℕ => PowerSeries.coeff s g * z ^ s := by
    rw [padic_summable_iff_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) hg₁
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_lt_r₁.le s) (norm_nonneg _)
  have hsplit := hsumm.sum_add_tsum_nat_add (s₀ + 1)
  have hhead : (∑ s ∈ Finset.range (s₀ + 1), PowerSeries.coeff s g * z ^ s) =
      PowerSeries.coeff s₀ g * z ^ s₀ := by
    rw [Finset.sum_eq_single s₀]
    · intro s hs hne
      have hs_lt : s < s₀ := by
        have := Finset.mem_range.mp hs
        omega
      rw [hs₀_min s hs_lt, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self s₀)) hnot
  let lead : ℂ_[p] := PowerSeries.coeff s₀ g * z ^ s₀
  let tail : ℂ_[p] := ∑' k : ℕ, PowerSeries.coeff (k + (s₀ + 1)) g * z ^ (k + (s₀ + 1))
  have hlead_pos : 0 < ‖lead‖ := by
    dsimp only [lead]
    rw [norm_mul, norm_pow]
    positivity
  have htail_le : ‖tail‖ ≤ (1 / 2) * ‖lead‖ := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun k => ?_
    let s : ℕ := k + (s₀ + 1)
    have hs_ge : s₀ + 1 ≤ s := by omega
    have hr₁s_pos : 0 < r₁ ^ s := pow_pos hr₁_pos s
    have hdiv_le : (‖z‖ / r₁) ^ s ≤ (‖z‖ / r₁) ^ (s₀ + 1) :=
      pow_le_pow_of_le_one (div_nonneg (norm_nonneg z) hr₁_pos.le)
        ((div_le_one hr₁_pos).mpr hz_lt_r₁.le) hs_ge
    rw [norm_mul, norm_pow]
    have hsplit_eq : ‖PowerSeries.coeff s g‖ * ‖z‖ ^ s =
        (‖PowerSeries.coeff s g‖ * r₁ ^ s) * (‖z‖ / r₁) ^ s := by
      have hdp : (‖z‖ / r₁) ^ s = ‖z‖ ^ s / r₁ ^ s := div_pow ‖z‖ r₁ s
      rw [hdp]
      calc
        ‖PowerSeries.coeff s g‖ * ‖z‖ ^ s
            = ‖PowerSeries.coeff s g‖ * (r₁ ^ s * (‖z‖ ^ s / r₁ ^ s)) := by
              rw [mul_div_cancel₀ _ hr₁s_pos.ne']
        _ = (‖PowerSeries.coeff s g‖ * r₁ ^ s) * (‖z‖ ^ s / r₁ ^ s) := by ring
    have hcoeff_simp : (C / r₁ ^ (s₀ + 1)) *
        ((‖PowerSeries.coeff s₀ g‖ * r₁ ^ (s₀ + 1)) / (2 * C)) * ‖z‖ ^ s₀ =
        (1 / 2) * (‖PowerSeries.coeff s₀ g‖ * ‖z‖ ^ s₀) := by
      have hr₁_pow_ne : r₁ ^ (s₀ + 1) ≠ 0 := (pow_pos hr₁_pos _).ne'
      have hC_ne : C ≠ 0 := hC_pos.ne'
      have hcancel : (C / r₁ ^ (s₀ + 1)) * ((‖PowerSeries.coeff s₀ g‖ * r₁ ^ (s₀ + 1)) / (2 * C)) =
          (1 / 2) * ‖PowerSeries.coeff s₀ g‖ := by
        calc
          (C / r₁ ^ (s₀ + 1)) * ((‖PowerSeries.coeff s₀ g‖ * r₁ ^ (s₀ + 1)) / (2 * C))
              = (C * (‖PowerSeries.coeff s₀ g‖ * r₁ ^ (s₀ + 1))) / (r₁ ^ (s₀ + 1) * (2 * C)) :=
                div_mul_div_comm _ _ _ _
          _ = ((1 / 2) * ‖PowerSeries.coeff s₀ g‖ * (r₁ ^ (s₀ + 1) * (2 * C))) /
                (r₁ ^ (s₀ + 1) * (2 * C)) := by ring
          _ = (1 / 2) * ‖PowerSeries.coeff s₀ g‖ :=
                mul_div_cancel_right₀ _ (mul_ne_zero hr₁_pow_ne (mul_ne_zero two_ne_zero hC_ne))
      rw [hcancel, mul_assoc]
    calc
      ‖PowerSeries.coeff s g‖ * ‖z‖ ^ s
          = (‖PowerSeries.coeff s g‖ * r₁ ^ s) * (‖z‖ / r₁) ^ s := hsplit_eq
      _ ≤ C * (‖z‖ / r₁) ^ (s₀ + 1) :=
            mul_le_mul (hcoeff_le s) hdiv_le (pow_nonneg (div_nonneg (norm_nonneg z) hr₁_pos.le) s)
              hC_pos.le
      _ = (C / r₁ ^ (s₀ + 1)) * ‖z‖ * ‖z‖ ^ s₀ := by
            rw [div_pow, pow_succ]
            ring
      _ ≤ (C / r₁ ^ (s₀ + 1)) * ((‖PowerSeries.coeff s₀ g‖ * r₁ ^ (s₀ + 1)) / (2 * C)) *
            ‖z‖ ^ s₀ := by
            have hfac_nn : 0 ≤ C / r₁ ^ (s₀ + 1) := by positivity
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hz_le_bound hfac_nn) (pow_nonneg (norm_nonneg z) s₀)
      _ = (1 / 2) * ‖lead‖ := by
            have hlead_norm : ‖lead‖ = ‖PowerSeries.coeff s₀ g‖ * ‖z‖ ^ s₀ := by
              change ‖PowerSeries.coeff s₀ g * z ^ s₀‖ = ‖PowerSeries.coeff s₀ g‖ * ‖z‖ ^ s₀
              rw [norm_mul, norm_pow]
            rw [hcoeff_simp, hlead_norm]
  have htail_lt : ‖tail‖ < ‖lead‖ := by linarith
  have hnorm_sum : ‖lead + tail‖ = ‖lead‖ := by
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt htail_lt),
      max_eq_left htail_lt.le]
  have htotal_zero : lead + tail = 0 := by
    have h0 := heval_zero z hz_lt_r₁.le
    rw [← hsplit, hhead] at h0
    exact h0
  rw [htotal_zero, norm_zero] at hnorm_sum
  linarith

end PadicIdentityTheorem

end DualPlaceMahler
