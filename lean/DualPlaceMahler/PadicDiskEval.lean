import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import DualPlaceMahler.RegularToMahler
import DualPlaceMahler.LiftingCore
import DualPlaceMahler.Applications

/-!
# Open-Disk Evaluation and Formal-Derivative Bridges at `ℂ_[p]` and `ℝ`

This module provides:
1. Open-disk convergence predicates `ConvergesOnPadicDisk` (ultrametric: `‖a_n‖ r^n → 0`)
   and `ConvergesOnRealDisk` (archimedean: `∑ |a_n| r^n < ∞`).
2. Evaluation maps `evalPadic` on `ℂ_[p]` and `evalReal` on `ℝ`, together with their
   ring-homomorphism and Mahler-substitution (`PowerSeries.expand`) identities on open disks.
   All `ℂ_[p]` proofs use purely ultrametric convergence (`NonarchimedeanAddGroup` /
   `NonarchimedeanRing`), never real-analysis absolute summability on `ℂ_[p]`.
3. Bridge `evalPadic_of_rat_eq_padic` from `ℚ_[p]` `HasSum` to `ℂ_[p]` `evalPadic`.
4. Persistence of open-disk convergence under formal differentiation `PowerSeries.derivative^[j]`
   at both `ℂ_[p]` and `ℝ`.
5. Formal Leibniz-factor identities (`formal_leibniz_factor_exists`, `formal_leibniz_factor_eval`,
   and evaluation corollaries at `ℂ_[p]` and `ℝ`) isolating `ν! * Dtilde(α) * f(α)` from
   `∂^ν ((X - α)^ν * Dtilde * f)`.
-/

namespace DualPlaceMahler

open scoped BigOperators Polynomial PowerSeries

/-!
## 1. Basic `PowerSeries.map` and `PowerSeries.derivative` Algebraic Lemmas
-/

section PowerSeriesAlgebra

lemma powerSeries_map_coe_poly {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (P : Polynomial R) :
    PowerSeries.map φ (P : PowerSeries R) = ((P.map φ : Polynomial S) : PowerSeries S) := by
  ext n
  simp [PowerSeries.coeff_map]

lemma powerSeries_map_derivative {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : PowerSeries R) :
    PowerSeries.map φ (PowerSeries.derivative f) =
      PowerSeries.derivative (PowerSeries.map φ f) := by
  ext n
  simp [PowerSeries.coeff_map, PowerSeries.coeff_derivative]

lemma powerSeries_map_iterate_derivative {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : PowerSeries R) (j : ℕ) :
    PowerSeries.map φ (PowerSeries.derivative^[j] f) =
      PowerSeries.derivative^[j] (PowerSeries.map φ f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      powerSeries_map_derivative, ih]

lemma powerSeries_iterate_derivative_coe_poly {R : Type*} [CommSemiring R]
    (P : Polynomial R) (j : ℕ) :
    PowerSeries.derivative^[j] (P : PowerSeries R) =
      ((Polynomial.derivative^[j] P : Polynomial R) : PowerSeries R) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, PowerSeries.derivative_coe]

lemma powerSeries_map_substPow {S : Type*} [CommRing S]
    (φ : ℚ →+* S) {q : ℕ} (hq : q ≠ 0) (f : PowerSeries ℚ) :
    PowerSeries.map φ (substPow q f) = PowerSeries.expand q hq (PowerSeries.map φ f) := by
  rw [substPow_eq_expand hq, PowerSeries.map_expand]

/-- General iterated Leibniz rule for `PowerSeries.derivative^[n] (f * g)`. -/
theorem iterate_derivative_mul {R : Type*} [CommSemiring R] (n : ℕ) (f g : PowerSeries R) :
    PowerSeries.derivative^[n] (f * g) =
      ∑ k ∈ Finset.range (n + 1),
        PowerSeries.C (Nat.choose n k : R) *
          (PowerSeries.derivative^[n - k] f) * (PowerSeries.derivative^[k] g) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hstep : ∀ k ∈ Finset.range (n + 1),
        PowerSeries.derivative
          (PowerSeries.C (Nat.choose n k : R) *
            (PowerSeries.derivative^[n - k] f) * (PowerSeries.derivative^[k] g)) =
          PowerSeries.C (Nat.choose n k : R) *
            (PowerSeries.derivative^[n + 1 - k] f) * (PowerSeries.derivative^[k] g) +
          PowerSeries.C (Nat.choose n k : R) *
            (PowerSeries.derivative^[n - k] f) * (PowerSeries.derivative^[k + 1] g) := by
      intro k hk
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : n + 1 - k = n - k + 1 := by omega
      rw [mul_assoc, PowerSeries.derivative.leibniz, PowerSeries.derivative_C, smul_eq_mul,
        smul_eq_mul, mul_zero, add_zero, PowerSeries.derivative.leibniz, smul_eq_mul, smul_eq_mul,
        ← Function.iterate_succ_apply' PowerSeries.derivative (n - k) f,
        ← Function.iterate_succ_apply' PowerSeries.derivative k g,
        Nat.succ_eq_add_one, Nat.succ_eq_add_one, ← hsub]
      ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    let term₁ : ℕ → PowerSeries R := fun k =>
      PowerSeries.C (Nat.choose n k : R) *
        (PowerSeries.derivative^[n + 1 - k] f) * (PowerSeries.derivative^[k] g)
    let term₂ : ℕ → PowerSeries R := fun k =>
      PowerSeries.C (Nat.choose n k : R) *
        (PowerSeries.derivative^[n - k] f) * (PowerSeries.derivative^[k + 1] g)
    change (∑ k ∈ Finset.range (n + 1), term₁ k) + (∑ k ∈ Finset.range (n + 1), term₂ k) = _
    rw [Finset.sum_range_succ' term₁ n, Finset.sum_range_succ term₂ n]
    have hmid :
        (∑ k ∈ Finset.range n, term₁ (k + 1)) + (∑ k ∈ Finset.range n, term₂ k) =
          ∑ k ∈ Finset.range n,
            PowerSeries.C (Nat.choose (n + 1) (k + 1) : R) *
              (PowerSeries.derivative^[n + 1 - (k + 1)] f) * (PowerSeries.derivative^[k + 1] g) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [term₁, term₂]
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [hsub, Nat.choose_succ_succ, Nat.cast_add, map_add]
      ring
    -- Match with the RHS expanded via `sum_range_succ'` and `sum_range_succ`
    symm
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      Function.iterate_zero, id_eq, Nat.cast_one, map_one, one_mul]
    rw [← hmid]
    dsimp only [term₁, term₂]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self,
      Function.iterate_zero, id_eq, Nat.cast_one, map_one, one_mul]
    abel

end PowerSeriesAlgebra

/-!
## 2. Open-Disk Convergence and Evaluation on `ℂ_[p]`
-/

section PadicDisk

/-- Open-disk convergence on `D_p(0, R) ⊆ ℂ_[p]` via ultrametric vanishing of terms. -/
def ConvergesOnPadicDisk (p : ℕ) [Fact p.Prime] (R : ℝ) (g : PowerSeries ℂ_[p]) : Prop :=
  0 < R ∧ ∀ r : ℝ, 0 ≤ r → r < R →
    Filter.Tendsto (fun n : ℕ => ‖PowerSeries.coeff n g‖ * r ^ n) Filter.atTop (nhds 0)

/-- Evaluation of a power series over `ℂ_[p]` at a point `z : ℂ_[p]`. -/
noncomputable def evalPadic {p : ℕ} [Fact p.Prime] (g : PowerSeries ℂ_[p]) (z : ℂ_[p]) : ℂ_[p] :=
  ∑' n : ℕ, PowerSeries.coeff n g * z ^ n

/-- Ultrametric norm of a rational number inside `ℂ_[p]` agrees with `padicNorm p`. -/
lemma norm_algebraMap_rat_padicComplex (p : ℕ) [Fact p.Prime] (x : ℚ) :
    ‖algebraMap ℚ ℂ_[p] x‖ = (padicNorm p x : ℝ) := by
  have hcast : algebraMap ℚ ℂ_[p] x = ((x : ℚ_[p]) : ℂ_[p]) := by
    simp [PadicComplex.coe_eq]
  rw [hcast, PadicComplex.norm_extends' p (x : ℚ_[p]), Padic.eq_padicNorm]

/-- Purely ultrametric summability criterion in `ℂ_[p]`: `‖a n‖ → 0` implies `Summable a`. -/
lemma padic_summable_of_tendsto_norm_zero {p : ℕ} [Fact p.Prime] {a : ℕ → ℂ_[p]}
    (h : Filter.Tendsto (fun n : ℕ => ‖a n‖) Filter.atTop (nhds 0)) : Summable a := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero, Nat.cofinite_eq_atTop]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h

lemma summable_evalPadic {p : ℕ} [Fact p.Prime] {R : ℝ} {g : PowerSeries ℂ_[p]}
    (hg : ConvergesOnPadicDisk p R g) {z : ℂ_[p]} (hz : ‖z‖ < R) :
    Summable (fun n : ℕ => PowerSeries.coeff n g * z ^ n) := by
  apply padic_summable_of_tendsto_norm_zero
  simpa only [norm_mul, norm_pow] using hg.2 ‖z‖ (norm_nonneg z) hz

lemma hasSum_evalPadic {p : ℕ} [Fact p.Prime] {R : ℝ} {g : PowerSeries ℂ_[p]}
    (hg : ConvergesOnPadicDisk p R g) {z : ℂ_[p]} (hz : ‖z‖ < R) :
    HasSum (fun n : ℕ => PowerSeries.coeff n g * z ^ n) (evalPadic g z) :=
  (summable_evalPadic hg hz).hasSum

lemma convergesOnPadicDisk_mono {p : ℕ} [Fact p.Prime] {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hle : R₁ ≤ R₂)
    {g : PowerSeries ℂ_[p]} (hg : ConvergesOnPadicDisk p R₂ g) :
    ConvergesOnPadicDisk p R₁ g :=
  ⟨hR₁, fun r hr0 hr1 => hg.2 r hr0 (lt_of_lt_of_le hr1 hle)⟩

lemma convergesOnPadicDisk_zero {p : ℕ} [Fact p.Prime] {R : ℝ} (hR : 0 < R) :
    ConvergesOnPadicDisk p R 0 := by
  refine ⟨hR, fun r _ _ => ?_⟩
  simp

lemma convergesOnPadicDisk_poly {p : ℕ} [Fact p.Prime] {R : ℝ} (hR : 0 < R)
    (P : Polynomial ℂ_[p]) :
    ConvergesOnPadicDisk p R (P : PowerSeries ℂ_[p]) := by
  refine ⟨hR, fun r _ _ => ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop P.natDegree] with n hn
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt hn]

lemma convergesOnPadicDisk_add {p : ℕ} [Fact p.Prime] {R : ℝ} {f g : PowerSeries ℂ_[p]}
    (hf : ConvergesOnPadicDisk p R f) (hg : ConvergesOnPadicDisk p R g) :
    ConvergesOnPadicDisk p R (f + g) := by
  refine ⟨hf.1, fun r hr0 hrR => ?_⟩
  have hsum : Filter.Tendsto
      (fun n : ℕ => ‖PowerSeries.coeff n f‖ * r ^ n + ‖PowerSeries.coeff n g‖ * r ^ n)
      Filter.atTop (nhds 0) := by
    simpa using (hf.2 r hr0 hrR).add (hg.2 r hr0 hrR)
  refine squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n)) ?_ hsum
  intro n
  rw [map_add]
  have hna : ‖PowerSeries.coeff n f + PowerSeries.coeff n g‖ ≤
      ‖PowerSeries.coeff n f‖ + ‖PowerSeries.coeff n g‖ := norm_add_le _ _
  calc
    ‖PowerSeries.coeff n f + PowerSeries.coeff n g‖ * r ^ n
        ≤ (‖PowerSeries.coeff n f‖ + ‖PowerSeries.coeff n g‖) * r ^ n :=
          mul_le_mul_of_nonneg_right hna (pow_nonneg hr0 n)
    _ = ‖PowerSeries.coeff n f‖ * r ^ n + ‖PowerSeries.coeff n g‖ * r ^ n := add_mul _ _ _

lemma convergesOnPadicDisk_neg {p : ℕ} [Fact p.Prime] {R : ℝ} {f : PowerSeries ℂ_[p]}
    (hf : ConvergesOnPadicDisk p R f) :
    ConvergesOnPadicDisk p R (-f) := by
  refine ⟨hf.1, fun r hr0 hrR => ?_⟩
  simpa only [map_neg, norm_neg] using hf.2 r hr0 hrR

lemma convergesOnPadicDisk_sub {p : ℕ} [Fact p.Prime] {R : ℝ} {f g : PowerSeries ℂ_[p]}
    (hf : ConvergesOnPadicDisk p R f) (hg : ConvergesOnPadicDisk p R g) :
    ConvergesOnPadicDisk p R (f - g) := by
  rw [sub_eq_add_neg]
  exact convergesOnPadicDisk_add hf (convergesOnPadicDisk_neg hg)

lemma convergesOnPadicDisk_sum {p : ℕ} [Fact p.Prime] {ι : Type*} {R : ℝ} (hR : 0 < R)
    (s : Finset ι) (f : ι → PowerSeries ℂ_[p])
    (hf : ∀ i ∈ s, ConvergesOnPadicDisk p R (f i)) :
    ConvergesOnPadicDisk p R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convergesOnPadicDisk_zero (p := p) hR
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact convergesOnPadicDisk_add
      (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma bdd_of_tendsto_zero_nonneg {u : ℕ → ℝ} (hu_nn : ∀ n, 0 ≤ u n)
    (hu : Filter.Tendsto u Filter.atTop (nhds 0)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℕ, u n ≤ M := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu 1 zero_lt_one
  let M : ℝ := max 1 (Finset.sum (Finset.range N) u)
  refine ⟨M, le_max_left _ _, fun n => ?_⟩
  by_cases hn : n < N
  · refine le_trans ?_ (le_max_right 1 _)
    exact Finset.single_le_sum (fun k _ => hu_nn k) (Finset.mem_range.mpr hn)
  · have hlt : u n < 1 := by
      have hdist := hN n (Nat.le_of_not_lt hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn n)] at hdist
      exact hdist
    exact le_trans hlt.le (le_max_left 1 _)

/-- Cauchy-product persistence of ultrametric open-disk convergence on `ℂ_[p]`. -/
lemma convergesOnPadicDisk_mul {p : ℕ} [Fact p.Prime] {R : ℝ} {f g : PowerSeries ℂ_[p]}
    (hf : ConvergesOnPadicDisk p R f) (hg : ConvergesOnPadicDisk p R g) :
    ConvergesOnPadicDisk p R (f * g) := by
  refine ⟨hf.1, fun r hr0 hrR => ?_⟩
  let u : ℕ → ℝ := fun n => ‖PowerSeries.coeff n f‖ * r ^ n
  let v : ℕ → ℝ := fun n => ‖PowerSeries.coeff n g‖ * r ^ n
  have hu_nn : ∀ n, 0 ≤ u n := fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n)
  have hv_nn : ∀ n, 0 ≤ v n := fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n)
  have hu : Filter.Tendsto u Filter.atTop (nhds 0) := hf.2 r hr0 hrR
  have hv : Filter.Tendsto v Filter.atTop (nhds 0) := hg.2 r hr0 hrR
  obtain ⟨Mf, hMf1, hMf⟩ := bdd_of_tendsto_zero_nonneg hu_nn hu
  obtain ⟨Mg, hMg1, hMg⟩ := bdd_of_tendsto_zero_nonneg hv_nn hv
  let M : ℝ := max Mf Mg
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_trans hMf1 (le_max_left _ _))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / (2 * M) := div_pos hε (by linarith)
  obtain ⟨Nf, hNf⟩ := Metric.tendsto_atTop.mp hu (ε / (2 * M)) hδ
  obtain ⟨Ng, hNg⟩ := Metric.tendsto_atTop.mp hv (ε / (2 * M)) hδ
  let N : ℕ := max Nf Ng
  refine ⟨2 * N, fun n hn => ?_⟩
  have hnn : 0 ≤ ‖PowerSeries.coeff n (f * g)‖ * r ^ n :=
    mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  -- Bound `‖coeff n (f * g)‖ * r^n ≤ ε / 2 < ε` by the ultrametric triangle inequality.
  have hbound : ‖PowerSeries.coeff n (f * g)‖ * r ^ n ≤ ε / 2 := by
    rw [PowerSeries.coeff_mul]
    have hmul_sum :
        ‖∑ ab ∈ Finset.antidiagonal n, PowerSeries.coeff ab.1 f * PowerSeries.coeff ab.2 g‖ * r ^ n
          ≤ ε / 2 := by
      have hterm : ∀ ab ∈ Finset.antidiagonal n,
          ‖PowerSeries.coeff ab.1 f * PowerSeries.coeff ab.2 g‖ * r ^ n ≤ ε / 2 := by
        intro ab hab
        have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
        have hr_split : r ^ n = r ^ ab.1 * r ^ ab.2 := by rw [← pow_add, hsum]
        have hprod :
            ‖PowerSeries.coeff ab.1 f * PowerSeries.coeff ab.2 g‖ * r ^ n = u ab.1 * v ab.2 := by
          rw [norm_mul, hr_split]
          dsimp only [u, v]
          ring
        rw [hprod]
        by_cases h1 : N ≤ ab.1
        · have hu1 : u ab.1 < ε / (2 * M) := by
            have := hNf ab.1 (le_trans (le_max_left Nf Ng) h1)
            rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hu_nn ab.1)] at this
          have hv2 : v ab.2 ≤ M := le_trans (hMg ab.2) (le_max_right _ _)
          calc
            u ab.1 * v ab.2 ≤ (ε / (2 * M)) * M :=
              mul_le_mul hu1.le hv2 (hv_nn ab.2) hδ.le
            _ = ε / 2 := by field_simp [ne_of_gt hM_pos]
        · have h2 : N ≤ ab.2 := by omega
          have hv2 : v ab.2 < ε / (2 * M) := by
            have := hNg ab.2 (le_trans (le_max_right Nf Ng) h2)
            rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hv_nn ab.2)] at this
          have hu1 : u ab.1 ≤ M := le_trans (hMf ab.1) (le_max_left _ _)
          calc
            u ab.1 * v ab.2 ≤ M * (ε / (2 * M)) :=
              mul_le_mul hu1 hv2.le (hv_nn ab.2) hM_pos.le
            _ = ε / 2 := by field_simp [ne_of_gt hM_pos]
      by_cases hr_zero : r = 0
      · subst hr_zero
        cases n with
        | zero =>
          have h0 : (0, 0) ∈ Finset.antidiagonal 0 := by simp
          simpa using hterm (0, 0) h0
        | succ m =>
          simp only [zero_pow (Nat.succ_ne_zero m), mul_zero]
          linarith
      · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
        have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
        have hsum_le :
            ‖∑ ab ∈ Finset.antidiagonal n, PowerSeries.coeff ab.1 f * PowerSeries.coeff ab.2 g‖ ≤
              (ε / 2) / r ^ n := by
          refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
            (div_nonneg (by linarith) hrn_pos.le) ?_
          intro ab hab
          exact (le_div_iff₀ hrn_pos).mpr (hterm ab hab)
        exact (le_div_iff₀ hrn_pos).mp hsum_le
    exact hmul_sum
  linarith

/-- Mahler substitution `expand q` preserves ultrametric open-disk convergence on `D_p(0, min R 1)`. -/
lemma convergesOnPadicDisk_expand {p : ℕ} [Fact p.Prime] {R : ℝ} {q : ℕ} (hq : q ≠ 0)
    {g : PowerSeries ℂ_[p]} (hg : ConvergesOnPadicDisk p R g) :
    ConvergesOnPadicDisk p (min R 1) (PowerSeries.expand q hq g) := by
  refine ⟨lt_min hg.1 zero_lt_one, fun r hr0 hrmin => ?_⟩
  have hrR : r < R := lt_of_lt_of_le hrmin (min_le_left R 1)
  have hr1 : r < 1 := lt_of_lt_of_le hrmin (min_le_right R 1)
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
  have hrq_nn : 0 ≤ r ^ q := pow_nonneg hr0 q
  have hrq_le : r ^ q ≤ r := by
    calc
      r ^ q ≤ r ^ 1 := pow_le_pow_of_le_one hr0 hr1.le hq1
      _ = r := pow_one r
  have hrq_R : r ^ q < R := lt_of_le_of_lt hrq_le hrR
  have htend_g : Filter.Tendsto (fun m : ℕ => ‖PowerSeries.coeff m g‖ * (r ^ q) ^ m)
      Filter.atTop (nhds 0) := hg.2 (r ^ q) hrq_nn hrq_R
  rw [Metric.tendsto_atTop] at htend_g ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := htend_g ε hε
  refine ⟨q * N, fun n hn => ?_⟩
  have hnn : 0 ≤ ‖PowerSeries.coeff n (PowerSeries.expand q hq g)‖ * r ^ n :=
    mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  rw [PowerSeries.coeff_expand]
  split_ifs with hdvd
  · obtain ⟨m, rfl⟩ := hdvd
    have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
    have hm_ge : N ≤ m := Nat.le_of_mul_le_mul_left hn hq_pos
    rw [Nat.mul_div_cancel_left m hq_pos, pow_mul]
    have hdist := hN m hm_ge
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hrq_nn m))]
      at hdist
  · simp [hε]

/-- Convergence bridge from `ℚ`-series with `padicNorm p` condition to `ConvergesOnPadicDisk`. -/
lemma convergesOnPadicDisk_of_rat {p : ℕ} [Fact p.Prime] {R : ℝ} (hR : 0 < R)
    (g : PowerSeries ℚ)
    (hg : ∀ r : ℝ, 0 ≤ r → r < R →
      Filter.Tendsto (fun n : ℕ => (padicNorm p (PowerSeries.coeff n g) : ℝ) * r ^ n)
        Filter.atTop (nhds 0)) :
    ConvergesOnPadicDisk p R (g.map (algebraMap ℚ ℂ_[p])) := by
  refine ⟨hR, fun r hr0 hrR => ?_⟩
  simpa only [PowerSeries.coeff_map, norm_algebraMap_rat_padicComplex] using hg r hr0 hrR

@[simp]
lemma evalPadic_zero {p : ℕ} [Fact p.Prime] (z : ℂ_[p]) :
    evalPadic (0 : PowerSeries ℂ_[p]) z = 0 := by
  simp [evalPadic]

lemma evalPadic_C {p : ℕ} [Fact p.Prime] (a z : ℂ_[p]) :
    evalPadic (PowerSeries.C a) z = a := by
  unfold evalPadic
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [PowerSeries.coeff_C, hn]

lemma evalPadic_X {p : ℕ} [Fact p.Prime] (z : ℂ_[p]) :
    evalPadic (PowerSeries.X : PowerSeries ℂ_[p]) z = z := by
  unfold evalPadic
  rw [tsum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro n hn
    simp [PowerSeries.coeff_X, hn]

lemma evalPadic_neg {p : ℕ} [Fact p.Prime] (g : PowerSeries ℂ_[p]) (z : ℂ_[p]) :
    evalPadic (-g) z = -evalPadic g z := by
  unfold evalPadic
  simp only [map_neg, neg_mul, tsum_neg]

lemma evalPadic_add {p : ℕ} [Fact p.Prime] {R : ℝ} {f g : PowerSeries ℂ_[p]}
    (hf : ConvergesOnPadicDisk p R f) (hg : ConvergesOnPadicDisk p R g)
    {z : ℂ_[p]} (hz : ‖z‖ < R) :
    evalPadic (f + g) z = evalPadic f z + evalPadic g z := by
  unfold evalPadic
  simp only [map_add, add_mul]
  exact (summable_evalPadic hf hz).tsum_add (summable_evalPadic hg hz)

lemma evalPadic_sub {p : ℕ} [Fact p.Prime] {R : ℝ} {f g : PowerSeries ℂ_[p]}
    (hf : ConvergesOnPadicDisk p R f) (hg : ConvergesOnPadicDisk p R g)
    {z : ℂ_[p]} (hz : ‖z‖ < R) :
    evalPadic (f - g) z = evalPadic f z - evalPadic g z := by
  rw [sub_eq_add_neg, evalPadic_add hf (convergesOnPadicDisk_neg hg) hz, evalPadic_neg,
    sub_eq_add_neg]

lemma evalPadic_sum {p : ℕ} [Fact p.Prime] {ι : Type*} {R : ℝ} (hR : 0 < R)
    (s : Finset ι) (f : ι → PowerSeries ℂ_[p])
    (hf : ∀ i ∈ s, ConvergesOnPadicDisk p R (f i)) {z : ℂ_[p]} (hz : ‖z‖ < R) :
    evalPadic (∑ i ∈ s, f i) z = ∑ i ∈ s, evalPadic (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalPadic_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      evalPadic_add (hf a (Finset.mem_insert_self a s))
        (convergesOnPadicDisk_sum hR s f fun i hi => hf i (Finset.mem_insert_of_mem hi)) hz,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Multiplicativity of `evalPadic` on open disks via purely nonarchimedean Cauchy product. -/
lemma evalPadic_mul {p : ℕ} [Fact p.Prime] {R : ℝ} {f g : PowerSeries ℂ_[p]}
    (hf : ConvergesOnPadicDisk p R f) (hg : ConvergesOnPadicDisk p R g)
    {z : ℂ_[p]} (hz : ‖z‖ < R) :
    evalPadic (f * g) z = evalPadic f z * evalPadic g z := by
  have : NonarchimedeanRing ℂ_[p] := ⟨NonarchimedeanAddGroup.is_nonarchimedean⟩
  let u : ℕ → ℂ_[p] := fun n => PowerSeries.coeff n f * z ^ n
  let v : ℕ → ℂ_[p] := fun n => PowerSeries.coeff n g * z ^ n
  have hu : Summable u := summable_evalPadic hf hz
  have hv : Summable v := summable_evalPadic hg hz
  have huv : Summable (fun x : ℕ × ℕ => u x.1 * v x.2) := hu.mul_of_nonarchimedean hv
  have hcp := hu.tsum_mul_tsum_eq_tsum_sum_antidiagonal hv huv
  change (∑' n : ℕ, PowerSeries.coeff n (f * g) * z ^ n) = (∑' n : ℕ, u n) * (∑' n : ℕ, v n)
  rw [hcp]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ab hab => ?_
  have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
  dsimp only [u, v]
  rw [← hsum, pow_add]
  ring

/-- Polynomial evaluation agrees identically with `evalPadic` at every point `z : ℂ_[p]`. -/
lemma evalPadic_poly {p : ℕ} [Fact p.Prime] (P : Polynomial ℂ_[p]) (z : ℂ_[p]) :
    evalPadic (P : PowerSeries ℂ_[p]) z = P.eval z := by
  unfold evalPadic
  rw [tsum_eq_sum (s := P.support)]
  · rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.coeff_coe]
  · intro n hn
    rw [Polynomial.coeff_coe, Polynomial.notMem_support_iff.mp hn, zero_mul]

/-- Mahler substitution evaluation on `ℂ_[p]`:
`evalPadic (expand q hq g) z = evalPadic g (z ^ q)` for `‖z‖ < min R 1`. -/
lemma evalPadic_substPow {p : ℕ} [Fact p.Prime] {R : ℝ} {q : ℕ} (hq : q ≠ 0)
    {g : PowerSeries ℂ_[p]} (hg : ConvergesOnPadicDisk p R g)
    {z : ℂ_[p]} (hz : ‖z‖ < min R 1) :
    evalPadic (PowerSeries.expand q hq g) z = evalPadic g (z ^ q) := by
  have hzR : ‖z‖ < R := lt_of_lt_of_le hz (min_le_left R 1)
  have hz1 : ‖z‖ < 1 := lt_of_lt_of_le hz (min_le_right R 1)
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
  have hzqR : ‖z ^ q‖ < R := by
    rw [norm_pow]
    calc
      ‖z‖ ^ q ≤ ‖z‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg z) hz1.le hq1
      _ = ‖z‖ := pow_one _
      _ < R := hzR
  have hsum_g : HasSum (fun m : ℕ => PowerSeries.coeff m g * (z ^ q) ^ m) (evalPadic g (z ^ q)) :=
    hasSum_evalPadic hg hzqR
  have hinj : Function.Injective (fun m : ℕ => q * m) := fun a b h =>
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) h
  have hsupp : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ => q * m) →
      PowerSeries.coeff n (PowerSeries.expand q hq g) * z ^ n = 0 := by
    intro n hn
    have hndvd : ¬ q ∣ n := by
      rintro ⟨m, rfl⟩
      exact hn ⟨m, rfl⟩
    rw [PowerSeries.coeff_expand, ite_eq_right hndvd, zero_mul]
  have hcomp :
      HasSum (fun n : ℕ => PowerSeries.coeff n (PowerSeries.expand q hq g) * z ^ n)
        (evalPadic g (z ^ q)) := by
    rw [← Function.Injective.hasSum_iff hinj hsupp]
    refine hsum_g.congr_fun fun m => ?_
    dsimp only [Function.comp_apply]
    rw [PowerSeries.coeff_expand_mul, pow_mul]
  exact hcomp.tsum_eq

/-- Bridge from `ℚ_[p]` `HasSum` to `ℂ_[p]` `evalPadic`. -/
lemma evalPadic_of_rat_eq_padic {p : ℕ} [Fact p.Prime] (g : PowerSeries ℚ) (α val : ℚ)
    (h : HasSum (fun n : ℕ => ((PowerSeries.coeff n g : ℚ) : ℚ_[p]) * ((α : ℚ) : ℚ_[p]) ^ n)
      ((val : ℚ) : ℚ_[p])) :
    evalPadic (g.map (algebraMap ℚ ℂ_[p])) (algebraMap ℚ ℂ_[p] α) = algebraMap ℚ ℂ_[p] val := by
  let φ : ℚ_[p] →+* ℂ_[p] := algebraMap ℚ_[p] ℂ_[p]
  have hcont : Continuous φ := by
    refine Isometry.continuous ?_
    rw [isometry_iff_dist_eq]
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact PadicComplex.norm_extends' p (x - y)
  have hmap : HasSum (fun n : ℕ => φ (((PowerSeries.coeff n g : ℚ) : ℚ_[p]) * ((α : ℚ) : ℚ_[p]) ^ n))
      (φ ((val : ℚ) : ℚ_[p])) :=
    h.map φ.toAddMonoidHom hcont
  have hcongr :
      HasSum (fun n : ℕ => PowerSeries.coeff n (g.map (algebraMap ℚ ℂ_[p])) *
          (algebraMap ℚ ℂ_[p] α) ^ n)
        (algebraMap ℚ ℂ_[p] val) := by
    have hval_eq : φ ((val : ℚ) : ℚ_[p]) = algebraMap ℚ ℂ_[p] val := by
      simp [φ]
    rw [hval_eq] at hmap
    refine hmap.congr_fun fun n => ?_
    simp [φ, PowerSeries.coeff_map]
  exact hcongr.tsum_eq

end PadicDisk

/-!
## 3. Open-Disk Convergence and Evaluation on `ℝ`
-/

section RealDisk

/-- Open-disk absolute convergence on `D_∞(0, R) ⊆ ℝ`. -/
def ConvergesOnRealDisk (R : ℝ) (g : PowerSeries ℝ) : Prop :=
  0 < R ∧ ∀ r : ℝ, 0 ≤ r → r < R →
    Summable (fun n : ℕ => |PowerSeries.coeff n g| * r ^ n)

/-- Evaluation of a power series over `ℝ` at a point `z : ℝ`. -/
noncomputable def evalReal (g : PowerSeries ℝ) (z : ℝ) : ℝ :=
  ∑' n : ℕ, PowerSeries.coeff n g * z ^ n

lemma summable_norm_evalReal {R : ℝ} {g : PowerSeries ℝ} (hg : ConvergesOnRealDisk R g)
    {z : ℝ} (hz : |z| < R) :
    Summable (fun n : ℕ => ‖PowerSeries.coeff n g * z ^ n‖) := by
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow] using hg.2 |z| (abs_nonneg z) hz

lemma summable_evalReal {R : ℝ} {g : PowerSeries ℝ} (hg : ConvergesOnRealDisk R g)
    {z : ℝ} (hz : |z| < R) :
    Summable (fun n : ℕ => PowerSeries.coeff n g * z ^ n) :=
  (summable_norm_evalReal hg hz).of_norm

lemma hasSum_evalReal {R : ℝ} {g : PowerSeries ℝ} (hg : ConvergesOnRealDisk R g)
    {z : ℝ} (hz : |z| < R) :
    HasSum (fun n : ℕ => PowerSeries.coeff n g * z ^ n) (evalReal g z) :=
  (summable_evalReal hg hz).hasSum

lemma convergesOnRealDisk_mono {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hle : R₁ ≤ R₂)
    {g : PowerSeries ℝ} (hg : ConvergesOnRealDisk R₂ g) :
    ConvergesOnRealDisk R₁ g :=
  ⟨hR₁, fun r hr0 hr1 => hg.2 r hr0 (lt_of_lt_of_le hr1 hle)⟩

lemma convergesOnRealDisk_zero {R : ℝ} (hR : 0 < R) :
    ConvergesOnRealDisk R 0 := by
  refine ⟨hR, fun _ _ _ => ?_⟩
  simp

lemma convergesOnRealDisk_poly {R : ℝ} (hR : 0 < R) (P : Polynomial ℝ) :
    ConvergesOnRealDisk R (P : PowerSeries ℝ) := by
  refine ⟨hR, fun r _ _ => ?_⟩
  refine summable_of_ne_finset_zero (s := P.support) ?_
  intro n hn
  rw [Polynomial.coeff_coe, Polynomial.notMem_support_iff.mp hn, abs_zero, zero_mul]

lemma convergesOnRealDisk_add {R : ℝ} {f g : PowerSeries ℝ}
    (hf : ConvergesOnRealDisk R f) (hg : ConvergesOnRealDisk R g) :
    ConvergesOnRealDisk R (f + g) := by
  refine ⟨hf.1, fun r hr0 hrR => ?_⟩
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hr0 n))
    (fun n => ?_)
    ((hf.2 r hr0 hrR).add (hg.2 r hr0 hrR))
  rw [map_add]
  calc
    |PowerSeries.coeff n f + PowerSeries.coeff n g| * r ^ n
        ≤ (|PowerSeries.coeff n f| + |PowerSeries.coeff n g|) * r ^ n :=
          mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hr0 n)
    _ = |PowerSeries.coeff n f| * r ^ n + |PowerSeries.coeff n g| * r ^ n := add_mul _ _ _

lemma convergesOnRealDisk_neg {R : ℝ} {f : PowerSeries ℝ}
    (hf : ConvergesOnRealDisk R f) :
    ConvergesOnRealDisk R (-f) := by
  refine ⟨hf.1, fun r hr0 hrR => ?_⟩
  simpa only [map_neg, abs_neg] using hf.2 r hr0 hrR

lemma convergesOnRealDisk_sub {R : ℝ} {f g : PowerSeries ℝ}
    (hf : ConvergesOnRealDisk R f) (hg : ConvergesOnRealDisk R g) :
    ConvergesOnRealDisk R (f - g) := by
  rw [sub_eq_add_neg]
  exact convergesOnRealDisk_add hf (convergesOnRealDisk_neg hg)

lemma convergesOnRealDisk_sum {ι : Type*} {R : ℝ} (hR : 0 < R)
    (s : Finset ι) (f : ι → PowerSeries ℝ)
    (hf : ∀ i ∈ s, ConvergesOnRealDisk R (f i)) :
    ConvergesOnRealDisk R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using convergesOnRealDisk_zero hR
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact convergesOnRealDisk_add
      (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma convergesOnRealDisk_mul {R : ℝ} {f g : PowerSeries ℝ}
    (hf : ConvergesOnRealDisk R f) (hg : ConvergesOnRealDisk R g) :
    ConvergesOnRealDisk R (f * g) := by
  refine ⟨hf.1, fun r hr0 hrR => ?_⟩
  let u : ℕ → ℝ := fun n => |PowerSeries.coeff n f| * r ^ n
  let v : ℕ → ℝ := fun n => |PowerSeries.coeff n g| * r ^ n
  have hu : Summable u := hf.2 r hr0 hrR
  have hv : Summable v := hg.2 r hr0 hrR
  have huv : Summable (fun x : ℕ × ℕ => u x.1 * v x.2) :=
    hu.mul_of_nonneg hv
      (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hr0 n))
      (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hr0 n))
  have hanti : Summable (fun n : ℕ => ∑ ab ∈ Finset.antidiagonal n, u ab.1 * v ab.2) :=
    summable_sum_mul_antidiagonal_of_summable_mul huv
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hr0 n)) ?_ hanti
  intro n
  rw [PowerSeries.coeff_mul]
  calc
    |∑ ab ∈ Finset.antidiagonal n, PowerSeries.coeff ab.1 f * PowerSeries.coeff ab.2 g| * r ^ n
        ≤ (∑ ab ∈ Finset.antidiagonal n, |PowerSeries.coeff ab.1 f * PowerSeries.coeff ab.2 g|) *
            r ^ n :=
          mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hr0 n)
    _ = ∑ ab ∈ Finset.antidiagonal n, |PowerSeries.coeff ab.1 f * PowerSeries.coeff ab.2 g| *
          r ^ n := Finset.sum_mul _ _ _
    _ = ∑ ab ∈ Finset.antidiagonal n, u ab.1 * v ab.2 := by
          refine Finset.sum_congr rfl fun ab hab => ?_
          have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
          rw [abs_mul, ← hsum, pow_add]
          dsimp only [u, v]
          ring

lemma convergesOnRealDisk_expand {R : ℝ} {q : ℕ} (hq : q ≠ 0)
    {g : PowerSeries ℝ} (hg : ConvergesOnRealDisk R g) :
    ConvergesOnRealDisk (min R 1) (PowerSeries.expand q hq g) := by
  refine ⟨lt_min hg.1 zero_lt_one, fun r hr0 hrmin => ?_⟩
  have hrR : r < R := lt_of_lt_of_le hrmin (min_le_left R 1)
  have hr1 : r < 1 := lt_of_lt_of_le hrmin (min_le_right R 1)
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
  have hrq_nn : 0 ≤ r ^ q := pow_nonneg hr0 q
  have hrq_le : r ^ q ≤ r := by
    calc
      r ^ q ≤ r ^ 1 := pow_le_pow_of_le_one hr0 hr1.le hq1
      _ = r := pow_one r
  have hrq_R : r ^ q < R := lt_of_le_of_lt hrq_le hrR
  have hsum_g : Summable (fun m : ℕ => |PowerSeries.coeff m g| * (r ^ q) ^ m) :=
    hg.2 (r ^ q) hrq_nn hrq_R
  have hinj : Function.Injective (fun m : ℕ => q * m) := fun a b h =>
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) h
  have hsupp : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ => q * m) →
      |PowerSeries.coeff n (PowerSeries.expand q hq g)| * r ^ n = 0 := by
    intro n hn
    have hndvd : ¬ q ∣ n := by
      rintro ⟨m, rfl⟩
      exact hn ⟨m, rfl⟩
    rw [PowerSeries.coeff_expand, ite_eq_right hndvd, abs_zero, zero_mul]
  rw [← Function.Injective.summable_iff hinj hsupp]
  refine hsum_g.congr fun m => ?_
  dsimp only [Function.comp_apply]
  rw [PowerSeries.coeff_expand_mul, pow_mul]

lemma convergesOnRealDisk_of_rat {R : ℝ} (hR : 0 < R) (g : PowerSeries ℚ)
    (hg : ∀ r : ℝ, 0 ≤ r → r < R →
      Summable (fun n : ℕ => |((PowerSeries.coeff n g : ℚ) : ℝ)| * r ^ n)) :
    ConvergesOnRealDisk R (g.map (algebraMap ℚ ℝ)) := by
  refine ⟨hR, fun r hr0 hrR => ?_⟩
  simpa only [PowerSeries.coeff_map, eq_ratCast] using hg r hr0 hrR

@[simp]
lemma evalReal_zero (z : ℝ) : evalReal (0 : PowerSeries ℝ) z = 0 := by
  simp [evalReal]

lemma evalReal_C (a z : ℝ) : evalReal (PowerSeries.C a) z = a := by
  unfold evalReal
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [PowerSeries.coeff_C, hn]

lemma evalReal_X (z : ℝ) : evalReal (PowerSeries.X : PowerSeries ℝ) z = z := by
  unfold evalReal
  rw [tsum_eq_single 1]
  · simp [PowerSeries.coeff_X]
  · intro n hn
    simp [PowerSeries.coeff_X, hn]

lemma evalReal_neg (g : PowerSeries ℝ) (z : ℝ) : evalReal (-g) z = -evalReal g z := by
  unfold evalReal
  simp only [map_neg, neg_mul, tsum_neg]

lemma evalReal_add {R : ℝ} {f g : PowerSeries ℝ}
    (hf : ConvergesOnRealDisk R f) (hg : ConvergesOnRealDisk R g)
    {z : ℝ} (hz : |z| < R) :
    evalReal (f + g) z = evalReal f z + evalReal g z := by
  unfold evalReal
  simp only [map_add, add_mul]
  exact (summable_evalReal hf hz).tsum_add (summable_evalReal hg hz)

lemma evalReal_sub {R : ℝ} {f g : PowerSeries ℝ}
    (hf : ConvergesOnRealDisk R f) (hg : ConvergesOnRealDisk R g)
    {z : ℝ} (hz : |z| < R) :
    evalReal (f - g) z = evalReal f z - evalReal g z := by
  rw [sub_eq_add_neg, evalReal_add hf (convergesOnRealDisk_neg hg) hz, evalReal_neg,
    sub_eq_add_neg]

lemma evalReal_sum {ι : Type*} {R : ℝ} (hR : 0 < R)
    (s : Finset ι) (f : ι → PowerSeries ℝ)
    (hf : ∀ i ∈ s, ConvergesOnRealDisk R (f i)) {z : ℝ} (hz : |z| < R) :
    evalReal (∑ i ∈ s, f i) z = ∑ i ∈ s, evalReal (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalReal_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      evalReal_add (hf a (Finset.mem_insert_self a s))
        (convergesOnRealDisk_sum hR s f fun i hi => hf i (Finset.mem_insert_of_mem hi)) hz,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

lemma evalReal_mul {R : ℝ} {f g : PowerSeries ℝ}
    (hf : ConvergesOnRealDisk R f) (hg : ConvergesOnRealDisk R g)
    {z : ℝ} (hz : |z| < R) :
    evalReal (f * g) z = evalReal f z * evalReal g z := by
  let u : ℕ → ℝ := fun n => PowerSeries.coeff n f * z ^ n
  let v : ℕ → ℝ := fun n => PowerSeries.coeff n g * z ^ n
  have hu : Summable (fun n => ‖u n‖) := summable_norm_evalReal hf hz
  have hv : Summable (fun n => ‖v n‖) := summable_norm_evalReal hg hz
  have hcp := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hu hv
  change (∑' n : ℕ, PowerSeries.coeff n (f * g) * z ^ n) = (∑' n : ℕ, u n) * (∑' n : ℕ, v n)
  rw [hcp]
  refine tsum_congr fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ab hab => ?_
  have hsum : ab.1 + ab.2 = n := Finset.mem_antidiagonal.mp hab
  dsimp only [u, v]
  rw [← hsum, pow_add]
  ring

lemma evalReal_poly (P : Polynomial ℝ) (z : ℝ) :
    evalReal (P : PowerSeries ℝ) z = P.eval z := by
  unfold evalReal
  rw [tsum_eq_sum (s := P.support)]
  · rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.coeff_coe]
  · intro n hn
    rw [Polynomial.coeff_coe, Polynomial.notMem_support_iff.mp hn, zero_mul]

lemma evalReal_substPow {R : ℝ} {q : ℕ} (hq : q ≠ 0)
    {g : PowerSeries ℝ} (hg : ConvergesOnRealDisk R g)
    {z : ℝ} (hz : |z| < min R 1) :
    evalReal (PowerSeries.expand q hq g) z = evalReal g (z ^ q) := by
  have hzR : |z| < R := lt_of_lt_of_le hz (min_le_left R 1)
  have hz1 : |z| < 1 := lt_of_lt_of_le hz (min_le_right R 1)
  have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
  have hzqR : |z ^ q| < R := by
    rw [abs_pow]
    calc
      |z| ^ q ≤ |z| ^ 1 := pow_le_pow_of_le_one (abs_nonneg z) hz1.le hq1
      _ = |z| := pow_one _
      _ < R := hzR
  have hsum_g : HasSum (fun m : ℕ => PowerSeries.coeff m g * (z ^ q) ^ m) (evalReal g (z ^ q)) :=
    hasSum_evalReal hg hzqR
  have hinj : Function.Injective (fun m : ℕ => q * m) := fun a b h =>
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) h
  have hsupp : ∀ n : ℕ, n ∉ Set.range (fun m : ℕ => q * m) →
      PowerSeries.coeff n (PowerSeries.expand q hq g) * z ^ n = 0 := by
    intro n hn
    have hndvd : ¬ q ∣ n := by
      rintro ⟨m, rfl⟩
      exact hn ⟨m, rfl⟩
    rw [PowerSeries.coeff_expand, ite_eq_right hndvd, zero_mul]
  have hcomp :
      HasSum (fun n : ℕ => PowerSeries.coeff n (PowerSeries.expand q hq g) * z ^ n)
        (evalReal g (z ^ q)) := by
    rw [← Function.Injective.hasSum_iff hinj hsupp]
    refine hsum_g.congr_fun fun m => ?_
    dsimp only [Function.comp_apply]
    rw [PowerSeries.coeff_expand_mul, pow_mul]
  exact hcomp.tsum_eq

end RealDisk

/-!
## 4. Persistence of Open-Disk Convergence under Formal Differentiation
-/

section DerivConvergence

private lemma deriv1_convergesOnPadicDisk {p : ℕ} [Fact p.Prime] {R : ℝ}
    {g : PowerSeries ℂ_[p]} (hg : ConvergesOnPadicDisk p R g) :
    ConvergesOnPadicDisk p R (PowerSeries.derivative g) := by
  refine ⟨hg.1, fun r hr0 hrR => ?_⟩
  by_cases hr_zero : r = 0
  · subst hr_zero
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp [zero_pow (by omega : n ≠ 0)]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    have htend_shift :
        Filter.Tendsto (fun n : ℕ => r⁻¹ * (‖PowerSeries.coeff (n + 1) g‖ * r ^ (n + 1)))
          Filter.atTop (nhds 0) := by
      have h1 := (hg.2 r hr0 hrR).comp (Filter.tendsto_add_atTop_nat 1)
      simpa using h1.const_mul r⁻¹
    refine squeeze_zero (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n)) ?_ htend_shift
    intro n
    rw [PowerSeries.coeff_derivative, norm_mul]
    have hnat : ‖((n + 1 : ℕ) : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℂ_[p] (n + 1)
    have hcast : ‖(n : ℂ_[p]) + 1‖ ≤ 1 := by simpa only [Nat.cast_add, Nat.cast_one] using hnat
    calc
      ‖PowerSeries.coeff (n + 1) g‖ * ‖(n : ℂ_[p]) + 1‖ * r ^ n
          ≤ ‖PowerSeries.coeff (n + 1) g‖ * 1 * r ^ n := by
            apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr0 n)
            exact mul_le_mul_of_nonneg_left hcast (norm_nonneg _)
      _ = r⁻¹ * (‖PowerSeries.coeff (n + 1) g‖ * r ^ (n + 1)) := by
            rw [mul_one, pow_succ]
            field_simp [hr_zero]

/-- Formal differentiation of any order `j` preserves `ConvergesOnPadicDisk p R`. -/
theorem deriv_convergesOnPadicDisk {p : ℕ} [Fact p.Prime] {R : ℝ}
    {g : PowerSeries ℂ_[p]} (hg : ConvergesOnPadicDisk p R g) :
    ∀ j : ℕ, ConvergesOnPadicDisk p R (PowerSeries.derivative^[j] g)
  | 0 => hg
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact deriv1_convergesOnPadicDisk (deriv_convergesOnPadicDisk hg j)

private lemma deriv1_convergesOnRealDisk {R : ℝ} {g : PowerSeries ℝ}
    (hg : ConvergesOnRealDisk R g) :
    ConvergesOnRealDisk R (PowerSeries.derivative g) := by
  refine ⟨hg.1, fun r hr0 hrR => ?_⟩
  by_cases hr_zero : r = 0
  · subst hr_zero
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    obtain ⟨r₂, hr₂_pos, hr_lt_r₂, hr₂_lt_R⟩ :
        ∃ r₂ : ℝ, 0 < r₂ ∧ r < r₂ ∧ r₂ < R :=
      ⟨(r + R) / 2, by linarith, by linarith, by linarith⟩
    have hs₂ : Summable (fun m : ℕ => |PowerSeries.coeff m g| * r₂ ^ m) :=
      hg.2 r₂ hr₂_pos.le hr₂_lt_R
    obtain ⟨M, hM1, hM⟩ := bdd_of_tendsto_zero_nonneg
      (fun m => mul_nonneg (abs_nonneg _) (pow_nonneg hr₂_pos.le m))
      hs₂.tendsto_atTop_zero
    let q : ℝ := r / r₂
    have hq_pos : 0 < q := div_pos hr_pos hr₂_pos
    have hq_lt1 : q < 1 := (div_lt_one hr₂_pos).mpr hr_lt_r₂
    have hq_norm : ‖q‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hq_pos]
      exact hq_lt1
    have hpow0 : Summable (fun n : ℕ => (n : ℝ) ^ 1 * q ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm
    have hpow1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 1 * q ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hpow0
    have hdom : Summable (fun n : ℕ => (M * r₂⁻¹) * (((n : ℝ) + 1) * q ^ n)) := by
      have hmul := hpow1.mul_left ((M * r₂⁻¹) * q⁻¹)
      refine hmul.congr fun n => ?_
      simp only [Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp [ne_of_gt hq_pos]
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg hr0 n)) ?_ hdom
    intro n
    rw [PowerSeries.coeff_derivative, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hrew :
        |PowerSeries.coeff (n + 1) g| * ((n : ℝ) + 1) * r ^ n =
          (|PowerSeries.coeff (n + 1) g| * r₂ ^ (n + 1)) * r₂⁻¹ * (((n : ℝ) + 1) * q ^ n) := by
      dsimp only [q]
      rw [div_pow, pow_succ]
      field_simp [ne_of_gt hr₂_pos]
    rw [hrew]
    have hfac_nn : 0 ≤ r₂⁻¹ * (((n : ℝ) + 1) * q ^ n) := by positivity
    calc
      (|PowerSeries.coeff (n + 1) g| * r₂ ^ (n + 1)) * r₂⁻¹ * (((n : ℝ) + 1) * q ^ n)
          = (|PowerSeries.coeff (n + 1) g| * r₂ ^ (n + 1)) * (r₂⁻¹ * (((n : ℝ) + 1) * q ^ n)) := by
            ring
      _ ≤ M * (r₂⁻¹ * (((n : ℝ) + 1) * q ^ n)) :=
            mul_le_mul_of_nonneg_right (hM (n + 1)) hfac_nn
      _ = (M * r₂⁻¹) * (((n : ℝ) + 1) * q ^ n) := by ring

/-- Formal differentiation of any order `j` preserves `ConvergesOnRealDisk R`. -/
theorem deriv_convergesOnRealDisk {R : ℝ} {g : PowerSeries ℝ}
    (hg : ConvergesOnRealDisk R g) :
    ∀ j : ℕ, ConvergesOnRealDisk R (PowerSeries.derivative^[j] g)
  | 0 => hg
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact deriv1_convergesOnRealDisk (deriv_convergesOnRealDisk hg j)

end DerivConvergence

/-!
## 5. Formal Leibniz-Factor Extraction and Dual-Place Evaluation
-/

section LeibnizFactor

/-- Iterated polynomial derivative of `(X - C α)^b` for `a ≤ b`. -/
lemma poly_iterate_deriv_X_sub_C_pow (α : ℚ) (b : ℕ) :
    ∀ a : ℕ, a ≤ b →
      Polynomial.derivative^[a] ((Polynomial.X - Polynomial.C α) ^ b) =
        Polynomial.C (Nat.descFactorial b a : ℚ) * (Polynomial.X - Polynomial.C α) ^ (b - a)
  | 0, _ => by simp
  | a + 1, hab => by
    have ha_le : a ≤ b := Nat.le_of_succ_le hab
    rw [Function.iterate_succ_apply', poly_iterate_deriv_X_sub_C_pow α b a ha_le]
    rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
      Polynomial.derivative_pow]
    have hd : Polynomial.derivative (Polynomial.X - Polynomial.C α) = 1 := by simp
    rw [hd, mul_one]
    have hsub : b - a - 1 = b - (a + 1) := by omega
    rw [hsub]
    have hdesc : (Nat.descFactorial b (a + 1) : ℚ) =
        (Nat.descFactorial b a : ℚ) * ((b - a : ℕ) : ℚ) := by
      rw [Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
    rw [hdesc, Polynomial.C_mul, Polynomial.C_eq_natCast]
    ring

/-- Formal Leibniz-factor identity with explicit polynomial-combination remainder `Q`:
`∂^ν (((X - C α)^ν * Dtilde) * f) = (C (ν!) * Dtilde) * f + (X - C α) * ∑ j ≤ ν, Q j * ∂^j f`. -/
theorem formal_leibniz_factor_exists (Dtilde : Polynomial ℚ) (α : ℚ) (ν : ℕ) :
    ∃ Q : Fin (ν + 1) → Polynomial ℚ,
      ∀ f : PowerSeries ℚ,
        PowerSeries.derivative^[ν]
            (((((Polynomial.X - Polynomial.C α) ^ ν * Dtilde : Polynomial ℚ) : PowerSeries ℚ)) * f) =
          ((((Polynomial.C (Nat.factorial ν : ℚ) * Dtilde : Polynomial ℚ) : PowerSeries ℚ)) * f) +
            (((Polynomial.X - Polynomial.C α : Polynomial ℚ) : PowerSeries ℚ)) *
              (∑ j : Fin (ν + 1),
                ((Q j : Polynomial ℚ) : PowerSeries ℚ) * PowerSeries.derivative^[j.1] f) := by
  -- Define the remainder polynomial coefficient of `∂^j f` explicitly by double sum over `k`
  let Q : Fin (ν + 1) → Polynomial ℚ := fun j =>
    ∑ k ∈ Finset.Icc (max 1 j.1) ν,
      Polynomial.C (Nat.choose ν k : ℚ) *
        Polynomial.C (Nat.descFactorial ν (ν - k) : ℚ) *
        (Polynomial.X - Polynomial.C α) ^ (k - 1) *
        Polynomial.C (Nat.choose k j.1 : ℚ) *
        (Polynomial.derivative^[k - j.1] Dtilde)
  refine ⟨Q, fun f => ?_⟩
  have hrew :
      ((((Polynomial.X - Polynomial.C α) ^ ν * Dtilde : Polynomial ℚ) : PowerSeries ℚ)) * f =
        (((Polynomial.X - Polynomial.C α) ^ ν : Polynomial ℚ) : PowerSeries ℚ) *
          ((Dtilde : PowerSeries ℚ) * f) := by
    rw [Polynomial.coe_mul, mul_assoc]
  rw [hrew, iterate_derivative_mul]
  rw [Finset.sum_range_succ']
  -- Term `k = 0` gives `(C (ν!) * Dtilde) * f`
  have hk0 :
      PowerSeries.C (Nat.choose ν 0 : ℚ) *
          (PowerSeries.derivative^[ν - 0]
            (((Polynomial.X - Polynomial.C α) ^ ν : Polynomial ℚ) : PowerSeries ℚ)) *
          (PowerSeries.derivative^[0] ((Dtilde : PowerSeries ℚ) * f)) =
        ((((Polynomial.C (Nat.factorial ν : ℚ) * Dtilde : Polynomial ℚ) : PowerSeries ℚ)) * f) := by
    rw [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, map_one, one_mul,
      Function.iterate_zero, id_eq, powerSeries_iterate_derivative_coe_poly,
      poly_iterate_deriv_X_sub_C_pow α ν ν le_rfl, Nat.descFactorial_self, Nat.sub_self,
      pow_zero, mul_one, Polynomial.coe_mul, mul_assoc]
  rw [hk0, add_comm]
  congr 1
  -- Remaining sum over `k' ∈ range ν` (representing `k = k' + 1 ∈ Icc 1 ν`)
  have hsum_rem :
      ∑ k' ∈ Finset.range ν,
          PowerSeries.C (Nat.choose ν (k' + 1) : ℚ) *
            (PowerSeries.derivative^[ν - (k' + 1)]
              (((Polynomial.X - Polynomial.C α) ^ ν : Polynomial ℚ) : PowerSeries ℚ)) *
            (PowerSeries.derivative^[k' + 1] ((Dtilde : PowerSeries ℚ) * f)) =
        (((Polynomial.X - Polynomial.C α : Polynomial ℚ) : PowerSeries ℚ)) *
          ∑ k ∈ Finset.Icc 1 ν,
            ∑ j ∈ Finset.range (k + 1),
              (((Polynomial.C (Nat.choose ν k : ℚ) *
                  Polynomial.C (Nat.descFactorial ν (ν - k) : ℚ) *
                  (Polynomial.X - Polynomial.C α) ^ (k - 1) *
                  Polynomial.C (Nat.choose k j : ℚ) *
                  (Polynomial.derivative^[k - j] Dtilde) : Polynomial ℚ) : PowerSeries ℚ)) *
                PowerSeries.derivative^[j] f := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij' (fun k' => k' + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
    · intro k' hk'
      rw [Finset.mem_range] at hk'
      rw [Finset.mem_Icc]
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro k' _; omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      omega
    · intro k' hk'
      rw [Finset.mem_range] at hk'
      set k : ℕ := k' + 1
      have hk_le : k ≤ ν := by omega
      have hsub_le : ν - k ≤ ν := Nat.sub_le ν k
      have hpow_split : ν - (ν - k) = k := by omega
      rw [powerSeries_iterate_derivative_coe_poly,
        poly_iterate_deriv_X_sub_C_pow α ν (ν - k) hsub_le, hpow_split,
        iterate_derivative_mul k (Dtilde : PowerSeries ℚ) f]
      have hk_pow : (Polynomial.X - Polynomial.C α) ^ k =
          (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C α) ^ (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ']
      rw [hk_pow, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [powerSeries_iterate_derivative_coe_poly]
      simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow]
      ring
  rw [hsum_rem]
  congr 1
  -- Swap sums over `k ∈ Icc 1 ν` and `j ∈ range (k + 1)` into `j : Fin (ν + 1)` and `k ∈ Icc (max 1 j) ν`
  let Fterm : ℕ → ℕ → PowerSeries ℚ := fun k j =>
    (((Polynomial.C (Nat.choose ν k : ℚ) *
        Polynomial.C (Nat.descFactorial ν (ν - k) : ℚ) *
        (Polynomial.X - Polynomial.C α) ^ (k - 1) *
        Polynomial.C (Nat.choose k j : ℚ) *
        (Polynomial.derivative^[k - j] Dtilde) : Polynomial ℚ) : PowerSeries ℚ)) *
      PowerSeries.derivative^[j] f
  have hlhs_pad :
      ∑ k ∈ Finset.Icc 1 ν, ∑ j ∈ Finset.range (k + 1), Fterm k j =
        ∑ k ∈ Finset.Icc 1 ν, ∑ j : Fin (ν + 1), if j.1 ≤ k then Fterm k j.1 else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ ν := (Finset.mem_Icc.mp hk).2
    rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ k then Fterm k j else 0) (ν + 1)]
    symm
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (ν + 1)).filter (fun j => j ≤ k) = Finset.range (k + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
  rw [hlhs_pad, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcoe_Q :
      ((Q j : Polynomial ℚ) : PowerSeries ℚ) =
        ∑ k ∈ Finset.Icc (max 1 j.1) ν,
          (((Polynomial.C (Nat.choose ν k : ℚ) *
              Polynomial.C (Nat.descFactorial ν (ν - k) : ℚ) *
              (Polynomial.X - Polynomial.C α) ^ (k - 1) *
              Polynomial.C (Nat.choose k j.1 : ℚ) *
              (Polynomial.derivative^[k - j.1] Dtilde) : Polynomial ℚ) : PowerSeries ℚ)) :=
    map_sum Polynomial.coeToPowerSeries.ringHom _ _
  rw [hcoe_Q, Finset.sum_mul]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.Icc 1 ν).filter (fun k => j.1 ≤ k) = Finset.Icc (max 1 j.1) ν := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, max_le_iff]
    tauto
  rw [hfilt]

/-- Formal Leibniz-factor identity (`H`-existential form) with automatic convergence at both places. -/
theorem formal_leibniz_factor_eval (Dtilde : Polynomial ℚ) (α : ℚ) (ν : ℕ) (f : PowerSeries ℚ) :
    ∃ H : PowerSeries ℚ,
      (PowerSeries.derivative^[ν]
          (((((Polynomial.X - Polynomial.C α) ^ ν * Dtilde : Polynomial ℚ) : PowerSeries ℚ)) * f) =
        ((((Polynomial.C (Nat.factorial ν : ℚ) * Dtilde : Polynomial ℚ) : PowerSeries ℚ)) * f) +
          (((Polynomial.X - Polynomial.C α : Polynomial ℚ) : PowerSeries ℚ)) * H) ∧
      (∀ (p : ℕ) [Fact p.Prime] (R : ℝ),
        ConvergesOnPadicDisk p R (f.map (algebraMap ℚ ℂ_[p])) →
        ConvergesOnPadicDisk p R (H.map (algebraMap ℚ ℂ_[p]))) ∧
      (∀ (R : ℝ),
        ConvergesOnRealDisk R (f.map (algebraMap ℚ ℝ)) →
        ConvergesOnRealDisk R (H.map (algebraMap ℚ ℝ))) := by
  obtain ⟨Q, hQ⟩ := formal_leibniz_factor_exists Dtilde α ν
  refine ⟨∑ j : Fin (ν + 1), ((Q j : Polynomial ℚ) : PowerSeries ℚ) * PowerSeries.derivative^[j.1] f,
    hQ f, ?_, ?_⟩
  · intro p _ R hf
    rw [map_sum]
    refine convergesOnPadicDisk_sum hf.1 Finset.univ _ fun j _ => ?_
    rw [map_mul, powerSeries_map_coe_poly, powerSeries_map_iterate_derivative]
    exact convergesOnPadicDisk_mul
      (convergesOnPadicDisk_poly hf.1 _)
      (deriv_convergesOnPadicDisk hf j.1)
  · intro R hf
    rw [map_sum]
    refine convergesOnRealDisk_sum hf.1 Finset.univ _ fun j _ => ?_
    rw [map_mul, powerSeries_map_coe_poly, powerSeries_map_iterate_derivative]
    exact convergesOnRealDisk_mul
      (convergesOnRealDisk_poly hf.1 _)
      (deriv_convergesOnRealDisk hf j.1)

/-- Evaluating `∂^ν (((X - α)^ν * Dtilde) * f)` at `z = α` in `ℂ_[p]` kills the `(z - α) H` term
and yields `ν! * Dtilde(α) * f_p(α)`. -/
theorem formal_leibniz_factor_eval_padic {p : ℕ} [Fact p.Prime] {R : ℝ}
    (Dtilde : Polynomial ℚ) (α : ℚ) (ν : ℕ) (f : PowerSeries ℚ)
    (hf : ConvergesOnPadicDisk p R (f.map (algebraMap ℚ ℂ_[p])))
    (hα : ‖algebraMap ℚ ℂ_[p] α‖ < R) :
    evalPadic
        ((PowerSeries.derivative^[ν]
          (((((Polynomial.X - Polynomial.C α) ^ ν * Dtilde : Polynomial ℚ) : PowerSeries ℚ)) * f)).map
          (algebraMap ℚ ℂ_[p]))
        (algebraMap ℚ ℂ_[p] α) =
      algebraMap ℚ ℂ_[p] ((Nat.factorial ν : ℚ) * Dtilde.eval α) *
        evalPadic (f.map (algebraMap ℚ ℂ_[p])) (algebraMap ℚ ℂ_[p] α) := by
  obtain ⟨H, hEq, hHp, _⟩ := formal_leibniz_factor_eval Dtilde α ν f
  have hH : ConvergesOnPadicDisk p R (H.map (algebraMap ℚ ℂ_[p])) := hHp p R hf
  rw [hEq, map_add, map_mul, map_mul, powerSeries_map_coe_poly, powerSeries_map_coe_poly]
  have h1 : ConvergesOnPadicDisk p R
      ((((Polynomial.C (Nat.factorial ν : ℚ) * Dtilde).map (algebraMap ℚ ℂ_[p]) :
          Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) * f.map (algebraMap ℚ ℂ_[p])) :=
    convergesOnPadicDisk_mul (convergesOnPadicDisk_poly hf.1 _) hf
  have h2 : ConvergesOnPadicDisk p R
      ((((Polynomial.X - Polynomial.C α).map (algebraMap ℚ ℂ_[p]) :
          Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) * H.map (algebraMap ℚ ℂ_[p])) :=
    convergesOnPadicDisk_mul (convergesOnPadicDisk_poly hf.1 _) hH
  rw [evalPadic_add h1 h2 hα,
    evalPadic_mul (convergesOnPadicDisk_poly hf.1 _) hf hα,
    evalPadic_mul (convergesOnPadicDisk_poly hf.1 _) hH hα,
    evalPadic_poly, evalPadic_poly]
  have hzero : ((Polynomial.X - Polynomial.C α).map (algebraMap ℚ ℂ_[p])).eval
      (algebraMap ℚ ℂ_[p] α) = 0 := by
    simp
  have hlead : ((Polynomial.C (Nat.factorial ν : ℚ) * Dtilde).map (algebraMap ℚ ℂ_[p])).eval
      (algebraMap ℚ ℂ_[p] α) = algebraMap ℚ ℂ_[p] ((Nat.factorial ν : ℚ) * Dtilde.eval α) := by
    rw [Polynomial.eval_map_apply, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hzero, zero_mul, add_zero, hlead]

/-- Evaluating `∂^ν (((X - α)^ν * Dtilde) * f)` at `z = α` in `ℝ` kills the `(z - α) H` term
and yields `ν! * Dtilde(α) * f_∞(α)`. -/
theorem formal_leibniz_factor_eval_real {R : ℝ}
    (Dtilde : Polynomial ℚ) (α : ℚ) (ν : ℕ) (f : PowerSeries ℚ)
    (hf : ConvergesOnRealDisk R (f.map (algebraMap ℚ ℝ)))
    (hα : |(α : ℝ)| < R) :
    evalReal
        ((PowerSeries.derivative^[ν]
          (((((Polynomial.X - Polynomial.C α) ^ ν * Dtilde : Polynomial ℚ) : PowerSeries ℚ)) * f)).map
          (algebraMap ℚ ℝ))
        (α : ℝ) =
      (((Nat.factorial ν : ℚ) * Dtilde.eval α : ℚ) : ℝ) *
        evalReal (f.map (algebraMap ℚ ℝ)) (α : ℝ) := by
  obtain ⟨H, hEq, _, hHr⟩ := formal_leibniz_factor_eval Dtilde α ν f
  have hH : ConvergesOnRealDisk R (H.map (algebraMap ℚ ℝ)) := hHr R hf
  rw [hEq, map_add, map_mul, map_mul, powerSeries_map_coe_poly, powerSeries_map_coe_poly]
  have h1 : ConvergesOnRealDisk R
      ((((Polynomial.C (Nat.factorial ν : ℚ) * Dtilde).map (algebraMap ℚ ℝ) :
          Polynomial ℝ) : PowerSeries ℝ) * f.map (algebraMap ℚ ℝ)) :=
    convergesOnRealDisk_mul (convergesOnRealDisk_poly hf.1 _) hf
  have h2 : ConvergesOnRealDisk R
      ((((Polynomial.X - Polynomial.C α).map (algebraMap ℚ ℝ) :
          Polynomial ℝ) : PowerSeries ℝ) * H.map (algebraMap ℚ ℝ)) :=
    convergesOnRealDisk_mul (convergesOnRealDisk_poly hf.1 _) hH
  rw [evalReal_add h1 h2 hα,
    evalReal_mul (convergesOnRealDisk_poly hf.1 _) hf hα,
    evalReal_mul (convergesOnRealDisk_poly hf.1 _) hH hα,
    evalReal_poly, evalReal_poly]
  have hzero : ((Polynomial.X - Polynomial.C α).map (algebraMap ℚ ℝ)).eval (α : ℝ) = 0 := by
    simp
  have hlead : ((Polynomial.C (Nat.factorial ν : ℚ) * Dtilde).map (algebraMap ℚ ℝ)).eval (α : ℝ) =
      (((Nat.factorial ν : ℚ) * Dtilde.eval α : ℚ) : ℝ) := by
    have hα' : (α : ℝ) = algebraMap ℚ ℝ α := rfl
    rw [hα', Polynomial.eval_map_apply, Polynomial.eval_mul, Polynomial.eval_C]
    rfl
  rw [hzero, zero_mul, add_zero, hlead]

end LeibnizFactor

end DualPlaceMahler
