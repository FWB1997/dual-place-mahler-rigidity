import DualPlaceMahler.AutomataAndKernel
import DualPlaceMahler.RegularToMahler
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Tactic

namespace DualPlaceMahler

open scoped BigOperators

/-!
# Applications of Dual-Place Mahler–Bernstein Value-Rigidity

This module formalizes the end-to-end derivations of Theorem 3, Corollaries 3.1–3.3,
and Theorem 4(a)–(b) from the dual-place specialization consistency statement of Theorem 2.

In keeping with strict formal-verification transparency (zero custom axioms), Theorem 2 is
expressed as a plain proposition `DualPlaceSpecializationConsistency : Prop` and passed
explicitly as a hypothesis `hDP` to every downstream rigidity theorem.
-/

/-!
## 1. Theorem 2 Interface (Dual-Place Specialization Consistency)
-/

/-- **Theorem 2 Interface (Dual-Place Specialization Consistency at `v = p` vs. `v = ∞`)**:
If `f(z) = ∑ c(n) z^n ∈ ℚ⟦X⟧` satisfies a nontrivial scalar `k`-Mahler relation (`k ≥ 2`),
converges on an open `p`-adic disk `D_p(0, R_p)` (`R_p > 0`) and an open complex disk
`D_∞(0, R_∞)` (`R_∞ > 0`), `α ∈ ℚˣ` satisfies `0 < |α|_p < min(R_p, 1)` and
`0 < |α|_∞ < min(R_∞, 1)`, and the `p`-adic series converges to `val ∈ ℚ` in `ℚ_[p]`,
then the real series converges to `val` in `ℝ`. -/
def DualPlaceSpecializationConsistency : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k →
    ∀ (c : ℕ → ℚ) (α val : ℚ),
      (∃ m : ℕ, HasMahlerRelOfOrder k (mkSeries c) m) →
      (∃ R_p : ℝ, 0 < R_p ∧ (padicNorm p α : ℝ) < min R_p 1 ∧
        ∀ r : ℝ, 0 ≤ r → r < R_p →
          Filter.Tendsto (fun n : ℕ => (padicNorm p (c n) : ℝ) * r ^ n) Filter.atTop (nhds 0)) →
      (∃ R_inf : ℝ, 0 < R_inf ∧ |(α : ℝ)| < min R_inf 1 ∧
        ∀ r : ℝ, 0 ≤ r → r < R_inf →
          Summable (fun n : ℕ => |(c n : ℝ)| * r ^ n)) →
      α ≠ 0 →
      HasSum (fun n : ℕ => ((c n : ℚ) : ℚ_[p]) * ((α : ℚ) : ℚ_[p]) ^ n) ((val : ℚ) : ℚ_[p]) →
      HasSum (fun n : ℕ => (c n : ℝ) * (α : ℝ) ^ n) (val : ℝ)

/-!
## 2. Summability, Prime-Witness, and Telescoping Bridges
-/

/-- Helper: in a Hausdorff topological commutative monoid, a summable sequence whose partial
sums over `Finset.range N` tend to `a` satisfies `HasSum f a`. -/
private lemma hasSum_of_summable_of_tendsto_range {E : Type*} [AddCommMonoid E]
    [TopologicalSpace E] [T2Space E] {f : ℕ → E} {a : E} (hs : Summable f)
    (ht : Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f n) Filter.atTop (nhds a)) :
    HasSum f a := by
  have heq : ∑' n, f n = a := tendsto_nhds_unique hs.hasSum.tendsto_sum_nat ht
  rw [← heq]
  exact hs.hasSum

/-- Helper: `padicNorm p (x ^ n) = (padicNorm p x) ^ n` for natural exponents. -/
private lemma padicNorm_pow {p : ℕ} [Fact p.Prime] (x : ℚ) (n : ℕ) :
    padicNorm p (x ^ n) = (padicNorm p x) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, padicNorm.one]
  | succ n ih => rw [pow_succ, pow_succ, padicNorm.mul, ih]

/-- Helper: if `padicNorm p x = 1`, then `padicNorm p (x ^ z) = 1` for every integer `z`. -/
private lemma padicNorm_zpow_of_eq_one {p : ℕ} [Fact p.Prime] {x : ℚ}
    (hx : padicNorm p x = 1) (z : ℤ) :
    padicNorm p (x ^ z) = 1 := by
  cases z with
  | ofNat n =>
    change padicNorm p (x ^ (n : ℤ)) = 1
    rw [zpow_natCast, padicNorm_pow, hx, one_pow]
  | negSucc n =>
    rw [zpow_negSucc, ← one_div, padicNorm.div, padicNorm.one, padicNorm_pow, hx, one_pow, div_one]

/-- Helper: nonnegative polynomial-growth sequences are summable against `r^n` for `0 ≤ r < 1`. -/
private lemma poly_growth_summable_nonneg {a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 ≤ a n)
    (hgrowth : ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ n : ℕ, a n ≤ C * ((n + 1 : ℝ) ^ M))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => a n * r ^ n) := by
  rcases hgrowth with ⟨C, M, _, hbound⟩
  by_cases hr_zero : r = 0
  · subst hr_zero
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    simp [zero_pow hn0]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
    have hr_norm : ‖r‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hr_pos]
      exact hr1
    have hs0 : Summable (fun n : ℕ => (n : ℝ) ^ M * r ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one M hr_norm
    have hs1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ M * r ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hs0
    have hs2 : Summable (fun n : ℕ => C * ((n + 1 : ℝ) ^ M) * r ^ n) := by
      have hmul : Summable (fun n : ℕ => (C * r⁻¹) * (((n + 1 : ℕ) : ℝ) ^ M * r ^ (n + 1))) :=
        hs1.mul_left (C * r⁻¹)
      refine hmul.congr fun n => ?_
      push_cast
      rw [pow_succ]
      field_simp [hr_zero]
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (ha n) (pow_nonneg hr0 n))
      (fun n => mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg hr0 n))
      hs2

/-- Open unit-disk `p`-adic term convergence from ultrametric polynomial coefficient growth. -/
theorem poly_growth_tendsto_padic {p : ℕ} [Fact p.Prime] {c : ℕ → ℚ}
    (hgrowth : ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧
      ∀ n : ℕ, (padicNorm p (c n) : ℝ) ≤ C * ((n + 1 : ℝ) ^ M)) :
    ∀ r : ℝ, 0 ≤ r → r < 1 →
      Filter.Tendsto (fun n : ℕ => (padicNorm p (c n) : ℝ) * r ^ n) Filter.atTop (nhds 0) := by
  intro r hr0 hr1
  have hs : Summable (fun n : ℕ => (padicNorm p (c n) : ℝ) * r ^ n) :=
    poly_growth_summable_nonneg (fun n => by exact_mod_cast padicNorm.nonneg (c n)) hgrowth hr0 hr1
  exact hs.tendsto_atTop_zero

/-- Open unit-disk absolute real summability from archimedean polynomial coefficient growth. -/
theorem poly_growth_summable_abs_real {c : ℕ → ℚ}
    (hgrowth : ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ n : ℕ, |(c n : ℝ)| ≤ C * ((n + 1 : ℝ) ^ M)) :
    ∀ r : ℝ, 0 ≤ r → r < 1 →
      Summable (fun n : ℕ => |(c n : ℝ)| * r ^ n) :=
  fun _ hr0 hr1 => poly_growth_summable_nonneg (fun _ => abs_nonneg _) hgrowth hr0 hr1

/-- Real summability from polynomial coefficient growth for `|α| < 1`. -/
theorem poly_growth_summable_real {c : ℕ → ℚ} {α : ℚ}
    (hgrowth : ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ n : ℕ, |(c n : ℝ)| ≤ C * ((n + 1 : ℝ) ^ M))
    (hα : |(α : ℝ)| < 1) :
    Summable (fun n : ℕ => (c n : ℝ) * (α : ℝ) ^ n) := by
  have hs : Summable (fun n : ℕ => |(c n : ℝ)| * |(α : ℝ)| ^ n) :=
    poly_growth_summable_abs_real hgrowth |(α : ℝ)| (abs_nonneg _) hα
  refine Summable.of_norm_bounded hs fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]

/-- Sharp prime-witness lemma: for positive integers `p, q` with `p ∤ q`, there exists a prime `ℓ`
such that `|p / q|_ℓ < 1` (equivalently `v_ℓ(q) < v_ℓ(p)`). -/
theorem exists_prime_padicNorm_lt_one_of_not_dvd {p q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hndvd : ¬ (p ∣ q)) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ (padicNorm ℓ ((p : ℚ) / (q : ℚ)) : ℝ) < 1 := by
  have hp_ne : p ≠ 0 := Nat.ne_of_gt hp
  have hq_ne : q ≠ 0 := Nat.ne_of_gt hq
  have hnotle : ¬ (p.factorization ≤ q.factorization) := by
    intro hle
    exact hndvd ((Nat.factorization_le_iff_dvd hp_ne hq_ne).mp hle)
  rw [Finsupp.le_def] at hnotle
  push Not at hnotle
  rcases hnotle with ⟨ℓ, hlt⟩
  have hp_fac_pos : p.factorization ℓ ≠ 0 := by omega
  have hℓ_mem : ℓ ∈ p.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr hp_fac_pos
  have hℓ_prime : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓ_mem
  have : Fact ℓ.Prime := ⟨hℓ_prime⟩
  refine ⟨ℓ, hℓ_prime, ?_⟩
  have hp_val : p.factorization ℓ = multiplicity ℓ p := Nat.factorization_def p hℓ_prime
  have hq_val : q.factorization ℓ = multiplicity ℓ q := Nat.factorization_def q hℓ_prime
  have hval_lt : multiplicity ℓ q < multiplicity ℓ p := by omega
  have hp_norm : padicNorm ℓ (p : ℚ) = (ℓ : ℚ) ^ (-(multiplicity ℓ p : ℤ)) := by
    rw [padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast hp_ne : (p : ℚ) ≠ 0)]
    congr 2
    exact padicValRat.of_nat
  have hq_norm : padicNorm ℓ (q : ℚ) = (ℓ : ℚ) ^ (-(multiplicity ℓ q : ℤ)) := by
    rw [padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast hq_ne : (q : ℚ) ≠ 0)]
    congr 2
    exact padicValRat.of_nat
  have hq_norm_pos : 0 < padicNorm ℓ (q : ℚ) := by
    have hne : padicNorm ℓ (q : ℚ) ≠ 0 := padicNorm.ne_zero (by exact_mod_cast hq_ne)
    exact lt_of_le_of_ne (padicNorm.nonneg _) hne.symm
  have hℓ_gt1 : (1 : ℚ) < (ℓ : ℚ) := by exact_mod_cast hℓ_prime.one_lt
  have hlt_q : padicNorm ℓ ((p : ℚ) / (q : ℚ)) < 1 := by
    rw [padicNorm.div, div_lt_one hq_norm_pos, hp_norm, hq_norm]
    exact zpow_lt_zpow_right₀ hℓ_gt1 (by omega)
  exact_mod_cast hlt_q

/-- Exact algebraic telescoping identity for `(p, q)`-affine recurrences in `ℚ`. -/
theorem telescoping_pq_affine (p q : ℕ) (hq : q ≠ 0) (m : ℕ → ℚ) (N : ℕ) :
    ∑ n ∈ Finset.range N, ((p : ℚ) * m (n + 1) - (q : ℚ) * m n) * ((p : ℚ) / q) ^ n =
      (q : ℚ) * (m N * ((p : ℚ) / q) ^ N - m 0) := by
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hterm : ∀ n : ℕ,
      ((p : ℚ) * m (n + 1) - (q : ℚ) * m n) * ((p : ℚ) / q) ^ n =
        (q : ℚ) * (m (n + 1) * ((p : ℚ) / q) ^ (n + 1) - m n * ((p : ℚ) / q) ^ n) := by
    intro n
    rw [pow_succ]
    field_simp [hq']
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun n => m n * ((p : ℚ) / q) ^ n) N]
  simp

/-- `ℓ`-adic convergence of the telescoped `(p, q)`-affine series to `-q * m 0` in `ℚ_[ℓ]`. -/
theorem padic_hasSum_of_telescoping {p q ℓ : ℕ} [Fact ℓ.Prime]
    (hq : q ≠ 0) (hα : (padicNorm ℓ ((p : ℚ) / q) : ℝ) < 1)
    {m : ℕ → ℚ} (hm : ∀ n, (padicNorm ℓ (m n) : ℝ) ≤ 1) :
    HasSum
      (fun n : ℕ =>
        (((p : ℚ) * m (n + 1) - (q : ℚ) * m n : ℚ) : ℚ_[ℓ]) *
          (((p : ℚ) / q : ℚ) : ℚ_[ℓ]) ^ n)
      (((-(q : ℚ) * m 0 : ℚ) : ℚ_[ℓ])) := by
  let d : ℕ → ℚ := fun n => (p : ℚ) * m (n + 1) - (q : ℚ) * m n
  let α : ℚ := (p : ℚ) / q
  let f : ℕ → ℚ_[ℓ] := fun n => ((d n : ℚ) : ℚ_[ℓ]) * ((α : ℚ) : ℚ_[ℓ]) ^ n
  let r : ℝ := (padicNorm ℓ α : ℝ)
  have hr_nonneg : 0 ≤ r := by dsimp only [r]; exact_mod_cast padicNorm.nonneg α
  have hr_lt : r < 1 := hα
  -- Step 1: Bound `|d n|_ℓ ≤ 1`, hence `f` is absolutely summable in `ℚ_[ℓ]`
  have hd_le : ∀ n, (padicNorm ℓ (d n) : ℝ) ≤ 1 := by
    intro n
    have hp_le : (padicNorm ℓ (p : ℚ) : ℝ) ≤ 1 := by exact_mod_cast padicNorm.of_nat (p := ℓ) p
    have hq_le : (padicNorm ℓ (q : ℚ) : ℝ) ≤ 1 := by exact_mod_cast padicNorm.of_nat (p := ℓ) q
    have hsub : (padicNorm ℓ (d n) : ℝ) ≤
        max (padicNorm ℓ ((p : ℚ) * m (n + 1)) : ℝ) (padicNorm ℓ ((q : ℚ) * m n) : ℝ) := by
      have hqsub : padicNorm ℓ (d n) ≤
          max (padicNorm ℓ ((p : ℚ) * m (n + 1))) (padicNorm ℓ ((q : ℚ) * m n)) :=
        padicNorm.sub
      exact_mod_cast hqsub
    refine le_trans hsub (max_le ?_ ?_)
    · rw [padicNorm.mul, Rat.cast_mul]
      calc
        (padicNorm ℓ (p : ℚ) : ℝ) * (padicNorm ℓ (m (n + 1)) : ℝ) ≤ 1 * 1 :=
          mul_le_mul hp_le (hm (n + 1)) (by exact_mod_cast padicNorm.nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [padicNorm.mul, Rat.cast_mul]
      calc
        (padicNorm ℓ (q : ℚ) : ℝ) * (padicNorm ℓ (m n) : ℝ) ≤ 1 * 1 :=
          mul_le_mul hq_le (hm n) (by exact_mod_cast padicNorm.nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hgeom : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr_nonneg hr_lt
  have hf_sum : Summable f := by
    refine Summable.of_norm_bounded hgeom fun n => ?_
    dsimp only [f]
    rw [norm_mul, norm_pow, Padic.eq_padicNorm, Padic.eq_padicNorm]
    calc
      (padicNorm ℓ (d n) : ℝ) * r ^ n ≤ 1 * r ^ n :=
        mul_le_mul_of_nonneg_right (hd_le n) (pow_nonneg hr_nonneg n)
      _ = r ^ n := one_mul _
  -- Step 2: Partial sums tend to `-q * m 0` in `ℚ_[ℓ]` via `telescoping_pq_affine`
  have hpartial : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, f n =
        ((((q : ℚ) * (m N * α ^ N) : ℚ) : ℚ_[ℓ])) + (((-(q : ℚ) * m 0 : ℚ) : ℚ_[ℓ])) := by
    intro N
    have hcast :
        ∑ n ∈ Finset.range N, f n =
          (((∑ n ∈ Finset.range N, d n * α ^ n : ℚ) : ℚ_[ℓ])) := by
      simp only [f, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow]
    rw [hcast, telescoping_pq_affine p q hq m N]
    have halg : (q : ℚ) * (m N * α ^ N - m 0) = (q : ℚ) * (m N * α ^ N) + (-(q : ℚ) * m 0) := by
      ring
    rw [halg, Rat.cast_add]
  have hrem_zero :
      Filter.Tendsto (fun N : ℕ => ((((q : ℚ) * (m N * α ^ N) : ℚ) : ℚ_[ℓ])))
        Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt)
    intro N
    rw [Padic.eq_padicNorm, padicNorm.mul, padicNorm.mul, padicNorm_pow, Rat.cast_mul,
      Rat.cast_mul, Rat.cast_pow]
    have hq_le : (padicNorm ℓ (q : ℚ) : ℝ) ≤ 1 := by exact_mod_cast padicNorm.of_nat (p := ℓ) q
    have h1 : (padicNorm ℓ (q : ℚ) : ℝ) * (padicNorm ℓ (m N) : ℝ) ≤ 1 := by
      calc
        (padicNorm ℓ (q : ℚ) : ℝ) * (padicNorm ℓ (m N) : ℝ) ≤ 1 * 1 :=
          mul_le_mul hq_le (hm N) (by exact_mod_cast padicNorm.nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc
      (padicNorm ℓ (q : ℚ) : ℝ) * ((padicNorm ℓ (m N) : ℝ) * r ^ N)
          = ((padicNorm ℓ (q : ℚ) : ℝ) * (padicNorm ℓ (m N) : ℝ)) * r ^ N := by ring
      _ ≤ 1 * r ^ N := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr_nonneg N)
      _ = r ^ N := one_mul _
  have htend :
      Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, f n)
        Filter.atTop (nhds (((-(q : ℚ) * m 0 : ℚ) : ℚ_[ℓ]))) := by
    simp_rw [hpartial]
    simpa using hrem_zero.add_const (((-(q : ℚ) * m 0 : ℚ) : ℚ_[ℓ]))
  exact hasSum_of_summable_of_tendsto_range hf_sum htend

/-!
## 3. Theorem 3: Supercritical `(p, q)`-Affine Value-Rigidity
-/

/-- **Theorem 3 (Supercritical `(p, q)`-Affine Value-Rigidity, `ℤ_{(ℓ)}` form)**:
Under `DualPlaceSpecializationConsistency`, if `0 < p < q`, `|p/q|_ℓ < 1`, `m : ℕ → ℚ` is
`ℓ`-integral (`|m n|_ℓ ≤ 1`), and `d n = p * m (n + 1) - q * m n` is `k`-regular (`k ≥ 2`),
then `m N * (p / q) ^ N → 0` in `ℝ`. -/
theorem supercritical_affine_rigidity (hDP : DualPlaceSpecializationConsistency)
    {p q ℓ k : ℕ} [Fact ℓ.Prime] (hp : 0 < p) (hpq : p < q)
    (hα_padic : (padicNorm ℓ ((p : ℚ) / q) : ℝ) < 1) (hk : 2 ≤ k)
    {m : ℕ → ℚ} (hm : ∀ n, (padicNorm ℓ (m n) : ℝ) ≤ 1)
    (hd : IsKRegular k (fun n => (p : ℚ) * m (n + 1) - (q : ℚ) * m n)) :
    Filter.Tendsto (fun N : ℕ => (m N : ℝ) * ((p : ℝ) / q) ^ N) Filter.atTop (nhds 0) := by
  let d : ℕ → ℚ := fun n => (p : ℚ) * m (n + 1) - (q : ℚ) * m n
  let α : ℚ := (p : ℚ) / q
  have hq_pos : 0 < q := lt_trans hp hpq
  have hp_ne : p ≠ 0 := Nat.ne_of_gt hp
  have hq_ne : q ≠ 0 := Nat.ne_of_gt hq_pos
  have hα_ne : α ≠ 0 := div_ne_zero (by exact_mod_cast hp_ne) (by exact_mod_cast hq_ne)
  have hα_real_pos : (0 : ℝ) < (α : ℝ) := by
    dsimp only [α]; push_cast; exact div_pos (by exact_mod_cast hp) (by exact_mod_cast hq_pos)
  have hα_real_lt : (α : ℝ) < 1 := by
    dsimp only [α]; push_cast
    exact (div_lt_one (by exact_mod_cast hq_pos)).mpr (by exact_mod_cast hpq)
  have hα_abs : |(α : ℝ)| < 1 := by
    rw [abs_of_pos hα_real_pos]
    exact hα_real_lt
  obtain ⟨deg, A, _, hA0, _, hArel⟩ := kRegular_exists_scalar_mahler hk hd
  have hmahler : ∃ deg' : ℕ, HasMahlerRelOfOrder k (mkSeries d) deg' :=
    ⟨deg, A, ⟨0, hA0⟩, hArel⟩
  have hpadic_disk :
      ∃ R_p : ℝ, 0 < R_p ∧ (padicNorm ℓ α : ℝ) < min R_p 1 ∧
        ∀ r : ℝ, 0 ≤ r → r < R_p →
          Filter.Tendsto (fun n : ℕ => (padicNorm ℓ (d n) : ℝ) * r ^ n) Filter.atTop (nhds 0) :=
    ⟨1, zero_lt_one, by rw [min_self]; exact hα_padic,
      poly_growth_tendsto_padic (kRegular_ultrametric_poly_growth hk hd ℓ)⟩
  have hreal_disk :
      ∃ R_inf : ℝ, 0 < R_inf ∧ |(α : ℝ)| < min R_inf 1 ∧
        ∀ r : ℝ, 0 ≤ r → r < R_inf →
          Summable (fun n : ℕ => |(d n : ℝ)| * r ^ n) :=
    ⟨1, zero_lt_one, by rw [min_self]; exact hα_abs,
      poly_growth_summable_abs_real (kRegular_archimedean_poly_growth hk hd)⟩
  have hpadic_hasSum :
      HasSum (fun n : ℕ => ((d n : ℚ) : ℚ_[ℓ]) * ((α : ℚ) : ℚ_[ℓ]) ^ n)
        (((-(q : ℚ) * m 0 : ℚ) : ℚ_[ℓ])) :=
    padic_hasSum_of_telescoping hq_ne hα_padic hm
  have hreal_hasSum :
      HasSum (fun n : ℕ => (d n : ℝ) * (α : ℝ) ^ n) (((-(q : ℚ) * m 0 : ℚ) : ℝ)) :=
    hDP ℓ k hk d α (-(q : ℚ) * m 0) hmahler hpadic_disk hreal_disk hα_ne hpadic_hasSum
  have htend_sum :
      Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (d n : ℝ) * (α : ℝ) ^ n)
        Filter.atTop (nhds (-(q : ℝ) * (m 0 : ℝ))) := by
    simpa using hreal_hasSum.tendsto_sum_nat
  have hqR_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq_ne
  have hrew : ∀ N : ℕ,
      (m N : ℝ) * ((p : ℝ) / q) ^ N =
        (q : ℝ)⁻¹ * ((∑ n ∈ Finset.range N, (d n : ℝ) * (α : ℝ) ^ n) + (q : ℝ) * (m 0 : ℝ)) := by
    intro N
    have htelR :
        ∑ n ∈ Finset.range N, (d n : ℝ) * (α : ℝ) ^ n =
          (q : ℝ) * ((m N : ℝ) * ((p : ℝ) / q) ^ N - (m 0 : ℝ)) := by
      have htelQ := telescoping_pq_affine p q hq_ne m N
      have := congr_arg (fun x : ℚ => (x : ℝ)) htelQ
      simpa [d, α] using this
    rw [htelR]
    field_simp [hqR_ne]
    ring
  simp_rw [hrew]
  have h1 :
      Filter.Tendsto
        (fun N : ℕ => (q : ℝ)⁻¹ * ((∑ n ∈ Finset.range N, (d n : ℝ) * (α : ℝ) ^ n) + (q : ℝ) * (m 0 : ℝ)))
        Filter.atTop (nhds ((q : ℝ)⁻¹ * ((-(q : ℝ) * (m 0 : ℝ)) + (q : ℝ) * (m 0 : ℝ)))) :=
    (htend_sum.add_const ((q : ℝ) * (m 0 : ℝ))).const_mul (q : ℝ)⁻¹
  simpa using h1

/-- **Theorem 3 (Integer-sequence wrapper)**: Requires only the sharp condition
`0 < p < q` and `p ∤ q`, automatically extracting a witnessing prime `ℓ`. -/
theorem supercritical_affine_rigidity_int (hDP : DualPlaceSpecializationConsistency)
    {p q k : ℕ} (hp : 0 < p) (hpq : p < q) (hndvd : ¬ (p ∣ q)) (hk : 2 ≤ k)
    {m : ℕ → ℤ}
    (hd : IsKRegular k (fun n => (((p : ℤ) * m (n + 1) - (q : ℤ) * m n : ℤ) : ℚ))) :
    Filter.Tendsto (fun N : ℕ => (m N : ℝ) * ((p : ℝ) / q) ^ N) Filter.atTop (nhds 0) := by
  obtain ⟨ℓ, hℓ_prime, hα_padic⟩ :=
    exists_prime_padicNorm_lt_one_of_not_dvd hp (lt_trans hp hpq) hndvd
  have : Fact ℓ.Prime := ⟨hℓ_prime⟩
  have hd' : IsKRegular k (fun n => (p : ℚ) * (m (n + 1) : ℚ) - (q : ℚ) * (m n : ℚ)) := by
    convert hd using 1
    funext n
    push_cast
    ring
  have hm : ∀ n, (padicNorm ℓ ((m n : ℤ) : ℚ) : ℝ) ≤ 1 := by
    intro n
    exact_mod_cast padicNorm.of_int (p := ℓ) (m n)
  simpa using supercritical_affine_rigidity hDP hp hpq hα_padic hk hm hd'

/-!
## 4. Corollary 3.1: Rounding Words, Steering Words, and Mahler `Z_{q/p}`-Numbers
-/

/-- **Corollary 3.1**: If `m : ℕ → ℤ` satisfies `m N * (p/q)^N → x ≠ 0` with `0 < p < q` and
`p ∤ q`, then `d n = p * m (n + 1) - q * m n` is not `k`-regular for any `k ≥ 2`. -/
theorem rounding_word_not_kRegular (hDP : DualPlaceSpecializationConsistency)
    {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hndvd : ¬ (p ∣ q))
    {x : ℝ} (hx : x ≠ 0) {m : ℕ → ℤ}
    (htend : Filter.Tendsto (fun N : ℕ => (m N : ℝ) * ((p : ℝ) / q) ^ N) Filter.atTop (nhds x)) :
    ∀ k : ℕ, 2 ≤ k → ¬ IsKRegular k (fun n => (((p : ℤ) * m (n + 1) - (q : ℤ) * m n : ℤ) : ℚ)) := by
  intro k hk hreg
  have hzero := supercritical_affine_rigidity_int hDP hp hpq hndvd hk hreg
  exact hx (tendsto_nhds_unique htend hzero)

/-- Concrete specialization of Corollary 3.1 to arbitrary shifted-floor / nearest-integer rounding
sequences `m n = ⌊x * (q / p) ^ n + θ⌋` for any `x ≠ 0` and any `θ : ℝ` (covering all Mahler
`Z_{q/p}`-numbers at `θ = 0` and the `(3/2)^n` nearest-integer steering word at `p = 2, q = 3,
x = 1, θ = 1/2`). -/
theorem nearest_integer_rounding_not_kRegular (hDP : DualPlaceSpecializationConsistency)
    {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hndvd : ¬ (p ∣ q))
    (x θ : ℝ) (hx : x ≠ 0) :
    ∀ k : ℕ, 2 ≤ k →
      ¬ IsKRegular k (fun n =>
        (((p : ℤ) * ⌊x * ((q : ℝ) / p) ^ (n + 1) + θ⌋ -
          (q : ℤ) * ⌊x * ((q : ℝ) / p) ^ n + θ⌋ : ℤ) : ℚ)) := by
  have hq_pos : 0 < q := lt_trans hp hpq
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hr_nonneg : (0 : ℝ) ≤ (p : ℝ) / q := (div_pos hpR hqR).le
  have hr_lt : (p : ℝ) / q < 1 := (div_lt_one hqR).mpr (by exact_mod_cast hpq)
  have hpow_zero : Filter.Tendsto (fun N : ℕ => ((p : ℝ) / q) ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
  have hlow_tend :
      Filter.Tendsto (fun N : ℕ => x + (θ - 1) * ((p : ℝ) / q) ^ N) Filter.atTop (nhds x) := by
    have h := (hpow_zero.const_mul (θ - 1)).const_add x
    rwa [mul_zero, add_zero] at h
  have hhigh_tend :
      Filter.Tendsto (fun N : ℕ => x + θ * ((p : ℝ) / q) ^ N) Filter.atTop (nhds x) := by
    have h := (hpow_zero.const_mul θ).const_add x
    rwa [mul_zero, add_zero] at h
  have hinv_pow : ∀ N : ℕ, (((q : ℝ) / p) ^ N) * (((p : ℝ) / q) ^ N) = 1 := by
    intro N
    rw [← mul_pow]
    have hmul : ((q : ℝ) / p) * ((p : ℝ) / q) = 1 := by
      field_simp [ne_of_gt hpR, ne_of_gt hqR]
    rw [hmul, one_pow]
  have htend :
      Filter.Tendsto
        (fun N : ℕ => ((⌊x * ((q : ℝ) / p) ^ N + θ⌋ : ℤ) : ℝ) * ((p : ℝ) / q) ^ N)
        Filter.atTop (nhds x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_tend hhigh_tend ?_ ?_
    · intro N
      have hfl : x * ((q : ℝ) / p) ^ N + θ - 1 ≤ (⌊x * ((q : ℝ) / p) ^ N + θ⌋ : ℝ) :=
        (Int.sub_one_lt_floor _).le
      have hmul := mul_le_mul_of_nonneg_right hfl (pow_nonneg hr_nonneg N)
      have heq :
          (x * ((q : ℝ) / p) ^ N + θ - 1) * ((p : ℝ) / q) ^ N =
            x + (θ - 1) * ((p : ℝ) / q) ^ N := by
        calc
          (x * ((q : ℝ) / p) ^ N + θ - 1) * ((p : ℝ) / q) ^ N
              = x * ((((q : ℝ) / p) ^ N) * (((p : ℝ) / q) ^ N)) + (θ - 1) * ((p : ℝ) / q) ^ N := by
                ring
          _ = x + (θ - 1) * ((p : ℝ) / q) ^ N := by rw [hinv_pow N, mul_one]
      rwa [heq] at hmul
    · intro N
      have hfl : (⌊x * ((q : ℝ) / p) ^ N + θ⌋ : ℝ) ≤ x * ((q : ℝ) / p) ^ N + θ :=
        Int.floor_le _
      have hmul := mul_le_mul_of_nonneg_right hfl (pow_nonneg hr_nonneg N)
      have heq :
          (x * ((q : ℝ) / p) ^ N + θ) * ((p : ℝ) / q) ^ N =
            x + θ * ((p : ℝ) / q) ^ N := by
        calc
          (x * ((q : ℝ) / p) ^ N + θ) * ((p : ℝ) / q) ^ N
              = x * ((((q : ℝ) / p) ^ N) * (((p : ℝ) / q) ^ N)) + θ * ((p : ℝ) / q) ^ N := by
                ring
          _ = x + θ * ((p : ℝ) / q) ^ N := by rw [hinv_pow N, mul_one]
      rwa [heq] at hmul
  exact rounding_word_not_kRegular hDP hp hpq hndvd hx
    (m := fun n => ⌊x * ((q : ℝ) / p) ^ n + θ⌋) htend

/-!
## 5. Corollary 3.2: Sharp Dichotomy for the Ceiling Map `m_{n+1} = ⌈q m_n / p⌉`
-/

/-- The ceiling-map orbit `m 0 = m₀`, `m (n + 1) = ⌈q * m n / p⌉`. -/
def ceilingOrbit (p q : ℕ) (m₀ : ℤ) : ℕ → ℤ
  | 0 => m₀
  | n + 1 => ⌈((q : ℚ) * (ceilingOrbit p q m₀ n : ℚ)) / (p : ℚ)⌉

private lemma ceilingOrbit_digit_bounds {p q : ℕ} (hp : 0 < p) (m₀ : ℤ) (n : ℕ) :
    0 ≤ (p : ℤ) * ceilingOrbit p q m₀ (n + 1) - (q : ℤ) * ceilingOrbit p q m₀ n ∧
      (p : ℤ) * ceilingOrbit p q m₀ (n + 1) - (q : ℤ) * ceilingOrbit p q m₀ n ≤ (p : ℤ) - 1 := by
  have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have h1 : ((q : ℚ) * (ceilingOrbit p q m₀ n : ℚ)) / (p : ℚ) ≤
      (ceilingOrbit p q m₀ (n + 1) : ℚ) := Int.le_ceil _
  have h2 : (ceilingOrbit p q m₀ (n + 1) : ℚ) <
      ((q : ℚ) * (ceilingOrbit p q m₀ n : ℚ)) / (p : ℚ) + 1 := Int.ceil_lt_add_one _
  have h1' : (q : ℚ) * (ceilingOrbit p q m₀ n : ℚ) ≤
      (p : ℚ) * (ceilingOrbit p q m₀ (n + 1) : ℚ) := by
    have := mul_le_mul_of_nonneg_left h1 hpQ.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hpQ)] at this
  have h2' : (p : ℚ) * (ceilingOrbit p q m₀ (n + 1) : ℚ) <
      (q : ℚ) * (ceilingOrbit p q m₀ n : ℚ) + (p : ℚ) := by
    have := mul_lt_mul_of_pos_left h2 hpQ
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hpQ), mul_one] at this
    exact this
  have h1Z : (q : ℤ) * ceilingOrbit p q m₀ n ≤ (p : ℤ) * ceilingOrbit p q m₀ (n + 1) := by
    exact_mod_cast h1'
  have h2Z : (p : ℤ) * ceilingOrbit p q m₀ (n + 1) < (q : ℤ) * ceilingOrbit p q m₀ n + (p : ℤ) := by
    exact_mod_cast h2'
  omega

/-- Exact fixed-point characterization for the ceiling map `m_{n+1} = ⌈q m_n / p⌉`. -/
theorem ceilingOrbit_fixed_iff {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (m₀ : ℤ) :
    (∀ n : ℕ, ceilingOrbit p q m₀ n = m₀) ↔
      (-((p : ℤ) - 1) ≤ ((q : ℤ) - p) * m₀ ∧ m₀ ≤ 0) := by
  have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hqp : (0 : ℤ) < (q : ℤ) - (p : ℤ) := by omega
  have hstep1 :
      ceilingOrbit p q m₀ 1 = m₀ ↔ (-((p : ℤ) - 1) ≤ ((q : ℤ) - p) * m₀ ∧ m₀ ≤ 0) := by
    simp only [ceilingOrbit]
    rw [Int.ceil_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : (p : ℚ) * (m₀ : ℚ) - (p : ℚ) < (q : ℚ) * (m₀ : ℚ) := by
        have := mul_lt_mul_of_pos_left h1 hpQ
        rw [mul_sub, mul_one, mul_div_cancel₀ _ (ne_of_gt hpQ)] at this
        exact this
      have h2' : (q : ℚ) * (m₀ : ℚ) ≤ (p : ℚ) * (m₀ : ℚ) := by
        have := mul_le_mul_of_nonneg_left h2 hpQ.le
        rwa [mul_div_cancel₀ _ (ne_of_gt hpQ)] at this
      have h1Z : (p : ℤ) * m₀ - (p : ℤ) < (q : ℤ) * m₀ := by exact_mod_cast h1'
      have h2Z : (q : ℤ) * m₀ ≤ (p : ℤ) * m₀ := by exact_mod_cast h2'
      constructor
      · linarith
      · have hmul : ((q : ℤ) - (p : ℤ)) * m₀ ≤ 0 := by linarith
        nlinarith
    · rintro ⟨h1, h2⟩
      have h1Z : (p : ℤ) * m₀ - (p : ℤ) < (q : ℤ) * m₀ := by linarith
      have h2Z : (q : ℤ) * m₀ ≤ (p : ℤ) * m₀ := by nlinarith
      have h1Q : (p : ℚ) * (m₀ : ℚ) - (p : ℚ) < (q : ℚ) * (m₀ : ℚ) := by exact_mod_cast h1Z
      have h2Q : (q : ℚ) * (m₀ : ℚ) ≤ (p : ℚ) * (m₀ : ℚ) := by exact_mod_cast h2Z
      constructor
      · rw [lt_div_iff₀ hpQ]
        linarith
      · rw [div_le_iff₀ hpQ]
        linarith
  constructor
  · intro hall
    exact hstep1.mp (hall 1)
  · intro hcond n
    have h1 : ceilingOrbit p q m₀ 1 = m₀ := hstep1.mpr hcond
    induction n with
    | zero => rfl
    | succ n ih =>
      show ⌈((q : ℚ) * (ceilingOrbit p q m₀ n : ℚ)) / (p : ℚ)⌉ = m₀
      rw [ih]
      exact h1

/-- **Corollary 3.2 (Ceiling Map Non-`k`-Regularity)**: For `2 ≤ p < q`, `p ∤ q`, and every
non-fixed-point initial value `m₀ ∈ ℤ`, the ceiling-map digit sequence
`d n = p * m (n + 1) - q * m n` is not `k`-regular for any `k ≥ 2`. -/
theorem ceiling_map_not_kRegular (hDP : DualPlaceSpecializationConsistency)
    {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hndvd : ¬ (p ∣ q)) {m₀ : ℤ}
    (hnotfixed : ¬ (-((p : ℤ) - 1) ≤ ((q : ℤ) - p) * m₀ ∧ m₀ ≤ 0)) :
    ∀ k : ℕ, 2 ≤ k →
      ¬ IsKRegular k (fun n =>
        (((p : ℤ) * ceilingOrbit p q m₀ (n + 1) - (q : ℤ) * ceilingOrbit p q m₀ n : ℤ) : ℚ)) := by
  intro k hk hreg
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := lt_trans hp_pos hpq
  have hq_ne : q ≠ 0 := Nat.ne_of_gt hq_pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hqpR : (0 : ℝ) < (q : ℝ) - (p : ℝ) := by
    have : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
    linarith
  have hzero := supercritical_affine_rigidity_int hDP hp_pos hpq hndvd hk hreg
  let m : ℕ → ℤ := ceilingOrbit p q m₀
  let d : ℕ → ℤ := fun n => (p : ℤ) * m (n + 1) - (q : ℤ) * m n
  let r : ℝ := (p : ℝ) / (q : ℝ)
  have hr_nonneg : 0 ≤ r := (div_pos hpR hqR).le
  have hr_lt : r < 1 := (div_lt_one hqR).mpr (by exact_mod_cast hpq)
  have htel : ∀ N : ℕ,
      (m N : ℝ) * r ^ N = (m₀ : ℝ) + (1 / (q : ℝ)) * ∑ n ∈ Finset.range N, (d n : ℝ) * r ^ n := by
    intro N
    have htelQ := telescoping_pq_affine p q hq_ne (fun n => (m n : ℚ)) N
    have htelR :
        ∑ n ∈ Finset.range N, (d n : ℝ) * r ^ n = (q : ℝ) * ((m N : ℝ) * r ^ N - (m₀ : ℝ)) := by
      have := congr_arg (fun x : ℚ => (x : ℝ)) htelQ
      simpa [d, m, r, ceilingOrbit] using this
    rw [htelR]
    field_simp [ne_of_gt hqR]
    ring
  have hlow : ∀ N : ℕ, (m₀ : ℝ) ≤ (m N : ℝ) * r ^ N := by
    intro N
    rw [htel N]
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.range N, (d n : ℝ) * r ^ n := by
      refine Finset.sum_nonneg fun n _ => ?_
      have hd0 : (0 : ℝ) ≤ (d n : ℝ) := by
        exact_mod_cast (ceilingOrbit_digit_bounds hp_pos m₀ n).1
      exact mul_nonneg hd0 (pow_nonneg hr_nonneg n)
    have : 0 ≤ (1 / (q : ℝ)) * ∑ n ∈ Finset.range N, (d n : ℝ) * r ^ n :=
      mul_nonneg (one_div_nonneg.mpr hqR.le) hsum_nn
    linarith
  have hhigh : ∀ N : ℕ, (m N : ℝ) * r ^ N ≤ (m₀ : ℝ) + ((p : ℝ) - 1) / ((q : ℝ) - (p : ℝ)) := by
    intro N
    rw [htel N]
    have hsum_le :
        ∑ n ∈ Finset.range N, (d n : ℝ) * r ^ n ≤
          ((p : ℝ) - 1) * ∑ n ∈ Finset.range N, r ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have hdup : (d n : ℝ) ≤ (p : ℝ) - 1 := by
        exact_mod_cast (ceilingOrbit_digit_bounds hp_pos m₀ n).2
      exact mul_le_mul_of_nonneg_right hdup (pow_nonneg hr_nonneg n)
    have hgeom_le : ∑ n ∈ Finset.range N, r ^ n ≤ (q : ℝ) / ((q : ℝ) - (p : ℝ)) := by
      rw [geom_sum_eq (ne_of_lt hr_lt)]
      have h1r : 1 - r = ((q : ℝ) - (p : ℝ)) / (q : ℝ) := by
        dsimp only [r]
        field_simp [ne_of_gt hqR]
      have hpos_1r : 0 < 1 - r := by linarith
      have hrN : 0 ≤ r ^ N := pow_nonneg hr_nonneg N
      have hle1 : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
        have hne : r - 1 ≠ 0 := by linarith
        have hne' : 1 - r ≠ 0 := by linarith
        field_simp [hne, hne']
        ring
      rw [hle1]
      calc
        (1 - r ^ N) / (1 - r) ≤ 1 / (1 - r) :=
          div_le_div_of_nonneg_right (by linarith) hpos_1r.le
        _ = (q : ℝ) / ((q : ℝ) - (p : ℝ)) := by
          rw [h1r]
          field_simp [ne_of_gt hqR, ne_of_gt hqpR]
    have hp1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      linarith
    have hcomb :
        (1 / (q : ℝ)) * ∑ n ∈ Finset.range N, (d n : ℝ) * r ^ n ≤
          ((p : ℝ) - 1) / ((q : ℝ) - (p : ℝ)) := by
      calc
        (1 / (q : ℝ)) * ∑ n ∈ Finset.range N, (d n : ℝ) * r ^ n
            ≤ (1 / (q : ℝ)) * (((p : ℝ) - 1) * ((q : ℝ) / ((q : ℝ) - (p : ℝ)))) := by
              apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr hqR.le)
              exact le_trans hsum_le (mul_le_mul_of_nonneg_left hgeom_le hp1_nn)
        _ = ((p : ℝ) - 1) / ((q : ℝ) - (p : ℝ)) := by
              field_simp [ne_of_gt hqR, ne_of_gt hqpR]
    linarith
  have hm0_le : (m₀ : ℝ) ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hzero
    (Filter.Eventually.of_forall hlow)
  have hzero_le : 0 ≤ (m₀ : ℝ) + ((p : ℝ) - 1) / ((q : ℝ) - (p : ℝ)) :=
    le_of_tendsto_of_tendsto hzero tendsto_const_nhds (Filter.Eventually.of_forall hhigh)
  have hm0_Z : m₀ ≤ 0 := by exact_mod_cast hm0_le
  have hmulR : 0 ≤ ((q : ℝ) - (p : ℝ)) * (m₀ : ℝ) + ((p : ℝ) - 1) := by
    have := mul_le_mul_of_nonneg_left hzero_le hqpR.le
    rw [mul_zero, mul_add, mul_div_cancel₀ _ (ne_of_gt hqpR)] at this
    exact this
  have hmulZ : -((p : ℤ) - 1) ≤ ((q : ℤ) - (p : ℤ)) * m₀ := by
    have : (0 : ℝ) ≤ ((((q : ℤ) - (p : ℤ)) * m₀ + ((p : ℤ) - 1) : ℤ) : ℝ) := by
      push_cast
      linarith
    have hZ : (0 : ℤ) ≤ ((q : ℤ) - (p : ℤ)) * m₀ + ((p : ℤ) - 1) := by exact_mod_cast this
    linarith
  exact hnotfixed ⟨hmulZ, hm0_Z⟩

/-- Immediate corollary of Corollary 3.2: non-`k`-automaticity for the ceiling-map digit word
(including the base-`3/2` minimal word `g_{3/2}` at `p = 2, q = 3, m₀ = 1`). -/
theorem ceiling_map_not_kAutomatic (hDP : DualPlaceSpecializationConsistency)
    {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hndvd : ¬ (p ∣ q)) {m₀ : ℤ}
    (hnotfixed : ¬ (-((p : ℤ) - 1) ≤ ((q : ℤ) - p) * m₀ ∧ m₀ ≤ 0)) :
    ∀ k : ℕ, 2 ≤ k →
      ¬ IsKAutomatic k (fun n =>
        (((p : ℤ) * ceilingOrbit p q m₀ (n + 1) - (q : ℤ) * ceilingOrbit p q m₀ n : ℤ) : ℚ)) :=
  fun k hk hauto => ceiling_map_not_kRegular hDP hp hpq hndvd hnotfixed k hk
    (isKAutomatic_implies_isKRegular hauto)

/-!
## 6. Corollary 3.3: Sharp Dichotomy for the Floor Map `m_{n+1} = ⌊q m_n / p⌋`
-/

/-- The floor-map orbit `m 0 = m₀`, `m (n + 1) = ⌊q * m n / p⌋`. -/
def floorOrbit (p q : ℕ) (m₀ : ℤ) : ℕ → ℤ
  | 0 => m₀
  | n + 1 => ⌊((q : ℚ) * (floorOrbit p q m₀ n : ℚ)) / (p : ℚ)⌋

private lemma floorOrbit_digit_bounds {p q : ℕ} (hp : 0 < p) (m₀ : ℤ) (n : ℕ) :
    -((p : ℤ) - 1) ≤ (p : ℤ) * floorOrbit p q m₀ (n + 1) - (q : ℤ) * floorOrbit p q m₀ n ∧
      (p : ℤ) * floorOrbit p q m₀ (n + 1) - (q : ℤ) * floorOrbit p q m₀ n ≤ 0 := by
  have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have h1 : ((q : ℚ) * (floorOrbit p q m₀ n : ℚ)) / (p : ℚ) - 1 <
      (floorOrbit p q m₀ (n + 1) : ℚ) := Int.sub_one_lt_floor _
  have h2 : (floorOrbit p q m₀ (n + 1) : ℚ) ≤
      ((q : ℚ) * (floorOrbit p q m₀ n : ℚ)) / (p : ℚ) := Int.floor_le _
  have h1' : (q : ℚ) * (floorOrbit p q m₀ n : ℚ) - (p : ℚ) <
      (p : ℚ) * (floorOrbit p q m₀ (n + 1) : ℚ) := by
    have := mul_lt_mul_of_pos_left h1 hpQ
    rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hpQ), mul_one] at this
    exact this
  have h2' : (p : ℚ) * (floorOrbit p q m₀ (n + 1) : ℚ) ≤
      (q : ℚ) * (floorOrbit p q m₀ n : ℚ) := by
    have := mul_le_mul_of_nonneg_left h2 hpQ.le
    rwa [mul_div_cancel₀ _ (ne_of_gt hpQ)] at this
  have h1Z : (q : ℤ) * floorOrbit p q m₀ n - (p : ℤ) < (p : ℤ) * floorOrbit p q m₀ (n + 1) := by
    exact_mod_cast h1'
  have h2Z : (p : ℤ) * floorOrbit p q m₀ (n + 1) ≤ (q : ℤ) * floorOrbit p q m₀ n := by
    exact_mod_cast h2'
  omega

/-- Exact fixed-point characterization for the floor map `m_{n+1} = ⌊q m_n / p⌋`. -/
theorem floorOrbit_fixed_iff {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (m₀ : ℤ) :
    (∀ n : ℕ, floorOrbit p q m₀ n = m₀) ↔
      (0 ≤ m₀ ∧ ((q : ℤ) - p) * m₀ ≤ (p : ℤ) - 1) := by
  have hpQ : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hqp : (0 : ℤ) < (q : ℤ) - (p : ℤ) := by omega
  have hstep1 :
      floorOrbit p q m₀ 1 = m₀ ↔ (0 ≤ m₀ ∧ ((q : ℤ) - p) * m₀ ≤ (p : ℤ) - 1) := by
    simp only [floorOrbit]
    rw [Int.floor_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : (p : ℚ) * (m₀ : ℚ) ≤ (q : ℚ) * (m₀ : ℚ) := by
        have := mul_le_mul_of_nonneg_left h1 hpQ.le
        rwa [mul_div_cancel₀ _ (ne_of_gt hpQ)] at this
      have h2' : (q : ℚ) * (m₀ : ℚ) < (p : ℚ) * (m₀ : ℚ) + (p : ℚ) := by
        have := mul_lt_mul_of_pos_left h2 hpQ
        rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hpQ), mul_one] at this
        exact this
      have h1Z : (p : ℤ) * m₀ ≤ (q : ℤ) * m₀ := by exact_mod_cast h1'
      have h2Z : (q : ℤ) * m₀ < (p : ℤ) * m₀ + (p : ℤ) := by exact_mod_cast h2'
      constructor
      · have hmul : 0 ≤ ((q : ℤ) - (p : ℤ)) * m₀ := by linarith
        nlinarith
      · linarith
    · rintro ⟨h1, h2⟩
      have h1Z : (p : ℤ) * m₀ ≤ (q : ℤ) * m₀ := by nlinarith
      have h2Z : (q : ℤ) * m₀ < (p : ℤ) * m₀ + (p : ℤ) := by linarith
      have h1Q : (p : ℚ) * (m₀ : ℚ) ≤ (q : ℚ) * (m₀ : ℚ) := by exact_mod_cast h1Z
      have h2Q : (q : ℚ) * (m₀ : ℚ) < (p : ℚ) * (m₀ : ℚ) + (p : ℚ) := by exact_mod_cast h2Z
      constructor
      · rw [le_div_iff₀ hpQ]
        linarith
      · rw [div_lt_iff₀ hpQ]
        linarith
  constructor
  · intro hall
    exact hstep1.mp (hall 1)
  · intro hcond n
    have h1 : floorOrbit p q m₀ 1 = m₀ := hstep1.mpr hcond
    induction n with
    | zero => rfl
    | succ n ih =>
      show ⌊((q : ℚ) * (floorOrbit p q m₀ n : ℚ)) / (p : ℚ)⌋ = m₀
      rw [ih]
      exact h1

/-- **Corollary 3.3 (Floor Map Non-`k`-Regularity)**: For `2 ≤ p < q`, `p ∤ q`, and every
non-fixed-point initial value `m₀ ∈ ℤ`, the floor-map digit sequence
`d n = p * m (n + 1) - q * m n` is not `k`-regular for any `k ≥ 2`. -/
theorem floor_map_not_kRegular (hDP : DualPlaceSpecializationConsistency)
    {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hndvd : ¬ (p ∣ q)) {m₀ : ℤ}
    (hnotfixed : ¬ (0 ≤ m₀ ∧ ((q : ℤ) - p) * m₀ ≤ (p : ℤ) - 1)) :
    ∀ k : ℕ, 2 ≤ k →
      ¬ IsKRegular k (fun n =>
        (((p : ℤ) * floorOrbit p q m₀ (n + 1) - (q : ℤ) * floorOrbit p q m₀ n : ℤ) : ℚ)) := by
  intro k hk hreg
  have hp_pos : 0 < p := by omega
  have hq_pos : 0 < q := lt_trans hp_pos hpq
  have hq_ne : q ≠ 0 := Nat.ne_of_gt hq_pos
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hqpR : (0 : ℝ) < (q : ℝ) - (p : ℝ) := by
    have : (p : ℝ) < (q : ℝ) := by exact_mod_cast hpq
    linarith
  have hzero := supercritical_affine_rigidity_int hDP hp_pos hpq hndvd hk hreg
  let m : ℕ → ℤ := floorOrbit p q m₀
  let d : ℕ → ℤ := fun n => (p : ℤ) * m (n + 1) - (q : ℤ) * m n
  let r : ℝ := (p : ℝ) / (q : ℝ)
  have hr_nonneg : 0 ≤ r := (div_pos hpR hqR).le
  have hr_lt : r < 1 := (div_lt_one hqR).mpr (by exact_mod_cast hpq)
  have htel : ∀ N : ℕ,
      (m N : ℝ) * r ^ N = (m₀ : ℝ) + (1 / (q : ℝ)) * ∑ n ∈ Finset.range N, (d n : ℝ) * r ^ n := by
    intro N
    have htelQ := telescoping_pq_affine p q hq_ne (fun n => (m n : ℚ)) N
    have htelR :
        ∑ n ∈ Finset.range N, (d n : ℝ) * r ^ n = (q : ℝ) * ((m N : ℝ) * r ^ N - (m₀ : ℝ)) := by
      have := congr_arg (fun x : ℚ => (x : ℝ)) htelQ
      simpa [d, m, r, floorOrbit] using this
    rw [htelR]
    field_simp [ne_of_gt hqR]
    ring
  have hhigh : ∀ N : ℕ, (m N : ℝ) * r ^ N ≤ (m₀ : ℝ) := by
    intro N
    rw [htel N]
    have hsum_np : ∑ n ∈ Finset.range N, (d n : ℝ) * r ^ n ≤ 0 := by
      refine Finset.sum_nonpos fun n _ => ?_
      have hd0 : (d n : ℝ) ≤ 0 := by
        exact_mod_cast (floorOrbit_digit_bounds hp_pos m₀ n).2
      exact mul_nonpos_of_nonpos_of_nonneg hd0 (pow_nonneg hr_nonneg n)
    have : (1 / (q : ℝ)) * ∑ n ∈ Finset.range N, (d n : ℝ) * r ^ n ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr hqR.le) hsum_np
    linarith
  have hlow : ∀ N : ℕ, (m₀ : ℝ) - ((p : ℝ) - 1) / ((q : ℝ) - (p : ℝ)) ≤ (m N : ℝ) * r ^ N := by
    intro N
    rw [htel N]
    have hsum_ge :
        -((p : ℝ) - 1) * ∑ n ∈ Finset.range N, r ^ n ≤
          ∑ n ∈ Finset.range N, (d n : ℝ) * r ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ => ?_
      have hdlo : -((p : ℝ) - 1) ≤ (d n : ℝ) := by
        exact_mod_cast (floorOrbit_digit_bounds hp_pos m₀ n).1
      exact mul_le_mul_of_nonneg_right hdlo (pow_nonneg hr_nonneg n)
    have hgeom_le : ∑ n ∈ Finset.range N, r ^ n ≤ (q : ℝ) / ((q : ℝ) - (p : ℝ)) := by
      rw [geom_sum_eq (ne_of_lt hr_lt)]
      have h1r : 1 - r = ((q : ℝ) - (p : ℝ)) / (q : ℝ) := by
        dsimp only [r]
        field_simp [ne_of_gt hqR]
      have hpos_1r : 0 < 1 - r := by linarith
      have hrN : 0 ≤ r ^ N := pow_nonneg hr_nonneg N
      have hle1 : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
        have hne : r - 1 ≠ 0 := by linarith
        have hne' : 1 - r ≠ 0 := by linarith
        field_simp [hne, hne']
        ring
      rw [hle1]
      calc
        (1 - r ^ N) / (1 - r) ≤ 1 / (1 - r) :=
          div_le_div_of_nonneg_right (by linarith) hpos_1r.le
        _ = (q : ℝ) / ((q : ℝ) - (p : ℝ)) := by
          rw [h1r]
          field_simp [ne_of_gt hqR, ne_of_gt hqpR]
    have hp1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
      linarith
    have hcomb :
        -(((p : ℝ) - 1) / ((q : ℝ) - (p : ℝ))) ≤
          (1 / (q : ℝ)) * ∑ n ∈ Finset.range N, (d n : ℝ) * r ^ n := by
      have hneg :
          -((p : ℝ) - 1) * ((q : ℝ) / ((q : ℝ) - (p : ℝ))) ≤
            -((p : ℝ) - 1) * ∑ n ∈ Finset.range N, r ^ n := by
        have := mul_le_mul_of_nonneg_left hgeom_le hp1_nn
        linarith
      calc
        -(((p : ℝ) - 1) / ((q : ℝ) - (p : ℝ)))
            = (1 / (q : ℝ)) * (-((p : ℝ) - 1) * ((q : ℝ) / ((q : ℝ) - (p : ℝ)))) := by
              field_simp [ne_of_gt hqR, ne_of_gt hqpR]
        _ ≤ (1 / (q : ℝ)) * ∑ n ∈ Finset.range N, (d n : ℝ) * r ^ n := by
              apply mul_le_mul_of_nonneg_left (le_trans hneg hsum_ge) (one_div_nonneg.mpr hqR.le)
    linarith
  have hzero_le_m0 : 0 ≤ (m₀ : ℝ) := le_of_tendsto_of_tendsto hzero tendsto_const_nhds
    (Filter.Eventually.of_forall hhigh)
  have hlow_le_zero : (m₀ : ℝ) - ((p : ℝ) - 1) / ((q : ℝ) - (p : ℝ)) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hzero (Filter.Eventually.of_forall hlow)
  have hm0_Z : 0 ≤ m₀ := by exact_mod_cast hzero_le_m0
  have hmulR : ((q : ℝ) - (p : ℝ)) * (m₀ : ℝ) ≤ (p : ℝ) - 1 := by
    have := mul_le_mul_of_nonneg_left hlow_le_zero hqpR.le
    rw [mul_zero, mul_sub, mul_div_cancel₀ _ (ne_of_gt hqpR)] at this
    linarith
  have hmulZ : ((q : ℤ) - (p : ℤ)) * m₀ ≤ (p : ℤ) - 1 := by
    have : ((((q : ℤ) - (p : ℤ)) * m₀ : ℤ) : ℝ) ≤ (((p : ℤ) - 1 : ℤ) : ℝ) := by
      push_cast
      exact hmulR
    exact_mod_cast this
  exact hnotfixed ⟨hm0_Z, hmulZ⟩

/-- Immediate corollary of Corollary 3.3: non-`k`-automaticity for the floor-map digit word. -/
theorem floor_map_not_kAutomatic (hDP : DualPlaceSpecializationConsistency)
    {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hndvd : ¬ (p ∣ q)) {m₀ : ℤ}
    (hnotfixed : ¬ (0 ≤ m₀ ∧ ((q : ℤ) - p) * m₀ ≤ (p : ℤ) - 1)) :
    ∀ k : ℕ, 2 ≤ k →
      ¬ IsKAutomatic k (fun n =>
        (((p : ℤ) * floorOrbit p q m₀ (n + 1) - (q : ℤ) * floorOrbit p q m₀ n : ℤ) : ℚ)) :=
  fun k hk hauto => floor_map_not_kRegular hDP hp hpq hndvd hnotfixed k hk
    (isKAutomatic_implies_isKRegular hauto)

/-!
## 7. Theorem 4: Supercritical Bounded-Discrepancy Rigidity for Generalized Collatz Maps
-/

/-- Generalized compressed Collatz step `T_{q, b}` on `ℤ`. -/
def collatzStep (q : ℕ) (b : ℤ) (m : ℤ) : ℤ :=
  if m % 2 = 0 then m / 2 else (q * m + b) / 2

/-- The `T_{q, b}`-orbit starting at `m₀ ∈ ℤ`. -/
def collatzOrbit (q : ℕ) (b : ℤ) (m₀ : ℤ) : ℕ → ℤ
  | 0 => m₀
  | n + 1 => collatzStep q b (collatzOrbit q b m₀ n)

/-- Parity bit `m mod 2 ∈ {0, 1}` as a natural number. -/
def parityBit (m : ℤ) : ℕ :=
  if m % 2 = 0 then 0 else 1

/-- Parity word `ω(n) = collatzOrbit q b m₀ n mod 2 ∈ {0, 1}`. -/
def parityWord (q : ℕ) (b : ℤ) (m₀ : ℤ) (n : ℕ) : ℕ :=
  parityBit (collatzOrbit q b m₀ n)

private lemma collatzOrbit_add (q : ℕ) (b : ℤ) (m₀ : ℤ) (s t : ℕ) :
    collatzOrbit q b m₀ (s + t) = collatzOrbit q b (collatzOrbit q b m₀ s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.add_succ]
    simp only [collatzOrbit, ih]

private lemma parityBit_le_one (m : ℤ) : parityBit m ≤ 1 := by
  unfold parityBit
  split_ifs <;> omega

private lemma two_mul_collatzStep_rat {q : ℕ} {b : ℤ} (hq_odd : Odd q) (hb_odd : Odd b) (m : ℤ) :
    (2 : ℚ) * (collatzStep q b m : ℚ) =
      (q : ℚ) ^ (parityBit m) * (m : ℚ) + (b : ℚ) * (parityBit m : ℚ) := by
  unfold collatzStep parityBit
  split_ifs with hm
  · have h2m : 2 * (m / 2) = m := by omega
    have h2mQ : (2 : ℚ) * ((m / 2 : ℤ) : ℚ) = (m : ℚ) := by exact_mod_cast h2m
    simpa using h2mQ
  · rcases hq_odd with ⟨kq, rfl⟩
    rcases hb_odd with ⟨kb, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t : ℤ, m = 2 * t + 1 := ⟨m / 2, by omega⟩
    rw [ht]
    have heven : ((2 * kq + 1 : ℕ) : ℤ) * (2 * t + 1) + (2 * kb + 1) =
        2 * ((kq : ℤ) * (2 * t + 1) + t + kb + 1) := by
      push_cast
      ring
    have h2div : 2 * ((((2 * kq + 1 : ℕ) : ℤ) * (2 * t + 1) + (2 * kb + 1)) / 2) =
        ((2 * kq + 1 : ℕ) : ℤ) * (2 * t + 1) + (2 * kb + 1) := by
      rw [heven, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    have h2divQ :
        (2 : ℚ) * (((((2 * kq + 1 : ℕ) : ℤ) * (2 * t + 1) + (2 * kb + 1)) / 2 : ℤ) : ℚ) =
          ((2 * kq + 1 : ℕ) : ℚ) * ((2 * t + 1 : ℤ) : ℚ) + ((2 * kb + 1 : ℤ) : ℚ) := by
      exact_mod_cast h2div
    simpa [pow_one, mul_one] using h2divQ

/-- Exact rational block-telescoping identity for `T_{q, b}` (Equation (5.2) of the paper). -/
theorem collatz_block_telescoping {q L a : ℕ} {b m₀ : ℤ}
    (hq_odd : Odd q) (hb_odd : Odd b) (M : ℕ) :
    ((2 : ℚ) ^ L / (q : ℚ) ^ a) ^ M *
        ((q : ℚ) ^ (- blockDiscrepancy (parityWord q b m₀) L a M)) *
        (collatzOrbit q b m₀ (L * M) : ℚ) - (collatzOrbit q b m₀ 0 : ℚ) =
      ∑ n ∈ Finset.range M,
        collatzBlockCoeff q b (parityWord q b m₀) L a n * ((2 : ℚ) ^ L / (q : ℚ) ^ a) ^ n := by
  let m : ℕ → ℤ := collatzOrbit q b m₀
  let ω : ℕ → ℕ := parityWord q b m₀
  let S : ℕ → ℕ := fun t => ∑ j ∈ Finset.range t, ω j
  let F : ℕ → ℚ := fun t => (2 : ℚ) ^ t / (q : ℚ) ^ (S t) * (m t : ℚ)
  have hq_ne : (q : ℚ) ≠ 0 := by
    rcases hq_odd with ⟨kq, rfl⟩
    exact_mod_cast (by omega : 2 * kq + 1 ≠ 0)
  -- Step 1: One-step telescoping identity
  have hstep : ∀ j : ℕ,
      F (j + 1) - F j =
        (b : ℚ) * (ω j : ℚ) * ((2 : ℚ) ^ j / (q : ℚ) ^ (S (j + 1))) := by
    intro j
    have hSj : S (j + 1) = S j + ω j := by
      dsimp only [S]
      rw [Finset.sum_range_succ]
    have h2m : (2 : ℚ) * (m (j + 1) : ℚ) =
        (q : ℚ) ^ (ω j) * (m j : ℚ) + (b : ℚ) * (ω j : ℚ) :=
      two_mul_collatzStep_rat hq_odd hb_odd (m j)
    dsimp only [F]
    rw [hSj, pow_succ, pow_add]
    have hqS : (q : ℚ) ^ S j ≠ 0 := pow_ne_zero _ hq_ne
    have hqω : (q : ℚ) ^ ω j ≠ 0 := pow_ne_zero _ hq_ne
    calc
      (2 : ℚ) ^ j * 2 / ((q : ℚ) ^ S j * (q : ℚ) ^ ω j) * (m (j + 1) : ℚ) -
          (2 : ℚ) ^ j / (q : ℚ) ^ S j * (m j : ℚ)
          = ((2 : ℚ) ^ j / ((q : ℚ) ^ S j * (q : ℚ) ^ ω j)) *
              ((2 : ℚ) * (m (j + 1) : ℚ) - (q : ℚ) ^ (ω j) * (m j : ℚ)) := by
            field_simp [hqS, hqω]
      _ = ((2 : ℚ) ^ j / ((q : ℚ) ^ S j * (q : ℚ) ^ ω j)) * ((b : ℚ) * (ω j : ℚ)) := by
            rw [h2m]; ring
      _ = (b : ℚ) * (ω j : ℚ) * ((2 : ℚ) ^ j / ((q : ℚ) ^ S j * (q : ℚ) ^ ω j)) := by ring
  -- Step 2: Express `F (L * n)` in block-discrepancy form
  have hF_block : ∀ n : ℕ,
      F (L * n) =
        ((2 : ℚ) ^ L / (q : ℚ) ^ a) ^ n *
          ((q : ℚ) ^ (- blockDiscrepancy ω L a n)) * (m (L * n) : ℚ) := by
    intro n
    dsimp only [F]
    have hexp : -(blockDiscrepancy ω L a n) - (a : ℤ) * (n : ℤ) = -(S (L * n) : ℤ) := by
      dsimp only [blockDiscrepancy, S]
      push_cast
      ring
    have hpow2 : ((2 : ℚ) ^ L) ^ n = (2 : ℚ) ^ (L * n) := by rw [← pow_mul]
    have hq_exp :
        (((q : ℚ) ^ a) ^ n)⁻¹ * (q : ℚ) ^ (- blockDiscrepancy ω L a n) =
          ((q : ℚ) ^ (S (L * n)))⁻¹ := by
      rw [← pow_mul, ← zpow_natCast (q : ℚ) (a * n), ← zpow_neg,
        ← zpow_add₀ hq_ne, ← zpow_natCast (q : ℚ) (S (L * n)), ← zpow_neg]
      congr 1
      push_cast
      linarith
    rw [div_pow, div_eq_mul_inv, hpow2]
    calc
      (2 : ℚ) ^ (L * n) / (q : ℚ) ^ S (L * n) * (m (L * n) : ℚ)
          = (2 : ℚ) ^ (L * n) * ((q : ℚ) ^ S (L * n))⁻¹ * (m (L * n) : ℚ) := by
            rw [div_eq_mul_inv]
      _ = (2 : ℚ) ^ (L * n) * ((((q : ℚ) ^ a) ^ n)⁻¹ * (q : ℚ) ^ (- blockDiscrepancy ω L a n)) *
            (m (L * n) : ℚ) := by
            rw [hq_exp]
      _ = (2 : ℚ) ^ (L * n) * (((q : ℚ) ^ a) ^ n)⁻¹ * (q : ℚ) ^ (- blockDiscrepancy ω L a n) *
            (m (L * n) : ℚ) := by ring
  -- Step 3: Single-block sum identity
  have hblock : ∀ n : ℕ,
      F (L * (n + 1)) - F (L * n) =
        collatzBlockCoeff q b ω L a n * ((2 : ℚ) ^ L / (q : ℚ) ^ a) ^ n := by
    intro n
    have hsum_F :
        ∑ r ∈ Finset.range L, (F (L * n + r + 1) - F (L * n + r)) =
          F (L * (n + 1)) - F (L * n) := by
      have htel := Finset.sum_range_sub (fun r => F (L * n + r)) L
      simpa [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using htel
    rw [← hsum_F]
    simp_rw [hstep]
    unfold collatzBlockCoeff
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hS_split :
        (S (L * n + r + 1) : ℤ) =
          (a : ℤ) * (n : ℤ) +
            (blockDiscrepancy ω L a n + ∑ u ∈ Finset.range (r + 1), (ω (L * n + u) : ℤ)) := by
      dsimp only [S, blockDiscrepancy]
      rw [Nat.add_assoc, Finset.sum_range_add]
      push_cast
      ring
    have hq_split :
        (q : ℚ) ^ (S (L * n + r + 1)) =
          ((q : ℚ) ^ a) ^ n *
            (q : ℚ) ^ (blockDiscrepancy ω L a n + ∑ u ∈ Finset.range (r + 1), (ω (L * n + u) : ℤ)) := by
      rw [← zpow_natCast (q : ℚ) (S (L * n + r + 1)), hS_split, zpow_add₀ hq_ne]
      congr 1
      rw [← pow_mul, ← zpow_natCast]
      congr 1
    have h2_split : (2 : ℚ) ^ (L * n + r) = (2 : ℚ) ^ r * ((2 : ℚ) ^ L) ^ n := by
      rw [pow_add, pow_mul, mul_comm]
    rw [hq_split, h2_split, div_pow]
    have hq1 : ((q : ℚ) ^ a) ^ n ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hq_ne)
    have hq2 : (q : ℚ) ^ (blockDiscrepancy ω L a n + ∑ u ∈ Finset.range (r + 1), (ω (L * n + u) : ℤ)) ≠ 0 :=
      zpow_ne_zero _ hq_ne
    field_simp [hq1, hq2]
  -- Step 4: Sum over `M` blocks
  have hF0 : F 0 = (m 0 : ℚ) := by simp [F, S]
  rw [← hF_block M, ← hF0]
  have hsum_M :
      ∑ n ∈ Finset.range M, (F (L * (n + 1)) - F (L * n)) = F (L * M) - F 0 := by
    have := Finset.sum_range_sub (fun n => F (L * n)) M
    simpa using this
  rw [← hsum_M]
  exact Finset.sum_congr rfl fun n _ => hblock n

/-- Shared core of Theorem 4(a)–(b): under the supercriticality, bounded-discrepancy, and
`k`-automaticity hypotheses plus `DualPlaceSpecializationConsistency`, the real block series
`∑ c_n α^n` converges to `-m₀` in `ℝ`. -/
private lemma collatz_real_hasSum_neg_m0 (hDP : DualPlaceSpecializationConsistency)
    {q L a k : ℕ} {b m₀ : ℤ}
    (hq_odd : Odd q) (hq3 : 3 ≤ q) (hb_odd : Odd b)
    (hL : 1 ≤ L) (ha : 1 ≤ a) (hsuper : 2 ^ L < q ^ a) (hk : 2 ≤ k)
    (hω : IsKAutomatic k (parityWord q b m₀))
    {E : ℕ} (hbound : ∀ n : ℕ, |blockDiscrepancy (parityWord q b m₀) L a n| ≤ (E : ℤ)) :
    HasSum
      (fun n : ℕ =>
        (collatzBlockCoeff q b (parityWord q b m₀) L a n : ℝ) *
          (((2 : ℚ) ^ L / (q : ℚ) ^ a : ℚ) : ℝ) ^ n)
      (-(m₀ : ℝ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ω : ℕ → ℕ := parityWord q b m₀
  let c : ℕ → ℚ := collatzBlockCoeff q b ω L a
  let α : ℚ := (2 : ℚ) ^ L / (q : ℚ) ^ a
  have hq_ndvd2 : ¬ (2 ∣ q) := Nat.not_even_iff_odd.mpr hq_odd |> fun h hd => h (even_iff_two_dvd.mpr hd)
  have hq_norm2 : padicNorm 2 (q : ℚ) = 1 := by
    exact_mod_cast (padicNorm.nat_eq_one_iff (p := 2) q).mpr hq_ndvd2
  have h2_norm : padicNorm 2 (2 : ℚ) = (2 : ℚ)⁻¹ := by
    simpa using padicNorm.padicNorm_p_of_prime (p := 2)
  have hα_ne : α ≠ 0 := div_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by exact_mod_cast (by omega : q ≠ 0)))
  have hα_padic_eq : padicNorm 2 α = ((2 : ℚ)⁻¹) ^ L := by
    dsimp only [α]
    rw [padicNorm.div, padicNorm_pow, padicNorm_pow, h2_norm,
      hq_norm2, one_pow, div_one]
  have hα_padic : (padicNorm 2 α : ℝ) < 1 := by
    rw [hα_padic_eq]
    have hq_lt : ((2 : ℚ)⁻¹) ^ L < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) (by omega : L ≠ 0)
    exact_mod_cast hq_lt
  have hα_real_pos : (0 : ℝ) < (α : ℝ) := by
    dsimp only [α]; push_cast
    exact div_pos (pow_pos (by norm_num) L) (pow_pos (by exact_mod_cast (by omega : 0 < q)) a)
  have hα_real_lt : (α : ℝ) < 1 := by
    dsimp only [α]; push_cast
    rw [div_lt_one (pow_pos (by exact_mod_cast (by omega : 0 < q)) a)]
    exact_mod_cast hsuper
  have hα_abs : |(α : ℝ)| < 1 := by
    rw [abs_of_pos hα_real_pos]
    exact hα_real_lt
  -- Step 1: `c` is `k`-automatic, hence `k`-regular, hence scalar `k`-Mahler and unit-disk convergent at `2` and `∞`
  have hc_auto : IsKAutomatic k c := collatz_block_coeff_kAutomatic hk hL q b hω hbound
  have hc_reg : IsKRegular k c := isKAutomatic_implies_isKRegular hc_auto
  obtain ⟨deg, A, _, hA0, _, hArel⟩ := kRegular_exists_scalar_mahler hk hc_reg
  have hmahler : ∃ deg' : ℕ, HasMahlerRelOfOrder k (mkSeries c) deg' :=
    ⟨deg, A, ⟨0, hA0⟩, hArel⟩
  have hpadic_disk :
      ∃ R_p : ℝ, 0 < R_p ∧ (padicNorm 2 α : ℝ) < min R_p 1 ∧
        ∀ r : ℝ, 0 ≤ r → r < R_p →
          Filter.Tendsto (fun n : ℕ => (padicNorm 2 (c n) : ℝ) * r ^ n) Filter.atTop (nhds 0) :=
    ⟨1, zero_lt_one, by rw [min_self]; exact hα_padic,
      poly_growth_tendsto_padic (kRegular_ultrametric_poly_growth hk hc_reg 2)⟩
  have hreal_disk :
      ∃ R_inf : ℝ, 0 < R_inf ∧ |(α : ℝ)| < min R_inf 1 ∧
        ∀ r : ℝ, 0 ≤ r → r < R_inf →
          Summable (fun n : ℕ => |(c n : ℝ)| * r ^ n) :=
    ⟨1, zero_lt_one, by rw [min_self]; exact hα_abs,
      poly_growth_summable_abs_real (kRegular_archimedean_poly_growth hk hc_reg)⟩
  -- Step 2: `2`-adic convergence to `-m₀` in `ℚ_[2]`
  have hc_norm2 : ∀ n : ℕ, padicNorm 2 (c n) ≤ 1 := by
    intro n
    dsimp only [c, collatzBlockCoeff]
    rw [padicNorm.mul]
    have hb_le : padicNorm 2 (b : ℚ) ≤ 1 := padicNorm.of_int b
    have hsum_le :
        padicNorm 2 (∑ r ∈ Finset.range L,
          (ω (L * n + r) : ℚ) *
            ((2 : ℚ) ^ r /
              (q : ℚ) ^ (blockDiscrepancy ω L a n + ∑ u ∈ Finset.range (r + 1), (ω (L * n + u) : ℤ)))) ≤ 1 := by
      refine padicNorm_sum_le (Finset.range L) _ zero_le_one fun r _ => ?_
      rw [padicNorm.mul, padicNorm.div, padicNorm_pow,
        padicNorm_zpow_of_eq_one hq_norm2, div_one]
      have hω_le : padicNorm 2 (ω (L * n + r) : ℚ) ≤ 1 := padicNorm.of_nat _
      have h2_le : (padicNorm 2 (2 : ℚ)) ^ r ≤ 1 :=
        pow_le_one₀ (padicNorm.nonneg _) (by rw [h2_norm]; norm_num)
      calc
        padicNorm 2 (ω (L * n + r) : ℚ) * (padicNorm 2 (2 : ℚ)) ^ r ≤ 1 * 1 :=
          mul_le_mul hω_le h2_le (pow_nonneg (padicNorm.nonneg _) _) zero_le_one
        _ = 1 := one_mul 1
    calc
      padicNorm 2 (b : ℚ) * _ ≤ 1 * 1 := mul_le_mul hb_le hsum_le (padicNorm.nonneg _) zero_le_one
      _ = 1 := one_mul 1
  let f2 : ℕ → ℚ_[2] := fun n => ((c n : ℚ) : ℚ_[2]) * ((α : ℚ) : ℚ_[2]) ^ n
  let r2 : ℝ := (padicNorm 2 α : ℝ)
  have hr2_nn : 0 ≤ r2 := by dsimp only [r2]; exact_mod_cast padicNorm.nonneg α
  have hf2_sum : Summable f2 := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hr2_nn hα_padic) fun n => ?_
    dsimp only [f2]
    rw [norm_mul, norm_pow, Padic.eq_padicNorm, Padic.eq_padicNorm]
    have hcR : (padicNorm 2 (c n) : ℝ) ≤ 1 := by exact_mod_cast hc_norm2 n
    calc
      (padicNorm 2 (c n) : ℝ) * r2 ^ n ≤ 1 * r2 ^ n :=
        mul_le_mul_of_nonneg_right hcR (pow_nonneg hr2_nn n)
      _ = r2 ^ n := one_mul _
  have hpartial2 : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, f2 n =
        (((α ^ M * (q : ℚ) ^ (- blockDiscrepancy ω L a M) *
          (collatzOrbit q b m₀ (L * M) : ℚ) : ℚ) : ℚ_[2])) + (((-(m₀ : ℚ) : ℚ) : ℚ_[2])) := by
    intro M
    have hcast :
        ∑ n ∈ Finset.range M, f2 n = (((∑ n ∈ Finset.range M, c n * α ^ n : ℚ) : ℚ_[2])) := by
      simp only [f2, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow]
    rw [hcast, ← collatz_block_telescoping hq_odd hb_odd M]
    have hm0eq : collatzOrbit q b m₀ 0 = m₀ := rfl
    rw [hm0eq, sub_eq_add_neg, Rat.cast_add]
  have hrem2 :
      Filter.Tendsto
        (fun M : ℕ =>
          (((α ^ M * (q : ℚ) ^ (- blockDiscrepancy ω L a M) *
            (collatzOrbit q b m₀ (L * M) : ℚ) : ℚ) : ℚ_[2])))
        Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr2_nn hα_padic)
    intro M
    rw [Padic.eq_padicNorm, padicNorm.mul, padicNorm.mul, padicNorm_pow,
      padicNorm_zpow_of_eq_one hq_norm2, mul_one, Rat.cast_mul, Rat.cast_pow]
    have hm_le : (padicNorm 2 (collatzOrbit q b m₀ (L * M) : ℚ) : ℝ) ≤ 1 := by
      exact_mod_cast padicNorm.of_int (p := 2) (collatzOrbit q b m₀ (L * M))
    calc
      r2 ^ M * (padicNorm 2 (collatzOrbit q b m₀ (L * M) : ℚ) : ℝ) ≤ r2 ^ M * 1 :=
        mul_le_mul_of_nonneg_left hm_le (pow_nonneg hr2_nn M)
      _ = r2 ^ M := mul_one _
  have htend2 :
      Filter.Tendsto (fun M : ℕ => ∑ n ∈ Finset.range M, f2 n)
        Filter.atTop (nhds (((-(m₀ : ℚ) : ℚ) : ℚ_[2]))) := by
    simp_rw [hpartial2]
    simpa using hrem2.add_const (((-(m₀ : ℚ) : ℚ) : ℚ_[2]))
  have hpadic_hasSum : HasSum f2 (((-(m₀ : ℚ) : ℚ) : ℚ_[2])) :=
    hasSum_of_summable_of_tendsto_range hf2_sum htend2
  have _ := hq3
  have _ := ha
  -- Step 3: Invoke Theorem 2 (`hDP`)
  simpa [c, α, ω] using hDP 2 k hk c α (-(m₀ : ℚ)) hmahler hpadic_disk hreal_disk hα_ne hpadic_hasSum

/-- **Theorem 4(a) (Supercritical Bounded-Discrepancy Collatz Rigidity — General Odd `b`)**:
Under `DualPlaceSpecializationConsistency`, any supercritical (`2^L < q^a`) `k`-automatic
parity orbit of `T_{q, b}` (`q ≥ 3` odd, `b` odd) with uniformly bounded block discrepancy
`|e(n)| ≤ E` is uniformly bounded and eventually periodic. -/
theorem generalized_collatz_rigidity_a (hDP : DualPlaceSpecializationConsistency)
    {q L a k : ℕ} {b m₀ : ℤ}
    (hq_odd : Odd q) (hq3 : 3 ≤ q) (hb_odd : Odd b)
    (hL : 1 ≤ L) (ha : 1 ≤ a) (haL : a ≤ L) (hsuper : 2 ^ L < q ^ a) (hk : 2 ≤ k)
    (hω : IsKAutomatic k (parityWord q b m₀))
    (hbound : ∃ E : ℕ, ∀ n : ℕ, |blockDiscrepancy (parityWord q b m₀) L a n| ≤ (E : ℤ)) :
    (∃ B : ℕ, ∀ n : ℕ, |collatzOrbit q b m₀ n| ≤ (B : ℤ)) ∧
      (∃ N₀ P : ℕ, 0 < P ∧ ∀ n ≥ N₀, collatzOrbit q b m₀ (n + P) = collatzOrbit q b m₀ n) := by
  rcases hbound with ⟨E, hE⟩
  let ω : ℕ → ℕ := parityWord q b m₀
  let c : ℕ → ℚ := collatzBlockCoeff q b ω L a
  let α : ℚ := (2 : ℚ) ^ L / (q : ℚ) ^ a
  have hsum : HasSum (fun n : ℕ => (c n : ℝ) * (α : ℝ) ^ n) (-(m₀ : ℝ)) :=
    collatz_real_hasSum_neg_m0 hDP hq_odd hq3 hb_odd hL ha hsuper hk hω hE
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqR_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hαR_pos : (0 : ℝ) < (α : ℝ) := by
    dsimp only [α]; push_cast
    exact div_pos (pow_pos (by norm_num) L) (pow_pos hqR_pos a)
  have hαR_lt : (α : ℝ) < 1 := by
    dsimp only [α]; push_cast
    rw [div_lt_one (pow_pos hqR_pos a)]
    exact_mod_cast hsuper
  -- Uniform archimedean bound `|c n| ≤ Cmax`
  let Cmax : ℝ := |(b : ℝ)| * (L : ℝ) * ((2 : ℝ) ^ L * (q : ℝ) ^ E)
  have hCmax_nn : 0 ≤ Cmax := by positivity
  have hc_bound : ∀ n : ℕ, |(c n : ℝ)| ≤ Cmax := by
    intro n
    dsimp only [c, collatzBlockCoeff]
    push_cast
    rw [abs_mul]
    have hsum_abs :
        |∑ r ∈ Finset.range L,
            (ω (L * n + r) : ℝ) *
              ((2 : ℝ) ^ r /
                (q : ℝ) ^ (blockDiscrepancy ω L a n + ∑ u ∈ Finset.range (r + 1), (ω (L * n + u) : ℤ)))| ≤
          (L : ℝ) * ((2 : ℝ) ^ L * (q : ℝ) ^ E) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hconst :
          (L : ℝ) * ((2 : ℝ) ^ L * (q : ℝ) ^ E) =
            ∑ _r ∈ Finset.range L, ((2 : ℝ) ^ L * (q : ℝ) ^ E) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hconst]
      refine Finset.sum_le_sum fun r hr => ?_
      have hrL : r < L := Finset.mem_range.mp hr
      have hω_nn : (0 : ℝ) ≤ (ω (L * n + r) : ℝ) := Nat.cast_nonneg _
      have hω_le1 : (ω (L * n + r) : ℝ) ≤ 1 := by
        exact_mod_cast parityBit_le_one (collatzOrbit q b m₀ (L * n + r))
      have hqpow_pos :
          (0 : ℝ) < (q : ℝ) ^ (blockDiscrepancy ω L a n + ∑ u ∈ Finset.range (r + 1), (ω (L * n + u) : ℤ)) :=
        zpow_pos hqR_pos _
      have hterm_nn :
          (0 : ℝ) ≤ (ω (L * n + r) : ℝ) *
            ((2 : ℝ) ^ r /
              (q : ℝ) ^ (blockDiscrepancy ω L a n + ∑ u ∈ Finset.range (r + 1), (ω (L * n + u) : ℤ))) :=
        mul_nonneg hω_nn (div_nonneg (pow_nonneg (by norm_num) r) hqpow_pos.le)
      rw [abs_of_nonneg hterm_nn]
      have hexp_ge : -(E : ℤ) ≤
          blockDiscrepancy ω L a n + ∑ u ∈ Finset.range (r + 1), (ω (L * n + u) : ℤ) := by
        have h1 : -(E : ℤ) ≤ blockDiscrepancy ω L a n := (abs_le.mp (hE n)).1
        have h2 : (0 : ℤ) ≤ ∑ u ∈ Finset.range (r + 1), (ω (L * n + u) : ℤ) :=
          Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
        linarith
      have hq_inv :
          ((q : ℝ) ^ (blockDiscrepancy ω L a n + ∑ u ∈ Finset.range (r + 1), (ω (L * n + u) : ℤ)))⁻¹ ≤
            (q : ℝ) ^ E := by
        have hpow_ge : (q : ℝ) ^ (-(E : ℤ)) ≤
            (q : ℝ) ^ (blockDiscrepancy ω L a n + ∑ u ∈ Finset.range (r + 1), (ω (L * n + u) : ℤ)) :=
          zpow_le_zpow_right₀ hqR_ge1 hexp_ge
        have hpos_neg : (0 : ℝ) < (q : ℝ) ^ (-(E : ℤ)) := zpow_pos hqR_pos _
        have hinv := inv_anti₀ hpos_neg hpow_ge
        simpa [zpow_neg, zpow_natCast] using hinv
      have h2_le : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ L := pow_le_pow_right₀ (by norm_num) hrL.le
      calc
        (ω (L * n + r) : ℝ) *
            ((2 : ℝ) ^ r /
              (q : ℝ) ^ (blockDiscrepancy ω L a n + ∑ u ∈ Finset.range (r + 1), (ω (L * n + u) : ℤ)))
            ≤ 1 * ((2 : ℝ) ^ r * ((q : ℝ) ^ (blockDiscrepancy ω L a n + ∑ u ∈ Finset.range (r + 1), (ω (L * n + u) : ℤ)))⁻¹) := by
              rw [div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_right hω_le1 (mul_nonneg (pow_nonneg (by norm_num) r) (inv_nonneg.mpr hqpow_pos.le))
        _ ≤ (2 : ℝ) ^ L * (q : ℝ) ^ E := by
              rw [one_mul]
              exact mul_le_mul h2_le hq_inv (inv_nonneg.mpr hqpow_pos.le) (pow_nonneg (by norm_num) L)
    calc
      |(b : ℝ)| * |∑ r ∈ Finset.range L, _| ≤ |(b : ℝ)| * ((L : ℝ) * ((2 : ℝ) ^ L * (q : ℝ) ^ E)) :=
        mul_le_mul_of_nonneg_left hsum_abs (abs_nonneg _)
      _ = Cmax := by dsimp only [Cmax]; ring
  -- Tail cancellation gives uniform bound on `|m (L * M)|`
  let Rbound : ℝ := (q : ℝ) ^ E * (Cmax * (1 - (α : ℝ))⁻¹)
  let B : ℕ := Nat.ceil Rbound
  have hB : ∀ M : ℕ, |collatzOrbit q b m₀ (L * M)| ≤ (B : ℤ) := by
    intro M
    have hsplit := hsum.summable.sum_add_tsum_nat_add M
    rw [hsum.tsum_eq] at hsplit
    have htelQ := collatz_block_telescoping (q := q) (L := L) (a := a) (b := b) (m₀ := m₀)
      hq_odd hb_odd M
    have htelR :
        (α : ℝ) ^ M * (q : ℝ) ^ (- blockDiscrepancy ω L a M) *
            (collatzOrbit q b m₀ (L * M) : ℝ) - (m₀ : ℝ) =
          ∑ n ∈ Finset.range M, (c n : ℝ) * (α : ℝ) ^ n := by
      have := congr_arg (fun x : ℚ => (x : ℝ)) htelQ
      have hm0eq : collatzOrbit q b m₀ 0 = m₀ := rfl
      rw [hm0eq] at this
      simpa [c, α, ω] using this
    have htail_eq :
        (α : ℝ) ^ M * (q : ℝ) ^ (- blockDiscrepancy ω L a M) *
            (collatzOrbit q b m₀ (L * M) : ℝ) =
          - ∑' n : ℕ, (c (n + M) : ℝ) * (α : ℝ) ^ (n + M) := by
      linarith
    have htail_factor :
        ∑' n : ℕ, (c (n + M) : ℝ) * (α : ℝ) ^ (n + M) =
          (α : ℝ) ^ M * ∑' n : ℕ, (c (n + M) : ℝ) * (α : ℝ) ^ n := by
      rw [← tsum_mul_left]
      congr 1
      funext n
      rw [pow_add]
      ring
    rw [htail_factor] at htail_eq
    have hαM_ne : (α : ℝ) ^ M ≠ 0 := pow_ne_zero M (ne_of_gt hαR_pos)
    have hcancel :
        (q : ℝ) ^ (- blockDiscrepancy ω L a M) * (collatzOrbit q b m₀ (L * M) : ℝ) =
          - ∑' n : ℕ, (c (n + M) : ℝ) * (α : ℝ) ^ n := by
      apply mul_left_cancel₀ hαM_ne
      calc
        (α : ℝ) ^ M * ((q : ℝ) ^ (- blockDiscrepancy ω L a M) * (collatzOrbit q b m₀ (L * M) : ℝ))
            = (α : ℝ) ^ M * (q : ℝ) ^ (- blockDiscrepancy ω L a M) *
                (collatzOrbit q b m₀ (L * M) : ℝ) := by ring
        _ = - ((α : ℝ) ^ M * ∑' n : ℕ, (c (n + M) : ℝ) * (α : ℝ) ^ n) := htail_eq
        _ = (α : ℝ) ^ M * (- ∑' n : ℕ, (c (n + M) : ℝ) * (α : ℝ) ^ n) := by ring
    have hm_eq :
        (collatzOrbit q b m₀ (L * M) : ℝ) =
          - ((q : ℝ) ^ (blockDiscrepancy ω L a M) * ∑' n : ℕ, (c (n + M) : ℝ) * (α : ℝ) ^ n) := by
      have hmul := congr_arg (fun x : ℝ => (q : ℝ) ^ (blockDiscrepancy ω L a M) * x) hcancel
      have hinv : (q : ℝ) ^ (blockDiscrepancy ω L a M) * (q : ℝ) ^ (- blockDiscrepancy ω L a M) = 1 := by
        rw [← zpow_add₀ (ne_of_gt hqR_pos), add_neg_cancel, zpow_zero]
      calc
        (collatzOrbit q b m₀ (L * M) : ℝ)
            = ((q : ℝ) ^ (blockDiscrepancy ω L a M) * (q : ℝ) ^ (- blockDiscrepancy ω L a M)) *
                (collatzOrbit q b m₀ (L * M) : ℝ) := by rw [hinv, one_mul]
        _ = (q : ℝ) ^ (blockDiscrepancy ω L a M) *
              ((q : ℝ) ^ (- blockDiscrepancy ω L a M) * (collatzOrbit q b m₀ (L * M) : ℝ)) := by ring
        _ = (q : ℝ) ^ (blockDiscrepancy ω L a M) * (- ∑' n : ℕ, (c (n + M) : ℝ) * (α : ℝ) ^ n) := hmul
        _ = - ((q : ℝ) ^ (blockDiscrepancy ω L a M) * ∑' n : ℕ, (c (n + M) : ℝ) * (α : ℝ) ^ n) := by ring
    have hgeom_M : Summable (fun n : ℕ => Cmax * (α : ℝ) ^ n) :=
      (summable_geometric_of_lt_one hαR_pos.le hαR_lt).mul_left Cmax
    have hnorm_sum : Summable (fun n : ℕ => ‖(c (n + M) : ℝ) * (α : ℝ) ^ n‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hgeom_M
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hαR_pos]
      exact mul_le_mul_of_nonneg_right (hc_bound (n + M)) (pow_nonneg hαR_pos.le n)
    have htsum_abs :
        |∑' n : ℕ, (c (n + M) : ℝ) * (α : ℝ) ^ n| ≤ Cmax * (1 - (α : ℝ))⁻¹ := by
      calc
        |∑' n : ℕ, (c (n + M) : ℝ) * (α : ℝ) ^ n|
            = ‖∑' n : ℕ, (c (n + M) : ℝ) * (α : ℝ) ^ n‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∑' n : ℕ, ‖(c (n + M) : ℝ) * (α : ℝ) ^ n‖ := norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' n : ℕ, Cmax * (α : ℝ) ^ n := by
            refine hnorm_sum.tsum_le_tsum (fun n => ?_) hgeom_M
            rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hαR_pos]
            exact mul_le_mul_of_nonneg_right (hc_bound (n + M)) (pow_nonneg hαR_pos.le n)
        _ = Cmax * ∑' n : ℕ, (α : ℝ) ^ n := tsum_mul_left
        _ = Cmax * (1 - (α : ℝ))⁻¹ := by rw [tsum_geometric_of_lt_one hαR_pos.le hαR_lt]
    have hq_eM : (q : ℝ) ^ (blockDiscrepancy ω L a M) ≤ (q : ℝ) ^ E := by
      have hle : blockDiscrepancy ω L a M ≤ (E : ℤ) := (abs_le.mp (hE M)).2
      simpa [zpow_natCast] using zpow_le_zpow_right₀ hqR_ge1 hle
    have hm_absR : |(collatzOrbit q b m₀ (L * M) : ℝ)| ≤ (B : ℝ) := by
      rw [hm_eq, abs_neg, abs_mul, abs_of_pos (zpow_pos hqR_pos _)]
      calc
        (q : ℝ) ^ (blockDiscrepancy ω L a M) * |∑' n : ℕ, (c (n + M) : ℝ) * (α : ℝ) ^ n|
            ≤ (q : ℝ) ^ E * (Cmax * (1 - (α : ℝ))⁻¹) :=
          mul_le_mul hq_eM htsum_abs (abs_nonneg _) (pow_nonneg hqR_pos.le E)
        _ ≤ (B : ℝ) := Nat.le_ceil Rbound
    have hm_absR' : ((|collatzOrbit q b m₀ (L * M)| : ℤ) : ℝ) ≤ ((B : ℤ) : ℝ) := by
      simpa using hm_absR
    exact_mod_cast hm_absR'
  -- Pigeonhole + determinism yields eventual periodicity
  have hper : ∃ N₀ P : ℕ, 0 < P ∧ ∀ n ≥ N₀, collatzOrbit q b m₀ (n + P) = collatzOrbit q b m₀ n := by
    let box : Set ℤ := Set.Icc (-(B : ℤ)) (B : ℤ)
    have hbox_fin : box.Finite := Set.finite_Icc _ _
    have : Finite box := hbox_fin.to_subtype
    let f : ℕ → box := fun M => ⟨collatzOrbit q b m₀ (L * M), abs_le.mp (hB M)⟩
    obtain ⟨M₁, M₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hm_eq : collatzOrbit q b m₀ (L * M₁) = collatzOrbit q b m₀ (L * M₂) :=
      congr_arg Subtype.val heq
    have hex_lt : ∃ i j : ℕ, i < j ∧ collatzOrbit q b m₀ (L * i) = collatzOrbit q b m₀ (L * j) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨M₁, M₂, hlt, hm_eq⟩
      · exact ⟨M₂, M₁, hgt, hm_eq.symm⟩
    rcases hex_lt with ⟨i, j, hij, hij_eq⟩
    refine ⟨L * i, L * (j - i), Nat.mul_pos (by omega) (Nat.sub_pos_of_lt hij), ?_⟩
    intro n hn
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hNP : L * i + L * (j - i) = L * j := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hij.le]
    calc
      collatzOrbit q b m₀ (L * i + t + L * (j - i))
          = collatzOrbit q b m₀ ((L * i + L * (j - i)) + t) := by congr 1; ring
      _ = collatzOrbit q b m₀ (L * j + t) := by rw [hNP]
      _ = collatzOrbit q b (collatzOrbit q b m₀ (L * j)) t := collatzOrbit_add q b m₀ (L * j) t
      _ = collatzOrbit q b (collatzOrbit q b m₀ (L * i)) t := by rw [hij_eq]
      _ = collatzOrbit q b m₀ (L * i + t) := (collatzOrbit_add q b m₀ (L * i) t).symm
  -- Full-orbit uniform boundedness from eventual periodicity
  have hfull_bound : ∃ B_full : ℕ, ∀ n : ℕ, |collatzOrbit q b m₀ n| ≤ (B_full : ℤ) := by
    rcases hper with ⟨N₀, P, hP, hper_eq⟩
    refine ⟨(Finset.range (N₀ + P)).sup (fun i => (collatzOrbit q b m₀ i).natAbs), ?_⟩
    have hshift : ∀ (m r : ℕ), collatzOrbit q b m₀ (N₀ + r + P * m) = collatzOrbit q b m₀ (N₀ + r) := by
      intro m r
      induction m with
      | zero => simp
      | succ m ih =>
        have hrew : N₀ + r + P * (m + 1) = (N₀ + r + P * m) + P := by ring
        rw [hrew, hper_eq _ (by omega), ih]
    intro n
    have hex_i : ∃ i < N₀ + P, collatzOrbit q b m₀ n = collatzOrbit q b m₀ i := by
      by_cases hn : n < N₀
      · exact ⟨n, by omega, rfl⟩
      · refine ⟨N₀ + (n - N₀) % P, by have := Nat.mod_lt (n - N₀) hP; omega, ?_⟩
        have hdiv : n = N₀ + (n - N₀) % P + P * ((n - N₀) / P) := by
          have := Nat.div_add_mod (n - N₀) P
          omega
        conv_lhs => rw [hdiv]
        exact hshift ((n - N₀) / P) ((n - N₀) % P)
    rcases hex_i with ⟨i, hi, heq⟩
    rw [heq, Int.abs_eq_natAbs]
    exact_mod_cast
      (Finset.le_sup (f := fun j => (collatzOrbit q b m₀ j).natAbs) (Finset.mem_range.mpr hi))
  have _ := haL
  exact ⟨hfull_bound, hper⟩

/-- **Theorem 4(b) (No Supercritical Bounded-Discrepancy `k`-Automatic Orbit when `m₀ * b > 0`)**:
Under `DualPlaceSpecializationConsistency` and the hypotheses of Theorem 4(a), if `0 < m₀ * b`
(covering both `m₀ > 0, b > 0` and `m₀ < 0, b < 0`), no such orbit exists. -/
theorem generalized_collatz_rigidity_b (hDP : DualPlaceSpecializationConsistency)
    {q L a k : ℕ} {b m₀ : ℤ}
    (hq_odd : Odd q) (hq3 : 3 ≤ q) (hb_odd : Odd b)
    (hL : 1 ≤ L) (ha : 1 ≤ a) (haL : a ≤ L) (hsuper : 2 ^ L < q ^ a) (hk : 2 ≤ k)
    (hω : IsKAutomatic k (parityWord q b m₀))
    (hbound : ∃ E : ℕ, ∀ n : ℕ, |blockDiscrepancy (parityWord q b m₀) L a n| ≤ (E : ℤ))
    (hsign : 0 < m₀ * b) : False := by
  rcases hbound with ⟨E, hE⟩
  let ω : ℕ → ℕ := parityWord q b m₀
  let c : ℕ → ℚ := collatzBlockCoeff q b ω L a
  let α : ℚ := (2 : ℚ) ^ L / (q : ℚ) ^ a
  have hsum : HasSum (fun n : ℕ => (c n : ℝ) * (α : ℝ) ^ n) (-(m₀ : ℝ)) :=
    collatz_real_hasSum_neg_m0 hDP hq_odd hq3 hb_odd hL ha hsuper hk hω hE
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hαR_pos : (0 : ℝ) < (α : ℝ) := by
    dsimp only [α]; push_cast
    exact div_pos (pow_pos (by norm_num) L) (pow_pos hqR_pos a)
  have hinner_nn : ∀ n : ℕ,
      (0 : ℝ) ≤ ∑ r ∈ Finset.range L,
        (ω (L * n + r) : ℝ) *
          ((2 : ℝ) ^ r /
            (q : ℝ) ^ (blockDiscrepancy ω L a n + ∑ u ∈ Finset.range (r + 1), (ω (L * n + u) : ℤ))) := by
    intro n
    refine Finset.sum_nonneg fun r _ => ?_
    exact mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (pow_nonneg (by norm_num) r) (zpow_pos hqR_pos _).le)
  have _ := haL
  rcases mul_pos_iff.mp hsign with ⟨hm0_pos, hb_pos⟩ | ⟨hm0_neg, hb_neg⟩
  · have hterm_nn : ∀ n : ℕ, 0 ≤ (c n : ℝ) * (α : ℝ) ^ n := by
      intro n
      have hc_nn : 0 ≤ (c n : ℝ) := by
        dsimp only [c, collatzBlockCoeff]
        push_cast
        exact mul_nonneg (by exact_mod_cast hb_pos.le) (hinner_nn n)
      exact mul_nonneg hc_nn (pow_nonneg hαR_pos.le n)
    have hsum_nn : 0 ≤ -(m₀ : ℝ) := by
      rw [← hsum.tsum_eq]
      exact tsum_nonneg hterm_nn
    have hm0R_pos : (0 : ℝ) < (m₀ : ℝ) := by exact_mod_cast hm0_pos
    linarith
  · have hterm_nn : ∀ n : ℕ, 0 ≤ -((c n : ℝ) * (α : ℝ) ^ n) := by
      intro n
      have hc_np : (c n : ℝ) ≤ 0 := by
        dsimp only [c, collatzBlockCoeff]
        push_cast
        exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hb_neg.le) (hinner_nn n)
      have hprod_np : (c n : ℝ) * (α : ℝ) ^ n ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc_np (pow_nonneg hαR_pos.le n)
      linarith
    have hsum_neg : HasSum (fun n : ℕ => -((c n : ℝ) * (α : ℝ) ^ n)) (m₀ : ℝ) := by
      simpa using hsum.neg
    have hsum_nn : 0 ≤ (m₀ : ℝ) := by
      rw [← hsum_neg.tsum_eq]
      exact tsum_nonneg hterm_nn
    have hm0R_neg : (m₀ : ℝ) < 0 := by exact_mod_cast hm0_neg
    linarith

end DualPlaceMahler
