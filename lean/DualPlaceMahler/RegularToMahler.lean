import DualPlaceMahler.AutomataAndKernel
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic

namespace DualPlaceMahler

open scoped BigOperators Polynomial PowerSeries

/-!
## 1. `k`-Regular Sequences over `ℚ`
-/

/-- A sequence `c : ℕ → ℚ` is `k`-regular if the `ℚ`-subspace spanned by its `k`-kernel
is finite-dimensional. -/
def IsKRegular (k : ℕ) (c : ℕ → ℚ) : Prop :=
  FiniteDimensional ℚ (Submodule.span ℚ (kKernel k c))

/-- Every `ℚ`-valued `k`-automatic sequence is `k`-regular. -/
theorem isKAutomatic_implies_isKRegular {k : ℕ} {c : ℕ → ℚ}
    (hc : IsKAutomatic k c) : IsKRegular k c := by
  unfold IsKRegular
  exact Module.Finite.iff_fg.mpr (Submodule.fg_span hc)

/-- Linear representation of a `k`-regular sequence: there exist a dimension `D`, basis
sequences `g : Fin D → ℕ → ℚ`, weights `α : Fin D → ℚ`, and transition matrices
`A : Fin k → Matrix (Fin D) (Fin D) ℚ` such that `c n = ∑ i, α i * g i n` and
`g i (k * n + r) = ∑ j, A r i j * g j n`. -/
lemma kRegular_linear_rep {k : ℕ} {c : ℕ → ℚ} (hc : IsKRegular k c) :
    ∃ (D : ℕ) (g : Fin D → ℕ → ℚ) (α : Fin D → ℚ) (A : Fin k → Matrix (Fin D) (Fin D) ℚ),
      (∀ n, c n = ∑ i : Fin D, α i * g i n) ∧
      (∀ (r : Fin k) (i : Fin D) (n : ℕ), g i (k * n + r.1) = ∑ j : Fin D, A r i j * g j n) := by
  let W : Submodule ℚ (ℕ → ℚ) := Submodule.span ℚ (kKernel k c)
  have : FiniteDimensional ℚ W := hc
  let D : ℕ := Module.finrank ℚ W
  let b : Module.Basis (Fin D) ℚ W := Module.finBasis ℚ W
  have hc_mem : c ∈ W := by
    apply Submodule.subset_span
    refine ⟨0, 0, by simp, ?_⟩
    funext n
    simp
  have hshift_mem : ∀ (r : Fin k) (h : ℕ → ℚ), h ∈ W → (fun n => h (k * n + r.1)) ∈ W := by
    intro r h hh
    let shift : (ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ) :=
      { toFun := fun f n => f (k * n + r.1)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hmap : Submodule.map shift W ≤ W := by
      rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro f ⟨i, t, ht, rfl⟩
      apply Submodule.subset_span
      refine ⟨i + 1, k ^ i * r.1 + t, ?_, ?_⟩
      · have h1 : k ^ i * r.1 + t < k ^ i * r.1 + k ^ i := Nat.add_lt_add_left ht _
        have h2 : k ^ i * r.1 + k ^ i = k ^ i * (r.1 + 1) := by ring
        have h3 : k ^ i * (r.1 + 1) ≤ k ^ i * k := Nat.mul_le_mul_left _ r.2
        have h4 : k ^ i * k = k ^ (i + 1) := by rw [pow_succ]
        omega
      · funext n
        change c (k ^ i * (k * n + r.1) + t) = c (k ^ (i + 1) * n + (k ^ i * r.1 + t))
        congr 1
        rw [pow_succ]
        ring
    exact hmap ⟨h, hh, rfl⟩
  let g : Fin D → ℕ → ℚ := fun i => (b i).1
  let α : Fin D → ℚ := fun i => b.repr ⟨c, hc_mem⟩ i
  let A : Fin k → Matrix (Fin D) (Fin D) ℚ :=
    fun r => Matrix.of fun i j =>
      b.repr ⟨fun n => g i (k * n + r.1), hshift_mem r (g i) (b i).2⟩ j
  refine ⟨D, g, α, A, ?_, ?_⟩
  · intro n
    have hsum : (∑ i : Fin D, α i • b i : W) = ⟨c, hc_mem⟩ := b.sum_repr ⟨c, hc_mem⟩
    have hval : (∑ i : Fin D, α i • b i : W).1 n = c n := congr_arg (fun x : W => x.1 n) hsum
    rw [← hval, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => rfl
  · intro r i n
    let target : W := ⟨fun m => g i (k * m + r.1), hshift_mem r (g i) (b i).2⟩
    have hsum : (∑ j : Fin D, b.repr target j • b j : W) = target := b.sum_repr target
    have hval : (∑ j : Fin D, b.repr target j • b j : W).1 n = target.1 n :=
      congr_arg (fun x : W => x.1 n) hsum
    change target.1 n = ∑ j : Fin D, A r i j * g j n
    rw [← hval, Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => rfl

/-!
## 2. Formal Power Series and Mahler Substitution `substPow`
-/

/-- Formal power series `∑ c(n) z^n ∈ ℚ⟦X⟧`. -/
noncomputable def mkSeries (c : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk c

@[simp]
lemma coeff_mkSeries (c : ℕ → ℚ) (n : ℕ) :
    PowerSeries.coeff n (mkSeries c) = c n := by
  simp [mkSeries]

/-- Mahler substitution `f(z) ↦ f(z^q)` on `ℚ⟦X⟧` (equal to `PowerSeries.expand q` for `q ≠ 0`). -/
noncomputable def substPow (q : ℕ) (f : PowerSeries ℚ) : PowerSeries ℚ :=
  if hq : q = 0 then PowerSeries.C (PowerSeries.constantCoeff f) else PowerSeries.expand q hq f

lemma substPow_eq_expand {q : ℕ} (hq : q ≠ 0) (f : PowerSeries ℚ) :
    substPow q f = PowerSeries.expand q hq f := by
  simp [substPow, hq]

lemma substPow_eq_subst {q : ℕ} (hq : q ≠ 0) (f : PowerSeries ℚ) :
    substPow q f = f.subst (PowerSeries.X ^ q) := by
  rw [substPow_eq_expand hq, PowerSeries.expand_apply]

@[simp]
lemma substPow_one (f : PowerSeries ℚ) : substPow 1 f = f := by
  rw [substPow_eq_expand one_ne_zero, PowerSeries.expand_one_apply]

@[simp]
lemma substPow_zero_series (q : ℕ) : substPow q 0 = 0 := by
  by_cases hq : q = 0 <;> simp [substPow, hq]

lemma substPow_add (q : ℕ) (f g : PowerSeries ℚ) :
    substPow q (f + g) = substPow q f + substPow q g := by
  by_cases hq : q = 0 <;> simp [substPow, hq]

lemma substPow_mul (q : ℕ) (f g : PowerSeries ℚ) :
    substPow q (f * g) = substPow q f * substPow q g := by
  by_cases hq : q = 0 <;> simp [substPow, hq]

lemma substPow_C (q : ℕ) (a : ℚ) :
    substPow q (PowerSeries.C a) = PowerSeries.C a := by
  by_cases hq : q = 0
  · simp [substPow, hq]
  · simp [substPow, hq, PowerSeries.expand_C]

lemma substPow_X {q : ℕ} (hq : q ≠ 0) :
    substPow q PowerSeries.X = PowerSeries.X ^ q := by
  rw [substPow_eq_expand hq, PowerSeries.expand_X]

lemma substPow_mul_exp {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (f : PowerSeries ℚ) :
    substPow (p * q) f = substPow p (substPow q f) := by
  rw [substPow_eq_expand (Nat.mul_ne_zero hp hq), substPow_eq_expand hp, substPow_eq_expand hq,
    PowerSeries.expand_mul]

lemma substPow_sum {ι : Type*} (s : Finset ι) (q : ℕ) (f : ι → PowerSeries ℚ) :
    substPow q (∑ i ∈ s, f i) = ∑ i ∈ s, substPow q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [substPow_zero_series]
  | insert a s ha ih => simp [Finset.sum_insert ha, substPow_add, ih]

lemma coeff_substPow {q : ℕ} (hq : q ≠ 0) (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (substPow q f) = if q ∣ n then PowerSeries.coeff (n / q) f else 0 := by
  rw [substPow_eq_expand hq, PowerSeries.coeff_expand]

lemma coeff_substPow_mul {q : ℕ} (hq : q ≠ 0) (f : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff (q * m) (substPow q f) = PowerSeries.coeff m f := by
  rw [substPow_eq_expand hq, PowerSeries.coeff_expand_mul]

lemma substPow_coe_poly {q : ℕ} (hq : q ≠ 0) (p : Polynomial ℚ) :
    substPow q (p : PowerSeries ℚ) = ((p.comp (Polynomial.X ^ q) : Polynomial ℚ) : PowerSeries ℚ) := by
  rw [substPow_eq_expand hq]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.coe_add, map_add, Polynomial.add_comp, ih₁, ih₂]
  | monomial n a =>
    simp only [Polynomial.monomial_comp, Polynomial.coe_monomial, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    rw [PowerSeries.expand_monomial, PowerSeries.monomial_eq_C_mul_X_pow, ← pow_mul, mul_comm q n]

lemma poly_coe_injective : Function.Injective (fun p : Polynomial ℚ => (p : PowerSeries ℚ)) := by
  intro p₁ p₂ h
  ext n
  have := congr_arg (PowerSeries.coeff n) h
  simpa using this

/-!
## 3. Mod-`k` Residue Extraction and Theorem 2 Step A (`minimal_mahler_p0_ne_zero`)
-/

/-- Extract the residue-class polynomial `∑ n, (p.coeff (k * n + r)) X^n`. -/
noncomputable def polyModResidue (k r : ℕ) (p : Polynomial ℚ) : Polynomial ℚ :=
  ∑ n ∈ Finset.range (p.natDegree / k + 1), Polynomial.monomial n (p.coeff (k * n + r))

lemma coeff_polyModResidue {k r : ℕ} (hk : 1 ≤ k) (p : Polynomial ℚ) (n : ℕ) :
    (polyModResidue k r p).coeff n = p.coeff (k * n + r) := by
  unfold polyModResidue
  change (Polynomial.lcoeff ℚ n)
      (∑ x ∈ Finset.range (p.natDegree / k + 1), Polynomial.monomial x (p.coeff (k * x + r))) = _
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hn : n < p.natDegree / k + 1
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn
      simp [hbn]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hn) hmem
  · rw [Finset.sum_eq_zero]
    · symm
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hk_pos : 0 < k := by omega
      have hdiv : p.natDegree < k * (p.natDegree / k + 1) := by
        have := Nat.div_add_mod p.natDegree k
        have := Nat.mod_lt p.natDegree hk_pos
        nlinarith
      have hle : p.natDegree / k + 1 ≤ n := by omega
      have hmul : k * (p.natDegree / k + 1) ≤ k * n := Nat.mul_le_mul_left k hle
      omega
    · intro x hx
      have hxn : x ≠ n := by
        have := Finset.mem_range.mp hx
        omega
      simp [hxn]

lemma exists_polyModResidue_ne_zero {k : ℕ} (hk : 1 ≤ k) {p : Polynomial ℚ} (hp : p ≠ 0) :
    ∃ r < k, polyModResidue k r p ≠ 0 := by
  have hk_pos : 0 < k := by omega
  have hex : ∃ d : ℕ, p.coeff d ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp (AddMonoidAlgebra.ext (Finsupp.ext fun d => by simpa using hall d))
  rcases hex with ⟨d, hd⟩
  refine ⟨d % k, Nat.mod_lt d hk_pos, ?_⟩
  intro hzero
  have hc := congr_arg (fun q : Polynomial ℚ => q.coeff (d / k)) hzero
  rw [coeff_polyModResidue hk, Nat.div_add_mod, Polynomial.coeff_zero] at hc
  exact hd hc

/-- Coefficient extraction identity for mod-`k` residue classes:
`[z^(k*N + r)] (p(z) * g(z^k)) = [z^N] (polyModResidue k r p (z) * g(z))`. -/
lemma coeff_mul_substPow_add {k r : ℕ} (hr : r < k) (p : Polynomial ℚ)
    (g : PowerSeries ℚ) (N : ℕ) :
    PowerSeries.coeff (k * N + r) ((p : PowerSeries ℚ) * substPow k g) =
      PowerSeries.coeff N ((polyModResidue k r p : PowerSeries ℚ) * g) := by
  have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have hk_ne : k ≠ 0 := Nat.ne_of_gt hk_pos
  have hk1 : 1 ≤ k := hk_pos
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  have hfilt :
      ∑ x ∈ Finset.antidiagonal (k * N + r),
          PowerSeries.coeff x.1 (p : PowerSeries ℚ) * PowerSeries.coeff x.2 (substPow k g) =
        ∑ x ∈ (Finset.antidiagonal (k * N + r)).filter (fun x => k ∣ x.2),
          PowerSeries.coeff x.1 (p : PowerSeries ℚ) * PowerSeries.coeff x.2 (substPow k g) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro x hx hnot
    have hndvd : ¬ k ∣ x.2 := fun hdvd => hnot (Finset.mem_filter.mpr ⟨hx, hdvd⟩)
    rw [coeff_substPow hk_ne, ite_eq_right hndvd, mul_zero]
  rw [hfilt]
  symm
  refine Finset.sum_nbij'
    (fun y => (k * y.1 + r, k * y.2))
    (fun x => (x.1 / k, x.2 / k))
    ?_ ?_ ?_ ?_ ?_
  · intro y hy
    rw [Finset.mem_antidiagonal] at hy
    rw [Finset.mem_filter, Finset.mem_antidiagonal]
    refine ⟨?_, dvd_mul_right k y.2⟩
    dsimp only
    rw [← hy]
    ring
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
    rcases hx with ⟨hsum, ⟨t, ht⟩⟩
    rw [Finset.mem_antidiagonal]
    have hx2 : x.2 / k = t := by rw [ht, Nat.mul_div_cancel_left t hk_pos]
    have hle : t ≤ N := by
      have : k * t < k * (N + 1) := by nlinarith
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left this)
    have hx1 : x.1 = k * (N - t) + r := by
      have hmul : k * (N - t) + k * t = k * N := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      omega
    have hx1_div : x.1 / k = N - t := by
      rw [hx1, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hr, add_zero]
    rw [hx1_div, hx2]
    omega
  · intro y _
    ext
    · dsimp only
      rw [Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hr, add_zero]
    · exact Nat.mul_div_cancel_left y.2 hk_pos
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
    rcases hx with ⟨hsum, ⟨t, ht⟩⟩
    have hx2 : x.2 / k = t := by rw [ht, Nat.mul_div_cancel_left t hk_pos]
    have hle : t ≤ N := by
      have : k * t < k * (N + 1) := by nlinarith
      exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left this)
    have hx1 : x.1 = k * (N - t) + r := by
      have hmul : k * (N - t) + k * t = k * N := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle]
      omega
    have hx1_div : x.1 / k = N - t := by
      rw [hx1, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt hr, add_zero]
    ext <;> dsimp only
    · rw [hx1_div]; exact hx1.symm
    · rw [hx2]; exact ht.symm
  · intro y _
    simp only [Polynomial.coeff_coe, coeff_polyModResidue hk1, coeff_substPow_mul hk_ne]

/-- Predicate asserting that `f ∈ ℚ⟦X⟧` satisfies a nontrivial polynomial `k`-Mahler relation
of order `m`. -/
def HasMahlerRelOfOrder (k : ℕ) (f : PowerSeries ℚ) (m : ℕ) : Prop :=
  ∃ p : Fin (m + 1) → Polynomial ℚ,
    (∃ j, p j ≠ 0) ∧
      ∑ j : Fin (m + 1), (p j : PowerSeries ℚ) * substPow (k ^ j.1) f = 0

/-- **Theorem 2 Step A (Minimal-Order Nonvanishing of `p₀` and `pₘ`)**:
For a nonzero `f ∈ ℚ⟦X⟧` and `k ≥ 2`, any minimal-order nontrivial polynomial `k`-Mahler relation
`∑ j : Fin (m + 1), p_j(z) f(z^{k^j}) = 0` necessarily satisfies `1 ≤ m`, `p 0 ≠ 0`, and
`p m ≠ 0`. -/
theorem minimal_mahler_p0_ne_zero {k m : ℕ} (hk : 2 ≤ k) {f : PowerSeries ℚ} (hf : f ≠ 0)
    (p : Fin (m + 1) → Polynomial ℚ)
    (hp_ne : ∃ j, p j ≠ 0)
    (hrel : ∑ j : Fin (m + 1), (p j : PowerSeries ℚ) * substPow (k ^ j.1) f = 0)
    (hmin : ∀ m' < m, ¬ HasMahlerRelOfOrder k f m') :
    1 ≤ m ∧ p 0 ≠ 0 ∧ p ⟨m, Nat.lt_succ_self m⟩ ≠ 0 := by
  have hk_ne : k ≠ 0 := by omega
  have hk1 : 1 ≤ k := by omega
  -- Step 1: `1 ≤ m` (if `m = 0`, `p 0 * f = 0` contradicts `NoZeroDivisors`)
  have hm_ge1 : 1 ≤ m := by
    by_contra hlt
    have hm0 : m = 0 := by omega
    subst hm0
    rcases hp_ne with ⟨j, hj⟩
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    rw [Fin.sum_univ_one] at hrel
    simp only [Fin.val_zero, pow_zero, substPow_one] at hrel
    rcases mul_eq_zero.mp hrel with hp0 | hf0
    · exact hj (poly_coe_injective (by simpa using hp0))
    · exact hf hf0
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  -- Step 2: `p (Fin.last (n + 1)) ≠ 0` (otherwise drop the last term)
  have hp_last : p ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ ≠ 0 := by
    intro hlast
    apply hmin n (Nat.lt_succ_self n)
    refine ⟨fun j => p j.castSucc, ?_, ?_⟩
    · rcases hp_ne with ⟨j, hj⟩
      refine Fin.lastCases ?_ (fun i hi => ⟨i, hi⟩) j hj
      intro hcon
      exact False.elim (hcon hlast)
    · rw [Fin.sum_univ_castSucc] at hrel
      have hlast_eq : p (Fin.last (n + 1)) = 0 := hlast
      simpa [hlast_eq] using hrel
  -- Step 3: `p 0 ≠ 0` by mod-`k` residue extraction
  have hp_zero : p 0 ≠ 0 := by
    intro hp0
    rw [Fin.sum_univ_succ] at hrel
    have hrel' : ∑ j : Fin (n + 1),
        (p j.succ : PowerSeries ℚ) * substPow (k ^ (j.1 + 1)) f = 0 := by
      simpa [hp0] using hrel
    obtain ⟨r, hr, hres_ne⟩ := exists_polyModResidue_ne_zero hk1 hp_last
    apply hmin n (Nat.lt_succ_self n)
    refine ⟨fun j => polyModResidue k r (p j.succ), ?_, ?_⟩
    · refine ⟨⟨n, Nat.lt_succ_self n⟩, ?_⟩
      simpa using hres_ne
    · ext N
      rw [map_zero, map_sum]
      have hcoeff := congr_arg (PowerSeries.coeff (k * N + r)) hrel'
      rw [map_zero, map_sum] at hcoeff
      rw [← hcoeff]
      refine Finset.sum_congr rfl ?_
      intro j _
      have hexp : substPow (k ^ (j.1 + 1)) f = substPow k (substPow (k ^ j.1) f) := by
        rw [pow_succ', substPow_mul_exp hk_ne (pow_ne_zero j.1 hk_ne)]
      rw [hexp, coeff_mul_substPow_add hr]
  exact ⟨hm_ge1, hp_zero, hp_last⟩

/-- From any nontrivial polynomial `k`-Mahler relation of order `n` for nonzero `f`, obtain a
minimal-order relation with `1 ≤ m ≤ n`, `p 0 ≠ 0`, and `p m ≠ 0`. -/
theorem exists_minimal_mahler_rel {k n : ℕ} (hk : 2 ≤ k) {f : PowerSeries ℚ} (hf : f ≠ 0)
    (h : HasMahlerRelOfOrder k f n) :
    ∃ (m : ℕ) (p : Fin (m + 1) → Polynomial ℚ),
      1 ≤ m ∧ m ≤ n ∧ p 0 ≠ 0 ∧ p ⟨m, Nat.lt_succ_self m⟩ ≠ 0 ∧
      (∑ j : Fin (m + 1), (p j : PowerSeries ℚ) * substPow (k ^ j.1) f = 0) ∧
      (∀ m' < m, ¬ HasMahlerRelOfOrder k f m') := by
  classical
  have hex : ∃ m, HasMahlerRelOfOrder k f m := ⟨n, h⟩
  let m : ℕ := Nat.find hex
  have hm : HasMahlerRelOfOrder k f m := Nat.find_spec hex
  have hm_le : m ≤ n := Nat.find_min' hex h
  have hmin : ∀ m' < m, ¬ HasMahlerRelOfOrder k f m' := fun m' hm' => Nat.find_min hex hm'
  rcases hm with ⟨p, hp_ne, hrel⟩
  obtain ⟨hm1, hp0, hpm⟩ := minimal_mahler_p0_ne_zero hk hf p hp_ne hrel hmin
  exact ⟨m, p, hm1, hm_le, hp0, hpm, hrel, hmin⟩

/-!
## 4. Lemma 4.3(i): Becker (1994) Scalar `k`-Mahler Equation via Backward Embedding
-/

/-- **Lemma 4.3(i) (Becker 1994, with Backward Embedding and Minimal-Order Nonvanishing Reduction)**:
Every `k`-regular sequence `c : ℕ → ℚ` (`k ≥ 2`) has a generating series `mkSeries c ∈ ℚ⟦X⟧`
satisfying a scalar `k`-Mahler equation of order `d ≥ 1` with **both** `A 0 ≠ 0` and `A d ≠ 0`. -/
theorem kRegular_exists_scalar_mahler {k : ℕ} (hk : 2 ≤ k) {c : ℕ → ℚ}
    (hc : IsKRegular k c) :
    ∃ (d : ℕ) (A : Fin (d + 1) → Polynomial ℚ),
      1 ≤ d ∧ A 0 ≠ 0 ∧ A ⟨d, Nat.lt_succ_self d⟩ ≠ 0 ∧
      ∑ j : Fin (d + 1), (A j : PowerSeries ℚ) * substPow (k ^ j.1) (mkSeries c) = 0 := by
  classical
  have hk_pos : 0 < k := by omega
  have hk_ne : k ≠ 0 := by omega
  -- Case 1: `c = 0` (explicitly `d = 1, A 0 = 1, A 1 = 1`)
  by_cases hc0 : mkSeries c = 0
  · refine ⟨1, fun _ => 1, le_rfl, one_ne_zero, one_ne_zero, ?_⟩
    simp [hc0]
  -- Case 2: `mkSeries c ≠ 0` — backward embedding in `FractionRing (PowerSeries ℚ)` over `RatFunc ℚ`
  obtain ⟨D, g, α, A, hc_rep, hg_rep⟩ := kRegular_linear_rep hc
  let G : Fin D → PowerSeries ℚ := fun i => mkSeries (g i)
  let M : Fin D → Fin D → Polynomial ℚ := fun i j =>
    ∑ r : Fin k, Polynomial.C (A r i j) * Polynomial.X ^ r.1
  -- Vector functional equation: `G i = ∑ j, M i j * substPow k (G j)`
  have hG_eq : ∀ i : Fin D, G i = ∑ j : Fin D, (M i j : PowerSeries ℚ) * substPow k (G j) := by
    intro i
    ext N
    rw [coeff_mkSeries, map_sum]
    have hdiv : k * (N / k) + N % k = N := Nat.div_add_mod N k
    have hmod_lt : N % k < k := Nat.mod_lt N hk_pos
    let r₀ : Fin k := ⟨N % k, hmod_lt⟩
    have hN : g i N = ∑ j : Fin D, A r₀ i j * g j (N / k) := by
      conv_lhs => rw [← hdiv]
      exact hg_rep r₀ i (N / k)
    rw [hN]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hcoe_sum :
        (M i j : PowerSeries ℚ) =
          ∑ r : Fin k, ((Polynomial.C (A r i j) * Polynomial.X ^ r.1 : Polynomial ℚ) : PowerSeries ℚ) :=
      map_sum Polynomial.coeToPowerSeries.ringHom _ _
    rw [hcoe_sum, Finset.sum_mul, map_sum]
    rw [Finset.sum_eq_single r₀]
    · simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
        mul_assoc, PowerSeries.coeff_C_mul]
      rw [PowerSeries.coeff_X_pow_mul']
      have hr0_val : r₀.1 = N % k := rfl
      have hr0_le : r₀.1 ≤ N := by rw [hr0_val]; exact Nat.mod_le N k
      rw [ite_eq_left hr0_le, coeff_substPow hk_ne]
      have hsub : N - r₀.1 = k * (N / k) := by rw [hr0_val]; omega
      rw [hsub, ite_eq_left (dvd_mul_right k (N / k)), Nat.mul_div_cancel_left _ hk_pos,
        coeff_mkSeries]
    · intro r _ hr_ne
      simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
        mul_assoc, PowerSeries.coeff_C_mul]
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · rw [coeff_substPow hk_ne]
        have hndvd : ¬ k ∣ (N - r.1) := by
          intro ⟨q, hq⟩
          apply hr_ne
          ext
          change r.1 = N % k
          have : N = k * q + r.1 := by omega
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
        rw [ite_eq_right hndvd, mul_zero]
      · rw [mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ r₀) hmem
  -- Express `mkSeries c` as `∑ i, C (α i) * G i`
  have hF_eq : mkSeries c = ∑ i : Fin D, PowerSeries.C (α i) * G i := by
    ext N
    rw [coeff_mkSeries, map_sum, hc_rep N]
    refine Finset.sum_congr rfl ?_
    intro i _
    simp [PowerSeries.coeff_C_mul, G]
  -- Embed `RatFunc ℚ` into `L := FractionRing (PowerSeries ℚ)`
  let L := FractionRing (PowerSeries ℚ)
  let psToL : PowerSeries ℚ →+* L := algebraMap (PowerSeries ℚ) L
  have hpsToL_inj : Function.Injective psToL := IsFractionRing.injective (PowerSeries ℚ) L
  let polyToPS : Polynomial ℚ →+* PowerSeries ℚ := Polynomial.coeToPowerSeries.ringHom
  let polyToL : Polynomial ℚ →+* L := psToL.comp polyToPS
  have hpolyToL_inj : Function.Injective polyToL := hpsToL_inj.comp poly_coe_injective
  have hpoly_nzd : (nonZeroDivisors (Polynomial ℚ)) ≤ (nonZeroDivisors L).comap polyToL := by
    intro p hp
    have hp_ne : p ≠ 0 := nonZeroDivisors.ne_zero hp
    have hmap_ne : polyToL p ≠ 0 := fun h0 => hp_ne (hpolyToL_inj (by rw [h0, map_zero]))
    exact mem_nonZeroDivisors_of_ne_zero hmap_ne
  let ratToL : RatFunc ℚ →+* L := RatFunc.liftRingHom polyToL hpoly_nzd
  let : Algebra (RatFunc ℚ) L := ratToL.toAlgebra
  have hsmul_poly : ∀ (p : Polynomial ℚ) (f : PowerSeries ℚ),
      (algebraMap (Polynomial ℚ) (RatFunc ℚ) p) • (psToL f) = psToL ((p : PowerSeries ℚ) * f) := by
    intro p f
    change ratToL (algebraMap (Polynomial ℚ) (RatFunc ℚ) p) * psToL f = _
    rw [RatFunc.liftRingHom_algebraMap]
    change psToL (p : PowerSeries ℚ) * psToL f = _
    rw [← map_mul]
  -- Backward embedding spaces `V t := span_{RatFunc ℚ} { G_i(z^{k^t}) }`
  let V : ℕ → Submodule (RatFunc ℚ) L := fun t =>
    Submodule.span (RatFunc ℚ) (Set.range fun i : Fin D => psToL (substPow (k ^ t) (G i)))
  have hV_step : ∀ t : ℕ, V t ≤ V (t + 1) := by
    intro t
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hkt_ne : k ^ t ≠ 0 := pow_ne_zero t hk_ne
    have hstep : substPow (k ^ t) (G i) =
        ∑ j : Fin D,
          (((M i j).comp (Polynomial.X ^ (k ^ t)) : Polynomial ℚ) : PowerSeries ℚ) *
            substPow (k ^ (t + 1)) (G j) := by
      conv_lhs => rw [hG_eq i]
      rw [substPow_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [substPow_mul, substPow_coe_poly hkt_ne, ← substPow_mul_exp hkt_ne hk_ne, ← pow_succ]
    dsimp only
    rw [hstep, map_sum]
    refine Submodule.sum_mem (V (t + 1)) ?_
    intro j _
    rw [← hsmul_poly]
    exact Submodule.smul_mem (V (t + 1)) _ (Submodule.subset_span ⟨j, rfl⟩)
  have hV_mono : ∀ {a b : ℕ}, a ≤ b → V a ≤ V b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (hV_step _)
  -- Every `substPow (k ^ t) (mkSeries c)` for `t ≤ D` lies in `V D`
  have hF_mem : ∀ t : ℕ, t ≤ D → psToL (substPow (k ^ t) (mkSeries c)) ∈ V D := by
    intro t ht
    apply hV_mono ht
    have hFt : substPow (k ^ t) (mkSeries c) =
        ∑ i : Fin D, ((Polynomial.C (α i) : Polynomial ℚ) : PowerSeries ℚ) *
          substPow (k ^ t) (G i) := by
      rw [hF_eq, substPow_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [substPow_mul, substPow_C, Polynomial.coe_C]
    rw [hFt, map_sum]
    refine Submodule.sum_mem (V t) ?_
    intro i _
    rw [← hsmul_poly]
    exact Submodule.smul_mem (V t) _ (Submodule.subset_span ⟨i, rfl⟩)
  -- `V D` has dimension `≤ D`, so the `D + 1` vectors `t = 0, ..., D` are linearly dependent
  have hVD_fin : FiniteDimensional (RatFunc ℚ) (V D) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  have hVD_rank : Module.finrank (RatFunc ℚ) (V D) ≤ D := by
    calc
      Module.finrank (RatFunc ℚ) (V D)
          ≤ (Set.range fun i : Fin D => psToL (substPow (k ^ D) (G i))).toFinset.card :=
        finrank_span_le_card _
      _ = (Finset.univ.image fun i : Fin D => psToL (substPow (k ^ D) (G i))).card := by
        congr 1; ext x; simp
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = D := by simp
  let vec : Fin (D + 1) → V D := fun j =>
    ⟨psToL (substPow (k ^ j.1) (mkSeries c)), hF_mem j.1 (Nat.lt_succ_iff.mp j.2)⟩
  have hnot_li : ¬ LinearIndependent (RatFunc ℚ) vec := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  rcases hnot_li with ⟨q, hq_sum, ⟨j₀, hj₀⟩⟩
  have hq_sum_L : ∑ j : Fin (D + 1), q j • psToL (substPow (k ^ j.1) (mkSeries c)) = 0 := by
    have := congr_arg Subtype.val hq_sum
    simpa [vec] using this
  -- Clear denominators in `RatFunc ℚ`
  let Δ : Polynomial ℚ := ∏ j : Fin (D + 1), (q j).denom
  have hΔ_ne : Δ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => RatFunc.denom_ne_zero (q j)
  let P : Fin (D + 1) → Polynomial ℚ := fun j =>
    (q j).num * ∏ i ∈ Finset.univ.erase j, (q i).denom
  have hP_eq : ∀ j : Fin (D + 1),
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (P j) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) Δ * q j := by
    intro j
    have hdenom_ne : (algebraMap (Polynomial ℚ) (RatFunc ℚ) (q j).denom) ≠ 0 := by
      intro h0
      exact RatFunc.denom_ne_zero (q j)
        (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) (by simpa using h0))
    have hΔ_split : Δ = (q j).denom * ∏ i ∈ Finset.univ.erase j, (q i).denom :=
      (Finset.mul_prod_erase Finset.univ (fun i => (q i).denom) (Finset.mem_univ j)).symm
    rw [← RatFunc.num_div_denom (q j), hΔ_split]
    simp only [P, map_mul]
    field_simp [hdenom_ne]
  have hrel_D : HasMahlerRelOfOrder k (mkSeries c) D := by
    refine ⟨P, ?_, ?_⟩
    · refine ⟨j₀, ?_⟩
      intro hPz
      have h0 : algebraMap (Polynomial ℚ) (RatFunc ℚ) Δ * q j₀ = 0 := by
        rw [← hP_eq j₀, hPz, map_zero]
      rcases mul_eq_zero.mp h0 with hΔ0 | hq0
      · exact hΔ_ne (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) (by simpa using hΔ0))
      · exact hj₀ hq0
    · apply hpsToL_inj
      rw [map_zero, map_sum]
      have hrewrite :
          ∑ j : Fin (D + 1), psToL ((P j : PowerSeries ℚ) * substPow (k ^ j.1) (mkSeries c)) =
            (algebraMap (Polynomial ℚ) (RatFunc ℚ) Δ) •
              ∑ j : Fin (D + 1), q j • psToL (substPow (k ^ j.1) (mkSeries c)) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl ?_
        intro j _
        rw [← hsmul_poly, hP_eq j, mul_smul]
      rw [hrewrite, hq_sum_L, smul_zero]
  obtain ⟨d, B, hd1, _, hB0, hBd, hBrel, _⟩ := exists_minimal_mahler_rel hk hc0 hrel_D
  exact ⟨d, B, hd1, hB0, hBd, hBrel⟩

/-!
## 5. Lemma 4.3(ii): Archimedean and Ultrametric Polynomial Growth Bounds
-/

/-- Elementary base-`k` induction bound: if `normVec 0 ≤ C₀` and `normVec (k * n + r) ≤ B * normVec n`
for all `r < k` (`k ≥ 2`, `1 ≤ B`, `0 ≤ C₀`), then `normVec n ≤ (C₀ * B) * (n + 1) ^ M` for `M = ⌈B⌉₊`. -/
lemma poly_growth_of_mul_step {k : ℕ} (hk : 2 ≤ k) {C₀ B : ℝ}
    (hC₀ : 0 ≤ C₀) (hB : 1 ≤ B) {normVec : ℕ → ℝ}
    (h0 : normVec 0 ≤ C₀)
    (hstep : ∀ n r, r < k → normVec (k * n + r) ≤ B * normVec n) :
    ∃ M : ℕ, ∀ n : ℕ, normVec n ≤ (C₀ * B) * ((n + 1 : ℝ) ^ M) := by
  let M : ℕ := Nat.ceil B
  have hB_le_kM : B ≤ (k : ℝ) ^ M := by
    have h1 : B ≤ (M : ℝ) := Nat.le_ceil B
    have h2 : M ≤ 2 ^ M := (Nat.lt_two_pow_self (n := M)).le
    have h3 : 2 ^ M ≤ k ^ M := Nat.pow_le_pow_left hk M
    have h4 : (M : ℝ) ≤ (k : ℝ) ^ M := by exact_mod_cast le_trans h2 h3
    exact le_trans h1 h4
  have hpos : ∀ n : ℕ, 1 ≤ n → normVec n ≤ (C₀ * B) * (n : ℝ) ^ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn1
      let q : ℕ := n / k
      let r : ℕ := n % k
      have hr : r < k := Nat.mod_lt n (by omega)
      have hdiv : k * q + r = n := Nat.div_add_mod n k
      by_cases hq0 : q = 0
      · have hn_eq : n = k * 0 + r := by rw [← hdiv, hq0]
        have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ M := one_le_pow₀ hn_real
        calc
          normVec n = normVec (k * 0 + r) := by rw [hn_eq]
          _ ≤ B * normVec 0 := hstep 0 r hr
          _ ≤ B * C₀ := mul_le_mul_of_nonneg_left h0 (by linarith)
          _ = (C₀ * B) * 1 := by ring
          _ ≤ (C₀ * B) * (n : ℝ) ^ M :=
            mul_le_mul_of_nonneg_left hpow1 (mul_nonneg hC₀ (by linarith))
      · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
        have hq_lt : q < n := Nat.div_lt_self (by omega) (by omega)
        have hih := ih q hq_lt hq1
        have hkq_le : (k * q : ℝ) ≤ (n : ℝ) := by
          have : k * q ≤ n := by rw [← hdiv]; exact Nat.le_add_right _ _
          exact_mod_cast this
        have hkq_nonneg : (0 : ℝ) ≤ (k * q : ℝ) := by positivity
        calc
          normVec n = normVec (k * q + r) := by rw [hdiv]
          _ ≤ B * normVec q := hstep q r hr
          _ ≤ B * ((C₀ * B) * (q : ℝ) ^ M) := mul_le_mul_of_nonneg_left hih (by linarith)
          _ = (C₀ * B) * (B * (q : ℝ) ^ M) := by ring
          _ ≤ (C₀ * B) * ((k : ℝ) ^ M * (q : ℝ) ^ M) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC₀ (by linarith))
            exact mul_le_mul_of_nonneg_right hB_le_kM (pow_nonneg (Nat.cast_nonneg q) M)
          _ = (C₀ * B) * ((k * q : ℝ) ^ M) := by rw [mul_pow]
          _ ≤ (C₀ * B) * (n : ℝ) ^ M := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC₀ (by linarith))
            exact pow_le_pow_left₀ hkq_nonneg hkq_le M
  refine ⟨M, ?_⟩
  intro n
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one]
    calc
      normVec 0 ≤ C₀ := h0
      _ = C₀ * 1 := by ring
      _ ≤ C₀ * B := mul_le_mul_of_nonneg_left hB hC₀
  | succ n =>
    have h1 := hpos (n + 1) (Nat.succ_pos n)
    have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by linarith
    calc
      normVec (n + 1) ≤ (C₀ * B) * ((n + 1 : ℕ) : ℝ) ^ M := h1
      _ ≤ (C₀ * B) * (((n + 1 : ℕ) : ℝ) + 1) ^ M := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC₀ (by linarith))
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle M

/-- **Lemma 4.3(ii), Archimedean place**: Every `k`-regular sequence `c : ℕ → ℚ` (`k ≥ 2`)
satisfies a polynomial growth bound `|c n| ≤ C * (n + 1) ^ M` in `ℝ`. -/
theorem kRegular_archimedean_poly_growth {k : ℕ} (hk : 2 ≤ k) {c : ℕ → ℚ}
    (hc : IsKRegular k c) :
    ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ n : ℕ, |(c n : ℝ)| ≤ C * ((n + 1 : ℝ) ^ M) := by
  obtain ⟨D, g, α, A, hc_rep, hg_rep⟩ := kRegular_linear_rep hc
  let normVec : ℕ → ℝ := fun n => ∑ i : Fin D, |(g i n : ℝ)|
  let C₀ : ℝ := normVec 0
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let B : ℝ := 1 + ∑ r : Fin k, ∑ i : Fin D, ∑ j : Fin D, |(A r i j : ℝ)|
  have hB : 1 ≤ B := by
    have hnn : 0 ≤ ∑ r : Fin k, ∑ i : Fin D, ∑ j : Fin D, |(A r i j : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hstep : ∀ n r, r < k → normVec (k * n + r) ≤ B * normVec n := by
    intro n r hr
    let rf : Fin k := ⟨r, hr⟩
    have h1 : normVec (k * n + r) ≤
        ∑ i : Fin D, ∑ j : Fin D, |(A rf i j : ℝ)| * |(g j n : ℝ)| := by
      dsimp only [normVec]
      refine Finset.sum_le_sum fun i _ => ?_
      have heq : (g i (k * n + r) : ℝ) = ∑ j : Fin D, (A rf i j : ℝ) * (g j n : ℝ) := by
        have := hg_rep rf i n
        exact_mod_cast this
      rw [heq]
      calc
        |∑ j : Fin D, (A rf i j : ℝ) * (g j n : ℝ)|
            ≤ ∑ j : Fin D, |(A rf i j : ℝ) * (g j n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin D, |(A rf i j : ℝ)| * |(g j n : ℝ)| := by
          simp_rw [abs_mul]
    have h2 : ∑ i : Fin D, ∑ j : Fin D, |(A rf i j : ℝ)| * |(g j n : ℝ)| =
        ∑ j : Fin D, (∑ i : Fin D, |(A rf i j : ℝ)|) * |(g j n : ℝ)| := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
    have hcol : ∀ j : Fin D, ∑ i : Fin D, |(A rf i j : ℝ)| ≤ B := by
      intro j
      have hinner : ∑ i : Fin D, |(A rf i j : ℝ)| ≤
          ∑ i : Fin D, ∑ j' : Fin D, |(A rf i j' : ℝ)| := by
        refine Finset.sum_le_sum fun i _ => ?_
        exact Finset.single_le_sum (f := fun j' : Fin D => |(A rf i j' : ℝ)|)
          (fun j' _ => abs_nonneg _) (Finset.mem_univ j)
      have houter : ∑ i : Fin D, ∑ j' : Fin D, |(A rf i j' : ℝ)| ≤
          ∑ r' : Fin k, ∑ i : Fin D, ∑ j' : Fin D, |(A r' i j' : ℝ)| :=
        Finset.single_le_sum (f := fun r' : Fin k => ∑ i : Fin D, ∑ j' : Fin D, |(A r' i j' : ℝ)|)
          (fun r' _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_univ rf)
      linarith
    calc
      normVec (k * n + r) ≤ ∑ j : Fin D, (∑ i : Fin D, |(A rf i j : ℝ)|) * |(g j n : ℝ)| := by
        rw [← h2]; exact h1
      _ ≤ ∑ j : Fin D, B * |(g j n : ℝ)| :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hcol j) (abs_nonneg _)
      _ = B * normVec n := by rw [← Finset.mul_sum]
  obtain ⟨M, hM⟩ := poly_growth_of_mul_step hk hC₀ hB le_rfl hstep
  let Cα : ℝ := ∑ i : Fin D, |(α i : ℝ)|
  have hCα : 0 ≤ Cα := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨Cα * (C₀ * B), M, mul_nonneg hCα (mul_nonneg hC₀ (by linarith)), ?_⟩
  intro n
  have hc_real : (c n : ℝ) = ∑ i : Fin D, (α i : ℝ) * (g i n : ℝ) := by
    have := hc_rep n
    exact_mod_cast this
  have hc_le : |(c n : ℝ)| ≤ Cα * normVec n := by
    rw [hc_real]
    calc
      |∑ i : Fin D, (α i : ℝ) * (g i n : ℝ)|
          ≤ ∑ i : Fin D, |(α i : ℝ) * (g i n : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin D, |(α i : ℝ)| * |(g i n : ℝ)| := by simp_rw [abs_mul]
      _ ≤ ∑ i : Fin D, Cα * |(g i n : ℝ)| := by
        refine Finset.sum_le_sum fun i _ => ?_
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        exact Finset.single_le_sum (f := fun i' : Fin D => |(α i' : ℝ)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      _ = Cα * normVec n := by rw [← Finset.mul_sum]
  calc
    |(c n : ℝ)| ≤ Cα * normVec n := hc_le
    _ ≤ Cα * ((C₀ * B) * ((n + 1 : ℝ) ^ M)) := mul_le_mul_of_nonneg_left (hM n) hCα
    _ = (Cα * (C₀ * B)) * ((n + 1 : ℝ) ^ M) := by ring

/-- Ultrametric finite-sum bound for `padicNorm p`. -/
lemma padicNorm_sum_le {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι)
    (f : ι → ℚ) {B : ℚ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, padicNorm p (f i) ≤ B) :
    padicNorm p (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine le_trans padicNorm.nonarchimedean (max_le ?_ ?_)
    · exact hf a (Finset.mem_insert_self a s)
    · exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

/-- **Lemma 4.3(ii), Ultrametric place**: For every prime `p`, every `k`-regular sequence `c : ℕ → ℚ`
(`k ≥ 2`) satisfies a polynomial growth bound `|c n|_p ≤ C * (n + 1) ^ M`, with **no**
`p`-integrality hypothesis. -/
theorem kRegular_ultrametric_poly_growth {k : ℕ} (hk : 2 ≤ k) {c : ℕ → ℚ}
    (hc : IsKRegular k c) (p : ℕ) [Fact p.Prime] :
    ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ n : ℕ, (padicNorm p (c n) : ℝ) ≤ C * ((n + 1 : ℝ) ^ M) := by
  obtain ⟨D, g, α, A, hc_rep, hg_rep⟩ := kRegular_linear_rep hc
  by_cases hD : D = 0
  · subst hD
    refine ⟨0, 0, le_rfl, ?_⟩
    intro n
    have hcn : c n = 0 := by simpa using hc_rep n
    simp [hcn]
  have hD_ne : Nonempty (Fin D) := ⟨⟨0, Nat.pos_of_ne_zero hD⟩⟩
  have hk_ne : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let vecNorm : ℕ → ℚ := fun n =>
    Finset.univ.sup' Finset.univ_nonempty (fun i : Fin D => padicNorm p (g i n))
  let matNorm : Matrix (Fin D) (Fin D) ℚ → ℚ := fun M =>
    Finset.univ.sup' Finset.univ_nonempty (fun ij : Fin D × Fin D => padicNorm p (M ij.1 ij.2))
  let Bq : ℚ := max 1 (Finset.univ.sup' Finset.univ_nonempty (fun r : Fin k => matNorm (A r)))
  have hBq_ge1 : 1 ≤ Bq := le_max_left _ _
  have hvec_nonneg : ∀ n, 0 ≤ vecNorm n := by
    intro n
    obtain ⟨i₀⟩ := hD_ne
    exact le_trans (padicNorm.nonneg _)
      (Finset.le_sup' (fun i : Fin D => padicNorm p (g i n)) (Finset.mem_univ i₀))
  have hstep_q : ∀ n r, r < k → vecNorm (k * n + r) ≤ Bq * vecNorm n := by
    intro n r hr
    let rf : Fin k := ⟨r, hr⟩
    apply Finset.sup'_le
    intro i _
    rw [hg_rep rf i n]
    refine padicNorm_sum_le Finset.univ (fun j => A rf i j * g j n)
      (mul_nonneg (le_trans zero_le_one hBq_ge1) (hvec_nonneg n)) ?_
    intro j _
    rw [padicNorm.mul]
    have hA_le : padicNorm p (A rf i j) ≤ Bq := by
      have h1 : padicNorm p (A rf i j) ≤ matNorm (A rf) :=
        Finset.le_sup' (fun ij : Fin D × Fin D => padicNorm p (A rf ij.1 ij.2))
          (Finset.mem_univ (i, j))
      have h2 : matNorm (A rf) ≤
          Finset.univ.sup' Finset.univ_nonempty (fun r' : Fin k => matNorm (A r')) :=
        Finset.le_sup' (fun r' : Fin k => matNorm (A r')) (Finset.mem_univ rf)
      exact le_trans (le_trans h1 h2) (le_max_right _ _)
    have hg_le : padicNorm p (g j n) ≤ vecNorm n :=
      Finset.le_sup' (fun i' : Fin D => padicNorm p (g i' n)) (Finset.mem_univ j)
    exact mul_le_mul hA_le hg_le (padicNorm.nonneg _) (le_trans zero_le_one hBq_ge1)
  let normVecR : ℕ → ℝ := fun n => (vecNorm n : ℝ)
  have hC₀R : 0 ≤ normVecR 0 := by dsimp only [normVecR]; exact_mod_cast hvec_nonneg 0
  have hBR : 1 ≤ (Bq : ℝ) := by exact_mod_cast hBq_ge1
  have hstepR : ∀ n r, r < k → normVecR (k * n + r) ≤ (Bq : ℝ) * normVecR n := by
    intro n r hr
    dsimp only [normVecR]
    exact_mod_cast hstep_q n r hr
  obtain ⟨M, hM⟩ := poly_growth_of_mul_step hk hC₀R hBR le_rfl hstepR
  let αNorm : ℚ := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin D => padicNorm p (α i))
  have hα_nonneg : 0 ≤ αNorm := by
    obtain ⟨i₀⟩ := hD_ne
    exact le_trans (padicNorm.nonneg _)
      (Finset.le_sup' (fun i : Fin D => padicNorm p (α i)) (Finset.mem_univ i₀))
  have hc_q : ∀ n, padicNorm p (c n) ≤ αNorm * vecNorm n := by
    intro n
    rw [hc_rep n]
    refine padicNorm_sum_le Finset.univ (fun i => α i * g i n)
      (mul_nonneg hα_nonneg (hvec_nonneg n)) ?_
    intro i _
    rw [padicNorm.mul]
    have h1 : padicNorm p (α i) ≤ αNorm :=
      Finset.le_sup' (fun i' : Fin D => padicNorm p (α i')) (Finset.mem_univ i)
    have h2 : padicNorm p (g i n) ≤ vecNorm n :=
      Finset.le_sup' (fun i' : Fin D => padicNorm p (g i' n)) (Finset.mem_univ i)
    exact mul_le_mul h1 h2 (padicNorm.nonneg _) hα_nonneg
  have hαR : 0 ≤ (αNorm : ℝ) := by exact_mod_cast hα_nonneg
  refine ⟨(αNorm : ℝ) * (normVecR 0 * (Bq : ℝ)), M,
    mul_nonneg hαR (mul_nonneg hC₀R (by linarith)), ?_⟩
  intro n
  have h1 : (padicNorm p (c n) : ℝ) ≤ (αNorm : ℝ) * normVecR n := by
    dsimp only [normVecR]
    exact_mod_cast hc_q n
  calc
    (padicNorm p (c n) : ℝ) ≤ (αNorm : ℝ) * normVecR n := h1
    _ ≤ (αNorm : ℝ) * ((normVecR 0 * (Bq : ℝ)) * ((n + 1 : ℝ) ^ M)) :=
      mul_le_mul_of_nonneg_left (hM n) hαR
    _ = ((αNorm : ℝ) * (normVecR 0 * (Bq : ℝ))) * ((n + 1 : ℝ) ^ M) := by ring

/-!
## 6. Theorem 2 Algebraic Core (Companion Matrix, Chain Rule, Derivative System Determinant)
-/

/-- **Theorem 2 Step B**: The `m × m` Mahler companion matrix with top row
`[-p 1 / p 0, ..., -p m / p 0]` and subdiagonal `1`s. -/
def companionMahlerMatrix {K : Type*} [Field K] (m : ℕ) (p : Fin (m + 1) → K) :
    Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j =>
    if i.1 = 0 then -(p j.succ / p 0)
    else if i.1 = j.1 + 1 then 1
    else 0

/-- **Theorem 2 Step B (Determinant of the Mahler Companion Matrix)**:
For `1 ≤ m` over any field `K`, `det (companionMahlerMatrix m p) = (-1) ^ m * (p m / p 0)`. -/
theorem companion_matrix_det {K : Type*} [Field K] {m : ℕ} (hm : 1 ≤ m)
    (p : Fin (m + 1) → K) :
    (companionMahlerMatrix m p).det = (-1 : K) ^ m * (p ⟨m, Nat.lt_succ_self m⟩ / p 0) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Matrix.det_succ_column (companionMahlerMatrix (n + 1) p) (Fin.last n)]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · have hsub :
        (companionMahlerMatrix (n + 1) p).submatrix (0 : Fin (n + 1)).succAbove
          (Fin.last n).succAbove = (1 : Matrix (Fin n) (Fin n) K) := by
      ext a b
      simp only [Matrix.submatrix_apply, companionMahlerMatrix, Matrix.of_apply,
        Fin.succAbove_zero, Fin.succAbove_last, Fin.val_succ, Fin.val_castSucc,
        Matrix.one_apply]
      have ha : a.1 + 1 ≠ 0 := Nat.succ_ne_zero a.1
      rw [ite_eq_right ha]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : a.1 + 1 ≠ b.1 + 1 := fun h => hab (Fin.ext (Nat.succ.inj h))
        rw [ite_eq_right hne, ite_eq_right hab]
    rw [hsub, Matrix.det_one, mul_one]
    simp only [companionMahlerMatrix, Matrix.of_apply, Fin.val_zero, zero_add,
      Fin.val_last, ↓reduceIte]
    have hsucc_last : (Fin.last n).succ = ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ := by
      ext; simp
    rw [hsucc_last, pow_succ]
    ring
  · intro i _ hi0
    have hi_ne : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
    have hi_lt : i.1 < n + 1 := i.2
    have hcol : companionMahlerMatrix (n + 1) p i (Fin.last n) = 0 := by
      simp only [companionMahlerMatrix, Matrix.of_apply, Fin.val_last]
      rw [ite_eq_right hi_ne, ite_eq_right (by omega)]
    rw [hcol, mul_zero, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ (0 : Fin (n + 1))) hmem

/-- **Theorem 2 Step D (Universal Chain-Rule Polynomials `U_{j,t}^{(q)}(z) ∈ ℤ[z]`)**:
Defined recursively by `U_{0,0} = 1`, `U_{0,t+1} = 0`, and
`U_{j+1,t} = ∂ U_{j,t} + q z^{q-1} U_{j,t-1}` (with `U_{j,-1} = 0`). -/
noncomputable def chainRulePoly (q : ℕ) : ℕ → ℕ → Polynomial ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, 0 => Polynomial.derivative (chainRulePoly q j 0)
  | j + 1, t + 1 =>
      Polynomial.derivative (chainRulePoly q j (t + 1)) +
        Polynomial.C (q : ℤ) * Polynomial.X ^ (q - 1) * chainRulePoly q j t

lemma chainRulePoly_eq_zero_of_lt (q : ℕ) :
    ∀ j t : ℕ, j < t → chainRulePoly q j t = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | j + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | j + 1, t + 1, h => by
    have h1 : j < t := Nat.lt_of_succ_lt_succ h
    have h2 : j < t + 1 := Nat.lt_succ_of_lt h1
    simp [chainRulePoly, chainRulePoly_eq_zero_of_lt q j (t + 1) h2,
      chainRulePoly_eq_zero_of_lt q j t h1]

/-- Diagonal formula: `U_{j,j}^{(q)}(z) = (q * z^(q - 1)) ^ j`. -/
theorem chainRulePoly_diag (q : ℕ) (j : ℕ) :
    chainRulePoly q j j = (Polynomial.C (q : ℤ) * Polynomial.X ^ (q - 1)) ^ j := by
  induction j with
  | zero =>
    simp [chainRulePoly]
  | succ j ih =>
    simp only [chainRulePoly, chainRulePoly_eq_zero_of_lt q j (j + 1) (Nat.lt_succ_self j),
      map_zero, zero_add, ih, pow_succ']

/-- First derivative chain rule for `substPow q`:
`d/dX (h(X^q)) = (q * X^(q-1)) * h'(X^q)` for `q ≥ 1`. -/
lemma derivative_substPow {q : ℕ} (hq : 1 ≤ q) (h : PowerSeries ℚ) :
    PowerSeries.derivative (substPow q h) =
      PowerSeries.C (q : ℚ) * PowerSeries.X ^ (q - 1) * substPow q (PowerSeries.derivative h) := by
  have hq_ne : q ≠ 0 := by omega
  rw [substPow_eq_subst hq_ne, PowerSeries.derivative_subst (PowerSeries.HasSubst.X_pow hq_ne),
    PowerSeries.derivative_X_pow, ← substPow_eq_subst hq_ne, mul_comm]

/-- **Theorem 2 Step D (Equation (3.2) — Higher Formal Derivatives of `h(z^q)`)**:
For `q ≥ 1`, `h ∈ ℚ⟦X⟧`, and any `j : ℕ`,
`∂^j (h(z^q)) = ∑ t = 0..j, U_{j,t}^{(q)}(z) * (∂^t h)(z^q)`. -/
theorem formal_deriv_substPow {q : ℕ} (hq : 1 ≤ q) (h : PowerSeries ℚ) (j : ℕ) :
    PowerSeries.derivative^[j] (substPow q h) =
      ∑ t ∈ Finset.range (j + 1),
        (((chainRulePoly q j t).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) *
          substPow q (PowerSeries.derivative^[t] h) := by
  let castU : ℕ → ℕ → PowerSeries ℚ := fun a b =>
    (((chainRulePoly q a b).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ)
  have hcast_deriv : ∀ a b,
      PowerSeries.derivative (castU a b) =
        (((Polynomial.derivative (chainRulePoly q a b)).map (Int.castRingHom ℚ) : Polynomial ℚ) :
          PowerSeries ℚ) := by
    intro a b
    dsimp only [castU]
    rw [PowerSeries.derivative_coe, Polynomial.derivative_map]
  have hcast_factor :
      ((((Polynomial.C (q : ℤ) * Polynomial.X ^ (q - 1)).map (Int.castRingHom ℚ) : Polynomial ℚ)) :
          PowerSeries ℚ) =
        PowerSeries.C (q : ℚ) * PowerSeries.X ^ (q - 1) := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    simp only [Int.coe_castRingHom, Int.cast_natCast]
  change PowerSeries.derivative^[j] (substPow q h) =
    ∑ t ∈ Finset.range (j + 1), castU j t * substPow q (PowerSeries.derivative^[t] h)
  induction j with
  | zero =>
    simp [castU, chainRulePoly]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hterm : ∀ t : ℕ,
        PowerSeries.derivative (castU j t * substPow q (PowerSeries.derivative^[t] h)) =
          (((Polynomial.derivative (chainRulePoly q j t)).map (Int.castRingHom ℚ) : Polynomial ℚ) :
              PowerSeries ℚ) * substPow q (PowerSeries.derivative^[t] h) +
            (PowerSeries.C (q : ℚ) * PowerSeries.X ^ (q - 1) * castU j t) *
              substPow q (PowerSeries.derivative^[t + 1] h) := by
      intro t
      rw [PowerSeries.derivative.leibniz, smul_eq_mul, smul_eq_mul, hcast_deriv,
        derivative_substPow hq, Function.iterate_succ_apply']
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    -- Expand the RHS `∑ t ∈ range (j + 2), castU (j + 1) t * substPow q (∂^t h)`
    symm
    rw [Finset.sum_range_succ']
    have hsplit : ∀ t : ℕ,
        castU (j + 1) (t + 1) * substPow q (PowerSeries.derivative^[t + 1] h) =
          (((Polynomial.derivative (chainRulePoly q j (t + 1))).map (Int.castRingHom ℚ) :
                Polynomial ℚ) : PowerSeries ℚ) *
              substPow q (PowerSeries.derivative^[t + 1] h) +
            (PowerSeries.C (q : ℚ) * PowerSeries.X ^ (q - 1) * castU j t) *
              substPow q (PowerSeries.derivative^[t + 1] h) := by
      intro t
      have hrec : castU (j + 1) (t + 1) =
          (((Polynomial.derivative (chainRulePoly q j (t + 1))).map (Int.castRingHom ℚ) :
                Polynomial ℚ) : PowerSeries ℚ) +
            PowerSeries.C (q : ℚ) * PowerSeries.X ^ (q - 1) * castU j t := by
        dsimp only [castU]
        rw [chainRulePoly, Polynomial.map_add, Polynomial.coe_add, Polynomial.map_mul,
          Polynomial.coe_mul, hcast_factor]
      rw [hrec, add_mul]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    have h0 : castU (j + 1) 0 =
        (((Polynomial.derivative (chainRulePoly q j 0)).map (Int.castRingHom ℚ) : Polynomial ℚ) :
          PowerSeries ℚ) := by
      simp [castU, chainRulePoly]
    rw [h0]
    have hfirst :
        (∑ t ∈ Finset.range (j + 1),
            (((Polynomial.derivative (chainRulePoly q j (t + 1))).map (Int.castRingHom ℚ) :
                  Polynomial ℚ) : PowerSeries ℚ) *
              substPow q (PowerSeries.derivative^[t + 1] h)) +
          (((Polynomial.derivative (chainRulePoly q j 0)).map (Int.castRingHom ℚ) : Polynomial ℚ) :
            PowerSeries ℚ) * substPow q (PowerSeries.derivative^[0] h) =
          ∑ t ∈ Finset.range (j + 1),
            (((Polynomial.derivative (chainRulePoly q j t)).map (Int.castRingHom ℚ) : Polynomial ℚ) :
              PowerSeries ℚ) * substPow q (PowerSeries.derivative^[t] h) := by
      have hcomb :=
        (Finset.sum_range_succ'
          (fun t =>
            (((Polynomial.derivative (chainRulePoly q j t)).map (Int.castRingHom ℚ) : Polynomial ℚ) :
              PowerSeries ℚ) * substPow q (PowerSeries.derivative^[t] h))
          (j + 1)).symm
      rw [hcomb, Finset.sum_range_succ,
        chainRulePoly_eq_zero_of_lt q j (j + 1) (Nat.lt_succ_self j)]
      simp
    rw [add_right_comm, hfirst]

/-- Determinant of a block lower-triangular `((ν + 1) * m) × ((ν + 1) * m)` matrix whose
`(j, j)` diagonal `m × m` block equals `(c ^ j) • A`, over any commutative ring `R`. -/
theorem blockLowerTriangular_det {R : Type*} [CommRing R] {ν m : ℕ}
    (c : R) (A : Matrix (Fin m) (Fin m) R)
    (Atilde : Matrix (Fin (ν + 1) × Fin m) (Fin (ν + 1) × Fin m) R)
    (hlower : ∀ (j t : Fin (ν + 1)) (a b : Fin m), j < t → Atilde (j, a) (t, b) = 0)
    (hdiag : ∀ (j : Fin (ν + 1)) (a b : Fin m), Atilde (j, a) (j, b) = c ^ j.1 * A a b) :
    Atilde.det = c ^ (m * ν * (ν + 1) / 2) * A.det ^ (ν + 1) := by
  let b : Fin (ν + 1) × Fin m → (Fin (ν + 1))ᵒᵈ := fun p => OrderDual.toDual p.1
  have hbt : Atilde.BlockTriangular b := by
    intro p q hpq
    exact hlower p.1 q.1 p.2 q.2 hpq
  rw [hbt.det_fintype]
  have hprod :
      ∏ k : (Fin (ν + 1))ᵒᵈ, (Atilde.toSquareBlock b k).det =
        ∏ j : Fin (ν + 1), (c ^ (m * j.1) * A.det) := by
    refine Fintype.prod_equiv OrderDual.ofDual _ _ fun k => ?_
    let j : Fin (ν + 1) := OrderDual.ofDual k
    let e : { p : Fin (ν + 1) × Fin m // b p = k } ≃ Fin m :=
      { toFun := fun p => p.1.2
        invFun := fun a => ⟨(j, a), rfl⟩
        left_inv := fun ⟨⟨j', a⟩, hj'⟩ => by
          apply Subtype.ext
          have : j' = j := OrderDual.toDual.injective hj'
          subst this
          rfl
        right_inv := fun _ => rfl }
    have hre : Matrix.reindex e e (Atilde.toSquareBlock b k) = (c ^ j.1) • A := by
      ext a₁ a₂
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock_def,
        Matrix.smul_apply, smul_eq_mul, e, Equiv.coe_fn_symm_mk]
      exact hdiag j a₁ a₂
    rw [← Matrix.det_reindex_self e (Atilde.toSquareBlock b k), hre, Matrix.det_smul,
      Fintype.card_fin, ← pow_mul, mul_comm j.1 m]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  have hsum : ∑ j : Fin (ν + 1), m * j.1 = m * ν * (ν + 1) / 2 := by
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ => i) (ν + 1),
      Finset.sum_range_id, Nat.add_sub_cancel]
    have heven : 2 ∣ (ν + 1) * ν := by
      rw [mul_comm]
      exact even_iff_two_dvd.mp (Nat.even_mul_succ_self ν)
    rw [← Nat.mul_div_assoc m heven]
    congr 1
    ring
  rw [hsum]

/-- **Theorem 2 Step D (Determinant of `diag(1, Ã)`)**:
Over any commutative ring `R`, the augmented derivative Mahler matrix
`Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 Atilde` has determinant
`c ^ (m * ν * (ν + 1) / 2) * A.det ^ (ν + 1)`. -/
theorem derivative_mahler_det {R : Type*} [CommRing R] {ν m : ℕ}
    (c : R) (A : Matrix (Fin m) (Fin m) R)
    (Atilde : Matrix (Fin (ν + 1) × Fin m) (Fin (ν + 1) × Fin m) R)
    (hlower : ∀ (j t : Fin (ν + 1)) (a b : Fin m), j < t → Atilde (j, a) (t, b) = 0)
    (hdiag : ∀ (j : Fin (ν + 1)) (a b : Fin m), Atilde (j, a) (j, b) = c ^ j.1 * A a b) :
    (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) R) 0 0 Atilde).det =
      c ^ (m * ν * (ν + 1) / 2) * A.det ^ (ν + 1) := by
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  exact blockLowerTriangular_det c A Atilde hlower hdiag

/-!
## 7. Formal Derivation on `RatFunc ℚ` and Explicit Derivative Mahler Matrix `Ã(z)`
-/

/-- Quotient-rule formula on the canonical representation `f = f.num / f.denom` in `RatFunc ℚ`. -/
private noncomputable def ratFuncDerivFun (f : RatFunc ℚ) : RatFunc ℚ :=
  algebraMap (Polynomial ℚ) (RatFunc ℚ)
      (Polynomial.derivative f.num * f.denom - f.num * Polynomial.derivative f.denom) /
    (algebraMap (Polynomial ℚ) (RatFunc ℚ) f.denom) ^ 2

private lemma algebraMap_poly_ratFunc_ne_zero {q : Polynomial ℚ} (hq : q ≠ 0) :
    algebraMap (Polynomial ℚ) (RatFunc ℚ) q ≠ 0 := by
  intro h0
  exact hq (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) (by simpa using h0))

/-- Well-definedness of `ratFuncDerivFun`: the quotient rule holds on **every** fraction
representation `p / q` with `q ≠ 0`. -/
private lemma ratFuncDerivFun_div (p q : Polynomial ℚ) (hq : q ≠ 0) :
    ratFuncDerivFun
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) p / algebraMap (Polynomial ℚ) (RatFunc ℚ) q) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ)
          (Polynomial.derivative p * q - p * Polynomial.derivative q) /
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) q) ^ 2 := by
  set f : RatFunc ℚ :=
    algebraMap (Polynomial ℚ) (RatFunc ℚ) p / algebraMap (Polynomial ℚ) (RatFunc ℚ) q
  have hfd_ne : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hq_ne : algebraMap (Polynomial ℚ) (RatFunc ℚ) q ≠ 0 := algebraMap_poly_ratFunc_ne_zero hq
  have hfd_ne' : algebraMap (Polynomial ℚ) (RatFunc ℚ) f.denom ≠ 0 :=
    algebraMap_poly_ratFunc_ne_zero hfd_ne
  have hfrac :
      algebraMap (Polynomial ℚ) (RatFunc ℚ) f.num /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) f.denom =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) p /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) q := by
    rw [RatFunc.num_div_denom]
  have hcross_rf :
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (f.num * q) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (p * f.denom) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hfd_ne' hq_ne).mp hfrac
  have hcross : f.num * q = p * f.denom :=
    IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ) hcross_rf
  have hderiv :
      Polynomial.derivative f.num * q + f.num * Polynomial.derivative q =
        Polynomial.derivative p * f.denom + p * Polynomial.derivative f.denom := by
    have h := congr_arg Polynomial.derivative hcross
    simpa [Polynomial.derivative_mul] using h
  have hpoly_id :
      (Polynomial.derivative f.num * f.denom - f.num * Polynomial.derivative f.denom) * q ^ 2 =
        (Polynomial.derivative p * q - p * Polynomial.derivative q) * f.denom ^ 2 := by
    linear_combination
      (f.denom * q) * hderiv -
        (q * Polynomial.derivative f.denom + f.denom * Polynomial.derivative q) * hcross
  dsimp only [ratFuncDerivFun]
  rw [div_eq_div_iff (pow_ne_zero 2 hfd_ne') (pow_ne_zero 2 hq_ne)]
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, hpoly_id]

private lemma ratFuncDerivFun_add (f g : RatFunc ℚ) :
    ratFuncDerivFun (f + g) = ratFuncDerivFun f + ratFuncDerivFun g := by
  have hfd : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hgd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hfd' : algebraMap (Polynomial ℚ) (RatFunc ℚ) f.denom ≠ 0 :=
    algebraMap_poly_ratFunc_ne_zero hfd
  have hgd' : algebraMap (Polynomial ℚ) (RatFunc ℚ) g.denom ≠ 0 :=
    algebraMap_poly_ratFunc_ne_zero hgd
  have hadd :
      f + g =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (f.num * g.denom + g.num * f.denom) /
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp [hfd', hgd']
  rw [hadd, ratFuncDerivFun_div _ _ (mul_ne_zero hfd hgd)]
  dsimp only [ratFuncDerivFun]
  simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
  field_simp [hfd', hgd']
  ring

private lemma ratFuncDerivFun_const_mul (c : ℚ) (f : RatFunc ℚ) :
    ratFuncDerivFun (algebraMap ℚ (RatFunc ℚ) c * f) =
      algebraMap ℚ (RatFunc ℚ) c * ratFuncDerivFun f := by
  have hfd : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hfd' : algebraMap (Polynomial ℚ) (RatFunc ℚ) f.denom ≠ 0 :=
    algebraMap_poly_ratFunc_ne_zero hfd
  have hC : algebraMap ℚ (RatFunc ℚ) c =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C c) := by
    rw [IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) (RatFunc ℚ), Polynomial.algebraMap_eq]
  rw [hC]
  have hmul :
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C c) * f =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C c * f.num) /
          algebraMap (Polynomial ℚ) (RatFunc ℚ) f.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom f]
    rw [map_mul, mul_div_assoc]
  rw [hmul, ratFuncDerivFun_div _ _ hfd]
  dsimp only [ratFuncDerivFun]
  simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    map_sub, map_mul]
  field_simp [hfd']

private lemma ratFuncDerivFun_one : ratFuncDerivFun 1 = 0 := by
  have hone :
      (1 : RatFunc ℚ) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 / algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 := by
    simp
  rw [hone, ratFuncDerivFun_div 1 1 one_ne_zero]
  simp

private lemma ratFuncDerivFun_mul (f g : RatFunc ℚ) :
    ratFuncDerivFun (f * g) = f * ratFuncDerivFun g + g * ratFuncDerivFun f := by
  have hfd : f.denom ≠ 0 := RatFunc.denom_ne_zero f
  have hgd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hfd' : algebraMap (Polynomial ℚ) (RatFunc ℚ) f.denom ≠ 0 :=
    algebraMap_poly_ratFunc_ne_zero hfd
  have hgd' : algebraMap (Polynomial ℚ) (RatFunc ℚ) g.denom ≠ 0 :=
    algebraMap_poly_ratFunc_ne_zero hgd
  have hmul :
      f * g =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (f.num * g.num) /
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [map_mul, map_mul, div_mul_div_comm]
  rw [hmul, ratFuncDerivFun_div _ _ (mul_ne_zero hfd hgd)]
  dsimp only [ratFuncDerivFun]
  conv_rhs =>
    lhs; lhs; rw [← RatFunc.num_div_denom f]
  conv_rhs =>
    rhs; lhs; rw [← RatFunc.num_div_denom g]
  simp only [Polynomial.derivative_mul, map_add, map_sub, map_mul]
  field_simp [hfd', hgd']
  ring

/-- The canonical `ℚ`-derivation `d/dz` on the rational function field `RatFunc ℚ`, bundling
well-definedness, `ℚ`-linearity, `d(1) = 0`, and the Leibniz rule. -/
noncomputable def ratFuncDerivation : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) where
  toFun := ratFuncDerivFun
  map_add' := ratFuncDerivFun_add
  map_smul' c f := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
    exact ratFuncDerivFun_const_mul c f
  map_one_eq_zero' := ratFuncDerivFun_one
  leibniz' f g := by
    simpa [smul_eq_mul] using ratFuncDerivFun_mul f g

/-- Formal derivative `d/dz : RatFunc ℚ → RatFunc ℚ` (underlying map of `ratFuncDerivation`). -/
noncomputable def ratFuncDeriv : RatFunc ℚ → RatFunc ℚ :=
  ratFuncDerivation

lemma ratFuncDeriv_div (p q : Polynomial ℚ) (hq : q ≠ 0) :
    ratFuncDeriv
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) p / algebraMap (Polynomial ℚ) (RatFunc ℚ) q) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ)
          (Polynomial.derivative p * q - p * Polynomial.derivative q) /
        (algebraMap (Polynomial ℚ) (RatFunc ℚ) q) ^ 2 :=
  ratFuncDerivFun_div p q hq

lemma ratFuncDeriv_algebraMap (p : Polynomial ℚ) :
    ratFuncDeriv (algebraMap (Polynomial ℚ) (RatFunc ℚ) p) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.derivative p) := by
  have h := ratFuncDeriv_div p 1 one_ne_zero
  simpa using h

lemma ratFuncDeriv_add (f g : RatFunc ℚ) :
    ratFuncDeriv (f + g) = ratFuncDeriv f + ratFuncDeriv g :=
  ratFuncDerivFun_add f g

lemma ratFuncDeriv_const_mul (c : ℚ) (f : RatFunc ℚ) :
    ratFuncDeriv ((c : RatFunc ℚ) * f) = (c : RatFunc ℚ) * ratFuncDeriv f := by
  rw [← eq_ratCast (algebraMap ℚ (RatFunc ℚ)) c]
  exact ratFuncDerivFun_const_mul c f

lemma ratFuncDeriv_mul (f g : RatFunc ℚ) :
    ratFuncDeriv (f * g) = f * ratFuncDeriv g + g * ratFuncDeriv f :=
  ratFuncDerivFun_mul f g

/-- **Theorem 2 Step D (Explicit Derivative Mahler Matrix `Ã(z)`)**:
Given any `m × m` Mahler transition matrix `A(z) ∈ M_m(ℚ(z))`, explicitly construct the
`((ν + 1) * m) × ((ν + 1) * m)` block matrix whose `(j, t)` block (`0 ≤ j, t ≤ ν`) is
`Ã_{j,t}(z) = ∑_{r=t}^j C(j, r) U_{r,t}^{(k)}(z) A^{(j-r)}(z)` for `t ≤ j` and `0` for `t > j`. -/
noncomputable def derivativeMahlerMatrix (k ν : ℕ) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) (RatFunc ℚ)) :
    Matrix (Fin (ν + 1) × Fin m) (Fin (ν + 1) × Fin m) (RatFunc ℚ) :=
  fun (j, a) (t, b) =>
    if t.1 ≤ j.1 then
      ∑ r ∈ Finset.Icc t.1 j.1,
        ((Nat.choose j.1 r : ℚ) : RatFunc ℚ) *
          algebraMap (Polynomial ℚ) (RatFunc ℚ)
            ((chainRulePoly k r t.1).map (Int.castRingHom ℚ)) *
          (ratFuncDeriv^[j.1 - r] (A a b))
    else 0

/-- Block lower-triangularity of the explicitly constructed derivative Mahler matrix `Ã(z)`. -/
theorem derivativeMahlerMatrix_lower (k ν : ℕ) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) (RatFunc ℚ)) :
    ∀ (j t : Fin (ν + 1)) (a b : Fin m), j < t →
      derivativeMahlerMatrix k ν A (j, a) (t, b) = 0 := by
  intro j t a b hjt
  have hnot : ¬ t.1 ≤ j.1 := Nat.not_le_of_gt hjt
  simp [derivativeMahlerMatrix, hnot]

/-- Diagonal-block formula for the explicitly constructed derivative Mahler matrix `Ã(z)`:
its `(j, j)` block equals `(k * z^(k - 1))^j * A(z)`. -/
theorem derivativeMahlerMatrix_diag (k ν : ℕ) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) (RatFunc ℚ)) :
    ∀ (j : Fin (ν + 1)) (a b : Fin m),
      derivativeMahlerMatrix k ν A (j, a) (j, b) =
        (algebraMap (Polynomial ℚ) (RatFunc ℚ)
            (Polynomial.C (k : ℚ) * Polynomial.X ^ (k - 1))) ^ j.1 *
          A a b := by
  intro j a b
  simp only [derivativeMahlerMatrix, le_rfl, ↓reduceIte, Finset.Icc_self, Finset.sum_singleton,
    Nat.choose_self, Nat.cast_one, Rat.cast_one, one_mul, Nat.sub_self, Function.iterate_zero,
    id_eq, chainRulePoly_diag]
  have hmap :
      ((Polynomial.C (k : ℤ) * Polynomial.X ^ (k - 1)) ^ j.1).map (Int.castRingHom ℚ) =
        (Polynomial.C (k : ℚ) * Polynomial.X ^ (k - 1)) ^ j.1 := by
    rw [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X]
    simp only [Int.coe_castRingHom, Int.cast_natCast]
  rw [hmap, map_pow]

/-- **Theorem 2 Step D (Assumption-Free Determinant of `diag(1, Ã(z))` over `RatFunc ℚ`)**:
For any `A : Matrix (Fin m) (Fin m) (RatFunc ℚ)`, the explicitly constructed augmented derivative
Mahler matrix `diag(1, derivativeMahlerMatrix k ν A)` has determinant
`(k * z^(k - 1)) ^ (m * ν * (ν + 1) / 2) * A.det ^ (ν + 1)`. -/
theorem derivative_mahler_matrix_det_ratFunc (k ν : ℕ) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) (RatFunc ℚ)) :
    (Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) (RatFunc ℚ)) 0 0
        (derivativeMahlerMatrix k ν A)).det =
      (algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C (k : ℚ) * Polynomial.X ^ (k - 1))) ^
          (m * ν * (ν + 1) / 2) *
        A.det ^ (ν + 1) :=
  derivative_mahler_det _ A (derivativeMahlerMatrix k ν A)
    (derivativeMahlerMatrix_lower k ν A) (derivativeMahlerMatrix_diag k ν A)

end DualPlaceMahler
