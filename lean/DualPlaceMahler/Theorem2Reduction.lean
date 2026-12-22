import DualPlaceMahler.PadicDiskEval
import DualPlaceMahler.LiftingCore
import DualPlaceMahler.RegularToMahler
import DualPlaceMahler.Applications
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Theorem 2 Reduction from Theorem 1 (Cleared-Polynomial Architecture)

This module proves `theorem2_from_theorem1`: the full derivation of
`DualPlaceSpecializationConsistency` (Theorem 2) from the cleared-polynomial
p-adic linear Mahler lifting interface `PadicLinearMahlerLifting` (Theorem 1),
with zero `sorry`, zero custom axioms, and zero `RatFunc` calculus.

## Overview of the 4-Step Reduction
- **Step A**: Handle `f = 0` directly; for `f ≠ 0`, invoke `exists_minimal_mahler_rel`
  to obtain a minimal-order scalar `k`-Mahler relation `∑_{j=0}^m P_j(z) f(z^{k^j}) = 0`
  with `1 ≤ m`, `P_0 ≠ 0`, `P_m ≠ 0`.
- **Step B**: Build the cleared polynomial companion matrix `(P_0, B_comp)` satisfying
  `P_0 * F_i = ∑_j B_comp_{i,j} * F_j(z^k)` for `F_s(z) = f(z^{k^s})`, with
  `det B_comp = (-1)^m * P_m * P_0^(m - 1) ≠ 0`.
- **Step C**: Choose a regular shift `M` such that `P_0` and `P_m` do not vanish along
  the forward orbit `β^{k^n} = α^{k^{M + n}}`, and iterate the cleared companion system `M`
  times to obtain a cleared relation `D(z) f(z) = ∑_s N_s(z) F_s(z^{k^M})` with `D ≠ 0`.
- **Step D**: Factor `D(z) = (z - α)^ν * Dtilde(z)` (`Dtilde(α) ≠ 0`), apply `∂^ν` via
  `formal_leibniz_factor_eval` and `formal_deriv_substPow`, construct the cleared
  block-lower-triangular derivative Mahler system `(P_0^{ν+1}, B_aug)` for
  `(1, F, F', ..., F^{(ν)})` directly over `Polynomial ℚ`, verify its determinant via
  `blockLowerTriangular_det`, apply Theorem 1 + Corollary 1.1 (`subfield_descent_linear_form`),
  and evaluate the descended formal identity in `ℝ` to conclude `HasSum ... (val : ℝ)`.
-/

namespace DualPlaceMahler

open scoped BigOperators Polynomial PowerSeries

/-!
## 1. Theorem 1 Cleared-Polynomial Interface
-/

/-- The algebraic closure of `ℚ`. -/
abbrev Qbar := AlgebraicClosure ℚ

/-- **Theorem 1 Interface (p-Adic Linear Mahler Lifting, Cleared-Polynomial Form)**:
Equivalent to `f(z) = A(z) f(z^k)` with `A(z) = b(z)⁻¹ B(z)` and `det A(z) = b(z)⁻ᵐ det B(z)`,
phrased purely with polynomial denominator `b` and polynomial matrix `B`. -/
def PadicLinearMahlerLifting (p : ℕ) [Fact p.Prime] (ι_p : Qbar →+* ℂ_[p]) : Prop :=
  ∀ (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m),
    ∀ (b : Polynomial Qbar) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar))
      (f : Fin m → PowerSeries Qbar) (R : ℝ) (α : Qbar) (τ : Fin m → Qbar),
      b ≠ 0 →
      B.det ≠ 0 →
      (∀ i, ConvergesOnPadicDisk p R ((f i).map ι_p)) →
      (∀ i, (b : PowerSeries Qbar) * f i =
        ∑ j : Fin m, (B i j : PowerSeries Qbar) *
          PowerSeries.expand k (by omega) (f j)) →
      α ≠ 0 →
      ‖ι_p α‖ < min R 1 →
      (∀ n : ℕ, b.eval (α ^ (k ^ n)) ≠ 0 ∧ B.det.eval (α ^ (k ^ n)) ≠ 0) →
      (∑ i : Fin m, ι_p (τ i) * evalPadic ((f i).map ι_p) (ι_p α) = 0) →
      ∃ Lbar : Fin m → Polynomial Qbar,
        (∑ i : Fin m, (Lbar i : PowerSeries Qbar) * f i = 0) ∧
        (∀ i : Fin m, (Lbar i).eval α = τ i)

private lemma coe_poly_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    ((∑ i ∈ s, f i : Polynomial ℚ) : PowerSeries ℚ) = ∑ i ∈ s, (f i : PowerSeries ℚ) :=
  map_sum Polynomial.coeToPowerSeries.ringHom f s

/-!
## 2. Step B: Cleared Polynomial Companion Matrix
-/

section StepB

/-- Cleared `m × m` polynomial companion matrix with top row `[-P 1, ..., -P m]`
and subdiagonal `P 0`. -/
noncomputable def clearedCompanionMatrix (m : ℕ) (P : Fin (m + 1) → Polynomial ℚ) :
    Matrix (Fin m) (Fin m) (Polynomial ℚ) :=
  Matrix.of fun i j =>
    if i.1 = 0 then -P j.succ
    else if i.1 = j.1 + 1 then P 0
    else 0

/-- Determinant of the cleared polynomial companion matrix:
`det (clearedCompanionMatrix m P) = (-1)^m * P m * (P 0)^(m - 1)`. -/
theorem clearedCompanionMatrix_det {m : ℕ} (hm : 1 ≤ m) (P : Fin (m + 1) → Polynomial ℚ) :
    (clearedCompanionMatrix m P).det =
      (-1 : Polynomial ℚ) ^ m * P ⟨m, Nat.lt_succ_self m⟩ * (P 0) ^ (m - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Matrix.det_succ_column (clearedCompanionMatrix (n + 1) P) (Fin.last n)]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · have hsub :
        (clearedCompanionMatrix (n + 1) P).submatrix (0 : Fin (n + 1)).succAbove
          (Fin.last n).succAbove = (P 0) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℚ)) := by
      ext a b
      simp only [Matrix.submatrix_apply, clearedCompanionMatrix, Matrix.of_apply,
        Fin.succAbove_zero, Fin.succAbove_last, Fin.val_succ, Fin.val_castSucc,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      have ha : a.1 + 1 ≠ 0 := Nat.succ_ne_zero a.1
      rw [ite_eq_right ha]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : a.1 + 1 ≠ b.1 + 1 := fun h => hab (Fin.ext (Nat.succ.inj h))
        rw [ite_eq_right hne, ite_eq_right hab, mul_zero]
    rw [hsub, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    simp only [clearedCompanionMatrix, Matrix.of_apply, Fin.val_zero, zero_add,
      Fin.val_last, ↓reduceIte]
    have hsucc_last : (Fin.last n).succ = ⟨n.succ, Nat.lt_succ_self n.succ⟩ := by
      ext; simp
    rw [hsucc_last, Nat.succ_sub_one, pow_succ]
    ring
  · intro i _ hi0
    have hi_ne : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
    have hi_lt : i.1 < n + 1 := i.2
    have hcol : clearedCompanionMatrix (n + 1) P i (Fin.last n) = 0 := by
      simp only [clearedCompanionMatrix, Matrix.of_apply, Fin.val_last]
      rw [ite_eq_right hi_ne, ite_eq_right (by omega)]
    rw [hcol, mul_zero, zero_mul]
  · intro hmem
    exact absurd (Finset.mem_univ (0 : Fin (n + 1))) hmem

/-- Cleared companion functional equation for `F s = substPow (k^s) f`. -/
lemma clearedCompanionMatrix_system {k m : ℕ} (hk : 2 ≤ k) (f : PowerSeries ℚ)
    (P : Fin (m + 1) → Polynomial ℚ)
    (hrel : ∑ j : Fin (m + 1), (P j : PowerSeries ℚ) * substPow (k ^ j.1) f = 0) :
    ∀ i : Fin m,
      (P 0 : PowerSeries ℚ) * substPow (k ^ i.1) f =
        ∑ j : Fin m, (clearedCompanionMatrix m P i j : PowerSeries ℚ) *
          substPow k (substPow (k ^ j.1) f) := by
  have hk_ne : k ≠ 0 := by omega
  intro i
  by_cases hi0 : i.1 = 0
  · rw [hi0, pow_zero, substPow_one]
    have hsplit : (P 0 : PowerSeries ℚ) * f +
        ∑ j : Fin m, (P j.succ : PowerSeries ℚ) * substPow (k ^ (j.1 + 1)) f = 0 := by
      rw [Fin.sum_univ_succ] at hrel
      simpa only [Fin.val_zero, pow_zero, substPow_one, Fin.val_succ] using hrel
    have hneg : (P 0 : PowerSeries ℚ) * f =
        - ∑ j : Fin m, (P j.succ : PowerSeries ℚ) * substPow (k ^ (j.1 + 1)) f :=
      eq_neg_of_add_eq_zero_left hsplit
    rw [hneg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [clearedCompanionMatrix, Matrix.of_apply, hi0, ↓reduceIte, Polynomial.coe_neg, neg_mul]
    rw [← substPow_mul_exp hk_ne (pow_ne_zero j.1 hk_ne), pow_succ']
  · let j₀ : Fin m := ⟨i.1 - 1, by omega⟩
    rw [Finset.sum_eq_single j₀]
    · have hij : i.1 = j₀.1 + 1 := by dsimp only [j₀]; omega
      simp only [clearedCompanionMatrix, Matrix.of_apply, hij, Nat.succ_ne_zero, ↓reduceIte]
      rw [← substPow_mul_exp hk_ne (pow_ne_zero j₀.1 hk_ne), ← pow_succ', ← hij]
    · intro j _ hne
      have hij : i.1 ≠ j.1 + 1 := by
        intro h
        apply hne
        ext
        dsimp only [j₀]
        omega
      simp only [clearedCompanionMatrix, Matrix.of_apply, hi0, hij, ↓reduceIte,
        Polynomial.coe_zero, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_univ j₀) hmem

end StepB

/-!
## 3. Step C: Regular Shift and Iterated Cleared Mahler System
-/

section StepC

/-- Composing a nonzero polynomial over `ℚ` with `X^q` (`q ≠ 0`) stays nonzero. -/
lemma poly_comp_X_pow_ne_zero {b : Polynomial ℚ} (hb : b ≠ 0) {q : ℕ} (hq : q ≠ 0) :
    b.comp (Polynomial.X ^ q) ≠ 0 := by
  intro h0
  have hps : substPow q (b : PowerSeries ℚ) = 0 := by
    rw [substPow_coe_poly hq, h0, Polynomial.coe_zero]
  apply hb
  ext d
  have hc := congr_arg (PowerSeries.coeff (q * d)) hps
  rw [coeff_substPow_mul hq, Polynomial.coeff_coe, map_zero] at hc
  simpa using hc

/-- Iterating a cleared polynomial Mahler system `(b, B)` `M` times produces a cleared
polynomial system `(D, BM)` with `D ≠ 0` and shift `k^M`. -/
lemma iterated_cleared_mahler {k m : ℕ} (hk : 2 ≤ k) (b : Polynomial ℚ) (hb : b ≠ 0)
    (B : Matrix (Fin m) (Fin m) (Polynomial ℚ)) (F : Fin m → PowerSeries ℚ)
    (hsys : ∀ i : Fin m,
      (b : PowerSeries ℚ) * F i = ∑ j : Fin m, (B i j : PowerSeries ℚ) * substPow k (F j)) :
    ∀ M : ℕ, ∃ (D : Polynomial ℚ) (BM : Matrix (Fin m) (Fin m) (Polynomial ℚ)),
      D ≠ 0 ∧ ∀ i : Fin m,
        (D : PowerSeries ℚ) * F i =
          ∑ j : Fin m, (BM i j : PowerSeries ℚ) * substPow (k ^ M) (F j)
  | 0 => by
    refine ⟨1, 1, one_ne_zero, fun i => ?_⟩
    simp only [Polynomial.coe_one, one_mul, pow_zero, substPow_one]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hmem
      exact absurd (Finset.mem_univ i) hmem
  | M + 1 => by
    have hk_ne : k ≠ 0 := by omega
    have hkM_ne : k ^ M ≠ 0 := pow_ne_zero M hk_ne
    obtain ⟨D, BM, hD_ne, hDM⟩ := iterated_cleared_mahler hk b hb B F hsys M
    let bM : Polynomial ℚ := b.comp (Polynomial.X ^ (k ^ M))
    have hbM_ne : bM ≠ 0 := poly_comp_X_pow_ne_zero hb hkM_ne
    let BM' : Matrix (Fin m) (Fin m) (Polynomial ℚ) :=
      Matrix.of fun i t => ∑ j : Fin m, BM i j * (B j t).comp (Polynomial.X ^ (k ^ M))
    refine ⟨D * bM, BM', mul_ne_zero hD_ne hbM_ne, fun i => ?_⟩
    have hstep : ∀ j : Fin m,
        (bM : PowerSeries ℚ) * substPow (k ^ M) (F j) =
          ∑ t : Fin m, (((B j t).comp (Polynomial.X ^ (k ^ M)) : Polynomial ℚ) : PowerSeries ℚ) *
            substPow (k ^ (M + 1)) (F t) := by
      intro j
      have hsub := congr_arg (substPow (k ^ M)) (hsys j)
      rw [substPow_mul, substPow_coe_poly hkM_ne, substPow_sum] at hsub
      rw [hsub]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [substPow_mul, substPow_coe_poly hkM_ne, ← substPow_mul_exp hkM_ne hk_ne, ← pow_succ]
    calc
      ((D * bM : Polynomial ℚ) : PowerSeries ℚ) * F i
          = (bM : PowerSeries ℚ) * ((D : PowerSeries ℚ) * F i) := by
            rw [Polynomial.coe_mul]; ring
      _ = (bM : PowerSeries ℚ) *
            ∑ j : Fin m, (BM i j : PowerSeries ℚ) * substPow (k ^ M) (F j) := by
            rw [hDM i]
      _ = ∑ j : Fin m, (BM i j : PowerSeries ℚ) * ((bM : PowerSeries ℚ) * substPow (k ^ M) (F j)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin m, (BM i j : PowerSeries ℚ) *
            ∑ t : Fin m, (((B j t).comp (Polynomial.X ^ (k ^ M)) : Polynomial ℚ) : PowerSeries ℚ) *
              substPow (k ^ (M + 1)) (F t) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hstep j]
      _ = ∑ j : Fin m, ∑ t : Fin m,
            ((BM i j * (B j t).comp (Polynomial.X ^ (k ^ M)) : Polynomial ℚ) : PowerSeries ℚ) *
              substPow (k ^ (M + 1)) (F t) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by rw [Polynomial.coe_mul, mul_assoc]
      _ = ∑ t : Fin m, ∑ j : Fin m,
            ((BM i j * (B j t).comp (Polynomial.X ^ (k ^ M)) : Polynomial ℚ) : PowerSeries ℚ) *
              substPow (k ^ (M + 1)) (F t) := Finset.sum_comm
      _ = ∑ t : Fin m, (BM' i t : PowerSeries ℚ) * substPow (k ^ (M + 1)) (F t) := by
            refine Finset.sum_congr rfl fun t _ => ?_
            dsimp only [BM', Matrix.of_apply]
            rw [coe_poly_sum, Finset.sum_mul]

/-- Existence of a regular shift `M`: since `0 < |α|_p < 1` and `k ≥ 2`, the orbit
`n ↦ α^{k^n}` is injective, so any nonzero polynomial `Q ∈ ℚ[X]` vanishes at only
finitely many points of the orbit. -/
lemma exists_regular_shift {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    {α : ℚ} (hα_ne : α ≠ 0) (hα_lt : (padicNorm p α : ℝ) < 1)
    {Q : Polynomial ℚ} (hQ : Q ≠ 0) :
    ∃ M : ℕ, ∀ n ≥ M, Q.eval (α ^ (k ^ n)) ≠ 0 := by
  classical
  have hr_pos : (0 : ℝ) < (padicNorm p α : ℝ) := by
    have hne : padicNorm p α ≠ 0 := padicNorm.ne_zero hα_ne
    exact_mod_cast lt_of_le_of_ne (padicNorm.nonneg α) hne.symm
  have hnorm_pow : ∀ n : ℕ, (padicNorm p (α ^ n) : ℝ) = (padicNorm p α : ℝ) ^ n := by
    intro n
    rw [← norm_algebraMap_rat_padicComplex p (α ^ n), map_pow, norm_pow,
      norm_algebraMap_rat_padicComplex]
  have hinj : Function.Injective (fun n : ℕ => α ^ (k ^ n)) := by
    have hanti : StrictAnti (fun n : ℕ => (padicNorm p (α ^ (k ^ n)) : ℝ)) := by
      intro a b hab
      dsimp only
      rw [hnorm_pow, hnorm_pow]
      have hpow_lt : k ^ a < k ^ b := Nat.pow_lt_pow_right (by omega : 1 < k) hab
      exact pow_lt_pow_right_of_lt_one₀ hr_pos hα_lt hpow_lt
    intro a b hab
    dsimp only at hab
    apply hanti.injective
    dsimp only
    rw [hab]
  have hfin_roots : Set.Finite {x : ℚ | Q.eval x = 0} := by
    refine (Q.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ]
    exact hx
  have hfin_pre : Set.Finite {n : ℕ | Q.eval (α ^ (k ^ n)) = 0} :=
    hfin_roots.preimage (Set.injOn_of_injective hinj)
  let S : Finset ℕ := hfin_pre.toFinset
  refine ⟨S.sup id + 1, fun n hn hzero => ?_⟩
  have hmem : n ∈ S := hfin_pre.mem_toFinset.mpr hzero
  have hle : n ≤ S.sup id := Finset.le_sup (f := id) hmem
  omega

end StepC

/-!
## 4. Step D: Root-Multiplicity Factoring and Cleared Derivative Mahler System
-/

section StepD

/-- Factor out the exact multiplicity of `α` from a nonzero polynomial `D ∈ ℚ[X]`. -/
lemma poly_factor_rootMultiplicity (D : Polynomial ℚ) (hD : D ≠ 0) (α : ℚ) :
    ∃ Dtilde : Polynomial ℚ,
      D = (Polynomial.X - Polynomial.C α) ^ (D.rootMultiplicity α) * Dtilde ∧
      Dtilde.eval α ≠ 0 := by
  obtain ⟨Dtilde, hDtilde⟩ := Polynomial.pow_rootMultiplicity_dvd D α
  refine ⟨Dtilde, hDtilde, ?_⟩
  intro heval
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr heval
  apply Polynomial.pow_rootMultiplicity_not_dvd hD α
  refine ⟨q, ?_⟩
  conv_lhs => rw [hDtilde, hq]
  rw [pow_succ]
  ring

/-- Polynomial coefficients arising from differentiating `P(z) * h(z^q)` `j` times. -/
noncomputable def derivSubstPoly (q j t : ℕ) (P : Polynomial ℚ) : Polynomial ℚ :=
  ∑ r ∈ Finset.range (j + 1),
    Polynomial.C (Nat.choose j r : ℚ) *
      (Polynomial.derivative^[j - r] P) *
      (chainRulePoly q r t).map (Int.castRingHom ℚ)

/-- Diagonal evaluation of `derivSubstPoly`:
`derivSubstPoly q j j P = P * (q * X^(q - 1))^j`. -/
lemma derivSubstPoly_diag (q j : ℕ) (P : Polynomial ℚ) :
    derivSubstPoly q j j P = P * (Polynomial.C (q : ℚ) * Polynomial.X ^ (q - 1)) ^ j := by
  unfold derivSubstPoly
  rw [Finset.sum_eq_single j]
  · rw [Nat.choose_self, Nat.cast_one, map_one, one_mul, Nat.sub_self, Function.iterate_zero,
      id_eq, chainRulePoly_diag]
    have hmap :
        ((Polynomial.C (q : ℤ) * Polynomial.X ^ (q - 1)) ^ j).map (Int.castRingHom ℚ) =
          (Polynomial.C (q : ℚ) * Polynomial.X ^ (q - 1)) ^ j := by
      rw [Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X]
      simp only [Int.coe_castRingHom, Int.cast_natCast]
    rw [hmap]
  · intro r hr hrj
    have hlt : r < j := by
      have := Finset.mem_range.mp hr
      omega
    rw [chainRulePoly_eq_zero_of_lt q r j hlt, Polynomial.map_zero, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hmem

/-- Formal `j`-th derivative of `P(z) * substPow q h` (`q ≥ 1`), expressed purely in terms of
`derivSubstPoly q j t P` and `substPow q (∂^t h)` for `0 ≤ t ≤ j`. -/
lemma formal_deriv_poly_mul_substPow {q : ℕ} (hq : 1 ≤ q) (j : ℕ)
    (P : Polynomial ℚ) (h : PowerSeries ℚ) :
    PowerSeries.derivative^[j] ((P : PowerSeries ℚ) * substPow q h) =
      ∑ t ∈ Finset.range (j + 1),
        (derivSubstPoly q j t P : PowerSeries ℚ) *
          substPow q (PowerSeries.derivative^[t] h) := by
  rw [iterate_derivative_mul]
  have hexp : ∀ r ∈ Finset.range (j + 1),
      PowerSeries.C (Nat.choose j r : ℚ) *
          (PowerSeries.derivative^[j - r] (P : PowerSeries ℚ)) *
          (PowerSeries.derivative^[r] (substPow q h)) =
        ∑ t ∈ Finset.range (j + 1),
          (((Polynomial.C (Nat.choose j r : ℚ) *
              (Polynomial.derivative^[j - r] P) *
              (chainRulePoly q r t).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ)) *
            substPow q (PowerSeries.derivative^[t] h) := by
    intro r hr
    have hr_le : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [powerSeries_iterate_derivative_coe_poly, formal_deriv_substPow hq h r]
    have hpad :
        ∑ t ∈ Finset.range (r + 1),
            (((chainRulePoly q r t).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) *
              substPow q (PowerSeries.derivative^[t] h) =
          ∑ t ∈ Finset.range (j + 1),
            (((chainRulePoly q r t).map (Int.castRingHom ℚ) : Polynomial ℚ) : PowerSeries ℚ) *
              substPow q (PowerSeries.derivative^[t] h) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr_le)) ?_
      intro t _ ht_not
      have hlt : r < t := by
        rw [Finset.mem_range] at ht_not
        omega
      rw [chainRulePoly_eq_zero_of_lt q r t hlt, Polynomial.map_zero, Polynomial.coe_zero, zero_mul]
    rw [hpad, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Polynomial.coe_mul, Polynomial.coe_C, mul_assoc]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold derivSubstPoly
  rw [coe_poly_sum, Finset.sum_mul]

/-- Triangular cleared-polynomial induction for the derivative Mahler system:
from `b * F a = ∑ s, B a s * substPow k (F s)`, construct `m × m` polynomial matrices
`Q j t` (`j ≤ N`) with `Q j t = 0` for `t > j`, diagonal block `b^j * (k X^{k-1})^j * B`,
and `b^(j + 1) * ∂^j (F a) = ∑_{t ≤ j} ∑_s Q j t a s * substPow k (∂^t (F s))`. -/
lemma cleared_deriv_mahler_rows {k m : ℕ} (hk : 2 ≤ k) (b : Polynomial ℚ)
    (B : Matrix (Fin m) (Fin m) (Polynomial ℚ)) (F : Fin m → PowerSeries ℚ)
    (hsys : ∀ a : Fin m,
      (b : PowerSeries ℚ) * F a = ∑ s : Fin m, (B a s : PowerSeries ℚ) * substPow k (F s)) :
    ∀ N : ℕ, ∃ Q : ℕ → ℕ → Matrix (Fin m) (Fin m) (Polynomial ℚ),
      (∀ j ≤ N, ∀ t, j < t → Q j t = 0) ∧
      (∀ j ≤ N, ∀ a s : Fin m,
        Q j j a s = b ^ j * (Polynomial.C (k : ℚ) * Polynomial.X ^ (k - 1)) ^ j * B a s) ∧
      (∀ j ≤ N, ∀ a : Fin m,
        ((b ^ (j + 1) : Polynomial ℚ) : PowerSeries ℚ) * PowerSeries.derivative^[j] (F a) =
          ∑ t ∈ Finset.range (j + 1), ∑ s : Fin m,
            (Q j t a s : PowerSeries ℚ) * substPow k (PowerSeries.derivative^[t] (F s)))
  | 0 => by
    let Q : ℕ → ℕ → Matrix (Fin m) (Fin m) (Polynomial ℚ) := fun j t =>
      if j = 0 ∧ t = 0 then B else 0
    refine ⟨Q, ?_, ?_, ?_⟩
    · intro j hj t hjt
      have hj0 : j = 0 := by omega
      have ht0 : t ≠ 0 := by omega
      simp [Q, hj0, ht0]
    · intro j hj a s
      have hj0 : j = 0 := by omega
      subst hj0
      simp [Q]
    · intro j hj a
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [Q] using hsys a
  | N + 1 => by
    have hk1 : 1 ≤ k := by omega
    obtain ⟨Q, hQ_upper, hQ_diag, hQ_sys⟩ := cleared_deriv_mahler_rows hk b B F hsys N
    set j₀ : ℕ := N + 1
    let Q' : ℕ → ℕ → Matrix (Fin m) (Fin m) (Polynomial ℚ) := fun j t =>
      if j < j₀ then Q j t
      else if j = j₀ then
        if j₀ < t then 0
        else if t = j₀ then
          Matrix.of fun a s =>
            b ^ j₀ * (Polynomial.C (k : ℚ) * Polynomial.X ^ (k - 1)) ^ j₀ * B a s
        else
          Matrix.of fun a s =>
            b ^ j₀ * derivSubstPoly k j₀ t (B a s) -
              ∑ r ∈ Finset.range j₀,
                Polynomial.C (Nat.choose j₀ r : ℚ) *
                  (Polynomial.derivative^[j₀ - r] b) *
                  b ^ (j₀ - (r + 1)) * Q r t a s
      else 0
    refine ⟨Q', ?_, ?_, ?_⟩
    · intro j hj t hjt
      by_cases hlt : j < j₀
      · simp only [Q', hlt, ↓reduceIte]
        exact hQ_upper j (by omega) t hjt
      · have heq : j = j₀ := by omega
        subst heq
        simp [Q', hjt]
    · intro j hj a s
      by_cases hlt : j < j₀
      · simp only [Q', hlt, ↓reduceIte]
        exact hQ_diag j (by omega) a s
      · have heq : j = j₀ := by omega
        subst heq
        simp [Q']
    · intro j hj a
      by_cases hlt : j < j₀
      · have hQ'_eq : ∀ t, Q' j t = Q j t := fun t => by simp [Q', hlt]
        simp_rw [hQ'_eq]
        exact hQ_sys j (by omega) a
      · have heq : j = j₀ := by omega
        subst heq
        -- Differentiate `hsys a` `j₀` times
        have hdiff := congr_arg (PowerSeries.derivative^[j₀]) (hsys a)
        -- Expand LHS by `iterate_derivative_mul` and split off the top term `r = j₀`
        have hlhs :
            PowerSeries.derivative^[j₀] ((b : PowerSeries ℚ) * F a) =
              (∑ r ∈ Finset.range j₀,
                PowerSeries.C (Nat.choose j₀ r : ℚ) *
                  ((Polynomial.derivative^[j₀ - r] b : Polynomial ℚ) : PowerSeries ℚ) *
                  PowerSeries.derivative^[r] (F a)) +
                (b : PowerSeries ℚ) * PowerSeries.derivative^[j₀] (F a) := by
          rw [iterate_derivative_mul, Finset.sum_range_succ]
          simp only [Nat.choose_self, Nat.cast_one, map_one, one_mul, Nat.sub_self,
            Function.iterate_zero, id_eq]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [powerSeries_iterate_derivative_coe_poly]
        -- Expand RHS by `PowerSeries.iterate_derivative_sum` + `formal_deriv_poly_mul_substPow`
        have hrhs :
            PowerSeries.derivative^[j₀]
                (∑ s : Fin m, (B a s : PowerSeries ℚ) * substPow k (F s)) =
              ∑ t ∈ Finset.range (j₀ + 1), ∑ s : Fin m,
                (derivSubstPoly k j₀ t (B a s) : PowerSeries ℚ) *
                  substPow k (PowerSeries.derivative^[t] (F s)) := by
          rw [PowerSeries.iterate_derivative_sum]
          have hterm : ∀ s : Fin m,
              PowerSeries.derivative^[j₀] ((B a s : PowerSeries ℚ) * substPow k (F s)) =
                ∑ t ∈ Finset.range (j₀ + 1),
                  (derivSubstPoly k j₀ t (B a s) : PowerSeries ℚ) *
                    substPow k (PowerSeries.derivative^[t] (F s)) :=
            fun s => formal_deriv_poly_mul_substPow hk1 j₀ (B a s) (F s)
          simp_rw [hterm]
          exact Finset.sum_comm
        -- Solve for `b * ∂^{j₀} (F a)` and multiply both sides by `b^{j₀}`
        have hsolve :
            (b : PowerSeries ℚ) * PowerSeries.derivative^[j₀] (F a) =
              (∑ t ∈ Finset.range (j₀ + 1), ∑ s : Fin m,
                (derivSubstPoly k j₀ t (B a s) : PowerSeries ℚ) *
                  substPow k (PowerSeries.derivative^[t] (F s))) -
              (∑ r ∈ Finset.range j₀,
                PowerSeries.C (Nat.choose j₀ r : ℚ) *
                  ((Polynomial.derivative^[j₀ - r] b : Polynomial ℚ) : PowerSeries ℚ) *
                  PowerSeries.derivative^[r] (F a)) := by
          rw [hlhs, hrhs] at hdiff
          exact eq_sub_of_add_eq' hdiff
        have hmul_b :
            ((b ^ (j₀ + 1) : Polynomial ℚ) : PowerSeries ℚ) * PowerSeries.derivative^[j₀] (F a) =
              ((b ^ j₀ : Polynomial ℚ) : PowerSeries ℚ) *
                ((b : PowerSeries ℚ) * PowerSeries.derivative^[j₀] (F a)) := by
          rw [pow_succ, Polynomial.coe_mul, mul_assoc]
        rw [hmul_b, hsolve, mul_sub]
        -- Rewrite the first term `b^{j₀} * ∑_{t ≤ j₀}` by splitting off `t = j₀`
        have hpart1 :
            ((b ^ j₀ : Polynomial ℚ) : PowerSeries ℚ) *
                (∑ t ∈ Finset.range (j₀ + 1), ∑ s : Fin m,
                  (derivSubstPoly k j₀ t (B a s) : PowerSeries ℚ) *
                    substPow k (PowerSeries.derivative^[t] (F s))) =
              (∑ t ∈ Finset.range j₀, ∑ s : Fin m,
                ((b ^ j₀ * derivSubstPoly k j₀ t (B a s) : Polynomial ℚ) : PowerSeries ℚ) *
                  substPow k (PowerSeries.derivative^[t] (F s))) +
              ∑ s : Fin m, (Q' j₀ j₀ a s : PowerSeries ℚ) *
                substPow k (PowerSeries.derivative^[j₀] (F s)) := by
          rw [Finset.sum_range_succ, mul_add]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [Polynomial.coe_mul, mul_assoc]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [Q', lt_irrefl, ↓reduceIte, Matrix.of_apply]
            rw [derivSubstPoly_diag]
            simp only [Polynomial.coe_mul]
            ring
        -- Rewrite the second term `b^{j₀} * ∑_{r < j₀}` using the induction hypothesis `hQ_sys`
        have hpart2 :
            ((b ^ j₀ : Polynomial ℚ) : PowerSeries ℚ) *
                (∑ r ∈ Finset.range j₀,
                  PowerSeries.C (Nat.choose j₀ r : ℚ) *
                    ((Polynomial.derivative^[j₀ - r] b : Polynomial ℚ) : PowerSeries ℚ) *
                    PowerSeries.derivative^[r] (F a)) =
              ∑ t ∈ Finset.range j₀, ∑ s : Fin m,
                ((∑ r ∈ Finset.range j₀,
                  Polynomial.C (Nat.choose j₀ r : ℚ) *
                    (Polynomial.derivative^[j₀ - r] b) *
                    b ^ (j₀ - (r + 1)) * Q r t a s : Polynomial ℚ) : PowerSeries ℚ) *
                  substPow k (PowerSeries.derivative^[t] (F s)) := by
          rw [Finset.mul_sum]
          have hterm_r : ∀ r ∈ Finset.range j₀,
              ((b ^ j₀ : Polynomial ℚ) : PowerSeries ℚ) *
                  (PowerSeries.C (Nat.choose j₀ r : ℚ) *
                    ((Polynomial.derivative^[j₀ - r] b : Polynomial ℚ) : PowerSeries ℚ) *
                    PowerSeries.derivative^[r] (F a)) =
                ∑ t ∈ Finset.range j₀, ∑ s : Fin m,
                  ((Polynomial.C (Nat.choose j₀ r : ℚ) *
                    (Polynomial.derivative^[j₀ - r] b) *
                    b ^ (j₀ - (r + 1)) * Q r t a s : Polynomial ℚ) : PowerSeries ℚ) *
                    substPow k (PowerSeries.derivative^[t] (F s)) := by
            intro r hr
            have hr_lt : r < j₀ := Finset.mem_range.mp hr
            have hr_le : r ≤ N := by omega
            have hpow_split : b ^ j₀ = b ^ (j₀ - (r + 1)) * b ^ (r + 1) := by
              rw [← pow_add]
              congr 1
              omega
            have hpull :
                ((b ^ j₀ : Polynomial ℚ) : PowerSeries ℚ) *
                    (PowerSeries.C (Nat.choose j₀ r : ℚ) *
                      ((Polynomial.derivative^[j₀ - r] b : Polynomial ℚ) : PowerSeries ℚ) *
                      PowerSeries.derivative^[r] (F a)) =
                  ((Polynomial.C (Nat.choose j₀ r : ℚ) *
                      (Polynomial.derivative^[j₀ - r] b) *
                      b ^ (j₀ - (r + 1)) : Polynomial ℚ) : PowerSeries ℚ) *
                    (((b ^ (r + 1) : Polynomial ℚ) : PowerSeries ℚ) *
                      PowerSeries.derivative^[r] (F a)) := by
              rw [hpow_split]
              simp only [Polynomial.coe_mul, Polynomial.coe_C]
              ring
            rw [hpull, hQ_sys r hr_le a]
            have hpad :
                ∑ t ∈ Finset.range (r + 1), ∑ s : Fin m,
                    (Q r t a s : PowerSeries ℚ) * substPow k (PowerSeries.derivative^[t] (F s)) =
                  ∑ t ∈ Finset.range j₀, ∑ s : Fin m,
                    (Q r t a s : PowerSeries ℚ) * substPow k (PowerSeries.derivative^[t] (F s)) := by
              refine Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ j₀)) ?_
              intro t _ ht_not
              have hrt : r < t := by
                rw [Finset.mem_range] at ht_not
                omega
              have hzero : Q r t = 0 := hQ_upper r hr_le t hrt
              simp [hzero]
            rw [hpad, Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp only [Polynomial.coe_mul]
            ring
          rw [Finset.sum_congr rfl hterm_r, Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [coe_poly_sum, Finset.sum_mul]
        -- Combine `hpart1` and `hpart2`
        rw [hpart1, hpart2, add_sub_right_comm]
        conv_rhs => rw [Finset.sum_range_succ]
        congr 1
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht_lt : t < j₀ := Finset.mem_range.mp ht
        have ht_not_gt : ¬ j₀ < t := by omega
        have ht_ne : t ≠ j₀ := by omega
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [Q', lt_irrefl, ht_not_gt, ht_ne, ↓reduceIte, Matrix.of_apply,
          Polynomial.coe_sub, sub_mul]

/-- Full cleared derivative Mahler system of dimension `d = 1 + (ν + 1) * m` for
`G_hat = (1, F, F', ..., F^{(ν)})` over `Polynomial ℚ`, together with its exact determinant. -/
lemma cleared_augmented_deriv_mahler_system {k m : ℕ} (hk : 2 ≤ k) (ν : ℕ)
    (b : Polynomial ℚ) (B : Matrix (Fin m) (Fin m) (Polynomial ℚ))
    (F : Fin m → PowerSeries ℚ)
    (hsys : ∀ a : Fin m,
      (b : PowerSeries ℚ) * F a = ∑ s : Fin m, (B a s : PowerSeries ℚ) * substPow k (F s)) :
    ∃ B_aug : Matrix (Fin 1 ⊕ (Fin (ν + 1) × Fin m)) (Fin 1 ⊕ (Fin (ν + 1) × Fin m)) (Polynomial ℚ),
      let G_hat : Fin 1 ⊕ (Fin (ν + 1) × Fin m) → PowerSeries ℚ :=
        Sum.elim (fun _ => (1 : PowerSeries ℚ)) (fun ja => PowerSeries.derivative^[ja.1.1] (F ja.2))
      (∀ idx, ((b ^ (ν + 1) : Polynomial ℚ) : PowerSeries ℚ) * G_hat idx =
        ∑ idx', (B_aug idx idx' : PowerSeries ℚ) * substPow k (G_hat idx')) ∧
      B_aug.det =
        b ^ (ν + 1) *
          (Polynomial.C (k : ℚ) * Polynomial.X ^ (k - 1)) ^ (m * ν * (ν + 1) / 2) *
          ((b ^ ν) ^ m * B.det) ^ (ν + 1) := by
  obtain ⟨Q, hQ_upper, hQ_diag, hQ_sys⟩ := cleared_deriv_mahler_rows hk b B F hsys ν
  let Atilde : Matrix (Fin (ν + 1) × Fin m) (Fin (ν + 1) × Fin m) (Polynomial ℚ) :=
    Matrix.of fun ja ts => b ^ (ν - ja.1.1) * Q ja.1.1 ts.1.1 ja.2 ts.2
  let B_aug : Matrix (Fin 1 ⊕ (Fin (ν + 1) × Fin m)) (Fin 1 ⊕ (Fin (ν + 1) × Fin m)) (Polynomial ℚ) :=
    Matrix.fromBlocks ((b ^ (ν + 1)) • (1 : Matrix (Fin 1) (Fin 1) (Polynomial ℚ))) 0 0 Atilde
  refine ⟨B_aug, ?_, ?_⟩
  · intro idx
    cases idx with
    | inl u =>
      simp only [Sum.elim_inl, Fintype.sum_sum_type, B_aug, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Polynomial.coe_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      have hu0 : u = 0 := Fin.eq_zero u
      subst hu0
      rw [Fin.sum_univ_one]
      have h1 : substPow k (1 : PowerSeries ℚ) = 1 := by
        simpa using substPow_C k 1
      simp [h1]
    | inr ja =>
      rcases ja with ⟨j, a⟩
      simp only [Sum.elim_inr, Fintype.sum_sum_type, B_aug, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Polynomial.coe_zero, zero_mul,
        Finset.sum_const_zero, zero_add]
      have hj_le : j.1 ≤ ν := Nat.lt_succ_iff.mp j.2
      have hpow : b ^ (ν + 1) = b ^ (ν - j.1) * b ^ (j.1 + 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, Polynomial.coe_mul, mul_assoc, hQ_sys j.1 hj_le a]
      rw [Fintype.sum_prod_type]
      have hpad :
          ∑ t ∈ Finset.range (j.1 + 1), ∑ s : Fin m,
              (Q j.1 t a s : PowerSeries ℚ) * substPow k (PowerSeries.derivative^[t] (F s)) =
            ∑ t : Fin (ν + 1), ∑ s : Fin m,
              (Q j.1 t.1 a s : PowerSeries ℚ) * substPow k (PowerSeries.derivative^[t.1] (F s)) := by
        rw [Fin.sum_univ_eq_sum_range (fun t =>
          ∑ s : Fin m, (Q j.1 t a s : PowerSeries ℚ) * substPow k (PowerSeries.derivative^[t] (F s)))
          (ν + 1)]
        refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hj_le)) ?_
        intro t _ ht_not
        have hjt : j.1 < t := by
          rw [Finset.mem_range] at ht_not
          omega
        simp [hQ_upper j.1 hj_le t hjt]
      rw [hpad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [Atilde, Matrix.of_apply]
      rw [Polynomial.coe_mul, mul_assoc]
  · -- Determinant via `Matrix.det_fromBlocks_zero₁₂` and `blockLowerTriangular_det`
    dsimp only [B_aug]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin, pow_one]
    let A_scaled : Matrix (Fin m) (Fin m) (Polynomial ℚ) := (b ^ ν) • B
    have hlower : ∀ (j t : Fin (ν + 1)) (a s : Fin m), j < t → Atilde (j, a) (t, s) = 0 := by
      intro j t a s hjt
      dsimp only [Atilde, Matrix.of_apply]
      have hj_le : j.1 ≤ ν := Nat.lt_succ_iff.mp j.2
      rw [hQ_upper j.1 hj_le t.1 hjt, Matrix.zero_apply, mul_zero]
    have hdiag : ∀ (j : Fin (ν + 1)) (a s : Fin m),
        Atilde (j, a) (j, s) =
          (Polynomial.C (k : ℚ) * Polynomial.X ^ (k - 1)) ^ j.1 * A_scaled a s := by
      intro j a s
      dsimp only [Atilde, A_scaled, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      have hj_le : j.1 ≤ ν := Nat.lt_succ_iff.mp j.2
      rw [hQ_diag j.1 hj_le a s]
      have hpow : b ^ (ν - j.1) * b ^ j.1 = b ^ ν := by
        rw [← pow_add, Nat.sub_add_cancel hj_le]
      calc
        b ^ (ν - j.1) * (b ^ j.1 * (Polynomial.C (k : ℚ) * Polynomial.X ^ (k - 1)) ^ j.1 * B a s)
            = (b ^ (ν - j.1) * b ^ j.1) *
                (Polynomial.C (k : ℚ) * Polynomial.X ^ (k - 1)) ^ j.1 * B a s := by ring
        _ = b ^ ν * (Polynomial.C (k : ℚ) * Polynomial.X ^ (k - 1)) ^ j.1 * B a s := by rw [hpow]
        _ = (Polynomial.C (k : ℚ) * Polynomial.X ^ (k - 1)) ^ j.1 * (b ^ ν * B a s) := by ring
    have hAtilde_det := blockLowerTriangular_det
      (Polynomial.C (k : ℚ) * Polynomial.X ^ (k - 1)) A_scaled Atilde hlower hdiag
    have hA_det : A_scaled.det = (b ^ ν) ^ m * B.det := by
      dsimp only [A_scaled]
      rw [Matrix.det_smul, Fintype.card_fin]
    rw [hAtilde_det, hA_det]
    ring

end StepD

/-!
## 5. Main Theorem: Complete Proof of Theorem 2 from Theorem 1
-/

/-- **Theorem 2 from Theorem 1 (`DualPlaceSpecializationConsistency`)**:
Assuming the cleared-polynomial p-adic linear Mahler lifting theorem (`PadicLinearMahlerLifting`),
every scalar `k`-Mahler series over `ℚ` converging on open `p`-adic and real disks whose `p`-adic
specialization at `α ∈ ℚˣ` equals `val ∈ ℚ` has the exact same real specialization `val ∈ ℝ`. -/
theorem theorem2_from_theorem1
    (hThm1 : ∀ (p : ℕ) [Fact p.Prime] (ι_p : Qbar →+* ℂ_[p]), PadicLinearMahlerLifting p ι_p) :
    DualPlaceSpecializationConsistency := by
  intro p _ k hk c α val hmahler hpadic_disk hreal_disk hα_ne hpadic_sum
  have hk_ne : k ≠ 0 := by omega
  have hk1 : 1 ≤ k := by omega
  let f : PowerSeries ℚ := mkSeries c
  rcases hpadic_disk with ⟨R_p, hRp_pos, hα_padic_min, hpadic_conv⟩
  rcases hreal_disk with ⟨R_inf, hRinf_pos, hα_real_min, hreal_conv⟩
  -- Open-disk convergence at both places
  have hf_padic : ConvergesOnPadicDisk p R_p (f.map (algebraMap ℚ ℂ_[p])) :=
    convergesOnPadicDisk_of_rat hRp_pos f fun r hr0 hrR => by
      simpa only [f, coeff_mkSeries] using hpadic_conv r hr0 hrR
  have hf_real : ConvergesOnRealDisk R_inf (f.map (algebraMap ℚ ℝ)) :=
    convergesOnRealDisk_of_rat hRinf_pos f fun r hr0 hrR => by
      simpa only [f, coeff_mkSeries] using hreal_conv r hr0 hrR
  have hα_padic_norm : ‖algebraMap ℚ ℂ_[p] α‖ < min R_p 1 := by
    rw [norm_algebraMap_rat_padicComplex]
    exact hα_padic_min
  have hα_real_lt : |(α : ℝ)| < R_inf := lt_of_lt_of_le hα_real_min (min_le_left R_inf 1)
  have hα_padic_lt1 : (padicNorm p α : ℝ) < 1 := lt_of_lt_of_le hα_padic_min (min_le_right R_p 1)
  have hα_real_lt1 : |(α : ℝ)| < 1 := lt_of_lt_of_le hα_real_min (min_le_right R_inf 1)
  -- Value of `evalPadic` at `α` equals `algebraMap ℚ ℂ_[p] val`
  have hval_padic :
      evalPadic (f.map (algebraMap ℚ ℂ_[p])) (algebraMap ℚ ℂ_[p] α) = algebraMap ℚ ℂ_[p] val :=
    evalPadic_of_rat_eq_padic f α val (by simpa only [f, coeff_mkSeries] using hpadic_sum)
  -- It suffices to prove `evalReal (f.map (algebraMap ℚ ℝ)) (α : ℝ) = (val : ℝ)`
  suffices hval_real : evalReal (f.map (algebraMap ℚ ℝ)) (α : ℝ) = (val : ℝ) by
    have hsum := hasSum_evalReal hf_real hα_real_lt
    rw [hval_real] at hsum
    exact hsum.congr_fun fun n => by simp [f]
  -- **Step A**: Handle `f = 0` directly; otherwise extract minimal-order Mahler relation
  by_cases hf0 : f = 0
  · have hval0_cp : algebraMap ℚ ℂ_[p] val = 0 := by
      rw [← hval_padic, hf0, map_zero, evalPadic_zero]
    have hval0 : val = 0 := (algebraMap ℚ ℂ_[p]).injective (by rwa [map_zero])
    rw [hf0, map_zero, evalReal_zero, hval0, Rat.cast_zero]
  rcases hmahler with ⟨m₀, hm₀⟩
  obtain ⟨m, P, hm1, _, hP0, hPm, hrel, _⟩ := exists_minimal_mahler_rel hk hf0 hm₀
  -- **Step B**: Cleared companion matrix `(P 0, B_comp)` for `F s = substPow (k^s) f`
  let F : Fin m → PowerSeries ℚ := fun s => substPow (k ^ s.1) f
  let B_comp : Matrix (Fin m) (Fin m) (Polynomial ℚ) := clearedCompanionMatrix m P
  have hF_sys : ∀ i : Fin m,
      (P 0 : PowerSeries ℚ) * F i =
        ∑ j : Fin m, (B_comp i j : PowerSeries ℚ) * substPow k (F j) :=
    clearedCompanionMatrix_system hk f P hrel
  have hBcomp_det :
      B_comp.det = (-1 : Polynomial ℚ) ^ m * P ⟨m, Nat.lt_succ_self m⟩ * (P 0) ^ (m - 1) :=
    clearedCompanionMatrix_det hm1 P
  -- **Step C**: Choose regular shift `M` and iterate `(P 0, B_comp)` `M` times
  have hQ_ne : P 0 * P ⟨m, Nat.lt_succ_self m⟩ ≠ 0 := mul_ne_zero hP0 hPm
  obtain ⟨M, hM⟩ := exists_regular_shift hk hα_ne hα_padic_lt1 hQ_ne
  let qM : ℕ := k ^ M
  have hqM_ne : qM ≠ 0 := pow_ne_zero M hk_ne
  have hqM1 : 1 ≤ qM := Nat.one_le_iff_ne_zero.mpr hqM_ne
  let β : ℚ := α ^ qM
  have hβ_ne : β ≠ 0 := pow_ne_zero qM hα_ne
  have hβ_orbit : ∀ n : ℕ, β ^ (k ^ n) = α ^ (k ^ (M + n)) := by
    intro n
    dsimp only [β, qM]
    rw [← pow_mul, ← pow_add]
  have hβ_reg : ∀ n : ℕ,
      (P 0).eval (β ^ (k ^ n)) ≠ 0 ∧ (P ⟨m, Nat.lt_succ_self m⟩).eval (β ^ (k ^ n)) ≠ 0 := by
    intro n
    rw [hβ_orbit n]
    have hne := hM (M + n) (Nat.le_add_right M n)
    rw [Polynomial.eval_mul] at hne
    exact mul_ne_zero_iff.mp hne
  have hβ_padic_lt : ‖algebraMap ℚ ℂ_[p] β‖ < min R_p 1 := by
    dsimp only [β]
    rw [map_pow, norm_pow]
    calc
      ‖algebraMap ℚ ℂ_[p] α‖ ^ qM ≤ ‖algebraMap ℚ ℂ_[p] α‖ ^ 1 :=
        pow_le_pow_of_le_one (norm_nonneg _)
          (le_of_lt (lt_of_lt_of_le hα_padic_norm (min_le_right R_p 1))) hqM1
      _ = ‖algebraMap ℚ ℂ_[p] α‖ := pow_one _
      _ < min R_p 1 := hα_padic_norm
  have hβ_real_lt : |(β : ℝ)| < min R_inf 1 := by
    dsimp only [β]
    rw [Rat.cast_pow, abs_pow]
    calc
      |(α : ℝ)| ^ qM ≤ |(α : ℝ)| ^ 1 :=
        pow_le_pow_of_le_one (abs_nonneg _) hα_real_lt1.le hqM1
      _ = |(α : ℝ)| := pow_one _
      _ < min R_inf 1 := hα_real_min
  obtain ⟨D, BM, hD_ne, hDM⟩ := iterated_cleared_mahler hk (P 0) hP0 B_comp F hF_sys M
  let i₀ : Fin m := ⟨0, by omega⟩
  have hF0 : F i₀ = f := by simp [F, i₀]
  let N : Fin m → Polynomial ℚ := fun s => BM i₀ s
  have hD_rel : (D : PowerSeries ℚ) * f = ∑ s : Fin m, (N s : PowerSeries ℚ) * substPow qM (F s) := by
    simpa only [hF0] using hDM i₀
  -- **Step D**: Factor `D = (X - C α)^ν * Dtilde`, differentiate `ν` times, build derivative system
  set ν : ℕ := D.rootMultiplicity α
  obtain ⟨Dtilde, hD_fac, hDtilde_ne⟩ := poly_factor_rootMultiplicity D hD_ne α
  let lam0 : ℚ := (Nat.factorial ν : ℚ) * Dtilde.eval α
  have hlam0_ne : lam0 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ν)) hDtilde_ne
  -- Differentiate `D * f = ∑ s, N s * substPow qM (F s)` `ν` times
  let W : Fin m → Fin (ν + 1) → Polynomial ℚ := fun s t => derivSubstPoly qM ν t.1 (N s)
  have hdiff_formal :
      PowerSeries.derivative^[ν]
          (((((Polynomial.X - Polynomial.C α) ^ ν * Dtilde : Polynomial ℚ) : PowerSeries ℚ)) * f) =
        ∑ s : Fin m, ∑ t : Fin (ν + 1),
          (W s t : PowerSeries ℚ) * substPow qM (PowerSeries.derivative^[t.1] (F s)) := by
    rw [← hD_fac, hD_rel, PowerSeries.iterate_derivative_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [formal_deriv_poly_mul_substPow hqM1 ν (N s) (F s),
      ← Fin.sum_univ_eq_sum_range (fun t =>
        (derivSubstPoly qM ν t (N s) : PowerSeries ℚ) *
          substPow qM (PowerSeries.derivative^[t] (F s))) (ν + 1)]
  -- Convergence of `F s` and `∂^t (F s)` on `min R_p 1` (p-adic) and `min R_inf 1` (real)
  let Rp' : ℝ := min R_p 1
  let Rinf' : ℝ := min R_inf 1
  have hRp'_pos : 0 < Rp' := lt_min hRp_pos zero_lt_one
  have hRinf'_pos : 0 < Rinf' := lt_min hRinf_pos zero_lt_one
  have hRp'_min : min Rp' 1 = Rp' := min_eq_left (min_le_right R_p 1)
  have hRinf'_min : min Rinf' 1 = Rinf' := min_eq_left (min_le_right R_inf 1)
  have hF_padic : ∀ s : Fin m, ConvergesOnPadicDisk p Rp' ((F s).map (algebraMap ℚ ℂ_[p])) := by
    intro s
    dsimp only [F]
    rw [powerSeries_map_substPow (algebraMap ℚ ℂ_[p]) (pow_ne_zero s.1 hk_ne)]
    exact convergesOnPadicDisk_expand (pow_ne_zero s.1 hk_ne) hf_padic
  have hF_real : ∀ s : Fin m, ConvergesOnRealDisk Rinf' ((F s).map (algebraMap ℚ ℝ)) := by
    intro s
    dsimp only [F]
    rw [powerSeries_map_substPow (algebraMap ℚ ℝ) (pow_ne_zero s.1 hk_ne)]
    exact convergesOnRealDisk_expand (pow_ne_zero s.1 hk_ne) hf_real
  have hdF_padic : ∀ (t : Fin (ν + 1)) (s : Fin m),
      ConvergesOnPadicDisk p Rp' ((PowerSeries.derivative^[t.1] (F s)).map (algebraMap ℚ ℂ_[p])) := by
    intro t s
    rw [powerSeries_map_iterate_derivative]
    exact deriv_convergesOnPadicDisk (hF_padic s) t.1
  have hdF_real : ∀ (t : Fin (ν + 1)) (s : Fin m),
      ConvergesOnRealDisk Rinf' ((PowerSeries.derivative^[t.1] (F s)).map (algebraMap ℚ ℝ)) := by
    intro t s
    rw [powerSeries_map_iterate_derivative]
    exact deriv_convergesOnRealDisk (hF_real s) t.1
  -- Evaluate `hdiff_formal` at `z = α` in `ℂ_[p]`
  have hpadic_eval_id :
      algebraMap ℚ ℂ_[p] (lam0 * val) =
        ∑ t : Fin (ν + 1), ∑ s : Fin m,
          algebraMap ℚ ℂ_[p] ((W s t).eval α) *
            evalPadic ((PowerSeries.derivative^[t.1] (F s)).map (algebraMap ℚ ℂ_[p]))
              (algebraMap ℚ ℂ_[p] β) := by
    have hmap_eq := congr_arg (fun g => evalPadic (g.map (algebraMap ℚ ℂ_[p])) (algebraMap ℚ ℂ_[p] α))
      hdiff_formal
    have hlhs_p := formal_leibniz_factor_eval_padic Dtilde α ν f hf_padic
      (lt_of_lt_of_le hα_padic_norm (min_le_left R_p 1))
    rw [hval_padic, ← map_mul] at hlhs_p
    rw [hlhs_p] at hmap_eq
    rw [hmap_eq]
    rw [map_sum, evalPadic_sum hRp'_pos Finset.univ _ _ hα_padic_norm]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_sum, evalPadic_sum hRp'_pos Finset.univ _ _ hα_padic_norm]
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_mul, powerSeries_map_coe_poly, powerSeries_map_substPow (algebraMap ℚ ℂ_[p]) hqM_ne]
        have hconv_exp : ConvergesOnPadicDisk p Rp'
            (PowerSeries.expand qM hqM_ne ((PowerSeries.derivative^[t.1] (F s)).map (algebraMap ℚ ℂ_[p]))) := by
          rw [← hRp'_min]
          exact convergesOnPadicDisk_expand hqM_ne (hdF_padic t s)
        rw [evalPadic_mul (convergesOnPadicDisk_poly hRp'_pos _) hconv_exp hα_padic_norm,
          evalPadic_poly, Polynomial.eval_map_apply,
          evalPadic_substPow hqM_ne (hdF_padic t s) (by rwa [hRp'_min]), ← map_pow]
      · intro t _
        rw [map_mul, powerSeries_map_coe_poly, powerSeries_map_substPow (algebraMap ℚ ℂ_[p]) hqM_ne]
        refine convergesOnPadicDisk_mul (convergesOnPadicDisk_poly hRp'_pos _) ?_
        rw [← hRp'_min]
        exact convergesOnPadicDisk_expand hqM_ne (hdF_padic t s)
    · intro s _
      rw [map_sum]
      refine convergesOnPadicDisk_sum hRp'_pos Finset.univ _ fun t _ => ?_
      rw [map_mul, powerSeries_map_coe_poly, powerSeries_map_substPow (algebraMap ℚ ℂ_[p]) hqM_ne]
      refine convergesOnPadicDisk_mul (convergesOnPadicDisk_poly hRp'_pos _) ?_
      rw [← hRp'_min]
      exact convergesOnPadicDisk_expand hqM_ne (hdF_padic t s)
  -- Evaluate `hdiff_formal` at `z = α` in `ℝ`
  have hreal_eval_id :
      (lam0 : ℝ) * evalReal (f.map (algebraMap ℚ ℝ)) (α : ℝ) =
        ∑ t : Fin (ν + 1), ∑ s : Fin m,
          (((W s t).eval α : ℚ) : ℝ) *
            evalReal ((PowerSeries.derivative^[t.1] (F s)).map (algebraMap ℚ ℝ)) (β : ℝ) := by
    have hmap_eq := congr_arg (fun g => evalReal (g.map (algebraMap ℚ ℝ)) (α : ℝ)) hdiff_formal
    have hlhs_r := formal_leibniz_factor_eval_real Dtilde α ν f hf_real hα_real_lt
    rw [hlhs_r] at hmap_eq
    rw [hmap_eq]
    rw [map_sum, evalReal_sum hRinf'_pos Finset.univ _ _ hα_real_min]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_sum, evalReal_sum hRinf'_pos Finset.univ _ _ hα_real_min]
      · refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_mul, powerSeries_map_coe_poly, powerSeries_map_substPow (algebraMap ℚ ℝ) hqM_ne]
        have hconv_exp : ConvergesOnRealDisk Rinf'
            (PowerSeries.expand qM hqM_ne ((PowerSeries.derivative^[t.1] (F s)).map (algebraMap ℚ ℝ))) := by
          rw [← hRinf'_min]
          exact convergesOnRealDisk_expand hqM_ne (hdF_real t s)
        rw [evalReal_mul (convergesOnRealDisk_poly hRinf'_pos _) hconv_exp hα_real_min,
          evalReal_poly,
          show (α : ℝ) = algebraMap ℚ ℝ α from rfl, Polynomial.eval_map_apply,
          evalReal_substPow hqM_ne (hdF_real t s) (by
            simpa only [hRinf'_min, eq_ratCast] using hα_real_min),
          ← map_pow]
        rfl
      · intro t _
        rw [map_mul, powerSeries_map_coe_poly, powerSeries_map_substPow (algebraMap ℚ ℝ) hqM_ne]
        refine convergesOnRealDisk_mul (convergesOnRealDisk_poly hRinf'_pos _) ?_
        rw [← hRinf'_min]
        exact convergesOnRealDisk_expand hqM_ne (hdF_real t s)
    · intro s _
      rw [map_sum]
      refine convergesOnRealDisk_sum hRinf'_pos Finset.univ _ fun t _ => ?_
      rw [map_mul, powerSeries_map_coe_poly, powerSeries_map_substPow (algebraMap ℚ ℝ) hqM_ne]
      refine convergesOnRealDisk_mul (convergesOnRealDisk_poly hRinf'_pos _) ?_
      rw [← hRinf'_min]
      exact convergesOnRealDisk_expand hqM_ne (hdF_real t s)
  -- Build the cleared augmented derivative Mahler system `(b_deriv, B_aug)` for `G_hat`
  obtain ⟨B_aug, hGhat_sys, hBaug_det⟩ :=
    cleared_augmented_deriv_mahler_system hk ν (P 0) B_comp F hF_sys
  let b_deriv : Polynomial ℚ := (P 0) ^ (ν + 1)
  let G_hat : Fin 1 ⊕ (Fin (ν + 1) × Fin m) → PowerSeries ℚ :=
    Sum.elim (fun _ => (1 : PowerSeries ℚ)) (fun ja => PowerSeries.derivative^[ja.1.1] (F ja.2))
  let τ : Fin 1 ⊕ (Fin (ν + 1) × Fin m) → ℚ :=
    Sum.elim (fun _ => -(lam0 * val)) (fun ts => (W ts.2 ts.1).eval α)
  -- Reindex `Fin 1 ⊕ (Fin (ν + 1) × Fin m) ≃ Fin d` where `d = 1 + (ν + 1) * m`
  let d : ℕ := 1 + (ν + 1) * m
  have hd1 : 1 ≤ d := by omega
  let e : Fin 1 ⊕ (Fin (ν + 1) × Fin m) ≃ Fin d :=
    (Equiv.sumCongr (Equiv.refl (Fin 1)) finProdFinEquiv).trans finSumFinEquiv
  let B_fin : Matrix (Fin d) (Fin d) (Polynomial ℚ) := Matrix.reindex e e B_aug
  let G_fin : Fin d → PowerSeries ℚ := fun i => G_hat (e.symm i)
  let τ_fin : Fin d → ℚ := fun i => τ (e.symm i)
  have hBfin_det : B_fin.det = B_aug.det := Matrix.det_reindex_self e B_aug
  -- Nonvanishing of `b_deriv` and `B_fin.det` along the orbit `β^{k^n}`
  have hb_eval_ne : ∀ n : ℕ, b_deriv.eval (β ^ (k ^ n)) ≠ 0 := by
    intro n
    dsimp only [b_deriv]
    rw [Polynomial.eval_pow]
    exact pow_ne_zero _ (hβ_reg n).1
  have hBfin_eval_ne : ∀ n : ℕ, B_fin.det.eval (β ^ (k ^ n)) ≠ 0 := by
    intro n
    rw [hBfin_det, hBaug_det]
    have hk_q_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
    have hβn_ne : β ^ (k ^ n) ≠ 0 := pow_ne_zero _ hβ_ne
    have hBcomp_eval_ne : B_comp.det.eval (β ^ (k ^ n)) ≠ 0 := by
      rw [hBcomp_det, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one]
      exact mul_ne_zero
        (mul_ne_zero (pow_ne_zero _ (by norm_num)) (hβ_reg n).2)
        (pow_ne_zero _ (hβ_reg n).1)
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hβ_reg n).1) ?_) ?_
    · exact pow_ne_zero _ (mul_ne_zero hk_q_ne (pow_ne_zero _ hβn_ne))
    · exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (hβ_reg n).1)) hBcomp_eval_ne)
  have hb_ne : b_deriv ≠ 0 := fun h => hb_eval_ne 0 (by rw [h, Polynomial.eval_zero])
  have hBfin_det_ne : B_fin.det ≠ 0 := fun h => hBfin_eval_ne 0 (by rw [h, Polynomial.eval_zero])
  -- Choose canonical field embedding `ι_p : Qbar →+* ℂ_[p]` fixing `ℚ`
  let ι_p_alg : Qbar →ₐ[ℚ] ℂ_[p] := IsAlgClosed.lift
  let ι_p : Qbar →+* ℂ_[p] := ι_p_alg.toRingHom
  have hι_rat : ∀ q : ℚ, ι_p (algebraMap ℚ Qbar q) = algebraMap ℚ ℂ_[p] q := fun q =>
    ι_p_alg.commutes q
  -- Lift the cleared `ℚ`-system to `Qbar`
  let φ : ℚ →+* Qbar := algebraMap ℚ Qbar
  let b_Qbar : Polynomial Qbar := b_deriv.map φ
  let B_Qbar : Matrix (Fin d) (Fin d) (Polynomial Qbar) := B_fin.map (Polynomial.map φ)
  let G_Qbar : Fin d → PowerSeries Qbar := fun i => (G_fin i).map φ
  let β_Qbar : Qbar := φ β
  let τ_Qbar : Fin d → Qbar := fun i => φ (τ_fin i)
  have hG_Qbar_map : ∀ i : Fin d, (G_Qbar i).map ι_p = (G_fin i).map (algebraMap ℚ ℂ_[p]) := by
    intro i
    ext n
    simp [G_Qbar, φ, PowerSeries.coeff_map]
  have hB_Qbar_det : B_Qbar.det = B_fin.det.map φ := by
    have := (Polynomial.mapRingHom φ).map_det B_fin
    simpa [B_Qbar, Matrix.map] using this.symm
  -- Verify all hypotheses of `hThm1 p ι_p`
  have hb_Qbar_ne : b_Qbar ≠ 0 := Polynomial.map_ne_zero hb_ne
  have hB_Qbar_det_ne : B_Qbar.det ≠ 0 := by
    rw [hB_Qbar_det]
    exact Polynomial.map_ne_zero hBfin_det_ne
  have hG_Qbar_conv : ∀ i : Fin d, ConvergesOnPadicDisk p Rp' ((G_Qbar i).map ι_p) := by
    intro i
    rw [hG_Qbar_map i]
    dsimp only [G_fin]
    cases hidx : e.symm i with
    | inl u =>
      simp only [G_hat, Sum.elim_inl, map_one]
      simpa using convergesOnPadicDisk_poly (p := p) hRp'_pos (1 : Polynomial ℂ_[p])
    | inr ts =>
      simp only [G_hat, Sum.elim_inr]
      exact hdF_padic ts.1 ts.2
  have hG_Qbar_sys : ∀ i : Fin d,
      (b_Qbar : PowerSeries Qbar) * G_Qbar i =
        ∑ j : Fin d, (B_Qbar i j : PowerSeries Qbar) *
          PowerSeries.expand k (by omega) (G_Qbar j) := by
    intro i
    have hq_eq : ((b_deriv : Polynomial ℚ) : PowerSeries ℚ) * G_fin i =
        ∑ j : Fin d, (B_fin i j : PowerSeries ℚ) * substPow k (G_fin j) := by
      dsimp only [G_fin, B_fin, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [hGhat_sys (e.symm i)]
      exact (Equiv.sum_comp e.symm fun idx =>
        (B_aug (e.symm i) idx : PowerSeries ℚ) * substPow k (G_hat idx)).symm
    have hmap := congr_arg (PowerSeries.map φ) hq_eq
    rw [map_mul, powerSeries_map_coe_poly, map_sum] at hmap
    rw [hmap]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, powerSeries_map_coe_poly, powerSeries_map_substPow φ hk_ne]
    rfl
  have hβ_Qbar_ne : β_Qbar ≠ 0 := (map_ne_zero φ).mpr hβ_ne
  have hβ_Qbar_norm : ‖ι_p β_Qbar‖ < min Rp' 1 := by
    rw [hι_rat β, hRp'_min]
    exact hβ_padic_lt
  have hβ_Qbar_reg : ∀ n : ℕ,
      b_Qbar.eval (β_Qbar ^ (k ^ n)) ≠ 0 ∧ B_Qbar.det.eval (β_Qbar ^ (k ^ n)) ≠ 0 := by
    intro n
    constructor
    · dsimp only [b_Qbar, β_Qbar]
      rw [← map_pow, Polynomial.eval_map_apply]
      exact (map_ne_zero φ).mpr (hb_eval_ne n)
    · rw [hB_Qbar_det]
      dsimp only [β_Qbar]
      rw [← map_pow, Polynomial.eval_map_apply]
      exact (map_ne_zero φ).mpr (hBfin_eval_ne n)
  have hpadic_linrel :
      ∑ i : Fin d, ι_p (τ_Qbar i) * evalPadic ((G_Qbar i).map ι_p) (ι_p β_Qbar) = 0 := by
    have hrew :
        ∑ i : Fin d, ι_p (τ_Qbar i) * evalPadic ((G_Qbar i).map ι_p) (ι_p β_Qbar) =
          ∑ idx : Fin 1 ⊕ (Fin (ν + 1) × Fin m),
            algebraMap ℚ ℂ_[p] (τ idx) *
              evalPadic ((G_hat idx).map (algebraMap ℚ ℂ_[p])) (algebraMap ℚ ℂ_[p] β) := by
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hG_Qbar_map i, hι_rat, hι_rat]
    rw [hrew, Fintype.sum_sum_type, Fin.sum_univ_one]
    simp only [τ, G_hat, Sum.elim_inl, Sum.elim_inr, map_one, map_neg]
    have h1 : evalPadic (1 : PowerSeries ℂ_[p]) (algebraMap ℚ ℂ_[p] β) = 1 := by
      simpa using evalPadic_C (p := p) (1 : ℂ_[p]) (algebraMap ℚ ℂ_[p] β)
    rw [h1, mul_one, Fintype.sum_prod_type, ← hpadic_eval_id, neg_add_cancel]
  -- Apply Theorem 1 (`hThm1`) to lift the p-adic linear relation to `Polynomial Qbar`
  obtain ⟨Lbar_Qbar, hLbar_Qbar_rel, hLbar_Qbar_eval⟩ :=
    hThm1 p ι_p k d hk hd1 b_Qbar B_Qbar G_Qbar Rp' β_Qbar τ_Qbar
      hb_Qbar_ne hB_Qbar_det_ne hG_Qbar_conv hG_Qbar_sys
      hβ_Qbar_ne hβ_Qbar_norm hβ_Qbar_reg hpadic_linrel
  -- Apply Corollary 1.1 (`subfield_descent_linear_form`) to descend from `Qbar` back to `ℚ`
  obtain ⟨Lbar, hLbar_rel, hLbar_eval⟩ :=
    subfield_descent_linear_form G_fin β τ_fin Lbar_Qbar hLbar_Qbar_rel hLbar_Qbar_eval
  -- Evaluate the descended formal relation `∑ Lbar_i * G_fin_i = 0` at `β` in `ℝ`
  have hreal_zero :
      ∑ i : Fin d, ((τ_fin i : ℚ) : ℝ) * evalReal ((G_fin i).map (algebraMap ℚ ℝ)) (β : ℝ) = 0 := by
    have hmap := congr_arg (fun g => evalReal (g.map (algebraMap ℚ ℝ)) (β : ℝ)) hLbar_rel
    rw [map_zero, evalReal_zero, map_sum] at hmap
    have hG_fin_convR : ∀ i : Fin d, ConvergesOnRealDisk Rinf' ((G_fin i).map (algebraMap ℚ ℝ)) := by
      intro i
      dsimp only [G_fin]
      cases hidx : e.symm i with
      | inl u =>
        simp only [G_hat, Sum.elim_inl, map_one]
        simpa using convergesOnRealDisk_poly hRinf'_pos (1 : Polynomial ℝ)
      | inr ts =>
        simp only [G_hat, Sum.elim_inr]
        exact hdF_real ts.1 ts.2
    rw [evalReal_sum hRinf'_pos Finset.univ _ _ hβ_real_lt] at hmap
    · rw [← hmap]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, powerSeries_map_coe_poly,
        evalReal_mul (convergesOnRealDisk_poly hRinf'_pos _) (hG_fin_convR i) hβ_real_lt,
        evalReal_poly,
        show (β : ℝ) = algebraMap ℚ ℝ β from rfl, Polynomial.eval_map_apply, hLbar_eval i]
      rfl
    · intro i _
      rw [map_mul, powerSeries_map_coe_poly]
      exact convergesOnRealDisk_mul (convergesOnRealDisk_poly hRinf'_pos _) (hG_fin_convR i)
  -- Unpack `hreal_zero` via `e.symm`, substitute `hreal_eval_id`, and cancel `lam0 ≠ 0`
  have hreal_unpacked :
      -((lam0 : ℝ) * (val : ℝ)) + (lam0 : ℝ) * evalReal (f.map (algebraMap ℚ ℝ)) (α : ℝ) = 0 := by
    rw [← hreal_zero]
    have hrew :
        ∑ i : Fin d, ((τ_fin i : ℚ) : ℝ) * evalReal ((G_fin i).map (algebraMap ℚ ℝ)) (β : ℝ) =
          ∑ idx : Fin 1 ⊕ (Fin (ν + 1) × Fin m),
            ((τ idx : ℚ) : ℝ) * evalReal ((G_hat idx).map (algebraMap ℚ ℝ)) (β : ℝ) :=
      (Equiv.sum_comp e.symm fun idx =>
        ((τ idx : ℚ) : ℝ) * evalReal ((G_hat idx).map (algebraMap ℚ ℝ)) (β : ℝ))
    rw [hrew, Fintype.sum_sum_type, Fin.sum_univ_one]
    simp only [τ, G_hat, Sum.elim_inl, Sum.elim_inr, map_one, Rat.cast_neg, Rat.cast_mul]
    have h1 : evalReal (1 : PowerSeries ℝ) (β : ℝ) = 1 := by
      simpa using evalReal_C (1 : ℝ) (β : ℝ)
    rw [h1, mul_one, Fintype.sum_prod_type, ← hreal_eval_id]
  have hlam0R_ne : (lam0 : ℝ) ≠ 0 := by exact_mod_cast hlam0_ne
  apply mul_left_cancel₀ hlam0R_ne
  linarith

end DualPlaceMahler
