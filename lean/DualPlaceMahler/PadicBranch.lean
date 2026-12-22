import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Adjoin.Singleton
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import DualPlaceMahler.LiftingCore
import DualPlaceMahler.PadicTateAlgebra

/-!
# Lemma 2.7 — p-Adic Analytic Branch at `ξ`

This module formalizes Lemma 2.7 of the paper (completely axiom-free and `sorry`-free):

Given a bivariate polynomial `P(z, T) ∈ F[z][T]` (in particular for `F = Qbar = AlgebraicClosure ℚ`),
a base point `ξ ∈ F`, and a simple root `η₀ ∈ F` of `P(ξ, T) = 0`:

1. `shiftBivar`, `branchCoeff`, `branchSeries`:
   Shift to `R(u, W) := P(ξ + u, η₀ + W) = ∑ c_{i,j} u^i W^j`, define `a_{i,j} = -c_{i,j} / c_{0,1}`,
   and construct the formal power series `φtilde(u) = ∑ η_n u^n ∈ F⟦u⟧` via total well-founded
   recursion matching `ultrametric_branch_majorant` from `DualPlaceMahler.LiftingCore`.
2. `padic_branch_solves_poly`:
   Proves `P(ξ + u, φtilde(u)) = 0` in `PowerSeries F`.
3. `padic_branch_norm_bound`:
   Invokes `ultrametric_branch_majorant` to prove `‖ι_p (η n)‖ ≤ M₀ ^ (2 * n - 1)` for all `n ≥ 1`.
4. `padic_branch_inTateAlgebra`:
   Proves `InTateAlgebra ρ (φtilde.map ι_p)` for every `0 < ρ < M₀⁻¹ ^ 2`.
5. `localRingAt`, `localEmbed`, `padic_branch_embed_injective`:
   Given any field extension `K / RatFunc F` and an element `φ ∈ K` with monic irreducible
   minimal polynomial `P(z, T)`, constructs the injective ring homomorphism
   `σ : 𝒪_ξ[φ] →+* PowerSeries ℂ_[p]` sending `z ↦ ξ + u` (and `g(z)/h(z) ↦ g(ξ+u) * h(ξ+u)⁻¹`
   for `h(ξ) ≠ 0`), `φ ↦ φtilde.map ι_p`, evaluating at `u = 0` to `z ↦ ξ` and `φ ↦ η₀`,
   and landing in `InTateAlgebra ρ` for all sufficiently small `ρ > 0`.
-/

namespace DualPlaceMahler

open scoped BigOperators

/-! ### 1. Bivariate Polynomial Shift and Recurrence Coefficients -/

section BivariateShift

/-- The polynomial shift endomorphism `p(z) ↦ p(ξ + u)` on `F[z]`. -/
noncomputable def polyShiftHom {F : Type*} [CommRing F] (ξ : F) : Polynomial F →+* Polynomial F :=
  (Polynomial.aeval (Polynomial.C ξ + Polynomial.X)).toRingHom

theorem polyShiftHom_apply {F : Type*} [CommRing F] (ξ : F) (p : Polynomial F) :
    polyShiftHom ξ p = p.comp (Polynomial.C ξ + Polynomial.X) := by
  change Polynomial.aeval (Polynomial.C ξ + Polynomial.X) p = p.comp (Polynomial.C ξ + Polynomial.X)
  rw [Polynomial.aeval_def, Polynomial.comp, Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum]
  rfl

theorem polyShiftHom_X {F : Type*} [CommRing F] (ξ : F) :
    polyShiftHom ξ Polynomial.X = Polynomial.C ξ + Polynomial.X := by
  rw [polyShiftHom_apply, Polynomial.X_comp]

theorem polyShiftHom_C {F : Type*} [CommRing F] (ξ a : F) :
    polyShiftHom ξ (Polynomial.C a) = Polynomial.C a := by
  rw [polyShiftHom_apply, Polynomial.C_comp]

theorem eval_zero_comp_polyShiftHom {F : Type*} [CommRing F] (ξ : F) :
    (Polynomial.evalRingHom 0).comp (polyShiftHom ξ) = Polynomial.evalRingHom ξ := by
  ext
  · simp [polyShiftHom_apply]
  · simp [polyShiftHom_apply]

theorem polyShiftHom_eval_zero {F : Type*} [CommRing F] (ξ : F) (p : Polynomial F) :
    (polyShiftHom ξ p).eval 0 = p.eval ξ := by
  have h := congr_arg (fun f : Polynomial F →+* F => f p) (eval_zero_comp_polyShiftHom ξ)
  simpa using h

theorem polyShiftHom_injective {F : Type*} [CommRing F] (ξ : F) :
    Function.Injective (polyShiftHom ξ) := by
  intro p q hpq
  have hcomp : (polyShiftHom ξ p).comp (Polynomial.C (-ξ) + Polynomial.X) =
      (polyShiftHom ξ q).comp (Polynomial.C (-ξ) + Polynomial.X) :=
    congr_arg (fun f : Polynomial F => f.comp (Polynomial.C (-ξ) + Polynomial.X)) hpq
  rw [polyShiftHom_apply, polyShiftHom_apply] at hcomp
  have hcancel : (Polynomial.C ξ + Polynomial.X).comp (Polynomial.C (-ξ) + Polynomial.X) =
      Polynomial.X := by
    simp [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
  rw [Polynomial.comp_assoc, Polynomial.comp_assoc, hcancel, Polynomial.comp_X,
    Polynomial.comp_X] at hcomp
  exact hcomp

/-- Specialization `P(ξ, T) ∈ F[T]` of a bivariate polynomial `P(z, T) ∈ F[z][T]` at `z = ξ`. -/
noncomputable def evalAtXi {F : Type*} [CommRing F] (P : Polynomial (Polynomial F)) (ξ : F) :
    Polynomial F :=
  P.map (Polynomial.evalRingHom ξ)

/-- Shifted bivariate polynomial `R(u, W) := P(ξ + u, η₀ + W) ∈ F[u][W]`. -/
noncomputable def shiftBivar {F : Type*} [CommRing F]
    (P : Polynomial (Polynomial F)) (ξ η₀ : F) : Polynomial (Polynomial F) :=
  (P.map (polyShiftHom ξ)).comp (Polynomial.C (Polynomial.C η₀) + Polynomial.X)

/-- Coefficient `c_{i, j} = [u^i W^j] R(u, W)` of the shifted polynomial `R(u, W)`. -/
noncomputable def shiftBivarCoeff {F : Type*} [CommRing F]
    (P : Polynomial (Polynomial F)) (ξ η₀ : F) (i j : ℕ) : F :=
  ((shiftBivar P ξ η₀).coeff j).coeff i

/-- Recurrence coefficient `a_{i, j} := - c_{i, j} / c_{0, 1}` for the implicit branch series. -/
noncomputable def branchRecCoeff {F : Type*} [Field F]
    (P : Polynomial (Polynomial F)) (ξ η₀ : F) (i j : ℕ) : F :=
  -(shiftBivarCoeff P ξ η₀ i j) / shiftBivarCoeff P ξ η₀ 0 1

theorem shiftBivar_map_eval_zero {F : Type*} [CommRing F]
    (P : Polynomial (Polynomial F)) (ξ η₀ : F) :
    (shiftBivar P ξ η₀).map (Polynomial.evalRingHom 0) =
      (evalAtXi P ξ).comp (Polynomial.C η₀ + Polynomial.X) := by
  rw [shiftBivar, Polynomial.map_comp, Polynomial.map_map, eval_zero_comp_polyShiftHom]
  congr 1
  simp [Polynomial.map_add, Polynomial.map_C, Polynomial.map_X]

theorem shiftBivarCoeff_zero_zero {F : Type*} [CommRing F]
    (P : Polynomial (Polynomial F)) (ξ η₀ : F) :
    shiftBivarCoeff P ξ η₀ 0 0 = (evalAtXi P ξ).eval η₀ := by
  have h0 : shiftBivarCoeff P ξ η₀ 0 0 =
      ((shiftBivar P ξ η₀).map (Polynomial.evalRingHom 0)).coeff 0 := by
    rw [shiftBivarCoeff, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
      Polynomial.coeff_zero_eq_eval_zero]
  rw [h0, shiftBivar_map_eval_zero, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
  simp

theorem shiftBivarCoeff_zero_one {F : Type*} [CommRing F]
    (P : Polynomial (Polynomial F)) (ξ η₀ : F) :
    shiftBivarCoeff P ξ η₀ 0 1 = (evalAtXi P ξ).derivative.eval η₀ := by
  have h1 : shiftBivarCoeff P ξ η₀ 0 1 =
      ((shiftBivar P ξ η₀).map (Polynomial.evalRingHom 0)).coeff 1 := by
    rw [shiftBivarCoeff, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
      Polynomial.coeff_zero_eq_eval_zero]
  rw [h1, shiftBivar_map_eval_zero]
  have hderiv : ∀ q : Polynomial F, q.coeff 1 = q.derivative.eval 0 := by
    intro q
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp
  rw [hderiv, Polynomial.derivative_comp]
  simp

end BivariateShift

/-! ### 2. Total Well-Founded Construction of the Implicit Branch Series `φtilde(u)` -/

section BranchSeriesDef

/-- Every coordinate `tup r` of a composition in `branchCompositions n i j` with `(i, j) ≠ (0, 1)`
and `j ≥ 1` is strictly less than `n`. -/
private lemma branchCompositions_lt {n i j : ℕ} (_hn : 1 ≤ n) (hj : 1 ≤ j)
    (hij : ¬(i = 0 ∧ j = 1)) {tup : Fin j → ℕ} (htup : tup ∈ branchCompositions n i j)
    (r₀ : Fin j) : tup r₀ < n := by
  obtain ⟨hpos, hsum⟩ := mem_branchCompositions.mp htup
  have hsplit : ∑ r : Fin j, tup r = tup r₀ + ∑ r ∈ Finset.univ.erase r₀, tup r :=
    (Finset.add_sum_erase Finset.univ tup (Finset.mem_univ r₀)).symm
  have herase : j - 1 ≤ ∑ r ∈ Finset.univ.erase r₀, tup r := by
    calc
      j - 1 = (Finset.univ.erase r₀).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_univ, Fintype.card_fin]
      _ = ∑ _r ∈ Finset.univ.erase r₀, (1 : ℕ) := by
        rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ r ∈ Finset.univ.erase r₀, tup r :=
        Finset.sum_le_sum fun r _ => hpos r
  have hij_ge : 1 ≤ i + (j - 1) := by
    by_cases hj_eq : j = 1
    · have hi_ne : i ≠ 0 := fun hi0 => hij ⟨hi0, hj_eq⟩
      omega
    · omega
  omega

/-- Auxiliary total well-founded recurrence defining the Taylor coefficients `η n` of `φtilde(u)`. -/
private noncomputable def branchCoeffAux {F : Type*} [Field F] (D_W : ℕ)
    (a : ℕ → ℕ → F) (η₀ : F) : ℕ → F :=
  WellFounded.fix Nat.lt_wfRel.wf fun n rec =>
    if hn : n = 0 then η₀
    else
      a n 0 +
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ (Finset.Icc 1 D_W).attach,
          if hij : i = 0 ∧ j.1 = 1 then 0
          else
            a i j.1 *
              ∑ tup ∈ (branchCompositions n i j.1).attach,
                ∏ r : Fin j.1,
                  rec (tup.1 r)
                    (branchCompositions_lt (Nat.pos_of_ne_zero hn)
                      (Finset.mem_Icc.mp j.2).1 hij tup.2 r)

private theorem branchCoeffAux_zero {F : Type*} [Field F] (D_W : ℕ) (a : ℕ → ℕ → F) (η₀ : F) :
    branchCoeffAux D_W a η₀ 0 = η₀ := by
  rw [branchCoeffAux, WellFounded.fix_eq]
  simp

private theorem branchCoeffAux_rec {F : Type*} [Field F] (D_W : ℕ) (a : ℕ → ℕ → F) (η₀ : F)
    {n : ℕ} (hn : 1 ≤ n) :
    branchCoeffAux D_W a η₀ n =
      a n 0 +
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 D_W,
          if i = 0 ∧ j = 1 then 0
          else
            a i j *
              ∑ tup ∈ branchCompositions n i j, ∏ r : Fin j, branchCoeffAux D_W a η₀ (tup r) := by
  have hn0 : n ≠ 0 := by omega
  conv_lhs => rw [branchCoeffAux, WellFounded.fix_eq]
  simp only [hn0, ↓reduceDIte]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_attach (Finset.Icc 1 D_W)]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rfl
  · congr 1
    rw [← Finset.sum_attach (branchCompositions n i j.1)]
    rfl

/-- The `n`-th coefficient `η n ∈ F` of the analytic branch `φtilde(u)` solving `P(ξ + u, φtilde(u)) = 0`. -/
noncomputable def branchCoeff {F : Type*} [Field F]
    (P : Polynomial (Polynomial F)) (ξ η₀ : F) : ℕ → F :=
  branchCoeffAux (shiftBivar P ξ η₀).natDegree (branchRecCoeff P ξ η₀) η₀

theorem branchCoeff_zero {F : Type*} [Field F]
    (P : Polynomial (Polynomial F)) (ξ η₀ : F) :
    branchCoeff P ξ η₀ 0 = η₀ :=
  branchCoeffAux_zero _ _ _

theorem branchCoeff_rec {F : Type*} [Field F]
    (P : Polynomial (Polynomial F)) (ξ η₀ : F) {n : ℕ} (hn : 1 ≤ n) :
    branchCoeff P ξ η₀ n =
      branchRecCoeff P ξ η₀ n 0 +
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 (shiftBivar P ξ η₀).natDegree,
          if i = 0 ∧ j = 1 then 0
          else
            branchRecCoeff P ξ η₀ i j *
              ∑ tup ∈ branchCompositions n i j, ∏ r : Fin j, branchCoeff P ξ η₀ (tup r) :=
  branchCoeffAux_rec _ _ _ hn

/-- The formal power series branch `φtilde(u) = ∑_{n=0}^∞ η_n u^n ∈ F⟦u⟧`. -/
noncomputable def branchSeries {F : Type*} [Field F]
    (P : Polynomial (Polynomial F)) (ξ η₀ : F) : PowerSeries F :=
  PowerSeries.mk (branchCoeff P ξ η₀)

theorem branchSeries_coeff {F : Type*} [Field F]
    (P : Polynomial (Polynomial F)) (ξ η₀ : F) (n : ℕ) :
    PowerSeries.coeff n (branchSeries P ξ η₀) = branchCoeff P ξ η₀ n := by
  simp [branchSeries]

theorem branchSeries_constantCoeff {F : Type*} [Field F]
    (P : Polynomial (Polynomial F)) (ξ η₀ : F) :
    PowerSeries.constantCoeff (branchSeries P ξ η₀) = η₀ := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, branchSeries_coeff, branchCoeff_zero]

end BranchSeriesDef

/-! ### 3. Proof of `padic_branch_solves_poly`: `P(ξ + u, φtilde(u)) = 0` -/

section BranchSolvesPoly

/-- Evaluate a bivariate polynomial `P(z, T) ∈ F[z][T]` at `(x, y)` in `PowerSeries F`. -/
noncomputable def evalBivarSeries {F : Type*} [CommRing F]
    (P : Polynomial (Polynomial F)) (x y : PowerSeries F) : PowerSeries F :=
  Polynomial.eval₂ (Polynomial.aeval x).toRingHom y P

/-- Coefficient of `w^j` for a power series `w` with zero constant term, expressed via
`branchCompositions`. -/
private lemma coeff_pow_eq_sum_branchCompositions {F : Type*} [CommRing F]
    {w : PowerSeries F} (hw0 : PowerSeries.coeff 0 w = 0) :
    ∀ (j n : ℕ),
      PowerSeries.coeff n (w ^ j) =
        ∑ tup ∈ branchCompositions n 0 j, ∏ r : Fin j, PowerSeries.coeff (tup r) w := by
  intro j
  induction j with
  | zero =>
    intro n
    rw [pow_zero, PowerSeries.coeff_one]
    by_cases hn : n = 0
    · subst hn
      have hset : branchCompositions 0 0 0 = {Fin.elim0} := by
        ext tup
        rw [mem_branchCompositions, Finset.mem_singleton]
        constructor
        · intro _
          ext r
          exact r.elim0
        · intro _
          exact ⟨fun r => r.elim0, by simp⟩
      rw [hset]
      simp
    · have hset : branchCompositions n 0 0 = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro tup htup
        have hsum := (mem_branchCompositions.mp htup).2
        simp at hsum
        exact hn hsum.symm
      rw [hset]
      simp [hn]
  | succ j ih =>
    intro n
    rw [pow_succ, PowerSeries.coeff_mul]
    -- Restrict antidiagonal n to pairs with ab.2 ≥ 1 since coeff 0 w = 0
    have hfilter :
        ∑ ab ∈ Finset.antidiagonal n,
          PowerSeries.coeff ab.1 (w ^ j) * PowerSeries.coeff ab.2 w =
        ∑ ab ∈ (Finset.antidiagonal n).filter (fun ab => 1 ≤ ab.2),
          PowerSeries.coeff ab.1 (w ^ j) * PowerSeries.coeff ab.2 w := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ab hab hnot => ?_
      rw [Finset.mem_filter] at hnot
      have hnot2 : ¬(1 ≤ ab.2) := fun h => hnot ⟨hab, h⟩
      have hab2 : ab.2 = 0 := by omega
      rw [hab2, hw0, mul_zero]
    rw [hfilter]
    have hsubst :
        ∑ ab ∈ (Finset.antidiagonal n).filter (fun ab => 1 ≤ ab.2),
          PowerSeries.coeff ab.1 (w ^ j) * PowerSeries.coeff ab.2 w =
        ∑ ab ∈ (Finset.antidiagonal n).filter (fun ab => 1 ≤ ab.2),
          ∑ tup ∈ branchCompositions ab.1 0 j,
            (∏ r : Fin j, PowerSeries.coeff (tup r) w) * PowerSeries.coeff ab.2 w := by
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [ih ab.1, Finset.sum_mul]
    rw [hsubst]
    trans ∑ x ∈ ((Finset.antidiagonal n).filter (fun ab => 1 ≤ ab.2)).sigma
        (fun ab => branchCompositions ab.1 0 j),
        (∏ r : Fin j, PowerSeries.coeff (x.2 r) w) * PowerSeries.coeff x.1.2 w
    · exact Finset.sum_sigma'
        ((Finset.antidiagonal n).filter (fun ab => 1 ≤ ab.2))
        (fun ab => branchCompositions ab.1 0 j)
        (fun (ab : ℕ × ℕ) (tup : Fin j → ℕ) =>
          (∏ r : Fin j, PowerSeries.coeff (tup r) w) * PowerSeries.coeff ab.2 w)
    refine Finset.sum_nbij'
      (fun x => Fin.snoc x.2 x.1.2)
      (fun tup' => ⟨(∑ r : Fin j, Fin.init tup' r, tup' (Fin.last j)), Fin.init tup'⟩)
      ?_ ?_ ?_ ?_ ?_
    · -- Maps into branchCompositions n 0 (j + 1)
      intro x hx
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
        mem_branchCompositions] at hx
      obtain ⟨⟨hsum_ab, hpos_b⟩, hpos_tup, hsum_tup⟩ := hx
      rw [mem_branchCompositions]
      refine ⟨fun r => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun r' => ?_) r
        · simpa [Fin.snoc_last] using hpos_b
        · simpa [Fin.snoc_castSucc] using hpos_tup r'
      · rw [zero_add, Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        omega
    · -- Inverse maps into sigma finset
      intro tup' htup'
      obtain ⟨hpos, hsum⟩ := mem_branchCompositions.mp htup'
      rw [zero_add, Fin.sum_univ_castSucc] at hsum
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal, mem_branchCompositions]
      refine ⟨⟨?_, hpos (Fin.last j)⟩, fun r => hpos (Fin.castSucc r), ?_⟩
      · simpa [Fin.init] using hsum
      · simp
    · -- Left inverse
      intro x hx
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_antidiagonal,
        mem_branchCompositions] at hx
      obtain ⟨⟨hsum_ab, _⟩, _, hsum_tup⟩ := hx
      let sn : Fin (j + 1) → ℕ := Fin.snoc x.2 x.1.2
      have hinit : Fin.init sn = x.2 := by
        ext r
        simp [sn, Fin.init, Fin.snoc_castSucc]
      have hlast : sn (Fin.last j) = x.1.2 := by
        simp [sn, Fin.snoc_last]
      have hfst : (∑ r : Fin j, Fin.init sn r, sn (Fin.last j)) = x.1 := by
        rw [hinit, hlast]
        exact Prod.ext (by omega) rfl
      exact Sigma.ext hfst (heq_of_eq hinit)
    · -- Right inverse
      intro tup' _
      exact Fin.snoc_init_self tup'
    · -- Summand equality
      intro x _
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Coefficient of `(p : PowerSeries F) * w^j` when `coeff 0 w = 0`. -/
private lemma coeff_poly_mul_pow_eq {F : Type*} [CommRing F]
    (p : Polynomial F) {w : PowerSeries F} (hw0 : PowerSeries.coeff 0 w = 0) (j n : ℕ) :
    PowerSeries.coeff n ((p : PowerSeries F) * w ^ j) =
      ∑ i ∈ Finset.range (n + 1),
        p.coeff i * ∑ tup ∈ branchCompositions n i j, ∏ r : Fin j, PowerSeries.coeff (tup r) w := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    PowerSeries.coeff a (p : PowerSeries F) * PowerSeries.coeff b (w ^ j)) n]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.coeff_coe, coeff_pow_eq_sum_branchCompositions hw0 j (n - i)]
  congr 1
  have hset : branchCompositions (n - i) 0 j = branchCompositions n i j := by
    ext tup
    rw [mem_branchCompositions, mem_branchCompositions]
    constructor <;> (rintro ⟨hpos, hsum⟩; exact ⟨hpos, by omega⟩)
  rw [hset]

/-- Shift identity: evaluating `P(z, T)` at `(ξ + u, η₀ + w)` equals evaluating `R(u, W)` at `(u, w)`. -/
private lemma evalBivarSeries_shift {F : Type*} [CommRing F]
    (P : Polynomial (Polynomial F)) (ξ η₀ : F) (w : PowerSeries F) :
    evalBivarSeries P ((Polynomial.C ξ + Polynomial.X : Polynomial F) : PowerSeries F)
      (PowerSeries.C η₀ + w) =
    Polynomial.eval₂ Polynomial.coeToPowerSeries.ringHom w (shiftBivar P ξ η₀) := by
  have hcomp_hom :
      Polynomial.coeToPowerSeries.ringHom.comp (polyShiftHom ξ) =
      (Polynomial.aeval ((Polynomial.C ξ + Polynomial.X : Polynomial F) : PowerSeries F)).toRingHom := by
    ext
    · simp [polyShiftHom_C, Polynomial.coeToPowerSeries.ringHom_apply]
    · simp [polyShiftHom_X, Polynomial.coeToPowerSeries.ringHom_apply]
  rw [shiftBivar, Polynomial.eval₂_comp, Polynomial.eval₂_map, hcomp_hom]
  have harg : Polynomial.eval₂ Polynomial.coeToPowerSeries.ringHom w
      (Polynomial.C (Polynomial.C η₀) + Polynomial.X) = PowerSeries.C η₀ + w := by
    simp [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [harg, evalBivarSeries]

/-- **Lemma 2.7 (Part 1 — Exact Algebraic Solution)**:
The recursively constructed formal series `branchSeries P ξ η₀` satisfies
`P(ξ + u, φtilde(u)) = 0` identically in `PowerSeries F`. -/
theorem padic_branch_solves_poly {F : Type*} [Field F]
    (P : Polynomial (Polynomial F)) (ξ η₀ : F)
    (hroot : (evalAtXi P ξ).eval η₀ = 0)
    (hsimple : (evalAtXi P ξ).derivative.eval η₀ ≠ 0) :
    evalBivarSeries P ((Polynomial.C ξ + Polynomial.X : Polynomial F) : PowerSeries F)
      (branchSeries P ξ η₀) = 0 := by
  let R : Polynomial (Polynomial F) := shiftBivar P ξ η₀
  let D_W : ℕ := R.natDegree
  let c : ℕ → ℕ → F := shiftBivarCoeff P ξ η₀
  let a : ℕ → ℕ → F := branchRecCoeff P ξ η₀
  let η : ℕ → F := branchCoeff P ξ η₀
  let w : PowerSeries F := PowerSeries.mk fun n => if n = 0 then 0 else η n
  have hw0 : PowerSeries.coeff 0 w = 0 := by simp [w]
  have hw_pos : ∀ {k : ℕ}, 1 ≤ k → PowerSeries.coeff k w = η k := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    simp [w, hk0]
  have hφ_eq : branchSeries P ξ η₀ = PowerSeries.C η₀ + w := by
    ext n
    rw [map_add, branchSeries_coeff]
    cases n with
    | zero =>
      rw [branchCoeff_zero, PowerSeries.coeff_zero_C, hw0, add_zero]
    | succ n =>
      rw [PowerSeries.coeff_C]
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
      exact (hw_pos (Nat.succ_pos n)).symm
  have hc00 : c 0 0 = 0 := by
    dsimp only [c]
    rw [shiftBivarCoeff_zero_zero, hroot]
  have hc01 : c 0 1 ≠ 0 := by
    dsimp only [c]
    rw [shiftBivarCoeff_zero_one]
    exact hsimple
  have hDW_pos : 1 ≤ D_W := by
    have hR1_ne : R.coeff 1 ≠ 0 := by
      intro hzero
      apply hc01
      change (R.coeff 1).coeff 0 = 0
      rw [hzero, Polynomial.coeff_zero]
    exact Polynomial.le_natDegree_of_ne_zero hR1_ne
  rw [hφ_eq, evalBivarSeries_shift]
  ext n
  rw [map_zero, Polynomial.eval₂_eq_sum_range, map_sum]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- Constant term n = 0
    rw [Finset.sum_eq_single 0]
    · simp only [pow_zero, mul_one, Polynomial.coeToPowerSeries.ringHom_apply,
        Polynomial.coeff_coe]
      exact hc00
    · intro j _ hj0
      have hw0_const : PowerSeries.constantCoeff w = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact hw0
      rw [Polynomial.coeToPowerSeries.ringHom_apply, PowerSeries.coeff_zero_eq_constantCoeff,
        map_mul, map_pow, hw0_const, zero_pow hj0, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ D_W)) hnot
  · -- Degree n ≥ 1: split j = 0 from j ∈ Icc 1 D_W
    have hsplit_j :
        ∑ j ∈ Finset.range (D_W + 1),
          PowerSeries.coeff n (Polynomial.coeToPowerSeries.ringHom (R.coeff j) * w ^ j) =
        c n 0 +
          ∑ j ∈ Finset.Icc 1 D_W,
            ∑ i ∈ Finset.range (n + 1),
              c i j * ∑ tup ∈ branchCompositions n i j, ∏ r : Fin j, η (tup r) := by
      have hrange : Finset.range (D_W + 1) = insert 0 (Finset.Icc 1 D_W) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      have h0not : (0 : ℕ) ∉ Finset.Icc 1 D_W := by simp
      rw [hrange, Finset.sum_insert h0not]
      congr 1
      · simp [c, shiftBivarCoeff, R, Polynomial.coeToPowerSeries.ringHom_apply]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.coeToPowerSeries.ringHom_apply, coeff_poly_mul_pow_eq (R.coeff j) hw0 j n]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun tup htup => ?_
        refine Finset.prod_congr rfl fun r _ => ?_
        exact hw_pos ((mem_branchCompositions.mp htup).1 r)
    rw [hsplit_j, Finset.sum_comm]
    -- Isolate the (i = 0, j = 1) term, which equals c 0 1 * η n
    have hcomp01 : branchCompositions n 0 1 = {fun _ : Fin 1 => n} := by
      ext tup
      rw [mem_branchCompositions, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hsum⟩
        ext r
        rw [Fin.eq_zero r]
        simpa using hsum
      · rintro rfl
        exact ⟨fun _ => hn, by simp⟩
    have hterm01 :
        c 0 1 * (∑ tup ∈ branchCompositions n 0 1, ∏ r : Fin 1, η (tup r)) =
        c 0 1 * η n := by
      rw [hcomp01]
      simp
    have hisolate :
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 D_W,
          c i j * (∑ tup ∈ branchCompositions n i j, ∏ r : Fin j, η (tup r)) =
        c 0 1 * η n +
          ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 D_W,
            if i = 0 ∧ j = 1 then 0
            else c i j * (∑ tup ∈ branchCompositions n i j, ∏ r : Fin j, η (tup r)) := by
      have hmem0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ n)
      have hmem1 : 1 ∈ Finset.Icc 1 D_W := Finset.mem_Icc.mpr ⟨le_rfl, hDW_pos⟩
      rw [← Finset.add_sum_erase _ _ hmem0]
      symm
      rw [← Finset.add_sum_erase _ _ hmem0]
      have herase_i :
          ∑ i ∈ (Finset.range (n + 1)).erase 0, ∑ j ∈ Finset.Icc 1 D_W,
            (if i = 0 ∧ j = 1 then 0
              else c i j * (∑ tup ∈ branchCompositions n i j, ∏ r : Fin j, η (tup r))) =
          ∑ i ∈ (Finset.range (n + 1)).erase 0, ∑ j ∈ Finset.Icc 1 D_W,
            c i j * (∑ tup ∈ branchCompositions n i j, ∏ r : Fin j, η (tup r)) := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
        simp [hi0]
      rw [herase_i, ← add_assoc]
      congr 1
      rw [← Finset.add_sum_erase _ _ hmem1]
      symm
      rw [← Finset.add_sum_erase _ _ hmem1, hterm01]
      simp only [true_and, ↓reduceIte, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : j ≠ 1 := (Finset.mem_erase.mp hj).1
      simp [hj1]
    rw [hisolate]
    -- Substitute c i j = - c 0 1 * a i j and apply branchCoeff_rec
    have hc_eq : ∀ i j : ℕ, c i j = -(c 0 1) * a i j := by
      intro i j
      have hc01' : shiftBivarCoeff P ξ η₀ 0 1 ≠ 0 := hc01
      dsimp only [a, branchRecCoeff, c]
      field_simp [hc01']
    have hfactor :
        c n 0 + (c 0 1 * η n +
          ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 D_W,
            if i = 0 ∧ j = 1 then 0
            else c i j * (∑ tup ∈ branchCompositions n i j, ∏ r : Fin j, η (tup r))) =
        c 0 1 * (η n - (a n 0 +
          ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 D_W,
            if i = 0 ∧ j = 1 then 0
            else a i j * (∑ tup ∈ branchCompositions n i j, ∏ r : Fin j, η (tup r)))) := by
      rw [mul_sub, mul_add, Finset.mul_sum]
      have hsum_eq :
          ∑ i ∈ Finset.range (n + 1),
            c 0 1 * ∑ j ∈ Finset.Icc 1 D_W,
              (if i = 0 ∧ j = 1 then 0
                else a i j * (∑ tup ∈ branchCompositions n i j, ∏ r : Fin j, η (tup r))) =
          -(∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 D_W,
              if i = 0 ∧ j = 1 then 0
              else c i j * (∑ tup ∈ branchCompositions n i j, ∏ r : Fin j, η (tup r))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · simp
        · rw [hc_eq i j]
          ring
      rw [hsum_eq, hc_eq n 0]
      ring
    rw [hfactor]
    have hrec : η n = a n 0 +
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 D_W,
          if i = 0 ∧ j = 1 then 0
          else a i j * (∑ tup ∈ branchCompositions n i j, ∏ r : Fin j, η (tup r)) :=
      branchCoeff_rec P ξ η₀ hn
    rw [← hrec, sub_self, mul_zero]

end BranchSolvesPoly

/-! ### 4. Ultrametric Norm Bound and Tate Algebra Membership of `φtilde(u)` -/

section BranchNormAndTate

/-- The ultrametric majorant constant `M₀ := max(1, max_{i,j} ‖ι_p (a_{i,j})‖)` from Lemma 2.7. -/
noncomputable def branchMajorantConst {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) (P : Polynomial (Polynomial F)) (ξ η₀ : F) : ℝ :=
  let R := shiftBivar P ξ η₀
  let D_W := R.natDegree
  let D_u := (Finset.range (D_W + 1)).sup fun j => (R.coeff j).natDegree
  max 1 ((Finset.range (D_u + 1) ×ˢ Finset.range (D_W + 1)).sup'
    ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _),
      Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩⟩
    fun ij => ‖ι_p (branchRecCoeff P ξ η₀ ij.1 ij.2)‖)

theorem one_le_branchMajorantConst {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) (P : Polynomial (Polynomial F)) (ξ η₀ : F) :
    1 ≤ branchMajorantConst ι_p P ξ η₀ :=
  le_max_left _ _

theorem branchRecCoeff_norm_le {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) (P : Polynomial (Polynomial F)) (ξ η₀ : F) (i j : ℕ) :
    ‖ι_p (branchRecCoeff P ξ η₀ i j)‖ ≤ branchMajorantConst ι_p P ξ η₀ := by
  let R := shiftBivar P ξ η₀
  let D_W := R.natDegree
  let D_u := (Finset.range (D_W + 1)).sup fun j' => (R.coeff j').natDegree
  have hM0_nn : 0 ≤ branchMajorantConst ι_p P ξ η₀ :=
    le_trans zero_le_one (one_le_branchMajorantConst ι_p P ξ η₀)
  by_cases hj : j ≤ D_W
  · by_cases hi : i ≤ D_u
    · have hmem : (i, j) ∈ Finset.range (D_u + 1) ×ˢ Finset.range (D_W + 1) :=
        Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi),
            Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩
      exact le_trans
        (Finset.le_sup' (f := fun ij : ℕ × ℕ => ‖ι_p (branchRecCoeff P ξ η₀ ij.1 ij.2)‖) hmem)
        (le_max_right _ _)
    · have hdeg_le : (R.coeff j).natDegree ≤ D_u :=
        Finset.le_sup (f := fun j' => (R.coeff j').natDegree)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
      have hc0 : shiftBivarCoeff P ξ η₀ i j = 0 := by
        change (R.coeff j).coeff i = 0
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp only [branchRecCoeff, hc0, neg_zero, zero_div, map_zero, norm_zero]
      exact hM0_nn
  · have hR0 : R.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hc0 : shiftBivarCoeff P ξ η₀ i j = 0 := by
      change (R.coeff j).coeff i = 0
      rw [hR0, Polynomial.coeff_zero]
    simp only [branchRecCoeff, hc0, neg_zero, zero_div, map_zero, norm_zero]
    exact hM0_nn

/-- **Lemma 2.7 (Part 2 — Ultrametric Coefficient Norm Bound)**:
For every `n ≥ 1`, `‖ι_p (η n)‖ ≤ M₀ ^ (2 * n - 1)`, proved directly via
`ultrametric_branch_majorant` from `DualPlaceMahler.LiftingCore`. -/
theorem padic_branch_norm_bound {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) (P : Polynomial (Polynomial F)) (ξ η₀ : F) :
    ∀ n ≥ 1,
      ‖ι_p (branchCoeff P ξ η₀ n)‖ ≤ (branchMajorantConst ι_p P ξ η₀) ^ (2 * n - 1) := by
  refine ultrametric_branch_majorant (one_le_branchMajorantConst ι_p P ξ η₀)
    (shiftBivar P ξ η₀).natDegree
    (fun i j => ι_p (branchRecCoeff P ξ η₀ i j))
    (branchRecCoeff_norm_le ι_p P ξ η₀)
    (fun n => ι_p (branchCoeff P ξ η₀ n))
    ?_
  intro n hn
  rw [branchCoeff_rec P ξ η₀ hn, map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · exact map_zero ι_p
  · rw [map_mul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun tup _ => map_prod ι_p _ _

/-- **Lemma 2.7 (Part 3 — Tate Algebra Convergence of `φtilde(u)`)**:
For every `0 < ρ < M₀⁻¹ ^ 2`, `(branchSeries P ξ η₀).map ι_p` belongs to `InTateAlgebra ρ`. -/
theorem padic_branch_inTateAlgebra {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) (P : Polynomial (Polynomial F)) (ξ η₀ : F)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < (branchMajorantConst ι_p P ξ η₀)⁻¹ ^ 2) :
    InTateAlgebra ρ ((branchSeries P ξ η₀).map ι_p) := by
  let M₀ : ℝ := branchMajorantConst ι_p P ξ η₀
  have hM0_ge : 1 ≤ M₀ := one_le_branchMajorantConst ι_p P ξ η₀
  have hM0_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one hM0_ge
  have hq_nn : 0 ≤ M₀ ^ 2 * ρ := by positivity
  have hq_lt : M₀ ^ 2 * ρ < 1 := by
    calc
      M₀ ^ 2 * ρ < M₀ ^ 2 * (M₀⁻¹ ^ 2) := mul_lt_mul_of_pos_left hρ (pow_pos hM0_pos 2)
      _ = (M₀ * M₀⁻¹) ^ 2 := by rw [← mul_pow]
      _ = 1 := by rw [mul_inv_cancel₀ hM0_pos.ne', one_pow]
  have hgeom : Filter.Tendsto (fun n : ℕ => M₀⁻¹ * (M₀ ^ 2 * ρ) ^ n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).const_mul M₀⁻¹
  refine squeeze_zero' (Filter.Eventually.of_forall fun n =>
    mul_nonneg (norm_nonneg _) (pow_nonneg hρ0.le n)) ?_ hgeom
  rw [Filter.eventually_atTop]
  refine ⟨1, fun n hn => ?_⟩
  rw [PowerSeries.coeff_map, branchSeries_coeff]
  have hbound : ‖ι_p (branchCoeff P ξ η₀ n)‖ ≤ M₀ ^ (2 * n - 1) :=
    padic_branch_norm_bound ι_p P ξ η₀ n hn
  have hpow_eq : M₀ ^ (2 * n - 1) * ρ ^ n = M₀⁻¹ * (M₀ ^ 2 * ρ) ^ n := by
    have hmul : (M₀ ^ 2 * ρ) ^ n = M₀ ^ (2 * n) * ρ ^ n := by
      rw [mul_pow, ← pow_mul]
    have hsplit : M₀ ^ (2 * n) = M₀ ^ (2 * n - 1) * M₀ := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hmul, hsplit]
    calc
      M₀ ^ (2 * n - 1) * ρ ^ n
          = (M₀⁻¹ * M₀) * M₀ ^ (2 * n - 1) * ρ ^ n := by
            rw [inv_mul_cancel₀ hM0_pos.ne', one_mul]
      _ = M₀⁻¹ * (M₀ ^ (2 * n - 1) * M₀ * ρ ^ n) := by ring
  calc
    ‖ι_p (branchCoeff P ξ η₀ n)‖ * ρ ^ n
        ≤ M₀ ^ (2 * n - 1) * ρ ^ n :=
          mul_le_mul_of_nonneg_right hbound (pow_nonneg hρ0.le n)
    _ = M₀⁻¹ * (M₀ ^ 2 * ρ) ^ n := hpow_eq

end BranchNormAndTate

/-! ### 5. Localization `𝒪_ξ`, Local Analytic Embedding, and Injectivity -/

section LocalEmbedding

/-- The local ring `𝒪_ξ := {g(z)/h(z) ∈ F(z) : h(ξ) ≠ 0}` as a subring of `RatFunc F`. -/
def localRingAt (F : Type*) [Field F] (ξ : F) : Subring (RatFunc F) where
  carrier := { r : RatFunc F | (RatFunc.denom r).eval ξ ≠ 0 }
  mul_mem' {a b} ha hb := by
    intro hzero
    have hdvd := RatFunc.denom_mul_dvd a b
    obtain ⟨q, hq⟩ := hdvd
    have hprod : (RatFunc.denom a * RatFunc.denom b).eval ξ = 0 := by
      rw [hq, Polynomial.eval_mul, hzero, zero_mul]
    rw [Polynomial.eval_mul] at hprod
    exact mul_ne_zero ha hb hprod
  one_mem' := by
    simp [RatFunc.denom_one]
  add_mem' {a b} ha hb := by
    intro hzero
    have hdvd := RatFunc.denom_add_dvd a b
    obtain ⟨q, hq⟩ := hdvd
    have hprod : (RatFunc.denom a * RatFunc.denom b).eval ξ = 0 := by
      rw [hq, Polynomial.eval_mul, hzero, zero_mul]
    rw [Polynomial.eval_mul] at hprod
    exact mul_ne_zero ha hb hprod
  zero_mem' := by
    simp [RatFunc.denom_zero]
  neg_mem' {a} ha := by
    intro hzero
    have hdvd : RatFunc.denom (-a) ∣ RatFunc.denom a := by
      rw [RatFunc.denom_dvd (RatFunc.denom_ne_zero a)]
      refine ⟨-(RatFunc.num a), ?_⟩
      rw [map_neg, neg_div, RatFunc.num_div_denom]
    obtain ⟨q, hq⟩ := hdvd
    apply ha
    rw [hq, Polynomial.eval_mul, hzero, zero_mul]

theorem mem_localRingAt_iff {F : Type*} [Field F] {ξ : F} {r : RatFunc F} :
    r ∈ localRingAt F ξ ↔ (RatFunc.denom r).eval ξ ≠ 0 :=
  Iff.rfl

theorem algebraMap_mem_localRingAt {F : Type*} [Field F] (ξ : F) (q : Polynomial F) :
    algebraMap (Polynomial F) (RatFunc F) q ∈ localRingAt F ξ := by
  rw [mem_localRingAt_iff, RatFunc.denom_algebraMap]
  simp

theorem X_mem_localRingAt {F : Type*} [Field F] (ξ : F) :
    (RatFunc.X : RatFunc F) ∈ localRingAt F ξ := by
  rw [← RatFunc.algebraMap_X]
  exact algebraMap_mem_localRingAt ξ Polynomial.X

theorem div_mem_localRingAt {F : Type*} [Field F] {ξ : F} (g h : Polynomial F)
    (hh : h.eval ξ ≠ 0) :
    algebraMap (Polynomial F) (RatFunc F) g / algebraMap (Polynomial F) (RatFunc F) h ∈
      localRingAt F ξ := by
  rw [mem_localRingAt_iff]
  have hh_ne : h ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hh
    exact hh rfl
  have hdvd : RatFunc.denom
      (algebraMap (Polynomial F) (RatFunc F) g / algebraMap (Polynomial F) (RatFunc F) h) ∣ h :=
    (RatFunc.denom_dvd hh_ne).mpr ⟨g, rfl⟩
  obtain ⟨q, hq⟩ := hdvd
  intro hzero
  apply hh
  rw [hq, Polynomial.eval_mul, hzero, zero_mul]

/-- The polynomial shift homomorphism `p(z) ↦ p(ξ + u)` into `PowerSeries ℂ_[p]`. -/
noncomputable def polyShiftSeries {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) (ξ : F) : Polynomial F →+* PowerSeries ℂ_[p] :=
  (PowerSeries.map ι_p).comp (Polynomial.coeToPowerSeries.ringHom.comp (polyShiftHom ξ))

theorem polyShiftSeries_apply {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) (ξ : F) (q : Polynomial F) :
    polyShiftSeries ι_p ξ q = (((polyShiftHom ξ q).map ι_p : Polynomial ℂ_[p]) : PowerSeries ℂ_[p]) := by
  ext n
  simp [polyShiftSeries, Polynomial.coeToPowerSeries.ringHom_apply]

theorem polyShiftSeries_X {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) (ξ : F) :
    polyShiftSeries ι_p ξ Polynomial.X = PowerSeries.C (ι_p ξ) + PowerSeries.X := by
  rw [polyShiftSeries_apply, polyShiftHom_X, Polynomial.map_add, Polynomial.map_C,
    Polynomial.map_X, Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X]

theorem polyShiftSeries_constantCoeff {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) (ξ : F) (q : Polynomial F) :
    PowerSeries.constantCoeff (polyShiftSeries ι_p ξ q) = ι_p (q.eval ξ) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, polyShiftSeries_apply,
    Polynomial.coeff_coe, Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero,
    polyShiftHom_eval_zero]

theorem polyShiftSeries_injective {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) (ξ : F) :
    Function.Injective (polyShiftSeries ι_p ξ) := by
  intro q₁ q₂ hq
  apply polyShiftHom_injective ξ
  ext n
  apply ι_p.injective
  have hc := congr_arg (PowerSeries.coeff n) hq
  simpa only [polyShiftSeries_apply, Polynomial.coeff_coe, Polynomial.coeff_map] using hc

private lemma polyShiftSeries_const_ne_zero {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) {ξ : F} {h : Polynomial F} (hh : h.eval ξ ≠ 0) :
    PowerSeries.constantCoeff (polyShiftSeries ι_p ξ h) ≠ 0 := by
  rw [polyShiftSeries_constantCoeff]
  exact map_ne_zero_of_mem_nonZeroDivisors ι_p ι_p.injective (mem_nonZeroDivisors_of_ne_zero hh)

private lemma localEmbed_eq_of_div {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) {ξ : F} {r : RatFunc F} (hr : r ∈ localRingAt F ξ)
    {g h : Polynomial F} (hh : h.eval ξ ≠ 0)
    (heq : r = algebraMap (Polynomial F) (RatFunc F) g / algebraMap (Polynomial F) (RatFunc F) h) :
    polyShiftSeries ι_p ξ (RatFunc.num r) * (polyShiftSeries ι_p ξ (RatFunc.denom r))⁻¹ =
      polyShiftSeries ι_p ξ g * (polyShiftSeries ι_p ξ h)⁻¹ := by
  have hh_ne : h ≠ 0 := fun h0 => hh (by rw [h0, Polynomial.eval_zero])
  have hcross : RatFunc.num r * h = g * RatFunc.denom r := by
    have h := (RatFunc.num_mul_eq_mul_denom_iff hh_ne).mpr heq
    simpa [mul_comm] using h
  have hcross_ps := congr_arg (polyShiftSeries ι_p ξ) hcross
  rw [map_mul, map_mul] at hcross_ps
  have hd_ne : PowerSeries.constantCoeff (polyShiftSeries ι_p ξ (RatFunc.denom r)) ≠ 0 :=
    polyShiftSeries_const_ne_zero ι_p hr
  have hh_ps_ne : PowerSeries.constantCoeff (polyShiftSeries ι_p ξ h) ≠ 0 :=
    polyShiftSeries_const_ne_zero ι_p hh
  calc
    polyShiftSeries ι_p ξ (RatFunc.num r) * (polyShiftSeries ι_p ξ (RatFunc.denom r))⁻¹
        = polyShiftSeries ι_p ξ (RatFunc.num r) *
            (polyShiftSeries ι_p ξ h * (polyShiftSeries ι_p ξ h)⁻¹) *
            (polyShiftSeries ι_p ξ (RatFunc.denom r))⁻¹ := by
          rw [PowerSeries.mul_inv_cancel _ hh_ps_ne, mul_one]
    _ = (polyShiftSeries ι_p ξ (RatFunc.num r) * polyShiftSeries ι_p ξ h) *
          (polyShiftSeries ι_p ξ (RatFunc.denom r))⁻¹ * (polyShiftSeries ι_p ξ h)⁻¹ := by
          ring
    _ = (polyShiftSeries ι_p ξ g * polyShiftSeries ι_p ξ (RatFunc.denom r)) *
          (polyShiftSeries ι_p ξ (RatFunc.denom r))⁻¹ * (polyShiftSeries ι_p ξ h)⁻¹ := by
          rw [hcross_ps]
    _ = polyShiftSeries ι_p ξ g *
          (polyShiftSeries ι_p ξ (RatFunc.denom r) * (polyShiftSeries ι_p ξ (RatFunc.denom r))⁻¹) *
          (polyShiftSeries ι_p ξ h)⁻¹ := by ring
    _ = polyShiftSeries ι_p ξ g * (polyShiftSeries ι_p ξ h)⁻¹ := by
          rw [PowerSeries.mul_inv_cancel _ hd_ne, mul_one]

/-- The local analytic embedding `𝒪_ξ →+* PowerSeries ℂ_[p]` sending `g(z)/h(z) ↦ g(ξ+u) h(ξ+u)⁻¹`. -/
noncomputable def localEmbed {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) (ξ : F) : localRingAt F ξ →+* PowerSeries ℂ_[p] where
  toFun r := polyShiftSeries ι_p ξ (RatFunc.num r.1) * (polyShiftSeries ι_p ξ (RatFunc.denom r.1))⁻¹
  map_one' := by
    change polyShiftSeries ι_p ξ (RatFunc.num (1 : RatFunc F)) *
      (polyShiftSeries ι_p ξ (RatFunc.denom (1 : RatFunc F)))⁻¹ = 1
    rw [RatFunc.num_one, RatFunc.denom_one, map_one, one_mul]
    exact (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr (one_mul 1)
  map_zero' := by
    change polyShiftSeries ι_p ξ (RatFunc.num (0 : RatFunc F)) *
      (polyShiftSeries ι_p ξ (RatFunc.denom (0 : RatFunc F)))⁻¹ = 0
    rw [RatFunc.num_zero, map_zero, zero_mul]
  map_mul' r s := by
    have hrs : (r * s).1 =
        algebraMap (Polynomial F) (RatFunc F) (RatFunc.num r.1 * RatFunc.num s.1) /
        algebraMap (Polynomial F) (RatFunc F) (RatFunc.denom r.1 * RatFunc.denom s.1) := by
      change r.1 * s.1 = _
      rw [map_mul, map_mul, ← div_mul_div_comm, RatFunc.num_div_denom, RatFunc.num_div_denom]
    have hden_ne : (RatFunc.denom r.1 * RatFunc.denom s.1).eval ξ ≠ 0 := by
      rw [Polynomial.eval_mul]
      exact mul_ne_zero r.2 s.2
    rw [localEmbed_eq_of_div ι_p (r * s).2 hden_ne hrs, map_mul, map_mul,
      PowerSeries.mul_inv_rev]
    ring
  map_add' r s := by
    have hrs : (r + s).1 =
        algebraMap (Polynomial F) (RatFunc F)
          (RatFunc.num r.1 * RatFunc.denom s.1 + RatFunc.denom r.1 * RatFunc.num s.1) /
        algebraMap (Polynomial F) (RatFunc F) (RatFunc.denom r.1 * RatFunc.denom s.1) := by
      change r.1 + s.1 = _
      rw [map_add, map_mul, map_mul, map_mul,
        ← div_add_div _ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r.1))
          (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero s.1)),
        RatFunc.num_div_denom, RatFunc.num_div_denom]
    have hden_ne : (RatFunc.denom r.1 * RatFunc.denom s.1).eval ξ ≠ 0 := by
      rw [Polynomial.eval_mul]
      exact mul_ne_zero r.2 s.2
    have hdr_ne : PowerSeries.constantCoeff (polyShiftSeries ι_p ξ (RatFunc.denom r.1)) ≠ 0 :=
      polyShiftSeries_const_ne_zero ι_p r.2
    have hds_ne : PowerSeries.constantCoeff (polyShiftSeries ι_p ξ (RatFunc.denom s.1)) ≠ 0 :=
      polyShiftSeries_const_ne_zero ι_p s.2
    rw [localEmbed_eq_of_div ι_p (r + s).2 hden_ne hrs, map_add, map_mul, map_mul, map_mul,
      PowerSeries.mul_inv_rev, add_mul]
    congr 1
    · calc
        polyShiftSeries ι_p ξ (RatFunc.num r.1) * polyShiftSeries ι_p ξ (RatFunc.denom s.1) *
            ((polyShiftSeries ι_p ξ (RatFunc.denom s.1))⁻¹ *
              (polyShiftSeries ι_p ξ (RatFunc.denom r.1))⁻¹)
            = polyShiftSeries ι_p ξ (RatFunc.num r.1) *
                (polyShiftSeries ι_p ξ (RatFunc.denom s.1) *
                  (polyShiftSeries ι_p ξ (RatFunc.denom s.1))⁻¹) *
                (polyShiftSeries ι_p ξ (RatFunc.denom r.1))⁻¹ := by ring
        _ = polyShiftSeries ι_p ξ (RatFunc.num r.1) *
              (polyShiftSeries ι_p ξ (RatFunc.denom r.1))⁻¹ := by
              rw [PowerSeries.mul_inv_cancel _ hds_ne, mul_one]
    · calc
        polyShiftSeries ι_p ξ (RatFunc.denom r.1) * polyShiftSeries ι_p ξ (RatFunc.num s.1) *
            ((polyShiftSeries ι_p ξ (RatFunc.denom s.1))⁻¹ *
              (polyShiftSeries ι_p ξ (RatFunc.denom r.1))⁻¹)
            = polyShiftSeries ι_p ξ (RatFunc.num s.1) *
                (polyShiftSeries ι_p ξ (RatFunc.denom r.1) *
                  (polyShiftSeries ι_p ξ (RatFunc.denom r.1))⁻¹) *
                (polyShiftSeries ι_p ξ (RatFunc.denom s.1))⁻¹ := by ring
        _ = polyShiftSeries ι_p ξ (RatFunc.num s.1) *
              (polyShiftSeries ι_p ξ (RatFunc.denom s.1))⁻¹ := by
              rw [PowerSeries.mul_inv_cancel _ hdr_ne, mul_one]

theorem localEmbed_algebraMap {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) (ξ : F) (q : Polynomial F) :
    localEmbed ι_p ξ ⟨algebraMap (Polynomial F) (RatFunc F) q, algebraMap_mem_localRingAt ξ q⟩ =
      polyShiftSeries ι_p ξ q := by
  have heq : algebraMap (Polynomial F) (RatFunc F) q =
      algebraMap (Polynomial F) (RatFunc F) q / algebraMap (Polynomial F) (RatFunc F) 1 := by
    simp
  change polyShiftSeries ι_p ξ (RatFunc.num _) * (polyShiftSeries ι_p ξ (RatFunc.denom _))⁻¹ = _
  rw [localEmbed_eq_of_div ι_p (algebraMap_mem_localRingAt ξ q) (by simp) heq, map_one]
  have h1inv : (1 : PowerSeries ℂ_[p])⁻¹ = 1 :=
    (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).mpr (one_mul 1)
  rw [h1inv, mul_one]

theorem localEmbed_X {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) (ξ : F) :
    localEmbed ι_p ξ ⟨RatFunc.X, X_mem_localRingAt ξ⟩ =
      PowerSeries.C (ι_p ξ) + PowerSeries.X := by
  have hsub : (⟨RatFunc.X, X_mem_localRingAt ξ⟩ : localRingAt F ξ) =
      ⟨algebraMap (Polynomial F) (RatFunc F) Polynomial.X,
        algebraMap_mem_localRingAt ξ Polynomial.X⟩ := by
    ext
    exact RatFunc.algebraMap_X.symm
  rw [hsub, localEmbed_algebraMap, polyShiftSeries_X]

theorem localEmbed_div {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) {ξ : F} (g h : Polynomial F) (hh : h.eval ξ ≠ 0) :
    localEmbed ι_p ξ
      ⟨algebraMap (Polynomial F) (RatFunc F) g / algebraMap (Polynomial F) (RatFunc F) h,
        div_mem_localRingAt g h hh⟩ =
      polyShiftSeries ι_p ξ g * (polyShiftSeries ι_p ξ h)⁻¹ :=
  localEmbed_eq_of_div ι_p (div_mem_localRingAt g h hh) hh rfl

theorem localEmbed_constantCoeff {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) (ξ : F) (r : localRingAt F ξ) :
    PowerSeries.constantCoeff (localEmbed ι_p ξ r) =
      ι_p ((RatFunc.num r.1).eval ξ / (RatFunc.denom r.1).eval ξ) := by
  change PowerSeries.constantCoeff
      (polyShiftSeries ι_p ξ (RatFunc.num r.1) * (polyShiftSeries ι_p ξ (RatFunc.denom r.1))⁻¹) = _
  rw [map_mul, PowerSeries.constantCoeff_inv, polyShiftSeries_constantCoeff,
    polyShiftSeries_constantCoeff, map_div₀, div_eq_mul_inv]

/-- Every element of `𝒪_ξ` maps under `localEmbed` into `InTateAlgebra ρ` for all sufficiently
small `ρ > 0` (using Neumann inversion `tate_inv_poly_of_eval_zero_ne`). -/
theorem localEmbed_exists_tate {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    (ι_p : F →+* ℂ_[p]) (ξ : F) (r : localRingAt F ξ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → InTateAlgebra ρ (localEmbed ι_p ξ r) := by
  let Q : Polynomial ℂ_[p] := (polyShiftHom ξ (RatFunc.denom r.1)).map ι_p
  have hQ0 : Q.coeff 0 ≠ 0 := by
    dsimp only [Q]
    rw [Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero, polyShiftHom_eval_zero]
    exact map_ne_zero_of_mem_nonZeroDivisors ι_p ι_p.injective (mem_nonZeroDivisors_of_ne_zero r.2)
  obtain ⟨ρ₀, hρ₀, hinv⟩ := tate_inv_poly_of_eval_zero_ne Q hQ0
  refine ⟨ρ₀, hρ₀, fun ρ hρ hρlt => ?_⟩
  change InTateAlgebra ρ
    (polyShiftSeries ι_p ξ (RatFunc.num r.1) * (polyShiftSeries ι_p ξ (RatFunc.denom r.1))⁻¹)
  rw [polyShiftSeries_apply, polyShiftSeries_apply]
  exact inTateAlgebra_mul hρ (inTateAlgebra_poly ρ _) (hinv ρ hρ hρlt)

/-- The polynomial inclusion `F[z] →+* 𝒪_ξ`. -/
noncomputable def polyToLocalRingAt (F : Type*) [Field F] (ξ : F) :
    Polynomial F →+* localRingAt F ξ where
  toFun q := ⟨algebraMap (Polynomial F) (RatFunc F) q, algebraMap_mem_localRingAt ξ q⟩
  map_one' := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  map_mul' _ _ := by ext; simp

private lemma exists_pos_forall_finset {ι : Type*} (s : Finset ι) {P : ι → ℝ → Prop}
    (h : ∀ i ∈ s, ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → P i ρ) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → ∀ i ∈ s, P i ρ := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨1, zero_lt_one, fun _ _ _ _ hi => absurd hi (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    obtain ⟨ρ₁, hρ₁, hP₁⟩ := h a (Finset.mem_insert_self a s)
    obtain ⟨ρ₂, hρ₂, hPs⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun ρ hρ hρlt i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hP₁ ρ hρ (lt_of_lt_of_le hρlt (min_le_left _ _))
    · exact hPs ρ hρ (lt_of_lt_of_le hρlt (min_le_right _ _)) i his

/-- **Lemma 2.7 (Part 4 — Injective Local Analytic Embedding `σ : 𝒪_ξ[φ] ↪ PowerSeries ℂ_[p]`)**:
Given any field extension `K / RatFunc F`, an element `φ : K` with monic minimal polynomial
`P(z, T) ∈ F[z][T]` irreducible in `(RatFunc F)[T]`, and a simple root `η₀ ∈ F` of `P(ξ, T) = 0`,
there exists an injective ring homomorphism `σ : 𝒪_ξ[φ] →+* PowerSeries ℂ_[p]` such that:
1. `σ` agrees with `localEmbed ι_p ξ` on `𝒪_ξ` (so `z ↦ ξ + u` and `g(z)/h(z) ↦ g(ξ+u) * h(ξ+u)⁻¹`);
2. `σ φ = (branchSeries P ξ η₀).map ι_p`;
3. Evaluating at `u = 0` sends `z ↦ ι_p ξ` and `φ ↦ ι_p η₀`;
4. For every `x ∈ 𝒪_ξ[φ]`, `σ x ∈ InTateAlgebra ρ` for all sufficiently small `ρ > 0`. -/
theorem padic_branch_embed_injective {p : ℕ} [Fact p.Prime] {F K : Type*} [Field F] [Field K]
    [Algebra (RatFunc F) K] (ι_p : F →+* ℂ_[p])
    (P : Polynomial (Polynomial F)) (φ : K)
    (hP_monic : P.Monic)
    (hP_irred : Irreducible (P.map (algebraMap (Polynomial F) (RatFunc F))))
    (hP_root : Polynomial.aeval φ (P.map (algebraMap (Polynomial F) (RatFunc F))) = 0)
    (ξ η₀ : F)
    (hroot : (evalAtXi P ξ).eval η₀ = 0)
    (hsimple : (evalAtXi P ξ).derivative.eval η₀ ≠ 0) :
    ∃ σ : Algebra.adjoin (localRingAt F ξ) ({φ} : Set K) →+* PowerSeries ℂ_[p],
      Function.Injective σ ∧
      (∀ r : localRingAt F ξ,
        σ ⟨algebraMap (localRingAt F ξ) K r, Subalgebra.algebraMap_mem _ r⟩ =
          localEmbed ι_p ξ r) ∧
      σ ⟨algebraMap (RatFunc F) K RatFunc.X,
        Subalgebra.algebraMap_mem _ (⟨RatFunc.X, X_mem_localRingAt ξ⟩ : localRingAt F ξ)⟩ =
          PowerSeries.C (ι_p ξ) + PowerSeries.X ∧
      σ ⟨φ, Algebra.subset_adjoin (Set.mem_singleton φ)⟩ =
          (branchSeries P ξ η₀).map ι_p ∧
      PowerSeries.constantCoeff
          (σ ⟨algebraMap (RatFunc F) K RatFunc.X,
            Subalgebra.algebraMap_mem _ (⟨RatFunc.X, X_mem_localRingAt ξ⟩ : localRingAt F ξ)⟩) =
          ι_p ξ ∧
      PowerSeries.constantCoeff (σ ⟨φ, Algebra.subset_adjoin (Set.mem_singleton φ)⟩) =
          ι_p η₀ ∧
      (∀ x : Algebra.adjoin (localRingAt F ξ) ({φ} : Set K),
        ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → InTateAlgebra ρ (σ x)) := by
  classical
  let Oξ := localRingAt F ξ
  let Oξφ := Algebra.adjoin Oξ ({φ} : Set K)
  let P_Oξ : Polynomial Oξ := P.map (polyToLocalRingAt F ξ)
  let P_RF : Polynomial (RatFunc F) := P.map (algebraMap (Polynomial F) (RatFunc F))
  have hP_Oξ_monic : P_Oξ.Monic := hP_monic.map (polyToLocalRingAt F ξ)
  have hP_RF_monic : P_RF.Monic := hP_monic.map (algebraMap (Polynomial F) (RatFunc F))
  have hP_RF_map : P_Oξ.map Oξ.subtype = P_RF := by
    dsimp only [P_Oξ, P_RF]
    rw [Polynomial.map_map]
    rfl
  -- Evaluation maps on Polynomial Oξ into K and PowerSeries ℂ_[p]
  let evK : Polynomial Oξ →ₐ[Oξ] K := Polynomial.aeval φ
  let φ_p : PowerSeries ℂ_[p] := (branchSeries P ξ η₀).map ι_p
  let evPS : Polynomial Oξ →+* PowerSeries ℂ_[p] :=
    Polynomial.eval₂RingHom (localEmbed ι_p ξ) φ_p
  have hevK_eq_RF : ∀ Q : Polynomial Oξ, evK Q = Polynomial.aeval φ (Q.map Oξ.subtype) := by
    intro Q
    change Polynomial.aeval φ Q = Polynomial.aeval φ (Q.map Oξ.subtype)
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  -- Step 1: evPS vanishes on P_Oξ (from padic_branch_solves_poly)
  have hevPS_P : evPS P_Oξ = 0 := by
    dsimp only [evPS, P_Oξ]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map]
    have hcomp : (localEmbed ι_p ξ).comp (polyToLocalRingAt F ξ) = polyShiftSeries ι_p ξ := by
      apply RingHom.ext
      intro q
      exact localEmbed_algebraMap ι_p ξ q
    rw [hcomp]
    have hsol := congr_arg (PowerSeries.map ι_p) (padic_branch_solves_poly P ξ η₀ hroot hsimple)
    rw [map_zero] at hsol
    rw [← hsol, evalBivarSeries, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range,
      map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow]
    congr 1
    have haeval : (PowerSeries.map ι_p)
        ((Polynomial.aeval ((Polynomial.C ξ + Polynomial.X : Polynomial F) : PowerSeries F))
          (P.coeff j)) = polyShiftSeries ι_p ξ (P.coeff j) := by
      have h1 : (Polynomial.aeval ((Polynomial.C ξ + Polynomial.X : Polynomial F) : PowerSeries F))
          (P.coeff j) = Polynomial.coeToPowerSeries.ringHom (polyShiftHom ξ (P.coeff j)) := by
        have hhom :
            (Polynomial.aeval ((Polynomial.C ξ + Polynomial.X : Polynomial F) : PowerSeries F)).toRingHom =
            Polynomial.coeToPowerSeries.ringHom.comp (polyShiftHom ξ) := by
          ext
          · simp [polyShiftHom_C, Polynomial.coeToPowerSeries.ringHom_apply]
          · simp [polyShiftHom_X, Polynomial.coeToPowerSeries.ringHom_apply]
        exact congr_arg (fun f : Polynomial F →+* PowerSeries F => f (P.coeff j)) hhom
      rw [h1]
      rfl
    exact haeval.symm
  -- Step 2: ker evK ⊆ ker evPS via monic Euclidean division in Polynomial Oξ
  have hker : ∀ Q : Polynomial Oξ, evK Q = 0 → evPS Q = 0 := by
    intro Q hQ
    let q := Q /ₘ P_Oξ
    let r := Q %ₘ P_Oξ
    have hdiv : r + P_Oξ * q = Q := Polynomial.modByMonic_add_div Q P_Oξ
    have hr_ev : evK r = 0 := by
      have hP_ev : evK P_Oξ = 0 := by
        rw [hevK_eq_RF, hP_RF_map]
        exact hP_root
      have hsum := congr_arg evK hdiv
      rw [map_add, map_mul, hP_ev, zero_mul, add_zero, hQ] at hsum
      exact hsum
    have hr_zero : r = 0 := by
      by_contra hr_ne
      have hP_Oξ_ne1 : P_Oξ ≠ 1 := by
        intro h1
        have hRF1 : P_RF = 1 := by rw [← hP_RF_map, h1, Polynomial.map_one]
        exact hP_irred.not_isUnit (by change IsUnit P_RF; rw [hRF1]; exact isUnit_one)
      have hdeg_lt : r.natDegree < P_Oξ.natDegree :=
        Polynomial.natDegree_modByMonic_lt Q hP_Oξ_monic hP_Oξ_ne1
      have hr_RF_ev : Polynomial.aeval φ (r.map Oξ.subtype) = 0 := by
        rw [← hevK_eq_RF]
        exact hr_ev
      have hdvd : P_RF ∣ r.map Oξ.subtype :=
        (hP_irred.dvd_iff_aeval_eq_zero hP_root).mp hr_RF_ev
      have hr_RF_ne : r.map Oξ.subtype ≠ 0 := by
        intro h0
        apply hr_ne
        ext n
        have hc := congr_arg (fun f : Polynomial (RatFunc F) => f.coeff n) h0
        simpa using hc
      have hdeg_le : P_RF.natDegree ≤ (r.map Oξ.subtype).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hr_RF_ne
      have hdeg_map : (r.map Oξ.subtype).natDegree ≤ r.natDegree :=
        Polynomial.natDegree_map_le
      have hdeg_P : P_RF.natDegree = P_Oξ.natDegree := by
        rw [← hP_RF_map, hP_Oξ_monic.natDegree_map]
      omega
    rw [← hdiv, hr_zero, zero_add, map_mul, hevPS_P, zero_mul]
  -- Step 3: Build σ : Oξφ →+* PowerSeries ℂ_[p] via witness polynomials
  have hmem_range : ∀ x : Oξφ, ∃ Q : Polynomial Oξ, evK Q = x.1 := by
    intro x
    have hx : x.1 ∈ Algebra.adjoin Oξ ({φ} : Set K) := x.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
    exact hx
  let witness : Oξφ → Polynomial Oξ := fun x => Classical.choose (hmem_range x)
  have hwitness : ∀ x : Oξφ, evK (witness x) = x.1 := fun x => Classical.choose_spec (hmem_range x)
  have hwell : ∀ (x : Oξφ) (Q : Polynomial Oξ), evK Q = x.1 → evPS Q = evPS (witness x) := by
    intro x Q hQ
    have hdiff : evK (Q - witness x) = 0 := by
      rw [map_sub, hQ, hwitness x, sub_self]
    have h0 := hker (Q - witness x) hdiff
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  let σ : Oξφ →+* PowerSeries ℂ_[p] :=
    { toFun := fun x => evPS (witness x)
      map_one' := by
        have h := hwell 1 1 (by simp)
        rw [← h, map_one]
      map_zero' := by
        have h := hwell 0 0 (by simp)
        rw [← h, map_zero]
      map_add' := fun x y => by
        have h := hwell (x + y) (witness x + witness y) (by
          rw [map_add, hwitness x, hwitness y]; rfl)
        rw [← h, map_add]
      map_mul' := fun x y => by
        have h := hwell (x * y) (witness x * witness y) (by
          rw [map_mul, hwitness x, hwitness y]; rfl)
        rw [← h, map_mul] }
  have hσ_ev : ∀ (x : Oξφ) (Q : Polynomial Oξ), evK Q = x.1 → σ x = evPS Q := fun x Q hQ =>
    (hwell x Q hQ).symm
  -- Basic evaluation properties of σ
  have hσ_Oξ : ∀ r : Oξ,
      σ ⟨algebraMap Oξ K r, Subalgebra.algebraMap_mem Oξφ r⟩ = localEmbed ι_p ξ r := by
    intro r
    rw [hσ_ev _ (Polynomial.C r) (by simp [evK])]
    simp [evPS]
  have hσ_X :
      σ ⟨algebraMap (RatFunc F) K RatFunc.X,
        Subalgebra.algebraMap_mem Oξφ (⟨RatFunc.X, X_mem_localRingAt ξ⟩ : Oξ)⟩ =
      PowerSeries.C (ι_p ξ) + PowerSeries.X := by
    have h := hσ_Oξ ⟨RatFunc.X, X_mem_localRingAt ξ⟩
    rw [localEmbed_X] at h
    exact h
  have hσ_φ : σ ⟨φ, Algebra.subset_adjoin (Set.mem_singleton φ)⟩ = φ_p := by
    rw [hσ_ev _ Polynomial.X (by simp [evK])]
    simp [evPS]
  -- Step 4: Prove σ is injective
  have hσ_inj : Function.Injective σ := by
    rw [injective_iff_map_eq_zero]
    intro x hσx
    by_contra hx_ne
    have hx1_ne : x.1 ≠ 0 := fun h0 => hx_ne (Subtype.ext h0)
    -- Every element of Oξφ is integral over RatFunc F because φ is integral over RatFunc F
    have hφ_int : IsIntegral (RatFunc F) φ := ⟨P_RF, hP_RF_monic, hP_root⟩
    have hx_int : IsIntegral (RatFunc F) x.1 := by
      have hmem : x.1 ∈ integralClosure (RatFunc F) K := by
        rw [← hwitness x, hevK_eq_RF, Polynomial.aeval_eq_sum_range]
        refine Subalgebra.sum_mem _ fun j _ => ?_
        exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hφ_int j) _
      exact hmem
    let m : Polynomial (RatFunc F) := minpoly (RatFunc F) x.1
    have hm_c0 : m.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hx_int hx1_ne
    have hm_eval : Polynomial.aeval x.1 m = 0 := minpoly.aeval (RatFunc F) x.1
    -- Clear denominators of m into Polynomial F
    let D : Polynomial F := ∏ j ∈ Finset.range (m.natDegree + 1), (m.coeff j).denom
    have hD_ne : D ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => RatFunc.denom_ne_zero (m.coeff j)
    have hD_dvd : ∀ j ∈ Finset.range (m.natDegree + 1), (m.coeff j).denom ∣ D :=
      fun j hj => Finset.dvd_prod_of_mem _ hj
    let b : ℕ → Polynomial F := fun j =>
      if hj : j ∈ Finset.range (m.natDegree + 1) then
        (m.coeff j).num * Classical.choose (hD_dvd j hj)
      else 0
    have hb_eq : ∀ j ∈ Finset.range (m.natDegree + 1),
        algebraMap (Polynomial F) (RatFunc F) (b j) =
          algebraMap (Polynomial F) (RatFunc F) D * m.coeff j := by
      intro j hj
      let q_j : Polynomial F := Classical.choose (hD_dvd j hj)
      have hfac : D = (m.coeff j).denom * q_j := Classical.choose_spec (hD_dvd j hj)
      have hD_map : algebraMap (Polynomial F) (RatFunc F) D =
          algebraMap (Polynomial F) (RatFunc F) (m.coeff j).denom *
            algebraMap (Polynomial F) (RatFunc F) q_j := by
        rw [hfac, map_mul]
      have hden_ne : algebraMap (Polynomial F) (RatFunc F) (m.coeff j).denom ≠ 0 :=
        RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero (m.coeff j))
      have hbj : b j = (m.coeff j).num * q_j := by
        dsimp only [b, q_j]
        simp only [hj, ↓reduceDIte]
      have hnd : algebraMap (Polynomial F) (RatFunc F) (m.coeff j).denom * m.coeff j =
          algebraMap (Polynomial F) (RatFunc F) (m.coeff j).num := by
        conv_lhs => rhs; rw [← RatFunc.num_div_denom (m.coeff j)]
        exact mul_div_cancel₀ _ hden_ne
      rw [hbj, map_mul, hD_map]
      calc
        algebraMap (Polynomial F) (RatFunc F) (m.coeff j).num *
            algebraMap (Polynomial F) (RatFunc F) q_j
            = (algebraMap (Polynomial F) (RatFunc F) (m.coeff j).denom * m.coeff j) *
                algebraMap (Polynomial F) (RatFunc F) q_j := by rw [hnd]
        _ = (algebraMap (Polynomial F) (RatFunc F) (m.coeff j).denom *
              algebraMap (Polynomial F) (RatFunc F) q_j) * m.coeff j := by ring
    have hb0_ne : b 0 ≠ 0 := by
      intro hb0
      have h0 := hb_eq 0 (Finset.mem_range.mpr (Nat.zero_lt_succ m.natDegree))
      rw [hb0, map_zero] at h0
      exact mul_ne_zero (RatFunc.algebraMap_ne_zero hD_ne) hm_c0 h0.symm
    -- The cleared polynomial relation holds inside Oξφ
    have hrel_Oξφ :
        (∑ j ∈ Finset.range (m.natDegree + 1),
          (⟨algebraMap Oξ K (polyToLocalRingAt F ξ (b j)),
            Subalgebra.algebraMap_mem Oξφ (polyToLocalRingAt F ξ (b j))⟩ : Oξφ) * x ^ j) = 0 := by
      apply Subtype.ext
      change (Oξφ.val (∑ j ∈ Finset.range (m.natDegree + 1),
        (⟨algebraMap Oξ K (polyToLocalRingAt F ξ (b j)),
          Subalgebra.algebraMap_mem Oξφ (polyToLocalRingAt F ξ (b j))⟩ : Oξφ) * x ^ j)) = 0
      rw [map_sum]
      have hsum :
          ∑ j ∈ Finset.range (m.natDegree + 1),
            Oξφ.val ((⟨algebraMap Oξ K (polyToLocalRingAt F ξ (b j)),
              Subalgebra.algebraMap_mem Oξφ (polyToLocalRingAt F ξ (b j))⟩ : Oξφ) * x ^ j) =
          algebraMap (RatFunc F) K (algebraMap (Polynomial F) (RatFunc F) D) *
            Polynomial.aeval x.1 m := by
        rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [map_mul, map_pow, Algebra.smul_def, ← mul_assoc, ← map_mul, ← hb_eq j hj]
        rfl
      rw [hsum, hm_eval, mul_zero]
    -- Apply σ; all terms with j ≥ 1 vanish since σ x = 0
    have hσ_rel := congr_arg σ hrel_Oξφ
    rw [map_zero, map_sum] at hσ_rel
    have hsingle :
        (∑ j ∈ Finset.range (m.natDegree + 1),
          σ (⟨algebraMap Oξ K (polyToLocalRingAt F ξ (b j)),
            Subalgebra.algebraMap_mem Oξφ (polyToLocalRingAt F ξ (b j))⟩ * x ^ j)) =
        polyShiftSeries ι_p ξ (b 0) := by
      rw [Finset.sum_eq_single 0]
      · rw [pow_zero, mul_one, hσ_Oξ]
        exact localEmbed_algebraMap ι_p ξ (b 0)
      · intro j _ hj0
        rw [map_mul, map_pow, hσx, zero_pow hj0, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m.natDegree)) hnot
    rw [hsingle] at hσ_rel
    exact hb0_ne (polyShiftSeries_injective ι_p ξ (hσ_rel.trans (map_zero _).symm))
  -- Step 5: Constant-term evaluations at u = 0
  have hconst_X :
      PowerSeries.constantCoeff
        (σ ⟨algebraMap (RatFunc F) K RatFunc.X,
          Subalgebra.algebraMap_mem Oξφ (⟨RatFunc.X, X_mem_localRingAt ξ⟩ : Oξ)⟩) = ι_p ξ := by
    rw [hσ_X, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
  have hconst_φ :
      PowerSeries.constantCoeff (σ ⟨φ, Algebra.subset_adjoin (Set.mem_singleton φ)⟩) = ι_p η₀ := by
    rw [hσ_φ]
    dsimp only [φ_p]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, branchSeries_coeff,
      branchCoeff_zero]
  -- Step 6: Tate algebra membership of σ x for all sufficiently small ρ > 0
  have hσ_tate : ∀ x : Oξφ,
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, 0 < ρ → ρ < ρ₀ → InTateAlgebra ρ (σ x) := by
    intro x
    let Q := witness x
    have hσx_eq : σ x = ∑ j ∈ Finset.range (Q.natDegree + 1),
        localEmbed ι_p ξ (Q.coeff j) * φ_p ^ j := by
      change evPS Q = _
      dsimp only [evPS]
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    obtain ⟨ρ₁, hρ₁, hcoeff_tate⟩ := exists_pos_forall_finset (Finset.range (Q.natDegree + 1))
      fun j _ => localEmbed_exists_tate ι_p ξ (Q.coeff j)
    let ρ₂ : ℝ := (branchMajorantConst ι_p P ξ η₀)⁻¹ ^ 2
    have hρ₂ : 0 < ρ₂ := by
      dsimp only [ρ₂]
      have hM0_pos : 0 < branchMajorantConst ι_p P ξ η₀ :=
        lt_of_lt_of_le zero_lt_one (one_le_branchMajorantConst ι_p P ξ η₀)
      positivity
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun ρ hρ hρlt => ?_⟩
    rw [hσx_eq]
    have hφ_tate : InTateAlgebra ρ φ_p :=
      padic_branch_inTateAlgebra ι_p P ξ η₀ hρ (lt_of_lt_of_le hρlt (min_le_right _ _))
    have hρlt1 : ρ < ρ₁ := lt_of_lt_of_le hρlt (min_le_left _ _)
    suffices hsum : ∀ s : Finset ℕ, s ⊆ Finset.range (Q.natDegree + 1) →
        InTateAlgebra ρ (∑ j ∈ s, localEmbed ι_p ξ (Q.coeff j) * φ_p ^ j) by
      exact hsum _ (Finset.Subset.refl _)
    intro s hs
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty]
      exact inTateAlgebra_zero ρ
    | @insert j s' hj ih =>
      rw [Finset.sum_insert hj]
      have hj_mem : j ∈ Finset.range (Q.natDegree + 1) := hs (Finset.mem_insert_self j s')
      have hs'_sub : s' ⊆ Finset.range (Q.natDegree + 1) :=
        Finset.Subset.trans (Finset.subset_insert j s') hs
      exact inTateAlgebra_add hρ.le
        (inTateAlgebra_mul hρ (hcoeff_tate ρ hρ hρlt1 j hj_mem) (inTateAlgebra_pow hρ hφ_tate j))
        (ih hs'_sub)
  exact ⟨σ, hσ_inj, hσ_Oξ, hσ_X, hσ_φ, hconst_X, hconst_φ, hσ_tate⟩

end LocalEmbedding

end DualPlaceMahler
