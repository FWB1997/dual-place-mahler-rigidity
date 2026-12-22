import DualPlaceMahler.LiftingCore
import DualPlaceMahler.RegularToMahler
import DualPlaceMahler.PadicLiouville
import DualPlaceMahler.Theorem2Reduction
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order

/-!
# Relation Ideal, Nullstellensatz Matrix, Base Change, Free Basis, and Linear Disjointness

This module formalizes the algebraic and field-theoretic pillar of Theorem 1
(p-Adic Univariate Linear Mahler Lifting Theorem):

1. **Part 1 — Relation Ideal & Hilbert's Nullstellensatz (Lemmas 2.2 & 2.6)**:
   - `polyRelationIdeal`, `ratRelationIdeal`
   - `polyRelationIdeal_radical`, `ratRelationIdeal_radical`
   - `exists_relation_matrix_and_primitive` (Nullstellensatz matrix `ϕ`, shift invariance,
     scaled integral primitive element `φ`, separable specialization denominator `Δ_P`,
     and entry/inverse-determinant representations `q_ϕ`, `q_det`).
2. **Part 2 — `K₀`-Structure of Bounded-Degree Quotients (Lemma 2.8)**:
   - `polyRelationIdealSubspace`, `relationIdeal_base_change_dim`.
3. **Part 3 — Explicit Gauss-Lemma Free Basis over `K[z]`**:
   - `ratFuncLiftToFrac`, `integral_poly_ring_free_basis_in_field`,
     `integral_poly_ring_free_basis`.
4. **Part 4 — Relative Algebraic Closure & Linear Disjointness (Lemma 2.12)**:
   - `NishiokaAlgebraicMahler`
   - `mahler_field_relAlgClosed` (AF17 Lemme 2.2)
   - `linear_indep_of_relAlgClosed_simple_ext` (Lemma 2.12(ii)).
-/

namespace DualPlaceMahler

open scoped BigOperators Polynomial PowerSeries IntermediateField

/-! ## Part 1: Relation Ideal & Hilbert's Nullstellensatz (Lemmas 2.2 & 2.6) -/

section RelationIdealAndNullstellensatz

/-- Ambient algebraic closure `Ω := AlgebraicClosure (RatFunc Qbar)`. -/
abbrev RatQbar := RatFunc Qbar

/-- Ambient algebraic closure `Ω := AlgebraicClosure (RatFunc Qbar)`. -/
abbrev RatQbarAlgClos := AlgebraicClosure (RatFunc Qbar)

/-- Canonical embedding `Polynomial Qbar →+* RatQbarAlgClos`. -/
noncomputable def polyToRatQbarAlgClos : Polynomial Qbar →+* RatQbarAlgClos :=
  (algebraMap (RatFunc Qbar) RatQbarAlgClos).comp (algebraMap (Polynomial Qbar) (RatFunc Qbar))

/-- Canonical embedding `Qbar →+* RatQbarAlgClos`. -/
noncomputable def qbarToRatQbarAlgClos : Qbar →+* RatQbarAlgClos :=
  (algebraMap (RatFunc Qbar) RatQbarAlgClos).comp (algebraMap Qbar (RatFunc Qbar))

lemma polyToRatQbarAlgClos_injective : Function.Injective polyToRatQbarAlgClos :=
  (algebraMap (RatFunc Qbar) RatQbarAlgClos).injective.comp
    (IsFractionRing.injective (Polynomial Qbar) (RatFunc Qbar))

/-- Along `0 < ‖ι_p α‖ < 1` with `k ≥ 2`, the Mahler orbit `n ↦ α ^ (k ^ n)` is injective. -/
theorem orbit_injective {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (ι_p : Qbar →+* ℂ_[p])
    {α : Qbar} (hα0 : 0 < ‖ι_p α‖) (hα1 : ‖ι_p α‖ < 1) :
    Function.Injective (fun n : ℕ => α ^ (k ^ n)) := by
  have hanti : StrictAnti (fun n : ℕ => ‖ι_p (α ^ (k ^ n))‖) := by
    intro a b hab
    dsimp only
    rw [map_pow, map_pow, norm_pow, norm_pow]
    have hpow_lt : k ^ a < k ^ b := Nat.pow_lt_pow_right (by omega : 1 < k) hab
    exact pow_lt_pow_right_of_lt_one₀ hα0 hα1 hpow_lt
  intro a b hab
  dsimp only at hab
  apply hanti.injective
  dsimp only
  rw [hab]

/-- Any nonzero polynomial over `Qbar` is eventually nonvanishing on the Mahler orbit
`n ↦ α ^ (k ^ n)` when `0 < ‖ι_p α‖ < 1` and `k ≥ 2`. -/
theorem exists_orbit_eval_ne_zero {p k : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (ι_p : Qbar →+* ℂ_[p])
    {α : Qbar} (hα0 : 0 < ‖ι_p α‖) (hα1 : ‖ι_p α‖ < 1)
    {q : Polynomial Qbar} (hq : q ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, q.eval (α ^ (k ^ n)) ≠ 0 := by
  classical
  have hinj := orbit_injective hk ι_p hα0 hα1
  have hfin_roots : Set.Finite {x : Qbar | q.eval x = 0} := by
    refine (q.roots.toFinset.finite_toSet).subset fun x hx => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq]
    exact hx
  have hfin_pre : Set.Finite {n : ℕ | q.eval (α ^ (k ^ n)) = 0} :=
    hfin_roots.preimage (Set.injOn_of_injective hinj)
  let S : Finset ℕ := hfin_pre.toFinset
  refine ⟨S.sup id + 1, fun n hn hzero => ?_⟩
  have hmem : n ∈ S := hfin_pre.mem_toFinset.mpr hzero
  have hle : n ≤ S.sup id := Finset.le_sup (f := id) hmem
  omega

/-- Evaluation homomorphism at `(A_n(α), α^{k^n})` on `MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar`. -/
noncomputable def evalAtOrbit {k m : ℕ} (b : Polynomial Qbar)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar) (n : ℕ) :
    MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar →+* Qbar :=
  MvPolynomial.eval
    (Sum.elim (fun ij : Fin m × Fin m => iteratedMahlerMatrix k b B α n ij.1 ij.2)
      (fun _ : Unit => α ^ (k ^ n)))

/-- Embedding `Qbar[z] →+* Qbar[Y, z]` sending `X` to `MvPolynomial.X (Sum.inr ())`. -/
noncomputable def polyToMvZ {m : ℕ} :
    Polynomial Qbar →+* MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar :=
  (Polynomial.aeval (MvPolynomial.X (Sum.inr ()) : MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar)).toRingHom

lemma eval_polyToMvZ {m : ℕ} (v : (Fin m × Fin m) → Qbar) (z : Qbar) (q : Polynomial Qbar) :
    MvPolynomial.eval (Sum.elim v (fun _ => z)) (polyToMvZ q) = q.eval z := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [map_add, Polynomial.eval_add, ih₁, ih₂]
  | monomial n c =>
    simp only [polyToMvZ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one, map_mul,
      MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X, Sum.elim_inr, Polynomial.eval_monomial]

lemma evalAtOrbit_polyToMvZ {k m : ℕ} (b : Polynomial Qbar)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar) (n : ℕ) (q : Polynomial Qbar) :
    evalAtOrbit (k := k) b B α n (polyToMvZ q) = q.eval (α ^ (k ^ n)) :=
  eval_polyToMvZ _ _ q

/-- Generic determinant polynomial `det Y ∈ Qbar[Y, z]`. -/
noncomputable def mvDetY {m : ℕ} : MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar :=
  (Matrix.of fun i j : Fin m => MvPolynomial.X (Sum.inl (i, j))).det

/-- Generic determinant polynomial `det Y ∈ RatFunc Qbar[Y]`. -/
noncomputable def mvDetY_rat {m : ℕ} : MvPolynomial (Fin m × Fin m) (RatFunc Qbar) :=
  (Matrix.of fun i j : Fin m => MvPolynomial.X (i, j)).det

lemma eval_mvDetY {m : ℕ} (M : Matrix (Fin m) (Fin m) Qbar) (z : Qbar) :
    MvPolynomial.eval (Sum.elim (fun ij : Fin m × Fin m => M ij.1 ij.2) (fun _ => z)) mvDetY =
      M.det := by
  unfold mvDetY
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

/-- Canonical ring homomorphism `Qbar[Y, z] →+* (RatFunc Qbar)[Y]` sending `z ↦ RatFunc.X`. -/
noncomputable def polyToRatMv {m : ℕ} :
    MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar →+* MvPolynomial (Fin m × Fin m) (RatFunc Qbar) :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp (algebraMap Qbar (RatFunc Qbar)))
    (Sum.elim (fun ij => MvPolynomial.X ij) (fun _ => MvPolynomial.C RatFunc.X))

@[simp]
lemma polyToRatMv_C {m : ℕ} (c : Qbar) :
    polyToRatMv (m := m) (MvPolynomial.C c) = MvPolynomial.C (algebraMap Qbar (RatFunc Qbar) c) := by
  simp [polyToRatMv]

@[simp]
lemma polyToRatMv_X_inl {m : ℕ} (ij : Fin m × Fin m) :
    polyToRatMv (m := m) (MvPolynomial.X (Sum.inl ij)) = MvPolynomial.X ij := by
  simp [polyToRatMv]

@[simp]
lemma polyToRatMv_X_inr {m : ℕ} :
    polyToRatMv (m := m) (MvPolynomial.X (Sum.inr ())) = MvPolynomial.C RatFunc.X := by
  simp [polyToRatMv]

lemma polyToRatMv_polyToMvZ {m : ℕ} (q : Polynomial Qbar) :
    polyToRatMv (m := m) (polyToMvZ q) =
      MvPolynomial.C (algebraMap (Polynomial Qbar) (RatFunc Qbar) q) := by
  induction q using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [map_add, ih₁, ih₂]
  | monomial n c =>
    have hX : algebraMap (Polynomial Qbar) (RatFunc Qbar) (Polynomial.X : Polynomial Qbar) =
        RatFunc.X := rfl
    have hC : algebraMap (Polynomial Qbar) (RatFunc Qbar) (Polynomial.C c) =
        algebraMap Qbar (RatFunc Qbar) c := rfl
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [polyToMvZ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      MvPolynomial.smul_eq_C_mul, mul_one, polyToRatMv_C, polyToRatMv_X_inr, hC, hX]

lemma polyToRatMv_mvDetY {m : ℕ} :
    polyToRatMv (m := m) mvDetY = mvDetY_rat := by
  unfold mvDetY mvDetY_rat
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

/-- Lift a multivariate polynomial over `Polynomial Qbar` into `MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar`. -/
noncomputable def mvPolyOverPolyToMv {m : ℕ} :
    MvPolynomial (Fin m × Fin m) (Polynomial Qbar) →+*
      MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar :=
  MvPolynomial.eval₂Hom polyToMvZ (fun ij => MvPolynomial.X (Sum.inl ij))

lemma polyToRatMv_comp_mvPolyOverPolyToMv {m : ℕ}
    (Q : MvPolynomial (Fin m × Fin m) (Polynomial Qbar)) :
    polyToRatMv (mvPolyOverPolyToMv Q) =
      Q.map (algebraMap (Polynomial Qbar) (RatFunc Qbar)) := by
  induction Q using MvPolynomial.induction_on with
  | C p =>
    simp [mvPolyOverPolyToMv, polyToRatMv_polyToMvZ]
  | add p₁ p₂ ih₁ ih₂ =>
    simp [map_add, ih₁, ih₂]
  | mul_X p ij ih =>
    rw [map_mul, map_mul, map_mul, ih]
    simp [mvPolyOverPolyToMv]

/-- Inverse of `mvPolyOverPolyToMv`: view `Qbar[Y, z]` as `(Qbar[z])[Y]`. -/
noncomputable def mvToMvPolyOverPoly {m : ℕ} :
    MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar →+*
      MvPolynomial (Fin m × Fin m) (Polynomial Qbar) :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp Polynomial.C)
    (Sum.elim (fun ij => MvPolynomial.X ij) (fun _ => MvPolynomial.C Polynomial.X))

lemma mvPolyOverPolyToMv_comp_mvToMvPolyOverPoly {m : ℕ}
    (P : MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar) :
    mvPolyOverPolyToMv (mvToMvPolyOverPoly P) = P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [mvToMvPolyOverPoly, mvPolyOverPolyToMv, polyToMvZ]
  | add p₁ p₂ ih₁ ih₂ =>
    simp [map_add, ih₁, ih₂]
  | mul_X p v ih =>
    rw [map_mul, map_mul, ih]
    cases v with
    | inl ij =>
      simp [mvToMvPolyOverPoly, mvPolyOverPolyToMv]
    | inr u =>
      rcases u with ⟨⟩
      simp [mvToMvPolyOverPoly, mvPolyOverPolyToMv, polyToMvZ]

lemma polyToRatMv_eq_map_mvToMvPolyOverPoly {m : ℕ}
    (P : MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar) :
    polyToRatMv P = (mvToMvPolyOverPoly P).map (algebraMap (Polynomial Qbar) (RatFunc Qbar)) := by
  conv_lhs => rw [← mvPolyOverPolyToMv_comp_mvToMvPolyOverPoly P]
  exact polyToRatMv_comp_mvPolyOverPolyToMv _

lemma polyToRatMv_injective {m : ℕ} : Function.Injective (polyToRatMv (m := m)) := by
  intro P₁ P₂ h
  rw [polyToRatMv_eq_map_mvToMvPolyOverPoly, polyToRatMv_eq_map_mvToMvPolyOverPoly] at h
  have hinj_map : Function.Injective
      (MvPolynomial.map (σ := Fin m × Fin m) (algebraMap (Polynomial Qbar) (RatFunc Qbar))) :=
    MvPolynomial.map_injective _ (IsFractionRing.injective (Polynomial Qbar) (RatFunc Qbar))
  have heq := hinj_map h
  rw [← mvPolyOverPolyToMv_comp_mvToMvPolyOverPoly P₁,
    ← mvPolyOverPolyToMv_comp_mvToMvPolyOverPoly P₂, heq]

/-- Clear denominators of any `P ∈ (RatFunc Qbar)[Y]`: there exist `D ≠ 0` in `Qbar[z]` and
`Q ∈ Qbar[Y, z]` such that `C (algebraMap D) * P = polyToRatMv Q`. -/
lemma exists_clear_denom_ratMv {m : ℕ} (P : MvPolynomial (Fin m × Fin m) (RatFunc Qbar)) :
    ∃ (D : Polynomial Qbar) (Q : MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar),
      D ≠ 0 ∧
      MvPolynomial.C (algebraMap (Polynomial Qbar) (RatFunc Qbar) D) * P = polyToRatMv Q := by
  classical
  let D : Polynomial Qbar := ∏ e ∈ P.support, (P.coeff e).denom
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun e _ => RatFunc.denom_ne_zero (P.coeff e)
  let cPoly : ((Fin m × Fin m) →₀ ℕ) → Polynomial Qbar := fun e =>
    (P.coeff e).num * ∏ e' ∈ P.support.erase e, (P.coeff e').denom
  let Q₀ : MvPolynomial (Fin m × Fin m) (Polynomial Qbar) :=
    ∑ e ∈ P.support, MvPolynomial.monomial e (cPoly e)
  refine ⟨D, mvPolyOverPolyToMv Q₀, hD, ?_⟩
  rw [polyToRatMv_comp_mvPolyOverPolyToMv]
  conv_lhs => rw [P.as_sum]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial]
  congr 1
  have hdenom_ne : algebraMap (Polynomial Qbar) (RatFunc Qbar) (P.coeff e).denom ≠ 0 := by
    intro h0
    exact RatFunc.denom_ne_zero (P.coeff e)
      (IsFractionRing.injective (Polynomial Qbar) (RatFunc Qbar) (by simpa using h0))
  have hD_split : D = (P.coeff e).denom * ∏ e' ∈ P.support.erase e, (P.coeff e').denom :=
    (Finset.mul_prod_erase P.support (fun e' => (P.coeff e').denom) he).symm
  rw [← RatFunc.num_div_denom (P.coeff e), hD_split]
  simp only [cPoly, map_mul]
  field_simp [hdenom_ne]

/-- The polynomial relation ideal `ℐ ⊆ Qbar[Y, z]` of polynomials vanishing on `(A_n(α), α^{k^n})`
for all sufficiently large `n`. -/
def polyRelationIdeal (k : ℕ) {m : ℕ} (b : Polynomial Qbar)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar) :
    Ideal (MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar) where
  carrier := {P | ∃ N : ℕ, ∀ n ≥ N,
    MvPolynomial.eval
      (Sum.elim (fun ij => iteratedMahlerMatrix k b B α n ij.1 ij.2)
        (fun _ => α ^ (k ^ n))) P = 0}
  zero_mem' := ⟨0, fun _ _ => map_zero _⟩
  add_mem' := fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ => ⟨max N₁ N₂, fun n hn => by
    rw [map_add, h₁ n (le_trans (le_max_left _ _) hn),
      h₂ n (le_trans (le_max_right _ _) hn), add_zero]⟩
  smul_mem' := fun Q P ⟨N, hP⟩ => ⟨N, fun n hn => by
    rw [smul_eq_mul, map_mul, hP n hn, mul_zero]⟩

/-- The extended relation ideal `ℐ_rat ⊆ (RatFunc Qbar)[Y]`. -/
noncomputable def ratRelationIdeal (k : ℕ) {m : ℕ} (b : Polynomial Qbar)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar) :
    Ideal (MvPolynomial (Fin m × Fin m) (RatFunc Qbar)) :=
  Ideal.map polyToRatMv (polyRelationIdeal k b B α)

/-- Every iterated Mahler matrix `A_n(α)` has nonzero determinant when `b(α^{k^n}) ≠ 0` and
`det B(α^{k^n}) ≠ 0` for all `n`. -/
lemma iteratedMahlerMatrix_det_ne_zero {k m : ℕ}
    (b : Polynomial Qbar) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar)
    (hreg : ∀ n : ℕ, b.eval (α ^ (k ^ n)) ≠ 0 ∧ B.det.eval (α ^ (k ^ n)) ≠ 0) :
    ∀ n : ℕ, (iteratedMahlerMatrix k b B α n).det ≠ 0
  | 0 => by
    rw [iteratedMahlerMatrix_zero, Matrix.det_one]
    exact one_ne_zero
  | n + 1 => by
    rw [iteratedMahlerMatrix_succ, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin]
    have hprev := iteratedMahlerMatrix_det_ne_zero b B α hreg n
    have hb_inv : (b.eval (α ^ (k ^ n)))⁻¹ ^ m ≠ 0 :=
      pow_ne_zero m (inv_ne_zero (hreg n).1)
    have hB_det : (B.map (Polynomial.eval (α ^ (k ^ n)))).det ≠ 0 := by
      have hmap : (B.map (Polynomial.eval (α ^ (k ^ n)))).det = B.det.eval (α ^ (k ^ n)) := by
        simpa using (Polynomial.evalRingHom (α ^ (k ^ n))).map_det B |>.symm
      rw [hmap]
      exact (hreg n).2
    exact mul_ne_zero hprev (mul_ne_zero hb_inv hB_det)

/-- **Lemma 2.2 (Polynomial Relation Ideal Properties)**:
`polyRelationIdeal` is radical, proper, intersects `Qbar[z]` trivially, and does not contain
`det Y`. -/
theorem polyRelationIdeal_radical {p k m : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    (ι_p : Qbar →+* ℂ_[p])
    (b : Polynomial Qbar) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar)
    (hα0 : 0 < ‖ι_p α‖) (hα1 : ‖ι_p α‖ < 1)
    (hreg : ∀ n : ℕ, b.eval (α ^ (k ^ n)) ≠ 0 ∧ B.det.eval (α ^ (k ^ n)) ≠ 0) :
    (polyRelationIdeal k b B α).radical = polyRelationIdeal k b B α ∧
    polyRelationIdeal k b B α ≠ ⊤ ∧
    (∀ q : Polynomial Qbar, q ≠ 0 → polyToMvZ (m := m) q ∉ polyRelationIdeal k b B α) ∧
    mvDetY (m := m) ∉ polyRelationIdeal k b B α := by
  have hrad : (polyRelationIdeal k b B α).radical = polyRelationIdeal k b B α := by
    refine le_antisymm ?_ Ideal.le_radical
    intro P ⟨r, N, hPr⟩
    refine ⟨N, fun n hn => ?_⟩
    have h0 := hPr n hn
    rw [map_pow] at h0
    exact eq_zero_of_pow_eq_zero h0
  have hprop : polyRelationIdeal k b B α ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar) ∈ polyRelationIdeal k b B α := by
      rw [htop]
      trivial
    rcases h1 with ⟨N, hN⟩
    have h0 := hN N le_rfl
    rw [map_one] at h0
    exact one_ne_zero h0
  have htriv : ∀ q : Polynomial Qbar, q ≠ 0 → polyToMvZ (m := m) q ∉ polyRelationIdeal k b B α := by
    intro q hq ⟨N₁, hN₁⟩
    obtain ⟨N₂, hN₂⟩ := exists_orbit_eval_ne_zero hk ι_p hα0 hα1 hq
    let n := max N₁ N₂
    have hev := hN₁ n (le_max_left _ _)
    rw [eval_polyToMvZ] at hev
    exact hN₂ n (le_max_right _ _) hev
  have hdet : mvDetY (m := m) ∉ polyRelationIdeal k b B α := by
    rintro ⟨N, hN⟩
    have hev := hN N le_rfl
    rw [eval_mvDetY] at hev
    exact iteratedMahlerMatrix_det_ne_zero b B α hreg N hev
  exact ⟨hrad, hprop, htriv, hdet⟩

/-- `polyRelationIdeal` is saturated with respect to nonzero polynomials in `z`. -/
lemma polyRelationIdeal_saturated {p k m : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    (ι_p : Qbar →+* ℂ_[p])
    (b : Polynomial Qbar) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar)
    (hα0 : 0 < ‖ι_p α‖) (hα1 : ‖ι_p α‖ < 1)
    {D : Polynomial Qbar} (hD : D ≠ 0) {Q : MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar}
    (hDQ : polyToMvZ (m := m) D * Q ∈ polyRelationIdeal k b B α) :
    Q ∈ polyRelationIdeal k b B α := by
  rcases hDQ with ⟨N₁, hN₁⟩
  obtain ⟨N₂, hN₂⟩ := exists_orbit_eval_ne_zero hk ι_p hα0 hα1 hD
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hmul := hN₁ n (le_trans (le_max_left _ _) hn)
  rw [map_mul, eval_polyToMvZ] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left (hN₂ n (le_trans (le_max_right _ _) hn))

/-- Characterization of membership in `ratRelationIdeal` via denominator clearing. -/
lemma mem_ratRelationIdeal_iff {k m : ℕ}
    (b : Polynomial Qbar) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar)
    (P : MvPolynomial (Fin m × Fin m) (RatFunc Qbar)) :
    P ∈ ratRelationIdeal k b B α ↔
      ∃ (D : Polynomial Qbar) (Q : MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar),
        D ≠ 0 ∧ Q ∈ polyRelationIdeal k b B α ∧
        MvPolynomial.C (algebraMap (Polynomial Qbar) (RatFunc Qbar) D) * P = polyToRatMv Q := by
  constructor
  · intro hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨Q, hQ, rfl⟩
      exact ⟨1, Q, one_ne_zero, hQ, by simp⟩
    · exact ⟨1, 0, one_ne_zero, Ideal.zero_mem _, by simp⟩
    · rintro x y _ _ ⟨D₁, Q₁, hD₁, hQ₁, hx⟩ ⟨D₂, Q₂, hD₂, hQ₂, hy⟩
      refine ⟨D₁ * D₂, polyToMvZ D₂ * Q₁ + polyToMvZ D₁ * Q₂, mul_ne_zero hD₁ hD₂,
        Ideal.add_mem _ (Ideal.mul_mem_left _ _ hQ₁) (Ideal.mul_mem_left _ _ hQ₂), ?_⟩
      simp only [map_add, map_mul, polyToRatMv_polyToMvZ]
      rw [← hx, ← hy]
      ring
    · rintro r x _ ⟨D₁, Q₁, hD₁, hQ₁, hx⟩
      obtain ⟨D₂, R₂, hD₂, hr⟩ := exists_clear_denom_ratMv r
      refine ⟨D₂ * D₁, R₂ * Q₁, mul_ne_zero hD₂ hD₁, Ideal.mul_mem_left _ _ hQ₁, ?_⟩
      rw [map_mul polyToRatMv, ← hr, ← hx, map_mul, map_mul, smul_eq_mul]
      ring
  · rintro ⟨D, Q, hD, hQ, hEq⟩
    have hD_ne : algebraMap (Polynomial Qbar) (RatFunc Qbar) D ≠ 0 := by
      intro h0
      exact hD (IsFractionRing.injective (Polynomial Qbar) (RatFunc Qbar) (by simpa using h0))
    have hP_eq : P =
        MvPolynomial.C (algebraMap (Polynomial Qbar) (RatFunc Qbar) D)⁻¹ * polyToRatMv Q := by
      rw [← hEq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hD_ne, map_one, one_mul]
    rw [hP_eq]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem polyToRatMv hQ)

/-- Contraction of `ratRelationIdeal` along `polyToRatMv` is `polyRelationIdeal` itself. -/
lemma polyToRatMv_mem_ratRelationIdeal_iff {p k m : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    (ι_p : Qbar →+* ℂ_[p])
    (b : Polynomial Qbar) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar)
    (hα0 : 0 < ‖ι_p α‖) (hα1 : ‖ι_p α‖ < 1)
    (Q : MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar) :
    polyToRatMv Q ∈ ratRelationIdeal k b B α ↔ Q ∈ polyRelationIdeal k b B α := by
  constructor
  · intro h
    rw [mem_ratRelationIdeal_iff b B α] at h
    rcases h with ⟨D, Q', hD, hQ', hEq⟩
    have hEq' : polyToRatMv (polyToMvZ D * Q) = polyToRatMv Q' := by
      rw [map_mul, polyToRatMv_polyToMvZ, hEq]
    have hDQ : polyToMvZ D * Q = Q' := polyToRatMv_injective hEq'
    rw [← hDQ] at hQ'
    exact polyRelationIdeal_saturated hk ι_p b B α hα0 hα1 hD hQ'
  · intro hQ
    exact Ideal.mem_map_of_mem polyToRatMv hQ

/-- **Lemma 2.2 (Rational Relation Ideal Properties)**:
`ratRelationIdeal` is radical, proper, and does not contain `det Y`. -/
theorem ratRelationIdeal_radical {p k m : ℕ} [Fact p.Prime] (hk : 2 ≤ k)
    (ι_p : Qbar →+* ℂ_[p])
    (b : Polynomial Qbar) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar)
    (hα0 : 0 < ‖ι_p α‖) (hα1 : ‖ι_p α‖ < 1)
    (hreg : ∀ n : ℕ, b.eval (α ^ (k ^ n)) ≠ 0 ∧ B.det.eval (α ^ (k ^ n)) ≠ 0) :
    (ratRelationIdeal k b B α).radical = ratRelationIdeal k b B α ∧
    ratRelationIdeal k b B α ≠ ⊤ ∧
    mvDetY_rat (m := m) ∉ ratRelationIdeal k b B α := by
  obtain ⟨hrad_poly, hprop_poly, _, hdet_poly⟩ :=
    polyRelationIdeal_radical hk ι_p b B α hα0 hα1 hreg
  have hrad : (ratRelationIdeal k b B α).radical = ratRelationIdeal k b B α := by
    refine le_antisymm ?_ Ideal.le_radical
    intro P ⟨r, hPr⟩
    obtain ⟨D, Q, hD, hEq⟩ := exists_clear_denom_ratMv P
    have hPow : polyToRatMv (Q ^ r) =
        MvPolynomial.C (algebraMap (Polynomial Qbar) (RatFunc Qbar) (D ^ r)) * P ^ r := by
      rw [map_pow, ← hEq, mul_pow, ← map_pow, ← map_pow]
    have hQr_rat : polyToRatMv (Q ^ r) ∈ ratRelationIdeal k b B α := by
      rw [hPow]
      exact Ideal.mul_mem_left _ _ hPr
    have hQr_poly : Q ^ r ∈ polyRelationIdeal k b B α :=
      (polyToRatMv_mem_ratRelationIdeal_iff hk ι_p b B α hα0 hα1 (Q ^ r)).mp hQr_rat
    have hQ_poly : Q ∈ polyRelationIdeal k b B α := by
      rw [← hrad_poly]
      exact ⟨r, hQr_poly⟩
    exact (mem_ratRelationIdeal_iff b B α P).mpr ⟨D, Q, hD, hQ_poly, hEq⟩
  have hprop : ratRelationIdeal k b B α ≠ ⊤ := by
    intro htop
    have h1 : polyToRatMv (m := m) 1 ∈ ratRelationIdeal k b B α := by
      rw [htop]
      trivial
    have h1' : (1 : MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar) ∈ polyRelationIdeal k b B α :=
      (polyToRatMv_mem_ratRelationIdeal_iff hk ι_p b B α hα0 hα1 1).mp h1
    exact hprop_poly (Ideal.eq_top_of_isUnit_mem _ h1' isUnit_one)
  have hdet : mvDetY_rat (m := m) ∉ ratRelationIdeal k b B α := by
    intro hmem
    rw [← polyToRatMv_mvDetY] at hmem
    exact hdet_poly ((polyToRatMv_mem_ratRelationIdeal_iff hk ι_p b B α hα0 hα1 mvDetY).mp hmem)
  exact ⟨hrad, hprop, hdet⟩

/-! ### Iterated Symbolic Mahler Matrices and Shift Invariance -/

/-- Symbolic scalar denominator `b_j(z) = ∏_{t < j} b(z^{k^t}) ∈ Qbar[z]`. -/
noncomputable def iteratedScalarPoly (k : ℕ) (b : Polynomial Qbar) (j : ℕ) : Polynomial Qbar :=
  ∏ t ∈ Finset.range j, b.comp (Polynomial.X ^ (k ^ t))

/-- Symbolic iterated polynomial matrix `B_j(z) = B(z) B(z^k) ⋯ B(z^{k^{j-1}})`. -/
noncomputable def iteratedPolyMatrixPoly {m : ℕ} (k : ℕ)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) :
    ℕ → Matrix (Fin m) (Fin m) (Polynomial Qbar)
  | 0 => 1
  | j + 1 => iteratedPolyMatrixPoly k B j * B.map (fun p => p.comp (Polynomial.X ^ (k ^ j)))

/-- Symbolic rational iterated Mahler matrix `A_j(z) = b_j(z)⁻¹ • B_j(z)` over `RatFunc Qbar`. -/
noncomputable def iteratedRatMahlerMatrix {m : ℕ} (k : ℕ) (b : Polynomial Qbar)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (j : ℕ) :
    Matrix (Fin m) (Fin m) (RatFunc Qbar) :=
  (algebraMap (Polynomial Qbar) (RatFunc Qbar) (iteratedScalarPoly k b j))⁻¹ •
    (iteratedPolyMatrixPoly k B j).map (algebraMap (Polynomial Qbar) (RatFunc Qbar))

lemma eval_iteratedScalarPoly (k : ℕ) (b : Polynomial Qbar) (x : Qbar) (j : ℕ) :
    (iteratedScalarPoly k b j).eval x = iteratedScalar k b x j := by
  unfold iteratedScalarPoly iteratedScalar
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]

lemma map_eval_iteratedPolyMatrixPoly {m : ℕ} (k : ℕ)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (x : Qbar) :
    ∀ j : ℕ, (iteratedPolyMatrixPoly k B j).map (Polynomial.eval x) = iteratedPolyMatrix k B x j
  | 0 => by
    ext i l
    simp [iteratedPolyMatrixPoly, iteratedPolyMatrix, Matrix.one_apply]
    split_ifs <;> simp
  | j + 1 => by
    have ih := map_eval_iteratedPolyMatrixPoly k B x j
    change (iteratedPolyMatrixPoly k B j *
        B.map (fun p => p.comp (Polynomial.X ^ (k ^ j)))).map (Polynomial.evalRingHom x) = _
    rw [Matrix.map_mul]
    have hstep : (B.map (fun p => p.comp (Polynomial.X ^ (k ^ j)))).map (Polynomial.evalRingHom x) =
        B.map (Polynomial.eval (x ^ (k ^ j))) := by
      ext i l
      simp [Polynomial.eval_comp, Polynomial.eval_pow]
    rw [hstep]
    simpa [iteratedPolyMatrix] using congrArg (· * B.map (Polynomial.eval (x ^ (k ^ j)))) ih

lemma iteratedScalar_add (k : ℕ) (b : Polynomial Qbar) (α : Qbar) (n j : ℕ) :
    iteratedScalar k b α (n + j) = iteratedScalar k b α n * iteratedScalar k b (α ^ (k ^ n)) j := by
  unfold iteratedScalar
  rw [Finset.prod_range_add]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [pow_add, pow_mul]

lemma iteratedPolyMatrix_add {m : ℕ} (k : ℕ) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar))
    (α : Qbar) (n : ℕ) :
    ∀ j : ℕ, iteratedPolyMatrix k B α (n + j) =
      iteratedPolyMatrix k B α n * iteratedPolyMatrix k B (α ^ (k ^ n)) j
  | 0 => by simp [iteratedPolyMatrix]
  | j + 1 => by
    rw [← Nat.add_assoc, iteratedPolyMatrix, iteratedPolyMatrix_add k B α n j, iteratedPolyMatrix,
      Matrix.mul_assoc]
    congr 2
    ext i l
    simp [pow_add, pow_mul]

lemma iteratedMahlerMatrix_add {m : ℕ} (k : ℕ) (b : Polynomial Qbar)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar) (n j : ℕ) :
    iteratedMahlerMatrix k b B α (n + j) =
      iteratedMahlerMatrix k b B α n * iteratedMahlerMatrix k b B (α ^ (k ^ n)) j := by
  unfold iteratedMahlerMatrix
  rw [iteratedScalar_add, iteratedPolyMatrix_add, mul_inv, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_comm]

lemma poly_comp_X_pow_ne_zero_qbar {q : Polynomial Qbar} (hq : q ≠ 0) {r : ℕ} (hr : r ≠ 0) :
    q.comp (Polynomial.X ^ r) ≠ 0 := by
  intro h0
  have h1 : (q.comp (Polynomial.X ^ r)).coeff (r * q.natDegree) = 0 := by rw [h0]; simp
  have h2 : (q.comp (Polynomial.X ^ r)).coeff (r * q.natDegree) = q.leadingCoeff := by
    have hdeg : (q.comp (Polynomial.X ^ r)).natDegree = q.natDegree * r := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
    have hlead : (q.comp (Polynomial.X ^ r)).leadingCoeff = q.leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_pow]; exact hr),
        Polynomial.leadingCoeff_X_pow, one_pow, mul_one]
    rw [mul_comm r q.natDegree, ← hdeg]
    exact hlead
  rw [h2] at h1
  exact Polynomial.leadingCoeff_ne_zero.mpr hq h1

lemma iteratedScalarPoly_ne_zero {k : ℕ} (hk : 2 ≤ k) {b : Polynomial Qbar} (hb : b ≠ 0) (j : ℕ) :
    iteratedScalarPoly k b j ≠ 0 := by
  unfold iteratedScalarPoly
  refine Finset.prod_ne_zero_iff.mpr fun t _ => ?_
  exact poly_comp_X_pow_ne_zero_qbar hb (pow_ne_zero t (by omega))

/-- Cleared symbolic shift of a polynomial `P ∈ Qbar[Y, z]` under `(Y, z) ↦ (Y * A_j(z), z^{k^j})`,
cleared by `b_j(z) ^ P.totalDegree`. -/
noncomputable def shiftPoly {m : ℕ} (k : ℕ) (b : Polynomial Qbar)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (j : ℕ)
    (P : MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar) :
    MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar :=
  ∑ e ∈ P.support,
    MvPolynomial.C (P.coeff e) *
      (polyToMvZ (iteratedScalarPoly k b j)) ^ (P.totalDegree - ∑ ij : Fin m × Fin m, e (Sum.inl ij)) *
      (∏ ij : Fin m × Fin m,
        (∑ t : Fin m, MvPolynomial.X (Sum.inl (ij.1, t)) *
          polyToMvZ (iteratedPolyMatrixPoly k B j t ij.2)) ^ (e (Sum.inl ij))) *
      (MvPolynomial.X (Sum.inr ()) ^ (k ^ j)) ^ (e (Sum.inr ()))

private lemma sum_Y_deg_le_totalDegree {m : ℕ}
    {P : MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar}
    {e : ((Fin m × Fin m) ⊕ Unit) →₀ ℕ} (he : e ∈ P.support) :
    ∑ ij : Fin m × Fin m, e (Sum.inl ij) ≤ P.totalDegree := by
  have h1 : e.sum (fun _ n => n) ≤ P.totalDegree :=
    Finset.le_sup (f := fun s : ((Fin m × Fin m) ⊕ Unit) →₀ ℕ => s.sum fun _ n => n) he
  have h2 : e.sum (fun _ n => n) = ∑ w : (Fin m × Fin m) ⊕ Unit, e w := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rw [h2, Fintype.sum_sum_type] at h1
  exact le_trans (Nat.le_add_right _ _) h1

lemma evalAtOrbit_shiftPoly {k m : ℕ} (b : Polynomial Qbar)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar)
    (hreg : ∀ n : ℕ, b.eval (α ^ (k ^ n)) ≠ 0 ∧ B.det.eval (α ^ (k ^ n)) ≠ 0)
    (j n : ℕ) (P : MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar) :
    evalAtOrbit (k := k) b B α n (shiftPoly k b B j P) =
      (iteratedScalar k b (α ^ (k ^ n)) j) ^ P.totalDegree *
        evalAtOrbit (k := k) b B α (n + j) P := by
  set s : Qbar := iteratedScalar k b (α ^ (k ^ n)) j
  have hs_ne : s ≠ 0 := by
    unfold s iteratedScalar
    refine Finset.prod_ne_zero_iff.mpr fun t _ => ?_
    rw [← pow_mul, ← pow_add]
    exact (hreg (n + t)).1
  have hprod_entry : ∀ ij : Fin m × Fin m,
      ∑ t : Fin m, iteratedMahlerMatrix k b B α n ij.1 t *
          (iteratedPolyMatrixPoly k B j t ij.2).eval (α ^ (k ^ n)) =
        s * iteratedMahlerMatrix k b B α (n + j) ij.1 ij.2 := by
    intro ij
    have hmat : iteratedMahlerMatrix k b B α n *
        (iteratedPolyMatrixPoly k B j).map (Polynomial.eval (α ^ (k ^ n))) =
        s • iteratedMahlerMatrix k b B α (n + j) := by
      rw [map_eval_iteratedPolyMatrixPoly, iteratedMahlerMatrix_add]
      unfold iteratedMahlerMatrix
      rw [Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
    have hent := congrArg (fun M : Matrix (Fin m) (Fin m) Qbar => M ij.1 ij.2) hmat
    simpa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using hent
  unfold shiftPoly
  rw [map_sum]
  have hEv : evalAtOrbit (k := k) b B α (n + j) P =
      ∑ e ∈ P.support, P.coeff e *
        ((∏ ij : Fin m × Fin m, (iteratedMahlerMatrix k b B α (n + j) ij.1 ij.2) ^ (e (Sum.inl ij))) *
          (α ^ (k ^ (n + j))) ^ (e (Sum.inr ()))) := by
    unfold evalAtOrbit
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    rw [Fintype.prod_sum_type]
    simp
  rw [hEv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hle : ∑ ij : Fin m × Fin m, e (Sum.inl ij) ≤ P.totalDegree := sum_Y_deg_le_totalDegree he
  simp only [map_mul, map_pow, map_prod, map_sum, evalAtOrbit_polyToMvZ, eval_iteratedScalarPoly]
  have hX_inl : ∀ (a c : Fin m),
      evalAtOrbit (k := k) b B α n (MvPolynomial.X (Sum.inl (a, c))) =
        iteratedMahlerMatrix k b B α n a c := fun _ _ => by simp [evalAtOrbit]
  have hX_inr : evalAtOrbit (k := k) b B α n (MvPolynomial.X (Sum.inr ())) = α ^ (k ^ n) := by
    simp [evalAtOrbit]
  have hC : evalAtOrbit (k := k) b B α n (MvPolynomial.C (P.coeff e)) = P.coeff e := by
    simp [evalAtOrbit]
  simp only [hX_inl, hX_inr, hC]
  have hprod_s :
      ∏ ij : Fin m × Fin m,
          (∑ t : Fin m, iteratedMahlerMatrix k b B α n ij.1 t *
            (iteratedPolyMatrixPoly k B j t ij.2).eval (α ^ (k ^ n))) ^ (e (Sum.inl ij)) =
        s ^ (∑ ij : Fin m × Fin m, e (Sum.inl ij)) *
          ∏ ij : Fin m × Fin m,
            (iteratedMahlerMatrix k b B α (n + j) ij.1 ij.2) ^ (e (Sum.inl ij)) := by
    simp_rw [hprod_entry, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod_s]
  have hpow_z : (α ^ (k ^ n)) ^ (k ^ j) = α ^ (k ^ (n + j)) := by
    rw [← pow_mul, ← pow_add]
  rw [hpow_z]
  have hs_pow : s ^ (P.totalDegree - ∑ ij : Fin m × Fin m, e (Sum.inl ij)) *
      s ^ (∑ ij : Fin m × Fin m, e (Sum.inl ij)) = s ^ P.totalDegree := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  calc
    P.coeff e * s ^ (P.totalDegree - ∑ ij : Fin m × Fin m, e (Sum.inl ij)) *
        (s ^ (∑ ij : Fin m × Fin m, e (Sum.inl ij)) *
          ∏ ij : Fin m × Fin m,
            (iteratedMahlerMatrix k b B α (n + j) ij.1 ij.2) ^ (e (Sum.inl ij))) *
        (α ^ (k ^ (n + j))) ^ (e (Sum.inr ()))
        = (s ^ (P.totalDegree - ∑ ij : Fin m × Fin m, e (Sum.inl ij)) *
            s ^ (∑ ij : Fin m × Fin m, e (Sum.inl ij))) *
          (P.coeff e *
            ((∏ ij : Fin m × Fin m,
                (iteratedMahlerMatrix k b B α (n + j) ij.1 ij.2) ^ (e (Sum.inl ij))) *
              (α ^ (k ^ (n + j))) ^ (e (Sum.inr ())))) := by ring
    _ = s ^ P.totalDegree *
          (P.coeff e *
            ((∏ ij : Fin m × Fin m,
                (iteratedMahlerMatrix k b B α (n + j) ij.1 ij.2) ^ (e (Sum.inl ij))) *
              (α ^ (k ^ (n + j))) ^ (e (Sum.inr ())))) := by rw [hs_pow]

lemma shiftPoly_mem_polyRelationIdeal {k m : ℕ} (b : Polynomial Qbar)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar)
    (hreg : ∀ n : ℕ, b.eval (α ^ (k ^ n)) ≠ 0 ∧ B.det.eval (α ^ (k ^ n)) ≠ 0)
    (j : ℕ) {P : MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar}
    (hP : P ∈ polyRelationIdeal k b B α) :
    shiftPoly k b B j P ∈ polyRelationIdeal k b B α := by
  rcases hP with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  change evalAtOrbit (k := k) b B α n (shiftPoly k b B j P) = 0
  rw [evalAtOrbit_shiftPoly b B α hreg j n P]
  have hzero : evalAtOrbit (k := k) b B α (n + j) P = 0 := hN (n + j) (le_trans hn (Nat.le_add_right n j))
  rw [hzero, mul_zero]

/-- Evaluating `polyToRatMv (shiftPoly k b B j P)` at `ϕ : Matrix (Fin m) (Fin m) RatQbarAlgClos`
recovers `b_j(z) ^ P.totalDegree * P(ϕ * A_j(z), z^{k^j})`. -/
lemma aeval_polyToRatMv_shiftPoly {k m : ℕ} (hk : 2 ≤ k)
    (b : Polynomial Qbar) (hb : b ≠ 0)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar))
    (ϕ : Matrix (Fin m) (Fin m) RatQbarAlgClos) (j : ℕ)
    (P : MvPolynomial ((Fin m × Fin m) ⊕ Unit) Qbar) :
    MvPolynomial.aeval (fun ij : Fin m × Fin m => ϕ ij.1 ij.2)
        (polyToRatMv (shiftPoly k b B j P)) =
      (polyToRatQbarAlgClos (iteratedScalarPoly k b j)) ^ P.totalDegree *
        MvPolynomial.eval₂ qbarToRatQbarAlgClos
          (Sum.elim
            (fun ij : Fin m × Fin m =>
              (ϕ * (iteratedRatMahlerMatrix k b B j).map (algebraMap (RatFunc Qbar) RatQbarAlgClos)) ij.1 ij.2)
            (fun _ : Unit => (algebraMap (RatFunc Qbar) RatQbarAlgClos RatFunc.X) ^ (k ^ j)))
          P := by
  set s : RatQbarAlgClos := polyToRatQbarAlgClos (iteratedScalarPoly k b j)
  have hs_ne : s ≠ 0 := by
    intro h0
    exact iteratedScalarPoly_ne_zero hk hb j (polyToRatQbarAlgClos_injective (by simpa [s] using h0))
  have hprod_entry : ∀ ij : Fin m × Fin m,
      ∑ t : Fin m, ϕ ij.1 t * polyToRatQbarAlgClos (iteratedPolyMatrixPoly k B j t ij.2) =
        s * (ϕ * (iteratedRatMahlerMatrix k b B j).map (algebraMap (RatFunc Qbar) RatQbarAlgClos)) ij.1 ij.2 := by
    intro ij
    have hmat :
        ϕ * (iteratedPolyMatrixPoly k B j).map polyToRatQbarAlgClos =
          s • (ϕ * (iteratedRatMahlerMatrix k b B j).map (algebraMap (RatFunc Qbar) RatQbarAlgClos)) := by
      have hAj :
          (iteratedRatMahlerMatrix k b B j).map (algebraMap (RatFunc Qbar) RatQbarAlgClos) =
            s⁻¹ • (iteratedPolyMatrixPoly k B j).map polyToRatQbarAlgClos := by
        ext a c
        simp [iteratedRatMahlerMatrix, s, polyToRatQbarAlgClos]
      rw [hAj, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
    have hent := congrArg (fun M : Matrix (Fin m) (Fin m) RatQbarAlgClos => M ij.1 ij.2) hmat
    simpa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using hent
  unfold shiftPoly
  rw [map_sum, map_sum]
  have hEv :
      MvPolynomial.eval₂ qbarToRatQbarAlgClos
        (Sum.elim
          (fun ij : Fin m × Fin m =>
            (ϕ * (iteratedRatMahlerMatrix k b B j).map (algebraMap (RatFunc Qbar) RatQbarAlgClos)) ij.1 ij.2)
          (fun _ : Unit => (algebraMap (RatFunc Qbar) RatQbarAlgClos RatFunc.X) ^ (k ^ j)))
        P =
      ∑ e ∈ P.support, qbarToRatQbarAlgClos (P.coeff e) *
        ((∏ ij : Fin m × Fin m,
            ((ϕ * (iteratedRatMahlerMatrix k b B j).map (algebraMap (RatFunc Qbar) RatQbarAlgClos)) ij.1 ij.2) ^
              (e (Sum.inl ij))) *
          ((algebraMap (RatFunc Qbar) RatQbarAlgClos RatFunc.X) ^ (k ^ j)) ^ (e (Sum.inr ()))) := by
    rw [MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    rw [Fintype.prod_sum_type]
    simp
  rw [hEv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have hle : ∑ ij : Fin m × Fin m, e (Sum.inl ij) ≤ P.totalDegree := sum_Y_deg_le_totalDegree he
  simp only [map_mul, map_pow, map_prod, map_sum, polyToRatMv_C, polyToRatMv_X_inl,
    polyToRatMv_X_inr, polyToRatMv_polyToMvZ, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  change qbarToRatQbarAlgClos (P.coeff e) *
      s ^ (P.totalDegree - ∑ ij : Fin m × Fin m, e (Sum.inl ij)) *
      (∏ ij : Fin m × Fin m,
        (∑ t : Fin m, ϕ ij.1 t * polyToRatQbarAlgClos (iteratedPolyMatrixPoly k B j t ij.2)) ^
          (e (Sum.inl ij))) *
      ((algebraMap (RatFunc Qbar) RatQbarAlgClos RatFunc.X) ^ (k ^ j)) ^ (e (Sum.inr ())) = _
  have hprod_s :
      ∏ ij : Fin m × Fin m,
          (∑ t : Fin m, ϕ ij.1 t * polyToRatQbarAlgClos (iteratedPolyMatrixPoly k B j t ij.2)) ^
            (e (Sum.inl ij)) =
        s ^ (∑ ij : Fin m × Fin m, e (Sum.inl ij)) *
          ∏ ij : Fin m × Fin m,
            ((ϕ * (iteratedRatMahlerMatrix k b B j).map (algebraMap (RatFunc Qbar) RatQbarAlgClos)) ij.1 ij.2) ^
              (e (Sum.inl ij)) := by
    simp_rw [hprod_entry, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod_s]
  have hs_pow : s ^ (P.totalDegree - ∑ ij : Fin m × Fin m, e (Sum.inl ij)) *
      s ^ (∑ ij : Fin m × Fin m, e (Sum.inl ij)) = s ^ P.totalDegree := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  calc
    qbarToRatQbarAlgClos (P.coeff e) * s ^ (P.totalDegree - ∑ ij : Fin m × Fin m, e (Sum.inl ij)) *
        (s ^ (∑ ij : Fin m × Fin m, e (Sum.inl ij)) *
          ∏ ij : Fin m × Fin m,
            ((ϕ * (iteratedRatMahlerMatrix k b B j).map (algebraMap (RatFunc Qbar) RatQbarAlgClos)) ij.1 ij.2) ^
              (e (Sum.inl ij))) *
        ((algebraMap (RatFunc Qbar) RatQbarAlgClos RatFunc.X) ^ (k ^ j)) ^ (e (Sum.inr ()))
        = (s ^ (P.totalDegree - ∑ ij : Fin m × Fin m, e (Sum.inl ij)) *
            s ^ (∑ ij : Fin m × Fin m, e (Sum.inl ij))) *
          (qbarToRatQbarAlgClos (P.coeff e) *
            ((∏ ij : Fin m × Fin m,
                ((ϕ * (iteratedRatMahlerMatrix k b B j).map (algebraMap (RatFunc Qbar) RatQbarAlgClos)) ij.1 ij.2) ^
                  (e (Sum.inl ij))) *
              ((algebraMap (RatFunc Qbar) RatQbarAlgClos RatFunc.X) ^ (k ^ j)) ^ (e (Sum.inr ())))) := by ring
    _ = s ^ P.totalDegree *
          (qbarToRatQbarAlgClos (P.coeff e) *
            ((∏ ij : Fin m × Fin m,
                ((ϕ * (iteratedRatMahlerMatrix k b B j).map (algebraMap (RatFunc Qbar) RatQbarAlgClos)) ij.1 ij.2) ^
                  (e (Sum.inl ij))) *
              ((algebraMap (RatFunc Qbar) RatQbarAlgClos RatFunc.X) ^ (k ^ j)) ^ (e (Sum.inr ())))) := by
      rw [hs_pow]

/-- Clear denominators of a polynomial `f ∈ (RatFunc Qbar)[T]` to a polynomial over `Polynomial Qbar`. -/
private lemma exists_clear_denom_poly_ratFunc (f : Polynomial (RatFunc Qbar)) :
    ∃ (D : Polynomial Qbar) (f₀ : Polynomial (Polynomial Qbar)),
      D ≠ 0 ∧
      f₀.map (algebraMap (Polynomial Qbar) (RatFunc Qbar)) =
        Polynomial.C (algebraMap (Polynomial Qbar) (RatFunc Qbar) D) * f := by
  classical
  let D : Polynomial Qbar := ∏ i ∈ f.support, (f.coeff i).denom
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => RatFunc.denom_ne_zero (f.coeff i)
  let cPoly : ℕ → Polynomial Qbar := fun i =>
    (f.coeff i).num * ∏ j ∈ f.support.erase i, (f.coeff j).denom
  let f₀ : Polynomial (Polynomial Qbar) := ∑ i ∈ f.support, Polynomial.monomial i (cPoly i)
  refine ⟨D, f₀, hD, ?_⟩
  ext n
  rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
  have hf₀_coeff : f₀.coeff n = if n ∈ f.support then cPoly n else 0 := by
    unfold f₀
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hn : n ∈ f.support
    · rw [ite_eq_left hn, Finset.sum_eq_single n]
      · simp
      · intro i _ hin; simp [hin]
      · intro hnot; exact absurd hn hnot
    · rw [ite_eq_right hn, Finset.sum_eq_zero]
      intro i hi
      have hin : i ≠ n := fun h => hn (h ▸ hi)
      simp [hin]
  rw [hf₀_coeff]
  by_cases hn : n ∈ f.support
  · rw [ite_eq_left hn]
    have hdenom_ne : algebraMap (Polynomial Qbar) (RatFunc Qbar) (f.coeff n).denom ≠ 0 := by
      intro h0
      exact RatFunc.denom_ne_zero (f.coeff n)
        (IsFractionRing.injective (Polynomial Qbar) (RatFunc Qbar) (by simpa using h0))
    have hD_split : D = (f.coeff n).denom * ∏ j ∈ f.support.erase n, (f.coeff j).denom :=
      (Finset.mul_prod_erase f.support (fun j => (f.coeff j).denom) hn).symm
    rw [← RatFunc.num_div_denom (f.coeff n), hD_split]
    simp only [cPoly, map_mul]
    field_simp [hdenom_ne]
  · rw [ite_eq_right hn, map_zero, Polynomial.notMem_support_iff.mp hn, mul_zero]

/-- Given a monic polynomial `P ∈ Qbar[z][T]` of degree `≥ 1` that is separable over
`RatFunc Qbar`, produces a nonzero denominator `Δ_P ∈ Qbar[z]` such that every specialization
`P_ξ` with `Δ_P(ξ) ≠ 0` is separable and possesses a simple root `η₀ ∈ Qbar`. -/
private lemma exists_separable_spec_denom (P : Polynomial (Polynomial Qbar))
    (hP_monic : P.Monic) (hd_pos : 1 ≤ P.natDegree)
    (hP_sep : (P.map (algebraMap (Polynomial Qbar) (RatFunc Qbar))).Separable) :
    ∃ Δ_P : Polynomial Qbar, Δ_P ≠ 0 ∧
      ∀ ξ : Qbar, Δ_P.eval ξ ≠ 0 →
        IsCoprime (P.map (Polynomial.evalRingHom ξ))
          (P.map (Polynomial.evalRingHom ξ)).derivative ∧
        ∃ η₀ : Qbar,
          (P.map (Polynomial.evalRingHom ξ)).eval η₀ = 0 ∧
          (P.map (Polynomial.evalRingHom ξ)).derivative.eval η₀ ≠ 0 := by
  have hcop_rat : IsCoprime (P.map (algebraMap (Polynomial Qbar) (RatFunc Qbar)))
      (P.map (algebraMap (Polynomial Qbar) (RatFunc Qbar))).derivative :=
    (Polynomial.separable_def _).mp hP_sep
  rcases hcop_rat with ⟨U_rat, V_rat, hUV_rat⟩
  obtain ⟨D_U, U₀, hDU_ne, hU₀_map⟩ := exists_clear_denom_poly_ratFunc U_rat
  obtain ⟨D_V, V₀, hDV_ne, hV₀_map⟩ := exists_clear_denom_poly_ratFunc V_rat
  let Δ_P : Polynomial Qbar := D_U * D_V
  have hΔ_ne : Δ_P ≠ 0 := mul_ne_zero hDU_ne hDV_ne
  let f : Polynomial Qbar →+* RatFunc Qbar := algebraMap (Polynomial Qbar) (RatFunc Qbar)
  have hbezout_poly :
      (Polynomial.C D_V * U₀) * P + (Polynomial.C D_U * V₀) * P.derivative = Polynomial.C Δ_P := by
    apply Polynomial.map_injective f (IsFractionRing.injective (Polynomial Qbar) (RatFunc Qbar))
    have h1 : ((Polynomial.C D_V * U₀) * P).map f =
        Polynomial.C (f D_V * f D_U) * (U_rat * P.map f) := by
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hU₀_map, Polynomial.C_mul]
      ring
    have h2 : ((Polynomial.C D_U * V₀) * P.derivative).map f =
        Polynomial.C (f D_V * f D_U) * (V_rat * (P.map f).derivative) := by
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hV₀_map,
        ← Polynomial.derivative_map, Polynomial.C_mul]
      ring
    rw [Polynomial.map_add, h1, h2, ← mul_add, hUV_rat, mul_one, Polynomial.map_C]
    simp only [Δ_P, map_mul, mul_comm]
  refine ⟨Δ_P, hΔ_ne, fun ξ hξ => ?_⟩
  have hmap := congrArg (Polynomial.map (Polynomial.evalRingHom ξ)) hbezout_poly
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] at hmap
  rw [← Polynomial.derivative_map] at hmap
  have hcop_ξ : IsCoprime (P.map (Polynomial.evalRingHom ξ))
      (P.map (Polynomial.evalRingHom ξ)).derivative := by
    refine ⟨Polynomial.C (Δ_P.eval ξ)⁻¹ *
        (Polynomial.C ((Polynomial.evalRingHom ξ) D_V) * U₀.map (Polynomial.evalRingHom ξ)),
      Polynomial.C (Δ_P.eval ξ)⁻¹ *
        (Polynomial.C ((Polynomial.evalRingHom ξ) D_U) * V₀.map (Polynomial.evalRingHom ξ)), ?_⟩
    have hrew :
        Polynomial.C (Δ_P.eval ξ)⁻¹ *
            (Polynomial.C ((Polynomial.evalRingHom ξ) D_V) * U₀.map (Polynomial.evalRingHom ξ)) *
            P.map (Polynomial.evalRingHom ξ) +
          Polynomial.C (Δ_P.eval ξ)⁻¹ *
            (Polynomial.C ((Polynomial.evalRingHom ξ) D_U) * V₀.map (Polynomial.evalRingHom ξ)) *
            (P.map (Polynomial.evalRingHom ξ)).derivative =
          Polynomial.C (Δ_P.eval ξ)⁻¹ *
            (Polynomial.C ((Polynomial.evalRingHom ξ) D_V) * U₀.map (Polynomial.evalRingHom ξ) *
                P.map (Polynomial.evalRingHom ξ) +
              Polynomial.C ((Polynomial.evalRingHom ξ) D_U) * V₀.map (Polynomial.evalRingHom ξ) *
                (P.map (Polynomial.evalRingHom ξ)).derivative) := by ring
    rw [hrew, hmap, Polynomial.coe_evalRingHom, ← Polynomial.C_mul,
      inv_mul_cancel₀ hξ, Polynomial.C_1]
  have hPξ_monic : (P.map (Polynomial.evalRingHom ξ)).Monic := hP_monic.map _
  have hPξ_deg : (P.map (Polynomial.evalRingHom ξ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hPξ_monic.ne_zero, hP_monic.natDegree_map]
    intro h0
    have hd0 : P.natDegree = 0 := WithBot.coe_eq_coe.mp h0
    omega
  obtain ⟨η₀, hη₀_root⟩ := IsAlgClosed.exists_root (P.map (Polynomial.evalRingHom ξ)) hPξ_deg
  have hη₀_deriv : (P.map (Polynomial.evalRingHom ξ)).derivative.eval η₀ ≠ 0 := by
    intro hderiv0
    rcases hcop_ξ with ⟨u, v, huv⟩
    have h1 := congrArg (Polynomial.eval η₀) huv
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      hη₀_root.eq_zero, hderiv0, mul_zero, add_zero] at h1
    exact zero_ne_one h1
  exact ⟨hcop_ξ, η₀, hη₀_root, hη₀_deriv⟩

/-- Denominator clearing identity for `RatFunc Qbar`: `denom(r) * r = num(r)`. -/
private lemma ratFunc_denom_mul_eq_num (r : RatFunc Qbar) :
    algebraMap (Polynomial Qbar) (RatFunc Qbar) r.denom * r =
      algebraMap (Polynomial Qbar) (RatFunc Qbar) r.num := by
  have hdenom_ne : algebraMap (Polynomial Qbar) (RatFunc Qbar) r.denom ≠ 0 := by
    intro h0
    exact RatFunc.denom_ne_zero r
      (IsFractionRing.injective (Polynomial Qbar) (RatFunc Qbar) (h0.trans (map_zero _).symm))
  have h := congrArg (· * algebraMap (Polynomial Qbar) (RatFunc Qbar) r.denom)
    (RatFunc.num_div_denom r)
  rw [div_mul_cancel₀ _ hdenom_ne, mul_comm] at h
  exact h.symm

/-- Clear a finite family of `RatFunc Qbar`-linear combinations of powers `1, φ, ..., φ^{d-1}`
to a single nonzero polynomial denominator `q ∈ Qbar[z]`. -/
private lemma clear_denom_ratFunc_family {ι : Type*} [Fintype ι] {d : ℕ}
    (φ : RatQbarAlgClos) (a : ι → Fin d → RatFunc Qbar) :
    ∃ (q : Polynomial Qbar) (c : ι → Fin d → Polynomial Qbar),
      q ≠ 0 ∧ ∀ idx : ι,
        polyToRatQbarAlgClos q *
            (∑ r : Fin d, algebraMap (RatFunc Qbar) RatQbarAlgClos (a idx r) * φ ^ r.1) =
          ∑ r : Fin d, polyToRatQbarAlgClos (c idx r) * φ ^ r.1 := by
  classical
  let rowDenom : ι → Polynomial Qbar := fun idx => ∏ r : Fin d, (a idx r).denom
  let q : Polynomial Qbar := ∏ idx : ι, rowDenom idx
  have hq_ne : q ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ =>
      Finset.prod_ne_zero_iff.mpr fun _ _ => RatFunc.denom_ne_zero _
  let k : ι → Fin d → Polynomial Qbar := fun idx r =>
    (∏ r' ∈ Finset.univ.erase r, (a idx r').denom) *
      (∏ idx' ∈ Finset.univ.erase idx, rowDenom idx')
  have hk : ∀ (idx : ι) (r : Fin d), q = (a idx r).denom * k idx r := fun idx r => by
    have h1 : q = rowDenom idx * ∏ idx' ∈ Finset.univ.erase idx, rowDenom idx' :=
      (Finset.mul_prod_erase Finset.univ rowDenom (Finset.mem_univ idx)).symm
    have h2 : rowDenom idx = (a idx r).denom * ∏ r' ∈ Finset.univ.erase r, (a idx r').denom :=
      (Finset.mul_prod_erase Finset.univ (fun r' => (a idx r').denom) (Finset.mem_univ r)).symm
    rw [h1, h2, mul_assoc]
  let c : ι → Fin d → Polynomial Qbar := fun idx r => (a idx r).num * k idx r
  refine ⟨q, c, hq_ne, fun idx => ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_assoc]
  congr 1
  have hrat : algebraMap (Polynomial Qbar) (RatFunc Qbar) q * a idx r =
      algebraMap (Polynomial Qbar) (RatFunc Qbar) (c idx r) := by
    dsimp only [c]
    rw [hk idx r, map_mul, mul_comm (algebraMap (Polynomial Qbar) (RatFunc Qbar) (a idx r).denom),
      mul_assoc, ratFunc_denom_mul_eq_num (a idx r), mul_comm, ← map_mul]
  have hΩ := congrArg (algebraMap (RatFunc Qbar) RatQbarAlgClos) hrat
  rw [map_mul] at hΩ
  exact hΩ

/-- **Lemma 2.6 (Nullstellensatz Relation Matrix and Scaled Integral Primitive Element)**:
Produces an invertible matrix `ϕ` over `Ω = AlgebraicClosure (RatFunc Qbar)` solving the
relation ideal with full shift invariance, together with an integral primitive element `φ`,
monic irreducible polynomial `P(z, T) ∈ Qbar[z][T]`, separability denominator `Δ_P`,
representation denominators `q_ϕ, q_det`, and a regular base index `n₀`. -/
theorem exists_relation_matrix_and_primitive {p k m : ℕ} [Fact p.Prime] (hk : 2 ≤ k) (hm : 1 ≤ m)
    (ι_p : Qbar →+* ℂ_[p])
    (b : Polynomial Qbar) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar)
    (hα0 : 0 < ‖ι_p α‖) (hα1 : ‖ι_p α‖ < 1)
    (hreg : ∀ n : ℕ, b.eval (α ^ (k ^ n)) ≠ 0 ∧ B.det.eval (α ^ (k ^ n)) ≠ 0) :
    ∃ (ϕ : Matrix (Fin m) (Fin m) RatQbarAlgClos)
      (φ : RatQbarAlgClos)
      (d : ℕ)
      (P : Polynomial (Polynomial Qbar))
      (Δ_P q_ϕ q_det : Polynomial Qbar)
      (c_ϕ : Fin m → Fin m → Fin d → Polynomial Qbar)
      (c_det : Fin d → Polynomial Qbar)
      (n₀ : ℕ),
      ϕ.det ≠ 0 ∧
      (∀ P_rel ∈ polyRelationIdeal k b B α, ∀ j : ℕ,
        MvPolynomial.eval₂ qbarToRatQbarAlgClos
          (Sum.elim
            (fun ij : Fin m × Fin m =>
              (ϕ * (iteratedRatMahlerMatrix k b B j).map (algebraMap (RatFunc Qbar) RatQbarAlgClos)) ij.1 ij.2)
            (fun _ : Unit => (algebraMap (RatFunc Qbar) RatQbarAlgClos RatFunc.X) ^ (k ^ j)))
          P_rel = 0) ∧
      IntermediateField.adjoin (RatFunc Qbar) ({φ} : Set RatQbarAlgClos) =
        IntermediateField.adjoin (RatFunc Qbar)
          (Set.range fun ij : Fin m × Fin m => ϕ ij.1 ij.2) ∧
      P.Monic ∧
      Irreducible P ∧
      P.natDegree = d ∧
      1 ≤ d ∧
      (P.map (algebraMap (Polynomial Qbar) (RatFunc Qbar))).Separable ∧
      (P.map polyToRatQbarAlgClos).eval φ = 0 ∧
      Δ_P ≠ 0 ∧
      q_ϕ ≠ 0 ∧
      q_det ≠ 0 ∧
      (∀ ξ : Qbar, Δ_P.eval ξ ≠ 0 →
        IsCoprime (P.map (Polynomial.evalRingHom ξ))
          (P.map (Polynomial.evalRingHom ξ)).derivative ∧
        ∃ η₀ : Qbar,
          (P.map (Polynomial.evalRingHom ξ)).eval η₀ = 0 ∧
          (P.map (Polynomial.evalRingHom ξ)).derivative.eval η₀ ≠ 0) ∧
      (∀ i j : Fin m,
        polyToRatQbarAlgClos q_ϕ * ϕ i j =
          ∑ r : Fin d, polyToRatQbarAlgClos (c_ϕ i j r) * φ ^ r.1) ∧
      (polyToRatQbarAlgClos q_det * (ϕ.det)⁻¹ =
        ∑ r : Fin d, polyToRatQbarAlgClos (c_det r) * φ ^ r.1) ∧
      (Δ_P.eval (α ^ (k ^ n₀)) ≠ 0 ∧
        q_ϕ.eval (α ^ (k ^ n₀)) ≠ 0 ∧
        q_det.eval (α ^ (k ^ n₀)) ≠ 0) := by
  classical
  have _ := hm
  have hb_ne : b ≠ 0 := by
    intro h0
    have := (hreg 0).1
    rw [h0, Polynomial.eval_zero] at this
    exact this rfl
  -- Step 1: Apply Hilbert's Nullstellensatz over Ω = AlgebraicClosure (RatFunc Qbar)
  obtain ⟨hrad_rat, _, hdet_not_mem⟩ := ratRelationIdeal_radical hk ι_p b B α hα0 hα1 hreg
  have hnull := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical
    (K := RatQbarAlgClos) (ratRelationIdeal k b B α)
  rw [hrad_rat] at hnull
  have hnot_van : mvDetY_rat (m := m) ∉
      MvPolynomial.vanishingIdeal (RatFunc Qbar)
        (MvPolynomial.zeroLocus RatQbarAlgClos (ratRelationIdeal k b B α)) := by
    rwa [hnull]
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hnot_van
  push Not at hnot_van
  rcases hnot_van with ⟨x, hx_locus, hx_det⟩
  let ϕ : Matrix (Fin m) (Fin m) RatQbarAlgClos := Matrix.of fun i j => x (i, j)
  have hϕ_det : ϕ.det ≠ 0 := by
    have hdet_eq : MvPolynomial.aeval x (mvDetY_rat (m := m)) = ϕ.det := by
      unfold mvDetY_rat
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp [ϕ]
    rwa [← hdet_eq]
  -- Step 2: Shift invariance of ϕ on polyRelationIdeal
  have hshift : ∀ P_rel ∈ polyRelationIdeal k b B α, ∀ j : ℕ,
      MvPolynomial.eval₂ qbarToRatQbarAlgClos
        (Sum.elim
          (fun ij : Fin m × Fin m =>
            (ϕ * (iteratedRatMahlerMatrix k b B j).map (algebraMap (RatFunc Qbar) RatQbarAlgClos)) ij.1 ij.2)
          (fun _ : Unit => (algebraMap (RatFunc Qbar) RatQbarAlgClos RatFunc.X) ^ (k ^ j)))
        P_rel = 0 := by
    intro P_rel hP_rel j
    have hsh_mem : shiftPoly k b B j P_rel ∈ polyRelationIdeal k b B α :=
      shiftPoly_mem_polyRelationIdeal b B α hreg j hP_rel
    have hsh_rat : polyToRatMv (shiftPoly k b B j P_rel) ∈ ratRelationIdeal k b B α :=
      Ideal.mem_map_of_mem polyToRatMv hsh_mem
    have hzero : MvPolynomial.aeval (fun ij : Fin m × Fin m => ϕ ij.1 ij.2)
        (polyToRatMv (shiftPoly k b B j P_rel)) = 0 :=
      hx_locus _ hsh_rat
    rw [aeval_polyToRatMv_shiftPoly hk b hb_ne B ϕ j P_rel] at hzero
    have hs_ne : polyToRatQbarAlgClos (iteratedScalarPoly k b j) ≠ 0 := by
      intro h0
      exact iteratedScalarPoly_ne_zero hk hb_ne j
        (polyToRatQbarAlgClos_injective (by simpa using h0))
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hs_ne)
  -- Step 3: Primitive element for K_field = RatFunc Qbar(ϕ_{ij}) inside Ω
  let K_field : IntermediateField (RatFunc Qbar) RatQbarAlgClos :=
    IntermediateField.adjoin (RatFunc Qbar) (Set.range fun ij : Fin m × Fin m => ϕ ij.1 ij.2)
  have hK_fin : FiniteDimensional (RatFunc Qbar) K_field := by
    have hEq : K_field = ⨆ ij : Fin m × Fin m,
        IntermediateField.adjoin (RatFunc Qbar) ({ϕ ij.1 ij.2} : Set RatQbarAlgClos) := by
      dsimp only [K_field]
      rw [← IntermediateField.adjoin_iUnion]
      congr 1
      ext y
      simp
    have hfin_each : ∀ ij : Fin m × Fin m,
        FiniteDimensional (RatFunc Qbar)
          (IntermediateField.adjoin (RatFunc Qbar) ({ϕ ij.1 ij.2} : Set RatQbarAlgClos)) :=
      fun ij => IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    rw [hEq]
    exact IntermediateField.finiteDimensional_iSup_of_finite
  have hCharZeroRat : CharZero (RatFunc Qbar) :=
    (RingHom.charZero_iff (algebraMap Qbar (RatFunc Qbar)).injective).mp inferInstance
  have hK_sep : Algebra.IsSeparable (RatFunc Qbar) K_field :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨γ, hγ_gen⟩ := Field.exists_primitive_element (RatFunc Qbar) K_field
  -- Step 4: Scale γ to an element φ integral over Polynomial Qbar
  have hpoly_alg : polyToRatQbarAlgClos = algebraMap (Polynomial Qbar) RatQbarAlgClos :=
    (IsScalarTower.algebraMap_eq (Polynomial Qbar) (RatFunc Qbar) RatQbarAlgClos).symm
  have hγ_int_rat : IsIntegral (RatFunc Qbar) γ.1 := Algebra.IsIntegral.isIntegral γ.1
  obtain ⟨⟨s, hs_nzd⟩, hφ_int⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (R := Polynomial Qbar)
      (Rₘ := RatFunc Qbar) (nonZeroDivisors (Polynomial Qbar)) γ.1 hγ_int_rat
  have hs_ne : s ≠ 0 := nonZeroDivisors.ne_zero hs_nzd
  let φ : RatQbarAlgClos := polyToRatQbarAlgClos s * γ.1
  have hφ_int' : IsIntegral (Polynomial Qbar) φ := by
    simpa [φ, Submonoid.smul_def, Algebra.smul_def, hpoly_alg] using hφ_int
  have hs_rat_ne : algebraMap (Polynomial Qbar) (RatFunc Qbar) s ≠ 0 := by
    intro h0
    exact hs_ne (IsFractionRing.injective (Polynomial Qbar) (RatFunc Qbar) (by simpa using h0))
  -- Show RatFunc Qbar(φ) = K_field
  have hγ_adjoin_eq :
      IntermediateField.adjoin (RatFunc Qbar) ({γ.1} : Set RatQbarAlgClos) = K_field := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr γ.2)) ?_
    intro y hy
    have hmem : (⟨y, hy⟩ : K_field) ∈ IntermediateField.adjoin (RatFunc Qbar) ({γ} : Set K_field) := by
      rw [hγ_gen]; trivial
    have hle : IntermediateField.adjoin (RatFunc Qbar) ({γ} : Set K_field) ≤
        (IntermediateField.adjoin (RatFunc Qbar) ({γ.1} : Set RatQbarAlgClos)).comap K_field.val :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (IntermediateField.subset_adjoin (RatFunc Qbar) _ (Set.mem_singleton γ.1)))
    exact hle hmem
  have hφ_adjoin_eq :
      IntermediateField.adjoin (RatFunc Qbar) ({φ} : Set RatQbarAlgClos) = K_field := by
    have hmul : φ = γ.1 * algebraMap (RatFunc Qbar) RatQbarAlgClos
        (algebraMap (Polynomial Qbar) (RatFunc Qbar) s) := by
      simp [φ, polyToRatQbarAlgClos, mul_comm]
    rw [hmul, IntermediateField.adjoin_simple_mul_algebraMap γ.1 _ hs_rat_ne, hγ_adjoin_eq]
  -- Step 5: Minimal polynomial P ∈ Qbar[z][T] of φ over Polynomial Qbar
  let P : Polynomial (Polynomial Qbar) := minpoly (Polynomial Qbar) φ
  have hP_monic : P.Monic := minpoly.monic hφ_int'
  have hP_map_minpoly :
      P.map (algebraMap (Polynomial Qbar) (RatFunc Qbar)) = minpoly (RatFunc Qbar) φ :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' (R := Polynomial Qbar)
      (K := RatFunc Qbar) hφ_int').symm
  have hP_irred_rat : Irreducible (P.map (algebraMap (Polynomial Qbar) (RatFunc Qbar))) := by
    rw [hP_map_minpoly]
    exact minpoly.irreducible (Algebra.IsIntegral.isIntegral φ)
  have hP_irred : Irreducible P :=
    (hP_monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc Qbar)).mpr hP_irred_rat
  let d : ℕ := P.natDegree
  have hd_pos : 1 ≤ d := minpoly.natDegree_pos hφ_int'
  have hP_sep : (P.map (algebraMap (Polynomial Qbar) (RatFunc Qbar))).Separable :=
    hP_irred_rat.separable
  have hP_eval_φ : (P.map polyToRatQbarAlgClos).eval φ = 0 := by
    have h : Polynomial.aeval φ P = 0 := minpoly.aeval (Polynomial Qbar) φ
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, ← hpoly_alg] at h
    exact h
  -- Step 6: Bézout separability denominator Δ_P
  obtain ⟨Δ_P, hΔ_ne, hspec_sep⟩ := exists_separable_spec_denom P hP_monic hd_pos hP_sep
  -- Step 7: Express ϕ i j and (ϕ.det)⁻¹ in the power basis 1, φ, ..., φ^{d-1}
  have hφ_int_rat : IsIntegral (RatFunc Qbar) φ := Algebra.IsIntegral.isIntegral φ
  let pb := IntermediateField.adjoin.powerBasis hφ_int_rat
  have hpb_dim : pb.dim = d := by
    rw [IntermediateField.adjoin.powerBasis_dim, ← hP_map_minpoly, hP_monic.natDegree_map]
  have hpb_gen : (pb.gen : RatQbarAlgClos) = φ := by
    rw [IntermediateField.adjoin.powerBasis_gen]
    rfl
  have hexpress : ∀ y : RatQbarAlgClos, y ∈ K_field →
      ∃ a : Fin d → RatFunc Qbar,
        y = ∑ r : Fin d, algebraMap (RatFunc Qbar) RatQbarAlgClos (a r) * φ ^ r.1 := by
    intro y hy
    have hy' : y ∈ IntermediateField.adjoin (RatFunc Qbar) ({φ} : Set RatQbarAlgClos) := by
      rwa [hφ_adjoin_eq]
    let y_elem : IntermediateField.adjoin (RatFunc Qbar) ({φ} : Set RatQbarAlgClos) := ⟨y, hy'⟩
    let a : Fin d → RatFunc Qbar := fun r => pb.basis.repr y_elem ⟨r.1, by omega⟩
    refine ⟨a, ?_⟩
    have hsum := pb.basis.sum_repr y_elem
    have hval : ∑ i : Fin pb.dim,
        algebraMap (RatFunc Qbar) RatQbarAlgClos (pb.basis.repr y_elem i) *
          (pb.basis i : RatQbarAlgClos) = y := by
      have h1 := congrArg Subtype.val hsum
      simpa [Algebra.smul_def, y_elem] using h1
    rw [← hval]
    refine Finset.sum_nbij'
      (fun i : Fin pb.dim => (⟨i.1, by omega⟩ : Fin d))
      (fun r : Fin d => (⟨r.1, by omega⟩ : Fin pb.dim))
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => rfl) (fun _ _ => rfl) ?_
    intro i _
    simp [a, pb.basis_eq_pow, hpb_gen]
  have hϕ_mem : ∀ i j : Fin m, ϕ i j ∈ K_field := fun i j =>
    IntermediateField.subset_adjoin (RatFunc Qbar) _ ⟨(i, j), rfl⟩
  have hdet_mem : ϕ.det ∈ K_field := by
    rw [Matrix.det_apply]
    refine K_field.sum_mem fun σ _ => ?_
    have hprod_mem : (∏ i : Fin m, ϕ (σ i) i) ∈ K_field :=
      K_field.prod_mem fun i _ => hϕ_mem (σ i) i
    simpa [Units.smul_def, zsmul_eq_mul] using
      K_field.mul_mem (K_field.intCast_mem (Equiv.Perm.sign σ : ℤ)) hprod_mem
  have hdet_inv_mem : (ϕ.det)⁻¹ ∈ K_field := K_field.inv_mem hdet_mem
  choose a_ϕ ha_ϕ using fun i j => hexpress (ϕ i j) (hϕ_mem i j)
  obtain ⟨a_det, ha_det⟩ := hexpress (ϕ.det)⁻¹ hdet_inv_mem
  obtain ⟨q_ϕ, c_ϕ_prod, hq_ϕ_ne, hc_ϕ_prod⟩ :=
    clear_denom_ratFunc_family φ (fun ij : Fin m × Fin m => a_ϕ ij.1 ij.2)
  let c_ϕ : Fin m → Fin m → Fin d → Polynomial Qbar := fun i j r => c_ϕ_prod (i, j) r
  have hc_ϕ_eq : ∀ i j : Fin m,
      polyToRatQbarAlgClos q_ϕ * ϕ i j =
        ∑ r : Fin d, polyToRatQbarAlgClos (c_ϕ i j r) * φ ^ r.1 := fun i j => by
    rw [ha_ϕ i j]
    exact hc_ϕ_prod (i, j)
  obtain ⟨q_det, c_det_unit, hq_det_ne, hc_det_unit⟩ :=
    clear_denom_ratFunc_family φ (fun _ : Unit => a_det)
  let c_det : Fin d → Polynomial Qbar := fun r => c_det_unit () r
  have hc_det_eq : polyToRatQbarAlgClos q_det * (ϕ.det)⁻¹ =
      ∑ r : Fin d, polyToRatQbarAlgClos (c_det r) * φ ^ r.1 := by
    rw [ha_det]
    exact hc_det_unit ()
  -- Step 8: Regular index n₀ avoiding roots of Δ_P * q_ϕ * q_det
  have hprod_ne : Δ_P * q_ϕ * q_det ≠ 0 := mul_ne_zero (mul_ne_zero hΔ_ne hq_ϕ_ne) hq_det_ne
  obtain ⟨n₀, hn₀⟩ := exists_orbit_eval_ne_zero hk ι_p hα0 hα1 hprod_ne
  have hgood := hn₀ n₀ le_rfl
  simp only [Polynomial.eval_mul, mul_ne_zero_iff] at hgood
  exact ⟨ϕ, φ, d, P, Δ_P, q_ϕ, q_det, c_ϕ, c_det, n₀,
    hϕ_det, hshift, hφ_adjoin_eq, hP_monic, hP_irred, rfl, hd_pos, hP_sep, hP_eval_φ,
    hΔ_ne, hq_ϕ_ne, hq_det_ne, hspec_sep, hc_ϕ_eq, hc_det_eq, hgood.1.1, hgood.1.2, hgood.2⟩

end RelationIdealAndNullstellensatz

/-! ## Part 2: Lemma 2.8 (`K₀`-Structure of `ℐ(δ₁, δ₂)`) -/

section BaseChangeDim

/-- The finite exponent box `{d : (σ ⊕ Unit) →₀ ℕ | ∀ s, d (inl s) ≤ δ₁ ∧ d (inr ()) ≤ δ₂}`. -/
noncomputable def boundedDegBox (σ : Type*) [Fintype σ] (δ₁ δ₂ : ℕ) :
    Finset ((σ ⊕ Unit) →₀ ℕ) := by
  classical
  exact (Fintype.piFinset fun v : σ ⊕ Unit =>
    match v with
    | Sum.inl _ => Finset.range (δ₁ + 1)
    | Sum.inr () => Finset.range (δ₂ + 1)).image Finsupp.equivFunOnFinite.symm

lemma mem_boundedDegBox_iff {σ : Type*} [Fintype σ] {δ₁ δ₂ : ℕ} {d : (σ ⊕ Unit) →₀ ℕ} :
    d ∈ boundedDegBox σ δ₁ δ₂ ↔
      (∀ s : σ, d (Sum.inl s) ≤ δ₁) ∧ d (Sum.inr ()) ≤ δ₂ := by
  classical
  unfold boundedDegBox
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [Fintype.mem_piFinset] at hf
    refine ⟨fun s => ?_, ?_⟩
    · have hs := hf (Sum.inl s)
      rw [Finset.mem_range] at hs
      exact Nat.lt_succ_iff.mp hs
    · have hz := hf (Sum.inr ())
      rw [Finset.mem_range] at hz
      exact Nat.lt_succ_iff.mp hz
  · rintro ⟨h1, h2⟩
    refine ⟨⇑d, ?_, by simp⟩
    rw [Fintype.mem_piFinset]
    intro v
    cases v with
    | inl s => exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h1 s))
    | inr u => rcases u with ⟨⟩; exact Finset.mem_range.mpr (Nat.lt_succ_of_le h2)

lemma finrank_boundedDegSubspace (F : Type*) [Field F] (σ : Type*) [Fintype σ] (δ₁ δ₂ : ℕ) :
    Module.finrank F (boundedDegSubspace F σ δ₁ δ₂) = (boundedDegBox σ δ₁ δ₂).card := by
  classical
  have hmem : ∀ d : boundedDegBox σ δ₁ δ₂,
      MvPolynomial.monomial d.1 (1 : F) ∈ boundedDegSubspace F σ δ₁ δ₂ := by
    intro d
    obtain ⟨h1, h2⟩ := mem_boundedDegBox_iff.mp d.2
    refine ⟨fun s => ?_, ?_⟩
    · rw [MvPolynomial.degreeOf_le_iff]
      intro e he
      have hed : e = d.1 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
      rw [hed]; exact h1 s
    · rw [MvPolynomial.degreeOf_le_iff]
      intro e he
      have hed : e = d.1 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
      rw [hed]; exact h2
  let v : boundedDegBox σ δ₁ δ₂ → boundedDegSubspace F σ δ₁ δ₂ :=
    fun d => ⟨MvPolynomial.monomial d.1 (1 : F), hmem d⟩
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc d
    have hpoly : ∑ e : boundedDegBox σ δ₁ δ₂, c e • MvPolynomial.monomial e.1 (1 : F) = 0 := by
      have := congrArg Subtype.val hc
      simpa [v] using this
    have hcoeff : (∑ e : boundedDegBox σ δ₁ δ₂, c e • MvPolynomial.monomial e.1 (1 : F)).coeff d.1 = 0 := by
      rw [hpoly]
      simp
    rw [MvPolynomial.coeff_sum] at hcoeff
    have hsingle :
        (∑ e : boundedDegBox σ δ₁ δ₂, (c e • MvPolynomial.monomial e.1 (1 : F)).coeff d.1) =
          c d := by
      rw [Finset.sum_eq_single d]
      · simp [MvPolynomial.coeff_monomial]
      · intro e _ hed
        have hne : e.1 ≠ d.1 := fun h => hed (Subtype.ext h)
        simp [MvPolynomial.smul_monomial, MvPolynomial.coeff_monomial, hne]
      · intro hnot
        exact absurd (Finset.mem_univ d) hnot
    exact hsingle.symm.trans hcoeff
  have hspan : ⊤ ≤ Submodule.span F (Set.range v) := by
    intro P _
    have hsum : P = ∑ d : boundedDegBox σ δ₁ δ₂, P.1.coeff d.1 • v d := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      conv_lhs => rw [P.1.as_sum]
      have hsub : P.1.support ⊆ boundedDegBox σ δ₁ δ₂ := by
        intro e he
        rw [mem_boundedDegBox_iff]
        exact ⟨fun s => (MvPolynomial.degreeOf_le_iff.mp (P.2.1 s)) e he,
          (MvPolynomial.degreeOf_le_iff.mp P.2.2) e he⟩
      rw [Finset.sum_subset hsub]
      · rw [← Finset.sum_coe_sort (boundedDegBox σ δ₁ δ₂)]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp [v, MvPolynomial.smul_monomial]
      · intro e _ henot
        rw [MvPolynomial.notMem_support_iff.mp henot, map_zero]
    rw [hsum]
    exact Submodule.sum_mem _ fun d _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)
  let b := Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis b, Fintype.card_coe]

/-- Any ascending chain of subspaces in a finite-dimensional vector space stabilizes. -/
private lemma ascending_submodule_stabilizes {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V]
    (W : ℕ → Submodule F V) (hmono : ∀ n, W n ≤ W (n + 1)) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, W n = W N₀ := by
  have hmono_le : ∀ {a b : ℕ}, a ≤ b → W a ≤ W b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (hmono _)
  suffices h : ∀ k : ℕ, (∀ n, Module.finrank F (W n) ≤ k) → ∃ N₀ : ℕ, ∀ n ≥ N₀, W n = W N₀ by
    exact h (Module.finrank F V) fun n => Submodule.finrank_le (W n)
  intro k
  induction k with
  | zero =>
    intro hle
    refine ⟨0, fun n _ => ?_⟩
    exact (Submodule.eq_of_le_of_finrank_eq (hmono_le (Nat.zero_le n)) (by
      have h0 := hle 0; have hn := hle n; omega)).symm
  | succ k ih =>
    intro hle
    by_cases hall : ∀ n, Module.finrank F (W n) ≤ k
    · exact ih hall
    · push Not at hall
      rcases hall with ⟨N₀, hN₀⟩
      refine ⟨N₀, fun n hn => ?_⟩
      have hle_sub : W N₀ ≤ W n := hmono_le hn
      have hfr_le : Module.finrank F (W N₀) ≤ Module.finrank F (W n) :=
        Submodule.finrank_mono hle_sub
      have hfr_eq : Module.finrank F (W N₀) = Module.finrank F (W n) := by
        have h1 := hle N₀
        have h2 := hle n
        omega
      exact (Submodule.eq_of_le_of_finrank_eq hle_sub hfr_eq).symm

/-- Apply a `K₀`-linear functional `φ : Qbar →ₗ[K₀] K₀` coefficientwise to a multivariate
polynomial over `Qbar`. -/
private noncomputable def mapMvPolyLinear {K₀ L σ : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    (φ : L →ₗ[K₀] K₀) (P : MvPolynomial σ L) : MvPolynomial σ K₀ :=
  ∑ e ∈ P.support, MvPolynomial.monomial e (φ (P.coeff e))

private lemma mapMvPolyLinear_coeff {K₀ L σ : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    (φ : L →ₗ[K₀] K₀) (P : MvPolynomial σ L) (e : σ →₀ ℕ) :
    (mapMvPolyLinear φ P).coeff e = φ (P.coeff e) := by
  classical
  unfold mapMvPolyLinear
  rw [MvPolynomial.coeff_sum]
  by_cases he : e ∈ P.support
  · rw [Finset.sum_eq_single e]
    · simp [MvPolynomial.coeff_monomial]
    · intro d _ hde
      simp [MvPolynomial.coeff_monomial, hde]
    · intro hnot
      exact absurd he hnot
  · rw [MvPolynomial.notMem_support_iff.mp he, map_zero]
    refine Finset.sum_eq_zero fun d hd => ?_
    have hde : d ≠ e := fun h => he (h ▸ hd)
    simp [MvPolynomial.coeff_monomial, hde]

private lemma mapMvPolyLinear_add {K₀ L σ : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    (φ : L →ₗ[K₀] K₀) (P Q : MvPolynomial σ L) :
    mapMvPolyLinear φ (P + Q) = mapMvPolyLinear φ P + mapMvPolyLinear φ Q := by
  ext e
  simp [mapMvPolyLinear_coeff, AddMonoidAlgebra.coeff_add]

private lemma mapMvPolyLinear_zero {K₀ L σ : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    (φ : L →ₗ[K₀] K₀) :
    mapMvPolyLinear φ (0 : MvPolynomial σ L) = 0 := by
  ext e
  simp [mapMvPolyLinear_coeff]

private lemma mapMvPolyLinear_sum {K₀ L σ ι : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    (φ : L →ₗ[K₀] K₀) (s : Finset ι) (f : ι → MvPolynomial σ L) :
    mapMvPolyLinear φ (∑ i ∈ s, f i) = ∑ i ∈ s, mapMvPolyLinear φ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mapMvPolyLinear_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, mapMvPolyLinear_add, ih]

private lemma mapMvPolyLinear_smul_map {K₀ L σ : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    (φ : L →ₗ[K₀] K₀) (c : L) (P : MvPolynomial σ K₀) :
    mapMvPolyLinear φ (c • P.map (algebraMap K₀ L)) = (φ c) • P := by
  ext e
  rw [mapMvPolyLinear_coeff, MvPolynomial.coeff_smul, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_map, smul_eq_mul, smul_eq_mul,
    mul_comm c (algebraMap K₀ L (P.coeff e)), ← Algebra.smul_def, map_smul,
    smul_eq_mul, mul_comm]

private lemma mapMvPolyLinear_mem_boundedDegSubspace {K₀ L σ : Type*} [Field K₀] [Field L]
    [Algebra K₀ L] {δ₁ δ₂ : ℕ} (φ : L →ₗ[K₀] K₀)
    {P : MvPolynomial (σ ⊕ Unit) L} (hP : P ∈ boundedDegSubspace L σ δ₁ δ₂) :
    mapMvPolyLinear φ P ∈ boundedDegSubspace K₀ σ δ₁ δ₂ := by
  have hsub : (mapMvPolyLinear φ P).support ⊆ P.support := by
    intro e he
    rw [MvPolynomial.mem_support_iff, mapMvPolyLinear_coeff] at he
    rw [MvPolynomial.mem_support_iff]
    intro h0
    exact he (by rw [h0, map_zero])
  refine ⟨fun s => ?_, ?_⟩
  · rw [MvPolynomial.degreeOf_le_iff]
    intro e he
    exact (MvPolynomial.degreeOf_le_iff.mp (hP.1 s)) e (hsub he)
  · rw [MvPolynomial.degreeOf_le_iff]
    intro e he
    exact (MvPolynomial.degreeOf_le_iff.mp hP.2) e (hsub he)

private lemma eval_mapMvPolyLinear {K₀ L σ : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    (φ : L →ₗ[K₀] K₀) (P : MvPolynomial σ L) (v : σ → K₀) :
    MvPolynomial.eval v (mapMvPolyLinear φ P) =
      φ (MvPolynomial.eval (fun w => algebraMap K₀ L (v w)) P) := by
  have hsub : (mapMvPolyLinear φ P).support ⊆ P.support := by
    intro e he
    rw [MvPolynomial.mem_support_iff, mapMvPolyLinear_coeff] at he
    rw [MvPolynomial.mem_support_iff]
    intro h0
    exact he (by rw [h0, map_zero])
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, map_sum]
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [mapMvPolyLinear_coeff]
    have hprod : (∏ w ∈ e.support, algebraMap K₀ L (v w) ^ e w) =
        algebraMap K₀ L (∏ w ∈ e.support, v w ^ e w) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun w _ => (map_pow (algebraMap K₀ L) (v w) (e w)).symm
    rw [hprod, mul_comm (P.coeff e), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  · intro e _ henot
    rw [MvPolynomial.notMem_support_iff.mp henot, zero_mul]

/-- Submodule of `boundedDegSubspace F σ δ₁ δ₂` vanishing at a family of points `pts`. -/
private def evalKerSubmodule {F σ ι : Type*} [Field F] (δ₁ δ₂ : ℕ) (pts : ι → (σ ⊕ Unit) → F) :
    Submodule F (boundedDegSubspace F σ δ₁ δ₂) where
  carrier := { P | ∀ t : ι, MvPolynomial.eval (pts t) P.1 = 0 }
  zero_mem' := fun t => by simp
  add_mem' := fun {P Q} hP hQ t => by
    change MvPolynomial.eval (pts t) (P.1 + Q.1) = 0
    rw [map_add, hP t, hQ t, add_zero]
  smul_mem' := fun c P hP t => by
    change MvPolynomial.eval (pts t) (c • P.1) = 0
    rw [MvPolynomial.smul_eq_C_mul, map_mul, hP t, mul_zero]

/-- Base change preserves the dimension of the kernel of evaluation at any family of `K₀`-points
inside `boundedDegSubspace`. -/
private lemma base_change_eval_ker_finrank {K₀ L σ ι : Type*} [Field K₀] [Field L] [Algebra K₀ L]
    [Fintype σ] (δ₁ δ₂ : ℕ) (pts : ι → (σ ⊕ Unit) → K₀) :
    Module.finrank K₀ (evalKerSubmodule δ₁ δ₂ pts) =
    Module.finrank L (evalKerSubmodule δ₁ δ₂ fun t w => algebraMap K₀ L (pts t w)) := by
  classical
  let E_K := boundedDegSubspace K₀ σ δ₁ δ₂
  let E_L := boundedDegSubspace L σ δ₁ δ₂
  let W_K : Submodule K₀ E_K := evalKerSubmodule δ₁ δ₂ pts
  let W_L : Submodule L E_L := evalKerSubmodule δ₁ δ₂ fun t w => algebraMap K₀ L (pts t w)
  change Module.finrank K₀ W_K = Module.finrank L W_L
  have hmap_mem : ∀ P : E_K, P.1.map (algebraMap K₀ L) ∈ E_L := by
    intro P
    have hsupp : (P.1.map (algebraMap K₀ L)).support ⊆ P.1.support :=
      MvPolynomial.support_map_subset _ _
    refine ⟨fun s => ?_, ?_⟩
    · rw [MvPolynomial.degreeOf_le_iff]
      intro e he
      exact (MvPolynomial.degreeOf_le_iff.mp (P.2.1 s)) e (hsupp he)
    · rw [MvPolynomial.degreeOf_le_iff]
      intro e he
      exact (MvPolynomial.degreeOf_le_iff.mp P.2.2) e (hsupp he)
  have hmap_W : ∀ P : W_K,
      (⟨P.1.1.map (algebraMap K₀ L), hmap_mem P.1⟩ : E_L) ∈ W_L := by
    intro P t
    change MvPolynomial.eval (fun w => algebraMap K₀ L (pts t w)) (P.1.1.map (algebraMap K₀ L)) = 0
    have hev : MvPolynomial.eval (fun w => algebraMap K₀ L (pts t w)) (P.1.1.map (algebraMap K₀ L)) =
        algebraMap K₀ L (MvPolynomial.eval (pts t) P.1.1) := by
      rw [MvPolynomial.eval_map]
      simpa using (MvPolynomial.hom_eval₂ P.1.1 (RingHom.id K₀) (algebraMap K₀ L) (pts t)).symm
    rw [hev, P.2 t, map_zero]
  let b_ext := Module.Basis.ofVectorSpace K₀ L
  have : Module.Free K₀ W_K := Module.Free.of_divisionRing K₀ W_K
  let r : ℕ := Module.finrank K₀ W_K
  let b_W : Module.Basis (Fin r) K₀ W_K := Module.finBasis K₀ W_K
  let v : Fin r → W_L := fun i =>
    ⟨⟨(b_W i).1.1.map (algebraMap K₀ L), hmap_mem (b_W i).1⟩, hmap_W (b_W i)⟩
  have hli : LinearIndependent L v := by
    refine LinearIndependent.of_comp (E_L.subtype.comp W_L.subtype) ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hpoly : ∑ j : Fin r, c j • (b_W j).1.1.map (algebraMap K₀ L) = 0 := by
      simpa [v] using hc
    apply b_ext.repr.injective
    ext t
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    have hproj := congrArg (mapMvPolyLinear (b_ext.coord t)) hpoly
    rw [mapMvPolyLinear_zero, mapMvPolyLinear_sum] at hproj
    have hsum_WK : ∑ j : Fin r, b_ext.coord t (c j) • b_W j = 0 := by
      apply Subtype.ext
      apply Subtype.ext
      have hcoe : (∑ j : Fin r, b_ext.coord t (c j) • b_W j : W_K).1.1 =
          ∑ j : Fin r, b_ext.coord t (c j) • (b_W j).1.1 := by
        simp only [Submodule.coe_sum, Submodule.coe_smul]
      rw [hcoe]
      simpa only [Submodule.coe_zero, mapMvPolyLinear_smul_map] using hproj
    have hrepr := congrArg (b_W.coord i) hsum_WK
    rw [map_zero, map_sum] at hrepr
    simp only [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero] at hrepr
    rw [Finset.sum_eq_single i] at hrepr
    · simpa using hrepr
    · intro j _ hji; simp [hji]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  have hspan : ⊤ ≤ Submodule.span L (Set.range v) := by
    intro P _
    let S_P := P.1.1.support.biUnion fun e => (b_ext.repr (P.1.1.coeff e)).support
    have hP_proj_W : ∀ t,
        (⟨mapMvPolyLinear (b_ext.coord t) P.1.1,
          mapMvPolyLinear_mem_boundedDegSubspace (b_ext.coord t) P.1.2⟩ : E_K) ∈ W_K := by
      intro t idx
      change MvPolynomial.eval (pts idx) (mapMvPolyLinear (b_ext.coord t) P.1.1) = 0
      rw [eval_mapMvPolyLinear, P.2 idx, map_zero]
    have hP_decomp : P = ∑ t ∈ S_P, b_ext t •
        (⟨⟨(mapMvPolyLinear (b_ext.coord t) P.1.1).map (algebraMap K₀ L),
            hmap_mem ⟨_, mapMvPolyLinear_mem_boundedDegSubspace (b_ext.coord t) P.1.2⟩⟩,
          hmap_W ⟨⟨_, mapMvPolyLinear_mem_boundedDegSubspace (b_ext.coord t) P.1.2⟩,
            hP_proj_W t⟩⟩ : W_L) := by
      apply Subtype.ext
      apply Subtype.ext
      ext e
      have hcoe : (∑ t ∈ S_P, b_ext t •
          (⟨⟨(mapMvPolyLinear (b_ext.coord t) P.1.1).map (algebraMap K₀ L),
              hmap_mem ⟨_, mapMvPolyLinear_mem_boundedDegSubspace (b_ext.coord t) P.1.2⟩⟩,
            hmap_W ⟨⟨_, mapMvPolyLinear_mem_boundedDegSubspace (b_ext.coord t) P.1.2⟩,
              hP_proj_W t⟩⟩ : W_L)).1.1 =
          ∑ t ∈ S_P, b_ext t • (mapMvPolyLinear (b_ext.coord t) P.1.1).map (algebraMap K₀ L) := by
        simp
      rw [hcoe, MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_map, mapMvPolyLinear_coeff,
        smul_eq_mul, mul_comm (b_ext _), ← Algebra.smul_def]
      by_cases he : e ∈ P.1.1.support
      · have hsub : (b_ext.repr (P.1.1.coeff e)).support ⊆ S_P :=
          Finset.subset_biUnion_of_mem (fun d => (b_ext.repr (P.1.1.coeff d)).support) he
        have hsum_repr : ∑ t ∈ (b_ext.repr (P.1.1.coeff e)).support,
            b_ext.coord t (P.1.1.coeff e) • b_ext t = P.1.1.coeff e := by
          simpa [Module.Basis.coord_apply, Finsupp.linearCombination_apply, Finsupp.sum] using
            b_ext.linearCombination_repr (P.1.1.coeff e)
        conv_lhs => rw [← hsum_repr]
        refine Finset.sum_subset hsub fun t _ htnot => ?_
        have h0 : b_ext.coord t (P.1.1.coeff e) = 0 := by
          simpa [Module.Basis.coord_apply] using Finsupp.notMem_support_iff.mp htnot
        rw [h0, zero_smul]
      · rw [MvPolynomial.notMem_support_iff.mp he]
        symm
        refine Finset.sum_eq_zero fun t _ => by simp
    rw [hP_decomp]
    refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
    let q_t : W_K :=
      ⟨⟨mapMvPolyLinear (b_ext.coord t) P.1.1,
        mapMvPolyLinear_mem_boundedDegSubspace (b_ext.coord t) P.1.2⟩, hP_proj_W t⟩
    have hq_repr := b_W.sum_repr q_t
    have hq_map :
        (⟨⟨(mapMvPolyLinear (b_ext.coord t) P.1.1).map (algebraMap K₀ L),
            hmap_mem ⟨_, mapMvPolyLinear_mem_boundedDegSubspace (b_ext.coord t) P.1.2⟩⟩,
          hmap_W q_t⟩ : W_L) =
        ∑ i : Fin r, (algebraMap K₀ L (b_W.repr q_t i)) • v i := by
      apply Subtype.ext
      apply Subtype.ext
      have h1 : (∑ i : Fin r, b_W.repr q_t i • b_W i : W_K).1.1 = q_t.1.1 :=
        congrArg (fun x : W_K => x.1.1) hq_repr
      have h1' : ∑ i : Fin r, b_W.repr q_t i • (b_W i).1.1 = q_t.1.1 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using h1
      have h2 := congrArg (MvPolynomial.map (algebraMap K₀ L)) h1'
      rw [map_sum] at h2
      have hcoe : (∑ i : Fin r, algebraMap K₀ L (b_W.repr q_t i) • v i : W_L).1.1 =
          ∑ i : Fin r, algebraMap K₀ L (b_W.repr q_t i) • (b_W i).1.1.map (algebraMap K₀ L) := by
        simp [v]
      change (mapMvPolyLinear (b_ext.coord t) P.1.1).map (algebraMap K₀ L) = _
      rw [hcoe]
      change q_t.1.1.map (algebraMap K₀ L) = _
      rw [← h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
        MvPolynomial.smul_eq_C_mul]
    rw [hq_map]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b_WL := Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis b_WL, Fintype.card_fin]

/-- The `K₀`-ideal of multivariate polynomials whose base change to `Qbar` lies in
`polyRelationIdeal k b B α`. -/
noncomputable def polyRelationIdealOver (K₀ : Type*) [Field K₀] [Algebra K₀ Qbar] (k : ℕ) {m : ℕ}
    (b : Polynomial Qbar) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar) :
    Ideal (MvPolynomial ((Fin m × Fin m) ⊕ Unit) K₀) :=
  (polyRelationIdeal k b B α).comap (MvPolynomial.map (algebraMap K₀ Qbar))

/-- The `K₀`-subspace `I_{K₀}(δ₁, δ₂)` of polynomials in `boundedDegSubspace K₀ (Fin m × Fin m) δ₁ δ₂`
whose base change to `Qbar` lies in `polyRelationIdeal k b B α`. -/
noncomputable def polyRelationIdealSubspace (K₀ : Type*) [Field K₀] [Algebra K₀ Qbar] (k : ℕ) {m : ℕ}
    (b : Polynomial Qbar) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar)
    (δ₁ δ₂ : ℕ) :
    Submodule K₀ (boundedDegSubspace K₀ (Fin m × Fin m) δ₁ δ₂) :=
  ((polyRelationIdealOver K₀ k b B α).restrictScalars K₀).comap
    (boundedDegSubspace K₀ (Fin m × Fin m) δ₁ δ₂).subtype

private lemma poly_eval_mem_K₀ (K₀ : IntermediateField ℚ Qbar)
    {q : Polynomial Qbar} (hq : ∀ r, q.coeff r ∈ K₀) {x : Qbar} (hx : x ∈ K₀) :
    q.eval x ∈ K₀ := by
  rw [Polynomial.eval_eq_sum_range]
  exact K₀.sum_mem fun r _ => K₀.mul_mem (hq r) (pow_mem hx r)

private lemma iteratedMahlerMatrix_mem_K₀ (K₀ : IntermediateField ℚ Qbar) {k m : ℕ}
    {b : Polynomial Qbar} {B : Matrix (Fin m) (Fin m) (Polynomial Qbar)} {α : Qbar}
    (hα : α ∈ K₀) (hb : ∀ r, b.coeff r ∈ K₀) (hB : ∀ i j r, (B i j).coeff r ∈ K₀) :
    ∀ (n : ℕ) (i j : Fin m), iteratedMahlerMatrix k b B α n i j ∈ K₀ := by
  have hscal : ∀ n : ℕ, iteratedScalar k b α n ∈ K₀ := fun n =>
    K₀.prod_mem fun t _ => poly_eval_mem_K₀ K₀ hb (pow_mem hα (k ^ t))
  have hpoly : ∀ (n : ℕ) (i j : Fin m), iteratedPolyMatrix k B α n i j ∈ K₀ := by
    intro n
    induction n with
    | zero =>
      intro i j
      simp only [iteratedPolyMatrix, Matrix.one_apply]
      split_ifs
      · exact K₀.one_mem
      · exact K₀.zero_mem
    | succ n ih =>
      intro i j
      simp only [iteratedPolyMatrix, Matrix.mul_apply, Matrix.map_apply]
      exact K₀.sum_mem fun t _ =>
        K₀.mul_mem (ih i t) (poly_eval_mem_K₀ K₀ (hB t j) (pow_mem hα (k ^ n)))
  intro n i j
  simp only [iteratedMahlerMatrix, Matrix.smul_apply, smul_eq_mul]
  exact K₀.mul_mem (K₀.inv_mem (hscal n)) (hpoly n i j)

/-- **Lemma 2.8 (Abstract Field Form)**:
For any field `F` with `Algebra F Qbar` such that every orbit point `(A_n(α), α^{k^n})` lifts
to `F`, the bounded-degree quotient dimension over `F` equals `boundedDegQuotientDim Qbar`. -/
theorem relationIdeal_base_change_dim_field (F : Type*) [Field F] [Algebra F Qbar] {k m : ℕ}
    (b : Polynomial Qbar) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar)
    (pts : ℕ → ((Fin m × Fin m) ⊕ Unit) → F)
    (hpts : ∀ n : ℕ, (fun w => algebraMap F Qbar (pts n w)) =
      Sum.elim (fun ij : Fin m × Fin m => iteratedMahlerMatrix k b B α n ij.1 ij.2)
        (fun _ : Unit => α ^ (k ^ n)))
    (δ₁ δ₂ : ℕ) :
    Module.finrank F
      (boundedDegSubspace F (Fin m × Fin m) δ₁ δ₂ ⧸
        polyRelationIdealSubspace F k b B α δ₁ δ₂) =
    boundedDegQuotientDim Qbar (polyRelationIdeal k b B α) δ₁ δ₂ := by
  let E_K := boundedDegSubspace F (Fin m × Fin m) δ₁ δ₂
  let E_Q := boundedDegSubspace Qbar (Fin m × Fin m) δ₁ δ₂
  let W_K : ℕ → Submodule F E_K := fun N =>
    evalKerSubmodule δ₁ δ₂ (fun n : { n : ℕ // N ≤ n } => pts n.1)
  let W_Q : ℕ → Submodule Qbar E_Q := fun N =>
    evalKerSubmodule δ₁ δ₂ (fun (n : { n : ℕ // N ≤ n }) w => algebraMap F Qbar (pts n.1 w))
  have hWK_mono : ∀ N, W_K N ≤ W_K (N + 1) := fun N P hP ⟨n, hn⟩ => hP ⟨n, by omega⟩
  have hWQ_mono : ∀ N, W_Q N ≤ W_Q (N + 1) := fun N P hP ⟨n, hn⟩ => hP ⟨n, by omega⟩
  obtain ⟨N₁, hN₁⟩ := ascending_submodule_stabilizes W_K hWK_mono
  obtain ⟨N₂, hN₂⟩ := ascending_submodule_stabilizes W_Q hWQ_mono
  let N₀ := max N₁ N₂
  have hIK_eq : polyRelationIdealSubspace F k b B α δ₁ δ₂ = W_K N₀ := by
    refine le_antisymm ?_ ?_
    · intro P ⟨N, hN⟩
      have hPN : P ∈ W_K (max N N₀) := by
        intro ⟨n, hn⟩
        have h0 : MvPolynomial.eval
            (Sum.elim (fun ij => iteratedMahlerMatrix k b B α n ij.1 ij.2) (fun _ => α ^ (k ^ n)))
            (P.1.map (algebraMap F Qbar)) = 0 := hN n (le_trans (le_max_left _ _) hn)
        have hmap : MvPolynomial.eval (fun w => algebraMap F Qbar (pts n w))
            (P.1.map (algebraMap F Qbar)) = algebraMap F Qbar (MvPolynomial.eval (pts n) P.1) := by
          rw [MvPolynomial.eval_map]
          simpa using (MvPolynomial.hom_eval₂ P.1 (RingHom.id F) (algebraMap F Qbar) (pts n)).symm
        rw [← hpts n, hmap] at h0
        exact (algebraMap F Qbar).injective (by simpa using h0)
      have heq1 := hN₁ (max N N₀) (le_trans (le_max_left N₁ N₂) (le_max_right N N₀))
      have heq2 := hN₁ N₀ (le_max_left N₁ N₂)
      rw [heq1, ← heq2] at hPN
      exact hPN
    · intro P hP
      refine ⟨N₀, fun n hn => ?_⟩
      change MvPolynomial.eval
          (Sum.elim (fun ij => iteratedMahlerMatrix k b B α n ij.1 ij.2) (fun _ => α ^ (k ^ n)))
          (P.1.map (algebraMap F Qbar)) = 0
      rw [← hpts n]
      have hmap : MvPolynomial.eval (fun w => algebraMap F Qbar (pts n w))
          (P.1.map (algebraMap F Qbar)) = algebraMap F Qbar (MvPolynomial.eval (pts n) P.1) := by
        rw [MvPolynomial.eval_map]
        simpa using (MvPolynomial.hom_eval₂ P.1 (RingHom.id F) (algebraMap F Qbar) (pts n)).symm
      rw [hmap, hP ⟨n, hn⟩, map_zero]
  let I_Q : Submodule Qbar E_Q :=
    ((polyRelationIdeal k b B α).restrictScalars Qbar).comap E_Q.subtype
  have hIQ_eq : I_Q = W_Q N₀ := by
    refine le_antisymm ?_ ?_
    · intro P ⟨N, hN⟩
      have hPN : P ∈ W_Q (max N N₀) := fun ⟨n, hn⟩ => by
        change MvPolynomial.eval (fun w => algebraMap F Qbar (pts n w)) P.1 = 0
        rw [hpts n]
        exact hN n (le_trans (le_max_left _ _) hn)
      have heq1 := hN₂ (max N N₀) (le_trans (le_max_right N₁ N₂) (le_max_right N N₀))
      have heq2 := hN₂ N₀ (le_max_right N₁ N₂)
      rw [heq1, ← heq2] at hPN
      exact hPN
    · intro P hP
      refine ⟨N₀, fun n hn => ?_⟩
      change MvPolynomial.eval
          (Sum.elim (fun ij => iteratedMahlerMatrix k b B α n ij.1 ij.2) (fun _ => α ^ (k ^ n)))
          P.1 = 0
      rw [← hpts n]
      exact hP ⟨n, hn⟩
  have hker_eq : Module.finrank F (W_K N₀) = Module.finrank Qbar (W_Q N₀) :=
    base_change_eval_ker_finrank (K₀ := F) (L := Qbar) δ₁ δ₂ (fun n : { n : ℕ // N₀ ≤ n } => pts n.1)
  have hadd_K : Module.finrank F (E_K ⧸ W_K N₀) + Module.finrank F (W_K N₀) =
      Module.finrank F E_K := Submodule.finrank_quotient_add_finrank (W_K N₀)
  have hadd_Q : Module.finrank Qbar (E_Q ⧸ W_Q N₀) + Module.finrank Qbar (W_Q N₀) =
      Module.finrank Qbar E_Q := Submodule.finrank_quotient_add_finrank (W_Q N₀)
  have hE_eq : Module.finrank F E_K = Module.finrank Qbar E_Q := by
    rw [finrank_boundedDegSubspace, finrank_boundedDegSubspace]
  unfold boundedDegQuotientDim
  change Module.finrank F (E_K ⧸ polyRelationIdealSubspace F k b B α δ₁ δ₂) =
    Module.finrank Qbar (E_Q ⧸ I_Q)
  rw [hIK_eq, hIQ_eq]
  omega

/-- **Lemma 2.8 (`K₀`-Structure of `ℐ(δ₁, δ₂)`)**:
When `α` and all coefficients of `b` and `B` lie in `K₀ : IntermediateField ℚ Qbar`, the
`K₀`-quotient dimension `boundedDegQuotientDim K₀ (polyRelationIdealOver K₀ k b B α) δ₁ δ₂`
equals `boundedDegQuotientDim Qbar (polyRelationIdeal k b B α) δ₁ δ₂`. -/
theorem relationIdeal_base_change_dim {k m : ℕ}
    (b : Polynomial Qbar) (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (α : Qbar)
    (K₀ : IntermediateField ℚ Qbar)
    (hα : α ∈ K₀) (hb : ∀ r, b.coeff r ∈ K₀) (hB : ∀ i j r, (B i j).coeff r ∈ K₀)
    (δ₁ δ₂ : ℕ) :
    boundedDegQuotientDim K₀ (polyRelationIdealOver K₀ k b B α) δ₁ δ₂ =
    boundedDegQuotientDim Qbar (polyRelationIdeal k b B α) δ₁ δ₂ := by
  have hA_mem := iteratedMahlerMatrix_mem_K₀ (k := k) K₀ hα hb hB
  let pts : ℕ → ((Fin m × Fin m) ⊕ Unit) → K₀ := fun n w =>
    match w with
    | Sum.inl ij => ⟨iteratedMahlerMatrix k b B α n ij.1 ij.2, hA_mem n ij.1 ij.2⟩
    | Sum.inr () => ⟨α ^ (k ^ n), pow_mem hα (k ^ n)⟩
  have hpts : ∀ n : ℕ, (fun w => algebraMap K₀ Qbar (pts n w)) =
      Sum.elim (fun ij : Fin m × Fin m => iteratedMahlerMatrix k b B α n ij.1 ij.2)
        (fun _ : Unit => α ^ (k ^ n)) := by
    intro n; ext w; cases w with | inl ij => rfl | inr u => rcases u with ⟨⟩; rfl
  exact relationIdeal_base_change_dim_field (↥K₀) b B α pts hpts δ₁ δ₂

end BaseChangeDim

/-! ## Part 3: Explicit Gauss-Lemma Free Basis over `K[z]` -/

section GaussFreeBasis

/-- Canonical ring homomorphism `RatFunc K →+* FractionRing R` induced by a torsion-free
algebra `Polynomial K →+* R`. -/
noncomputable def ratFuncLiftToFrac (K R : Type*) [Field K] [CommRing R] [IsDomain R]
    [Algebra (Polynomial K) R] [NoZeroSMulDivisors (Polynomial K) R] :
    RatFunc K →+* FractionRing R :=
  RatFunc.liftRingHom
    ((algebraMap R (FractionRing R)).comp (algebraMap (Polynomial K) R))
    (by
      intro p hp
      have hp_ne : p ≠ 0 := nonZeroDivisors.ne_zero hp
      have hinj_alg : Function.Injective (algebraMap (Polynomial K) R) := by
        intro p₁ p₂ h
        rw [← sub_eq_zero]
        have h1 : (p₁ - p₂) • (1 : R) = 0 := by
          rw [Algebra.smul_def, mul_one, map_sub, h, sub_self]
        exact (smul_eq_zero.mp h1).resolve_right one_ne_zero
      have hinj : Function.Injective
          ((algebraMap R (FractionRing R)).comp (algebraMap (Polynomial K) R)) :=
        (IsFractionRing.injective R (FractionRing R)).comp hinj_alg
      exact mem_nonZeroDivisors_of_ne_zero fun h0 =>
        hp_ne (hinj (by simpa using h0)))

/-- **Explicit Gauss-Lemma Free Basis (General Field Embedding Form)**:
If `ψ ∈ R` (an integral domain torsion-free over `K[z]`) satisfies a monic polynomial
`P ∈ K[z][T]`, then its minimal polynomial `Q = minpoly K[z] ψ` is monic of degree `δ ≥ 1`,
every `w ∈ K[z][ψ]` is a `K[z]`-linear combination of `1, ψ, ..., ψ^{δ-1}`, and
`1, ψ, ..., ψ^{δ-1}` are `RatFunc K`-linearly independent inside any compatible field `L`
extending `R` and `RatFunc K` (with `Q.map _ = minpoly (RatFunc K) (algebraMap R L ψ)`). -/
theorem integral_poly_ring_free_basis_in_field {K R L : Type*} [Field K] [CommRing R] [IsDomain R]
    [Algebra (Polynomial K) R] [NoZeroSMulDivisors (Polynomial K) R]
    [Field L] [Algebra R L] [Algebra (Polynomial K) L] [Algebra (RatFunc K) L]
    [IsScalarTower (Polynomial K) R L] [IsScalarTower (Polynomial K) (RatFunc K) L]
    {ψ : R} {P : Polynomial (Polynomial K)}
    (hP_monic : P.Monic) (hP_eval : Polynomial.aeval ψ P = 0) :
    ∃ (Q : Polynomial (Polynomial K)) (δ : ℕ),
      Q.Monic ∧
      Q.natDegree = δ ∧
      1 ≤ δ ∧
      Polynomial.aeval ψ Q = 0 ∧
      Q.map (algebraMap (Polynomial K) (RatFunc K)) =
        minpoly (RatFunc K) (algebraMap R L ψ) ∧
      (∀ w ∈ Algebra.adjoin (Polynomial K) ({ψ} : Set R),
        ∃ ℓ : Fin δ → Polynomial K,
          w = ∑ r : Fin δ, algebraMap (Polynomial K) R (ℓ r) * ψ ^ r.1) ∧
      LinearIndependent (RatFunc K) (fun r : Fin δ => algebraMap R L (ψ ^ r.1)) := by
  have hψ_int : IsIntegral (Polynomial K) ψ := ⟨P, hP_monic, hP_eval⟩
  let Q : Polynomial (Polynomial K) := minpoly (Polynomial K) ψ
  have hQ_monic : Q.Monic := minpoly.monic hψ_int
  let δ : ℕ := Q.natDegree
  have hδ_pos : 1 ≤ δ := minpoly.natDegree_pos hψ_int
  have hQ_eval : Polynomial.aeval ψ Q = 0 := minpoly.aeval (Polynomial K) ψ
  have hQ_minpoly : Q.map (algebraMap (Polynomial K) (RatFunc K)) =
      minpoly (RatFunc K) (algebraMap R L ψ) :=
    (minpoly.isIntegrallyClosed_eq_field_fractions (R := Polynomial K) (RatFunc K) L hψ_int).symm
  have hspan : ∀ w ∈ Algebra.adjoin (Polynomial K) ({ψ} : Set R),
      ∃ ℓ : Fin δ → Polynomial K,
        w = ∑ r : Fin δ, algebraMap (Polynomial K) R (ℓ r) * ψ ^ r.1 := by
    intro w hw
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hw
    rcases hw with ⟨f, rfl⟩
    let g : Polynomial (Polynomial K) := f %ₘ Q
    have hrem : Polynomial.aeval ψ f = Polynomial.aeval ψ g := by
      have hdiv := Polynomial.modByMonic_add_div f Q
      have h := congrArg (Polynomial.aeval ψ) hdiv
      simp only [map_add, map_mul, hQ_eval, zero_mul, add_zero] at h
      exact h.symm
    have hg_deg : g.degree < Q.degree := Polynomial.degree_modByMonic_lt f hQ_monic
    refine ⟨fun r => g.coeff r.1, ?_⟩
    change Polynomial.aeval ψ f = _
    rw [hrem, Polynomial.aeval_eq_sum_range' (n := δ)]
    · rw [Fin.sum_univ_eq_sum_range (fun r => algebraMap (Polynomial K) R (g.coeff r) * ψ ^ r) δ]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [Algebra.smul_def]
    · by_cases hg0 : g = 0
      · simp [hg0]; omega
      · rw [Polynomial.degree_eq_natDegree hg0, Polynomial.degree_eq_natDegree hQ_monic.ne_zero] at hg_deg
        exact WithBot.coe_lt_coe.mp hg_deg
  have hli : LinearIndependent (RatFunc K) (fun r : Fin δ => algebraMap R L (ψ ^ r.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r₀
    let f : Polynomial (RatFunc K) := ∑ r : Fin δ, Polynomial.C (c r) * Polynomial.X ^ r.1
    have hf_eval : Polynomial.aeval (algebraMap R L ψ) f = 0 := by
      unfold f
      rw [map_sum]
      have hsum : ∑ r : Fin δ,
          Polynomial.aeval (algebraMap R L ψ) (Polynomial.C (c r) * Polynomial.X ^ r.1) =
          ∑ r : Fin δ, c r • algebraMap R L (ψ ^ r.1) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def, map_pow]
      rw [hsum, hc]
    have hdvd : minpoly (RatFunc K) (algebraMap R L ψ) ∣ f :=
      minpoly.dvd (RatFunc K) (algebraMap R L ψ) hf_eval
    have hf0 : f = 0 := by
      by_contra hf_ne
      have hle : (minpoly (RatFunc K) (algebraMap R L ψ)).natDegree ≤ f.natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hf_ne
      have hmin_deg : (minpoly (RatFunc K) (algebraMap R L ψ)).natDegree = δ := by
        rw [← hQ_minpoly, hQ_monic.natDegree_map]
      have hf_lt : f.natDegree < δ := by
        have hcoeff_zero : ∀ n : ℕ, δ ≤ n → f.coeff n = 0 := by
          intro n hn
          unfold f
          rw [← Polynomial.lcoeff_apply, map_sum]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
          have hne : n ≠ r.1 := by omega
          simp [hne]
        by_contra hge
        push Not at hge
        exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne (hcoeff_zero f.natDegree hge)
      omega
    have hcoeff := congrArg (fun p : Polynomial (RatFunc K) => p.coeff r₀.1) hf0
    rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
    have hsingle : (∑ r : Fin δ, if r₀.1 = r.1 then c r else 0) = c r₀ := by
      rw [Finset.sum_eq_single r₀]
      · simp
      · intro r _ hne
        have : r₀.1 ≠ r.1 := fun h => hne (Fin.ext h.symm)
        simp [this]
      · intro hnot
        exact absurd (Finset.mem_univ r₀) hnot
    exact hsingle.symm.trans hcoeff
  exact ⟨Q, δ, hQ_monic, rfl, hδ_pos, hQ_eval, hQ_minpoly, hspan, hli⟩

/-- **Explicit Gauss-Lemma Free Basis for `A_v[ψ]` inside `FractionRing R`**:
Specialization of `integral_poly_ring_free_basis_in_field` to `L = FractionRing R` with
`RatFunc K ↪ FractionRing R` given by `ratFuncLiftToFrac`. -/
theorem integral_poly_ring_free_basis {K R : Type*} [Field K] [CommRing R] [IsDomain R]
    [Algebra (Polynomial K) R] [NoZeroSMulDivisors (Polynomial K) R]
    {ψ : R} {P : Polynomial (Polynomial K)}
    (hP_monic : P.Monic) (hP_eval : Polynomial.aeval ψ P = 0) :
    ∃ (Q : Polynomial (Polynomial K)) (δ : ℕ),
      Q.Monic ∧
      Q.natDegree = δ ∧
      1 ≤ δ ∧
      Polynomial.aeval ψ Q = 0 ∧
      (∀ w ∈ Algebra.adjoin (Polynomial K) ({ψ} : Set R),
        ∃ ℓ : Fin δ → Polynomial K,
          w = ∑ r : Fin δ, algebraMap (Polynomial K) R (ℓ r) * ψ ^ r.1) ∧
      (letI : Algebra (RatFunc K) (FractionRing R) := (ratFuncLiftToFrac K R).toAlgebra
       LinearIndependent (RatFunc K) (fun r : Fin δ => algebraMap R (FractionRing R) (ψ ^ r.1))) := by
  let _ : Algebra (RatFunc K) (FractionRing R) := (ratFuncLiftToFrac K R).toAlgebra
  have _ : IsScalarTower (Polynomial K) (RatFunc K) (FractionRing R) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      change (algebraMap R (FractionRing R)) (algebraMap (Polynomial K) R p) =
        ratFuncLiftToFrac K R (algebraMap (Polynomial K) (RatFunc K) p)
      exact (RatFunc.liftRingHom_algebraMap
        ((algebraMap R (FractionRing R)).comp (algebraMap (Polynomial K) R)) _ p).symm
  obtain ⟨Q, δ, hQ_monic, hQ_deg, hδ_pos, hQ_eval, _, hspan, hli⟩ :=
    integral_poly_ring_free_basis_in_field (L := FractionRing R) hP_monic hP_eval
  exact ⟨Q, δ, hQ_monic, hQ_deg, hδ_pos, hQ_eval, hspan, hli⟩

end GaussFreeBasis

/-! ## Part 4: Lemma 2.12 (`NishiokaAlgebraicMahler`, `mahler_field_relAlgClosed`, and Linear Disjointness) -/

section RelativeAlgClosureAndDisjointness

/-- **Classical External Hypothesis (Nishioka 1996 / Adamczewski-Faverjon 2017)**:
Every algebraic formal power series `g ∈ Qbar⟦z⟧` that satisfies a nontrivial linear `k`-Mahler
functional equation over `Qbar[z]` (`k ≥ 2`) is a rational function in `Qbar(z)`. -/
def NishiokaAlgebraicMahler : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k), ∀ (g : PowerSeries Qbar),
    (∃ P : Polynomial (Polynomial Qbar),
      P ≠ 0 ∧ Polynomial.aeval g (P.map (Polynomial.coeToPowerSeries.ringHom (R := Qbar))) = 0) →
    (∃ (m : ℕ) (r : Fin (m + 1) → Polynomial Qbar),
      (∃ j, r j ≠ 0) ∧
      ∑ j : Fin (m + 1), (r j : PowerSeries Qbar) *
        PowerSeries.expand (k ^ j.1) (pow_ne_zero j.1 (by omega)) g = 0) →
    ∃ (p q : Polynomial Qbar), q ≠ 0 ∧ (q : PowerSeries Qbar) * g = (p : PowerSeries Qbar)

/-- Fraction field of formal power series `Qbar⟦z⟧`. -/
abbrev PSFrac := FractionRing (PowerSeries Qbar)

lemma poly_coe_qbar_injective :
    Function.Injective (Polynomial.coeToPowerSeries.ringHom (R := Qbar)) := by
  intro p₁ p₂ h
  ext n
  have := congrArg (PowerSeries.coeff n) h
  simpa using this

/-- Canonical embedding `RatFunc Qbar →+* FractionRing (PowerSeries Qbar)`. -/
noncomputable def ratFuncToPSFrac : RatFunc Qbar →+* PSFrac :=
  RatFunc.liftRingHom
    ((algebraMap (PowerSeries Qbar) PSFrac).comp (Polynomial.coeToPowerSeries.ringHom (R := Qbar)))
    (by
      intro p hp
      have hp_ne : p ≠ 0 := nonZeroDivisors.ne_zero hp
      have hinj : Function.Injective
          ((algebraMap (PowerSeries Qbar) PSFrac).comp
            (Polynomial.coeToPowerSeries.ringHom (R := Qbar))) :=
        (IsFractionRing.injective (PowerSeries Qbar) PSFrac).comp poly_coe_qbar_injective
      exact mem_nonZeroDivisors_of_ne_zero fun h0 => hp_ne (hinj (by simpa using h0)))

/-- The image `K_rat` of `RatFunc Qbar` inside `FractionRing (PowerSeries Qbar)`. -/
noncomputable def ratFuncSubfieldPSFrac : Subfield PSFrac :=
  ratFuncToPSFrac.fieldRange

lemma ratFuncToPSFrac_algebraMap (p : Polynomial Qbar) :
    ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) p) =
      algebraMap (PowerSeries Qbar) PSFrac (p : PowerSeries Qbar) :=
  RatFunc.liftRingHom_algebraMap
    ((algebraMap (PowerSeries Qbar) PSFrac).comp (Polynomial.coeToPowerSeries.ringHom (R := Qbar)))
    _ p

/-- Every element of `IntermediateField.adjoin F S` is a quotient of two elements of the
subalgebra `Algebra.adjoin F S` with nonzero denominator. -/
private lemma exists_div_of_mem_intermediateField_adjoin {F E : Type*} [Field F] [Field E]
    [Algebra F E] {S : Set E} {x : E} (hx : x ∈ IntermediateField.adjoin F S) :
    ∃ u v : Algebra.adjoin F S, (v : E) ≠ 0 ∧ x = (u : E) / (v : E) := by
  let Q : Subfield E :=
    { carrier := { y : E | ∃ u v : Algebra.adjoin F S, (v : E) ≠ 0 ∧ y = (u : E) / (v : E) }
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro a b ⟨u₁, v₁, hv₁, rfl⟩ ⟨u₂, v₂, hv₂, rfl⟩
        refine ⟨u₁ * v₂ + u₂ * v₁, v₁ * v₂, mul_ne_zero hv₁ hv₂, ?_⟩
        change (u₁ : E) / (v₁ : E) + (u₂ : E) / (v₂ : E) =
          ((u₁ : E) * (v₂ : E) + (u₂ : E) * (v₁ : E)) / ((v₁ : E) * (v₂ : E))
        rw [div_add_div _ _ hv₁ hv₂, mul_comm (v₁ : E) (u₂ : E)]
      neg_mem' := by
        rintro a ⟨u, v, hv, rfl⟩
        exact ⟨-u, v, hv, by simp [neg_div]⟩
      mul_mem' := by
        rintro a b ⟨u₁, v₁, hv₁, rfl⟩ ⟨u₂, v₂, hv₂, rfl⟩
        refine ⟨u₁ * u₂, v₁ * v₂, mul_ne_zero hv₁ hv₂, ?_⟩
        change (u₁ : E) / (v₁ : E) * ((u₂ : E) / (v₂ : E)) =
          ((u₁ : E) * (u₂ : E)) / ((v₁ : E) * (v₂ : E))
        rw [div_mul_div_comm]
      inv_mem' := by
        rintro a ⟨u, v, hv, rfl⟩
        by_cases hu : (u : E) = 0
        · refine ⟨0, 1, one_ne_zero, ?_⟩
          simp [hu]
        · refine ⟨v, u, hu, ?_⟩
          rw [inv_div] }
  have hle : (IntermediateField.adjoin F S).toSubfield ≤ Q := by
    refine IntermediateField.adjoin_le_subfield F S ?_ ?_
    · rintro _ ⟨c, rfl⟩
      exact ⟨⟨algebraMap F E c, Subalgebra.algebraMap_mem _ c⟩, 1, one_ne_zero, by simp⟩
    · intro s hs
      exact ⟨⟨s, Algebra.subset_adjoin hs⟩, 1, one_ne_zero, by simp⟩
  exact hle hx

/-- The relative algebraic closure of `F` inside a finitely generated field extension
`F(g_0, ..., g_{m-1})` is finite-dimensional over `F`. -/
private lemma finiteDimensional_algebraicClosure_adjoin_range {F E : Type*} [Field F] [Field E]
    [Algebra F E] {m : ℕ} (g : Fin m → E) :
    FiniteDimensional F
      (_root_.algebraicClosure F (IntermediateField.adjoin F (Set.range g))) := by
  classical
  let L := IntermediateField.adjoin F (Set.range g)
  let genL : Fin m → L := fun i => ⟨g i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  let 𝒞 : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun S => AlgebraicIndependent F (fun i : S => genL i.1)
  have hempty_mem : (∅ : Finset (Fin m)) ∈ 𝒞 := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [algebraicIndependent_iff_injective_aeval]
    intro p₁ p₂ h
    have heq : ∀ p : MvPolynomial (↥(∅ : Finset (Fin m))) F,
        MvPolynomial.C (MvPolynomial.constantCoeff p) = p := fun p => by
      ext e
      have he : e = 0 := by ext ⟨i, hi⟩; exact absurd hi (Finset.notMem_empty i)
      subst he
      simp [MvPolynomial.coeff_C, MvPolynomial.constantCoeff_eq]
    rw [← heq p₁, ← heq p₂] at h ⊢
    simp only [MvPolynomial.aeval_C] at h
    rw [(algebraMap F L).injective h]
  obtain ⟨S, hS_mem, hS_max⟩ := Finset.exists_max_image 𝒞 Finset.card ⟨∅, hempty_mem⟩
  have ht : AlgebraicIndependent F (fun i : S => genL i.1) := (Finset.mem_filter.mp hS_mem).2
  let t : S → L := fun i => genL i.1
  let K_T : IntermediateField F L := IntermediateField.adjoin F (Set.range t)
  -- Every generator genL j is integral over K_T
  have hgen_int : ∀ j : Fin m, IsIntegral K_T (genL j) := by
    intro j
    by_cases hj : j ∈ S
    · have hmem : genL j ∈ K_T := IntermediateField.subset_adjoin F _ ⟨⟨j, hj⟩, rfl⟩
      exact isIntegral_algebraMap (x := (⟨genL j, hmem⟩ : K_T))
    · let S' : Finset (Fin m) := insert j S
      have hS'_not_mem : S' ∉ 𝒞 := by
        intro hmem
        have hle := hS_max S' hmem
        have hcard : S'.card = S.card + 1 := Finset.card_insert_of_notMem hj
        omega
      have hnot_ind : ¬ AlgebraicIndependent F (fun i : S' => genL i.1) := by
        intro hind
        exact hS'_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hind⟩)
      let eOpt : Option S ≃ S' :=
        { toFun := fun o => match o with
            | none => ⟨j, Finset.mem_insert_self j S⟩
            | some i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩
          invFun := fun i => if h : i.1 = j then none
            else some ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
          left_inv := fun o => by
            cases o with
            | none => simp
            | some i =>
              have hne : i.1 ≠ j := fun h => hj (h ▸ i.2)
              simp [hne]
          right_inv := fun i => by
            by_cases h : i.1 = j
            · ext; simp [h]
            · ext; simp [h] }
      have hnot_opt : ¬ AlgebraicIndependent F (fun o : Option S => o.elim (genL j) t) := by
        intro hopt
        apply hnot_ind
        have hcomp : (fun i : S' => genL i.1) = (fun o : Option S => o.elim (genL j) t) ∘ eOpt.symm := by
          ext i
          dsimp [eOpt, t]
          split_ifs with h
          · simp [h]
          · rfl
        rw [hcomp]
        exact hopt.comp eOpt.symm eOpt.symm.injective
      have hnot_trans : ¬ Transcendental (Algebra.adjoin F (Set.range t)) (genL j) := by
        rwa [← ht.option_iff_transcendental (genL j)]
      have halg_sub : IsAlgebraic (Algebra.adjoin F (Set.range t)) (genL j) := by
        by_contra hnot
        exact hnot_trans hnot
      have halg_K : IsAlgebraic K_T (genL j) :=
        IntermediateField.isAlgebraic_adjoin_iff.mpr halg_sub
      exact isAlgebraic_iff_isIntegral.mp halg_K
  -- L is finite-dimensional over K_T
  have hL_fin : FiniteDimensional K_T L := by
    let M : IntermediateField K_T L :=
      ⨆ j : Fin m, IntermediateField.adjoin K_T ({genL j} : Set L)
    have hM_fin : FiniteDimensional K_T M := by
      have : ∀ j : Fin m, FiniteDimensional K_T (IntermediateField.adjoin K_T ({genL j} : Set L)) :=
        fun j => IntermediateField.adjoin.finiteDimensional (hgen_int j)
      exact IntermediateField.finiteDimensional_iSup_of_finite
    have hM_top : M = ⊤ := by
      refine top_unique fun x _ => ?_
      have hx_mem : (x : E) ∈ L := x.2
      let M_E : IntermediateField F E := (M.restrictScalars F).map L.val
      have hL_le : L ≤ M_E := by
        refine IntermediateField.adjoin_le_iff.mpr ?_
        rintro _ ⟨j, rfl⟩
        refine ⟨genL j, ?_, rfl⟩
        have hle_j : IntermediateField.adjoin K_T ({genL j} : Set L) ≤ M :=
          le_iSup (fun i : Fin m => IntermediateField.adjoin K_T ({genL i} : Set L)) j
        exact hle_j (IntermediateField.subset_adjoin K_T _ (Set.mem_singleton (genL j)))
      obtain ⟨y, hyM, hyEq⟩ := hL_le hx_mem
      have hyx : y = x := Subtype.ext hyEq
      rwa [← hyx]
    have htop_fin : FiniteDimensional K_T (⊤ : IntermediateField K_T L) := hM_top ▸ hM_fin
    exact (IntermediateField.topEquiv (F := K_T) (E := L)).toLinearEquiv.finiteDimensional
  -- Any F-linearly independent family in L' = algebraicClosure F L is K_T-linearly independent in L
  let L' : IntermediateField F L := _root_.algebraicClosure F L
  have hli_transfer : ∀ {n : ℕ} (y : Fin n → L'),
      LinearIndependent F y → LinearIndependent K_T (fun i : Fin n => (y i : L)) := by
    intro n y hy
    rw [Fintype.linearIndependent_iff]
    intro c hc i₀
    have hval : ∑ i : Fin n, (c i : L) * (y i : L) = 0 := by
      simpa [Algebra.smul_def] using hc
    choose u v hv hc_eq using fun i : Fin n =>
      exists_div_of_mem_intermediateField_adjoin (c i).2
    let w : Fin n → Algebra.adjoin F (Set.range t) := fun i =>
      u i * ∏ j ∈ Finset.univ.erase i, v j
    have hw_sum : ∑ i : Fin n, (w i : L) * (y i : L) = 0 := by
      have hmul : (∏ j : Fin n, (v j : L)) * (∑ i : Fin n, (c i : L) * (y i : L)) = 0 := by
        rw [hval, mul_zero]
      rw [Finset.mul_sum] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsplit : (∏ j : Fin n, (v j : L)) = (v i : L) * ∏ j ∈ Finset.univ.erase i, (v j : L) :=
        (Finset.mul_prod_erase Finset.univ (fun j : Fin n => (v j : L)) (Finset.mem_univ i)).symm
      rw [hc_eq i, hsplit]
      have hcoe_w : (w i : L) = (u i : L) * ∏ j ∈ Finset.univ.erase i, (v j : L) := by
        simp [w]
      rw [hcoe_w]
      have hv_ne : (v i : L) ≠ 0 := hv i
      calc
        (u i : L) * (∏ j ∈ Finset.univ.erase i, (v j : L)) * (y i : L)
            = (∏ j ∈ Finset.univ.erase i, (v j : L)) * ((v i : L) * ((u i : L) / (v i : L))) * (y i : L) := by
              rw [mul_div_cancel₀ _ hv_ne]; ring
        _ = (v i : L) * (∏ j ∈ Finset.univ.erase i, (v j : L)) * ((u i : L) / (v i : L) * (y i : L)) := by
              ring
    -- Lift each w i ∈ Algebra.adjoin F (range t) to a polynomial P i ∈ MvPolynomial S F
    have hw_range : ∀ i : Fin n, ∃ P : MvPolynomial S F, MvPolynomial.aeval t P = (w i : L) := by
      intro i
      have hmem : (w i : L) ∈ (MvPolynomial.aeval (R := F) t).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact (w i).2
      exact hmem
    choose P hP using hw_range
    let Q : MvPolynomial S L' :=
      ∑ i : Fin n, MvPolynomial.C (y i) * (P i).map (algebraMap F L')
    have hQ_eval : MvPolynomial.aeval (R := L') t Q = 0 := by
      unfold Q
      rw [map_sum]
      have hterm : ∀ i : Fin n,
          MvPolynomial.aeval (R := L') t (MvPolynomial.C (y i) * (P i).map (algebraMap F L')) =
            (w i : L) * (y i : L) := by
        intro i
        rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_map_algebraMap, hP i, mul_comm]
        rfl
      simp_rw [hterm]
      exact hw_sum
    have ht_L' : AlgebraicIndependent L' t := ht.algebraicClosure
    have hQ0 : Q = 0 := by
      rw [algebraicIndependent_iff_injective_aeval] at ht_L'
      exact ht_L' (by rw [hQ_eval, map_zero])
    have hP0 : P i₀ = 0 := by
      ext e
      have hcoeff : Q.coeff e = 0 := by rw [hQ0]; simp
      unfold Q at hcoeff
      rw [MvPolynomial.coeff_sum] at hcoeff
      have hsum_L' : ∑ i : Fin n, (P i).coeff e • y i = 0 := by
        rw [← hcoeff]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm, Algebra.smul_def]
      simpa using Fintype.linearIndependent_iff.mp hy (fun i => (P i).coeff e) hsum_L' i₀
    have hw0 : (w i₀ : L) = 0 := by rw [← hP i₀, hP0, map_zero]
    have hprod_ne : (∏ j ∈ Finset.univ.erase i₀, (v j : L)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hv j
    have hu0 : (u i₀ : L) = 0 := by
      have hcoe_w : (w i₀ : L) = (u i₀ : L) * ∏ j ∈ Finset.univ.erase i₀, (v j : L) := by
        simp [w]
      rw [hcoe_w] at hw0
      exact (mul_eq_zero.mp hw0).resolve_right hprod_ne
    apply Subtype.ext
    change (c i₀ : L) = 0
    rw [hc_eq i₀, hu0, zero_div]
  -- Conclude FiniteDimensional F L' since every F-linearly independent finite subset has size ≤ finrank K_T L
  by_contra hnot_fin
  let b := Module.Basis.ofVectorSpace F L'
  have hinf : Infinite (Module.Basis.ofVectorSpaceIndex F L') := by
    by_contra hnot_inf
    have : Finite (Module.Basis.ofVectorSpaceIndex F L') := not_infinite_iff_finite.mp hnot_inf
    exact hnot_fin (Module.Finite.of_basis b)
  let N : ℕ := Module.finrank K_T L
  let emb := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex F L')
  let y : Fin (N + 1) → L' := fun i => b (emb i.1)
  have hy_li : LinearIndependent F y :=
    b.linearIndependent.comp (fun i : Fin (N + 1) => emb i.1)
      (fun i j hij => Fin.ext (emb.injective hij))
  have hKT_li : LinearIndependent K_T (fun i : Fin (N + 1) => (y i : L)) := hli_transfer y hy_li
  have hcard := hKT_li.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- Lifting `PowerSeries.expand k` to an endomorphism of `FractionRing (PowerSeries Qbar)`. -/
private noncomputable def expandFrac {k : ℕ} (hk : k ≠ 0) : PSFrac →+* PSFrac :=
  IsLocalization.lift (M := nonZeroDivisors (PowerSeries Qbar))
    (g := (algebraMap (PowerSeries Qbar) PSFrac).comp (PowerSeries.expand k hk).toRingHom)
    (by
      intro ⟨h, hh⟩
      have hh_ne : h ≠ 0 := nonZeroDivisors.ne_zero hh
      have hexp_ne : PowerSeries.expand k hk h ≠ 0 := by
        intro h0
        apply hh_ne
        ext n
        have := congrArg (PowerSeries.coeff (k * n)) h0
        rw [PowerSeries.coeff_expand_mul, map_zero] at this
        simpa using this
      exact isUnit_iff_ne_zero.mpr fun h0 =>
        hexp_ne (IsFractionRing.injective (PowerSeries Qbar) PSFrac (by simpa using h0)))

private lemma expandFrac_algebraMap {k : ℕ} (hk : k ≠ 0) (h : PowerSeries Qbar) :
    expandFrac hk (algebraMap (PowerSeries Qbar) PSFrac h) =
      algebraMap (PowerSeries Qbar) PSFrac (PowerSeries.expand k hk h) := by
  unfold expandFrac
  rw [IsLocalization.lift_eq]
  rfl

private lemma expandFrac_iterate_algebraMap {k : ℕ} (hk : k ≠ 0) (h : PowerSeries Qbar) :
    ∀ j : ℕ, (expandFrac hk)^[j] (algebraMap (PowerSeries Qbar) PSFrac h) =
      algebraMap (PowerSeries Qbar) PSFrac (PowerSeries.expand (k ^ j) (pow_ne_zero j hk) h)
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply', expandFrac_iterate_algebraMap hk h j, expandFrac_algebraMap,
      ← PowerSeries.expand_mul]
    congr 1
    ext n
    rw [PowerSeries.coeff_expand, PowerSeries.coeff_expand, pow_succ']

private lemma expand_coe_poly_qbar {k : ℕ} (hk : k ≠ 0) (p : Polynomial Qbar) :
    PowerSeries.expand k hk (p : PowerSeries Qbar) =
      ((p.comp (Polynomial.X ^ k) : Polynomial Qbar) : PowerSeries Qbar) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    simp only [Polynomial.coe_add, map_add, Polynomial.add_comp, ih₁, ih₂]
  | monomial n a =>
    simp only [Polynomial.monomial_comp, Polynomial.coe_monomial, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    rw [PowerSeries.expand_monomial, PowerSeries.monomial_eq_C_mul_X_pow, ← pow_mul, mul_comm k n]

private lemma expandRatFunc_nzd {k : ℕ} (hk : k ≠ 0) :
    nonZeroDivisors (Polynomial Qbar) ≤
      (nonZeroDivisors (RatFunc Qbar)).comap
        ((algebraMap (Polynomial Qbar) (RatFunc Qbar)).comp
          (Polynomial.aeval (Polynomial.X ^ k : Polynomial Qbar)).toRingHom) := by
  intro p hp
  have hp_ne : p ≠ 0 := nonZeroDivisors.ne_zero hp
  have hcomp_ne : p.comp (Polynomial.X ^ k) ≠ 0 := poly_comp_X_pow_ne_zero_qbar hp_ne hk
  have heq : (Polynomial.aeval (Polynomial.X ^ k : Polynomial Qbar)) p =
      p.comp (Polynomial.X ^ k) := by
    rw [Polynomial.aeval_def, Polynomial.comp]
    rfl
  exact mem_nonZeroDivisors_of_ne_zero fun h0 => by
    apply hcomp_ne
    rw [← heq]
    exact IsFractionRing.injective (Polynomial Qbar) (RatFunc Qbar) (by simpa using h0)

/-- Endomorphism `r(z) ↦ r(z^k)` on `RatFunc Qbar`. -/
private noncomputable def expandRatFunc {k : ℕ} (hk : k ≠ 0) : RatFunc Qbar →+* RatFunc Qbar :=
  RatFunc.liftRingHom
    ((algebraMap (Polynomial Qbar) (RatFunc Qbar)).comp
      (Polynomial.aeval (Polynomial.X ^ k : Polynomial Qbar)).toRingHom)
    (expandRatFunc_nzd hk)

private lemma expandFrac_ratFuncToPSFrac {k : ℕ} (hk : k ≠ 0) (r : RatFunc Qbar) :
    expandFrac hk (ratFuncToPSFrac r) = ratFuncToPSFrac (expandRatFunc hk r) := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := Polynomial Qbar) r
  have hq_ne : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hcomp_eq : ∀ f : Polynomial Qbar,
      expandRatFunc hk (algebraMap (Polynomial Qbar) (RatFunc Qbar) f) =
        algebraMap (Polynomial Qbar) (RatFunc Qbar) (f.comp (Polynomial.X ^ k)) := by
    intro f
    have h1 := RatFunc.liftRingHom_algebraMap
      ((algebraMap (Polynomial Qbar) (RatFunc Qbar)).comp
        (Polynomial.aeval (Polynomial.X ^ k : Polynomial Qbar)).toRingHom)
      (expandRatFunc_nzd hk) f
    change expandRatFunc hk (algebraMap (Polynomial Qbar) (RatFunc Qbar) f) = _
    unfold expandRatFunc
    rw [h1]
    change algebraMap (Polynomial Qbar) (RatFunc Qbar)
        (Polynomial.aeval (Polynomial.X ^ k : Polynomial Qbar) f) = _
    congr 1
  rw [map_div₀, map_div₀, map_div₀, map_div₀, hcomp_eq p, hcomp_eq q,
    ratFuncToPSFrac_algebraMap, ratFuncToPSFrac_algebraMap,
    ratFuncToPSFrac_algebraMap, ratFuncToPSFrac_algebraMap,
    expandFrac_algebraMap, expandFrac_algebraMap,
    expand_coe_poly_qbar hk p, expand_coe_poly_qbar hk q]

/-- Every element `g ∈ FractionRing (PowerSeries Qbar)` is a formal Laurent series `z^{-N} * gtilde`
with `gtilde ∈ PowerSeries Qbar`. -/
private lemma exists_X_pow_mul_eq_powerSeries (g : PSFrac) :
    ∃ (N : ℕ) (gtilde : PowerSeries Qbar),
      algebraMap (PowerSeries Qbar) PSFrac (PowerSeries.X ^ N) * g =
        algebraMap (PowerSeries Qbar) PSFrac gtilde := by
  obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := PowerSeries Qbar) g
  have hv_ne : v ≠ 0 := nonZeroDivisors.ne_zero hv
  let N : ℕ := v.order.toNat
  let w : PowerSeries Qbar := v.divXPowOrder
  have hw_const : w.constantCoeff ≠ 0 :=
    PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.not.mpr hv_ne
  have hv_eq : PowerSeries.X ^ N * w = v := PowerSeries.X_pow_order_mul_divXPowOrder
  refine ⟨N, u * w⁻¹, ?_⟩
  have hv_frac_ne : algebraMap (PowerSeries Qbar) PSFrac v ≠ 0 := fun h0 =>
    hv_ne (IsFractionRing.injective (PowerSeries Qbar) PSFrac (by simpa using h0))
  rw [← mul_div_assoc, div_eq_iff hv_frac_ne, ← map_mul, ← map_mul]
  congr 1
  calc
    PowerSeries.X ^ N * u = (PowerSeries.X ^ N * u) * (w * w⁻¹) := by
      rw [PowerSeries.mul_inv_cancel w hw_const, mul_one]
    _ = u * w⁻¹ * (PowerSeries.X ^ N * w) := by ring
    _ = u * w⁻¹ * v := by rw [hv_eq]

/-- **Lemma 2.12(i) / AF17 Lemme 2.2 (`RatFunc Qbar` Form)**:
Assuming `NishiokaAlgebraicMahler`, inside `FractionRing (PowerSeries Qbar)`, every element of the
Mahler field `Qbar(z)(f_1, ..., f_m)` that is algebraic over `Qbar(z)` already belongs to `Qbar(z)`. -/
theorem mahler_field_relAlgClosed_ratFunc
    (hNishioka : NishiokaAlgebraicMahler)
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (b : Polynomial Qbar) (hb : b ≠ 0)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (hB : B.det ≠ 0)
    (f : Fin m → PowerSeries Qbar)
    (hsys : ∀ i : Fin m, (b : PowerSeries Qbar) * f i =
      ∑ j : Fin m, (B i j : PowerSeries Qbar) * PowerSeries.expand k (by omega) (f j)) :
    letI : Algebra (RatFunc Qbar) PSFrac := ratFuncToPSFrac.toAlgebra
    ∀ g ∈ IntermediateField.adjoin (RatFunc Qbar)
        (Set.range fun i : Fin m => algebraMap (PowerSeries Qbar) PSFrac (f i)),
      IsAlgebraic (RatFunc Qbar) g → ∃ r : RatFunc Qbar, ratFuncToPSFrac r = g := by
  classical
  have _ := hm
  have _ := hb
  have hk_ne : k ≠ 0 := by omega
  let _ : Algebra (RatFunc Qbar) PSFrac := ratFuncToPSFrac.toAlgebra
  let f_E : Fin m → PSFrac := fun i => algebraMap (PowerSeries Qbar) PSFrac (f i)
  let L_f : IntermediateField (RatFunc Qbar) PSFrac :=
    IntermediateField.adjoin (RatFunc Qbar) (Set.range f_E)
  -- Step 1: Show σ = expandFrac preserves L_f
  let σ : PSFrac →+* PSFrac := expandFrac hk_ne
  let B_F : Matrix (Fin m) (Fin m) (RatFunc Qbar) :=
    B.map (algebraMap (Polynomial Qbar) (RatFunc Qbar))
  have hBF_det_ne : B_F.det ≠ 0 := by
    have hdet : B_F.det = algebraMap (Polynomial Qbar) (RatFunc Qbar) B.det :=
      (RingHom.map_det (algebraMap (Polynomial Qbar) (RatFunc Qbar)) B).symm
    rw [hdet]
    intro h0
    exact hB (IsFractionRing.injective (Polynomial Qbar) (RatFunc Qbar) (by simpa using h0))
  have hσ_gen_mem : ∀ i : Fin m, σ (f_E i) ∈ L_f := by
    let B_E : Matrix (Fin m) (Fin m) PSFrac := B_F.map ratFuncToPSFrac
    let B_inv_E : Matrix (Fin m) (Fin m) PSFrac := B_F⁻¹.map ratFuncToPSFrac
    have hmul_inv : B_inv_E * B_E = 1 := by
      have h1 : B_F⁻¹ * B_F = 1 := Matrix.nonsing_inv_mul B_F (isUnit_iff_ne_zero.mpr hBF_det_ne)
      have h2 := congrArg (Matrix.map · ratFuncToPSFrac) h1
      rw [Matrix.map_mul] at h2
      have h3 : (1 : Matrix (Fin m) (Fin m) (RatFunc Qbar)).map ratFuncToPSFrac = 1 := by
        ext a c; simp [Matrix.one_apply]
      exact h2.trans h3
    have hsys_E : ∀ a : Fin m,
        ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) b) * f_E a =
          ∑ j : Fin m, B_E a j * σ (f_E j) := by
      intro a
      have h := congrArg (algebraMap (PowerSeries Qbar) PSFrac) (hsys a)
      rw [map_mul, map_sum] at h
      rw [ratFuncToPSFrac_algebraMap, h]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul]
      congr 1
      · simp [B_E, B_F, ratFuncToPSFrac_algebraMap]
      · exact (expandFrac_algebraMap hk_ne (f j)).symm
    intro i
    have hexpr : σ (f_E i) =
        ∑ a : Fin m,
          ratFuncToPSFrac (B_F⁻¹ i a * algebraMap (Polynomial Qbar) (RatFunc Qbar) b) * f_E a := by
      have h1 : σ (f_E i) = ∑ j : Fin m, (B_inv_E * B_E) i j * σ (f_E j) := by
        rw [hmul_inv, Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      rw [h1]
      calc
        ∑ j : Fin m, (B_inv_E * B_E) i j * σ (f_E j)
            = ∑ j : Fin m, ∑ a : Fin m, B_inv_E i a * (B_E a j * σ (f_E j)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Matrix.mul_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ a : Fin m, B_inv_E i a * (∑ j : Fin m, B_E a j * σ (f_E j)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ a : Fin m, B_inv_E i a *
              (ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) b) * f_E a) := by
              refine Finset.sum_congr rfl fun a _ => by rw [← hsys_E a]
        _ = ∑ a : Fin m,
              ratFuncToPSFrac (B_F⁻¹ i a * algebraMap (Polynomial Qbar) (RatFunc Qbar) b) * f_E a := by
              refine Finset.sum_congr rfl fun a _ => by
                simp only [B_inv_E, Matrix.map_apply, map_mul, mul_assoc]
    rw [hexpr]
    refine L_f.sum_mem fun a _ => L_f.mul_mem ?_ (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩)
    exact L_f.algebraMap_mem _
  have hσ_mem_Lf : ∀ x ∈ L_f, σ x ∈ L_f := by
    have hle : L_f.toSubfield ≤ L_f.toSubfield.comap σ := by
      refine IntermediateField.adjoin_le_subfield (RatFunc Qbar) (Set.range f_E) ?_ ?_
      · rintro _ ⟨r, rfl⟩
        change σ (ratFuncToPSFrac r) ∈ L_f
        rw [expandFrac_ratFuncToPSFrac]
        exact L_f.algebraMap_mem _
      · rintro _ ⟨i, rfl⟩
        exact hσ_gen_mem i
    exact fun x hx => hle hx
  -- Step 2: Show σ preserves L' = algebraicClosure (RatFunc Qbar) L_f
  let L' : IntermediateField (RatFunc Qbar) L_f := _root_.algebraicClosure (RatFunc Qbar) L_f
  have hL'_fin : FiniteDimensional (RatFunc Qbar) L' :=
    finiteDimensional_algebraicClosure_adjoin_range f_E
  have hσ_alg : ∀ x : PSFrac, IsAlgebraic (RatFunc Qbar) x → IsAlgebraic (RatFunc Qbar) (σ x) := by
    rintro x ⟨P, hP_ne, hP_eval⟩
    refine ⟨P.map (expandRatFunc hk_ne), ?_, ?_⟩
    · intro h0
      exact hP_ne (Polynomial.map_injective (expandRatFunc hk_ne)
        (expandRatFunc hk_ne).injective (by simpa using h0))
    · have h1 := congrArg σ hP_eval
      rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : σ.comp (algebraMap (RatFunc Qbar) PSFrac) =
          (algebraMap (RatFunc Qbar) PSFrac).comp (expandRatFunc hk_ne) := by
        ext r
        exact expandFrac_ratFuncToPSFrac hk_ne r
      rwa [hcomp] at h1
  have hσ_iter_L' : ∀ (g : PSFrac) (hgL : g ∈ L_f) (hgalg : IsAlgebraic (RatFunc Qbar) g) (j : ℕ),
      σ^[j] g ∈ L_f ∧ IsAlgebraic (RatFunc Qbar) (σ^[j] g) := by
    intro g hgL hgalg j
    induction j with
    | zero => exact ⟨hgL, hgalg⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨hσ_mem_Lf _ ih.1, hσ_alg _ ih.2⟩
  -- Step 3: For g ∈ L' derive a k-Mahler relation, clear denominator to gtilde ∈ PowerSeries Qbar, apply hNishioka
  intro g hgL hgalg
  let M : ℕ := Module.finrank (RatFunc Qbar) L'
  let vec : Fin (M + 1) → L' := fun j =>
    ⟨⟨σ^[j.1] g, (hσ_iter_L' g hgL hgalg j.1).1⟩,
      by
        rw [mem_algebraicClosure_iff]
        exact (isAlgebraic_algHom_iff L_f.val Subtype.val_injective).mp
          (hσ_iter_L' g hgL hgalg j.1).2⟩
  have hnot_li : ¬ LinearIndependent (RatFunc Qbar) vec := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hnot_li
  rcases hnot_li with ⟨q, hq_sum, ⟨j₀, hj₀⟩⟩
  have hq_sum_E : ∑ j : Fin (M + 1), ratFuncToPSFrac (q j) * σ^[j.1] g = 0 := by
    have h1 := congrArg (fun x : L' => (x.1 : PSFrac)) hq_sum
    have h2 : ∑ x : Fin (M + 1), algebraMap (RatFunc Qbar) PSFrac (q x) * σ^[x.1] g = 0 := by
      simpa [vec, Algebra.smul_def] using h1
    exact h2
  -- Clear denominators of q j in Polynomial Qbar
  let Δ : Polynomial Qbar := ∏ j : Fin (M + 1), (q j).denom
  have hΔ_ne : Δ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => RatFunc.denom_ne_zero (q j)
  let r_poly : Fin (M + 1) → Polynomial Qbar := fun j =>
    (q j).num * ∏ i ∈ Finset.univ.erase j, (q i).denom
  have hr_eq : ∀ j : Fin (M + 1),
      algebraMap (Polynomial Qbar) (RatFunc Qbar) (r_poly j) =
        algebraMap (Polynomial Qbar) (RatFunc Qbar) Δ * q j := by
    intro j
    have hΔ_split : Δ = (q j).denom * ∏ i ∈ Finset.univ.erase j, (q i).denom :=
      (Finset.mul_prod_erase Finset.univ (fun i => (q i).denom) (Finset.mem_univ j)).symm
    dsimp only [r_poly]
    rw [hΔ_split, map_mul, map_mul,
      mul_comm (algebraMap (Polynomial Qbar) (RatFunc Qbar) (q j).denom),
      mul_assoc, ratFunc_denom_mul_eq_num (q j), mul_comm]
  have hr_ne : r_poly j₀ ≠ 0 := by
    intro h0
    have h1 : algebraMap (Polynomial Qbar) (RatFunc Qbar) Δ * q j₀ = 0 := by
      rw [← hr_eq j₀, h0, map_zero]
    rcases mul_eq_zero.mp h1 with hΔ0 | hq0
    · exact hΔ_ne (IsFractionRing.injective (Polynomial Qbar) (RatFunc Qbar) (by simpa using hΔ0))
    · exact hj₀ hq0
  have hr_sum : ∑ j : Fin (M + 1),
      ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) (r_poly j)) * σ^[j.1] g = 0 := by
    have h1 : ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) Δ) *
        (∑ j : Fin (M + 1), ratFuncToPSFrac (q j) * σ^[j.1] g) = 0 := by
      rw [hq_sum_E, mul_zero]
    rw [Finset.mul_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hr_eq j, map_mul, mul_assoc]
  -- Clear power-series denominator of g: X^N * g = gtilde ∈ PowerSeries Qbar
  obtain ⟨N, gtilde, hgtilde⟩ := exists_X_pow_mul_eq_powerSeries g
  have hXN_eq : algebraMap (PowerSeries Qbar) PSFrac (PowerSeries.X ^ N) =
      ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) (Polynomial.X ^ N)) := by
    rw [ratFuncToPSFrac_algebraMap, Polynomial.coe_pow, Polynomial.coe_X]
  -- (a) gtilde is algebraic over Polynomial Qbar
  have hgtilde_alg_rat : IsAlgebraic (RatFunc Qbar) (algebraMap (PowerSeries Qbar) PSFrac gtilde) := by
    rw [← hgtilde, hXN_eq]
    have h1 : IsIntegral (RatFunc Qbar)
        (ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) (Polynomial.X ^ N))) :=
      isIntegral_algebraMap
    have h2 : IsIntegral (RatFunc Qbar) g := isAlgebraic_iff_isIntegral.mp hgalg
    exact isAlgebraic_iff_isIntegral.mpr (h1.mul h2)
  have hgtilde_alg_poly : ∃ P : Polynomial (Polynomial Qbar),
      P ≠ 0 ∧ Polynomial.aeval gtilde (P.map (Polynomial.coeToPowerSeries.ringHom (R := Qbar))) = 0 := by
    rcases hgtilde_alg_rat with ⟨P_rat, hPrat_ne, hPrat_eval⟩
    obtain ⟨D, P, hD_ne, hP_map⟩ := exists_clear_denom_poly_ratFunc P_rat
    have hP_ne : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hP_map
      have hD_rat_ne : algebraMap (Polynomial Qbar) (RatFunc Qbar) D ≠ 0 := fun h =>
        hD_ne (IsFractionRing.injective (Polynomial Qbar) (RatFunc Qbar) (by simpa using h))
      have hC_ne : Polynomial.C (algebraMap (Polynomial Qbar) (RatFunc Qbar) D) ≠ 0 :=
        Polynomial.C_ne_zero.mpr hD_rat_ne
      exact (mul_ne_zero hC_ne hPrat_ne) hP_map.symm
    refine ⟨P, hP_ne, ?_⟩
    apply IsFractionRing.injective (PowerSeries Qbar) PSFrac
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    have hcomp' :
        ((algebraMap (PowerSeries Qbar) PSFrac).comp
            (algebraMap (PowerSeries Qbar) (PowerSeries Qbar))).comp
          (Polynomial.coeToPowerSeries.ringHom (R := Qbar)) =
          ratFuncToPSFrac.comp (algebraMap (Polynomial Qbar) (RatFunc Qbar)) :=
      RingHom.ext fun p => (ratFuncToPSFrac_algebraMap p).symm
    rw [hcomp', ← Polynomial.eval₂_map, hP_map, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) D) *
        Polynomial.aeval (algebraMap (PowerSeries Qbar) PSFrac gtilde) P_rat = 0
    rw [hPrat_eval, mul_zero]
  -- (b) gtilde satisfies a nontrivial k-Mahler equation over Polynomial Qbar
  have hgtilde_mahler : ∃ (m' : ℕ) (r : Fin (m' + 1) → Polynomial Qbar),
      (∃ j, r j ≠ 0) ∧
      ∑ j : Fin (m' + 1), (r j : PowerSeries Qbar) *
        PowerSeries.expand (k ^ j.1) (pow_ne_zero j.1 hk_ne) gtilde = 0 := by
    let r' : Fin (M + 1) → Polynomial Qbar := fun j =>
      r_poly j * Polynomial.X ^ (N * k ^ M - N * k ^ j.1)
    refine ⟨M, r', ⟨j₀, mul_ne_zero hr_ne (pow_ne_zero _ Polynomial.X_ne_zero)⟩, ?_⟩
    apply IsFractionRing.injective (PowerSeries Qbar) PSFrac
    rw [map_zero, map_sum]
    have hiter_X : ∀ j : ℕ,
        σ^[j] (algebraMap (PowerSeries Qbar) PSFrac (PowerSeries.X ^ N)) =
          ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) (Polynomial.X ^ (N * k ^ j))) := by
      intro j
      rw [expandFrac_iterate_algebraMap hk_ne, map_pow, PowerSeries.expand_X, ← pow_mul,
        mul_comm (k ^ j) N, ratFuncToPSFrac_algebraMap, Polynomial.coe_pow, Polynomial.coe_X]
    have hiter_gt : ∀ j : ℕ,
        algebraMap (PowerSeries Qbar) PSFrac (PowerSeries.expand (k ^ j) (pow_ne_zero j hk_ne) gtilde) =
          ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) (Polynomial.X ^ (N * k ^ j))) *
            σ^[j] g := by
      intro j
      rw [← expandFrac_iterate_algebraMap hk_ne, ← hgtilde]
      have hmul : σ^[j] (algebraMap (PowerSeries Qbar) PSFrac (PowerSeries.X ^ N) * g) =
          σ^[j] (algebraMap (PowerSeries Qbar) PSFrac (PowerSeries.X ^ N)) * σ^[j] g := by
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', ih, map_mul]
      rw [hmul, hiter_X j]
    have hle_exp : ∀ j : Fin (M + 1), N * k ^ j.1 ≤ N * k ^ M := fun j =>
      Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.mp j.2))
    have hsum_eq :
        ∑ j : Fin (M + 1), algebraMap (PowerSeries Qbar) PSFrac
            ((r' j : PowerSeries Qbar) *
              PowerSeries.expand (k ^ j.1) (pow_ne_zero j.1 hk_ne) gtilde) =
          ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) (Polynomial.X ^ (N * k ^ M))) *
            ∑ j : Fin (M + 1),
              ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) (r_poly j)) * σ^[j.1] g := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, ← ratFuncToPSFrac_algebraMap, hiter_gt j.1]
      dsimp only [r']
      have hpow_eq : Polynomial.X ^ (N * k ^ M - N * k ^ j.1) * Polynomial.X ^ (N * k ^ j.1) =
          (Polynomial.X ^ (N * k ^ M) : Polynomial Qbar) := by
        rw [← pow_add, Nat.sub_add_cancel (hle_exp j)]
      have h1 := congrArg (fun p : Polynomial Qbar =>
        ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) p)) hpow_eq
      simp only [map_mul] at h1
      calc
        ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) (r_poly j *
              Polynomial.X ^ (N * k ^ M - N * k ^ j.1))) *
            (ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar)
              (Polynomial.X ^ (N * k ^ j.1))) * σ^[j.1] g)
            = ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) (r_poly j)) *
                (ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar)
                  (Polynomial.X ^ (N * k ^ M - N * k ^ j.1))) *
                 ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar)
                  (Polynomial.X ^ (N * k ^ j.1)))) * σ^[j.1] g := by
              simp only [map_mul]; ring
        _ = ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar)
                (Polynomial.X ^ (N * k ^ M))) *
              (ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) (r_poly j)) *
                σ^[j.1] g) := by
              rw [h1]; ring
    rw [hsum_eq, hr_sum, mul_zero]
  -- (c) Apply NishiokaAlgebraicMahler to gtilde and deduce g ∈ ratFuncToPSFrac.range
  obtain ⟨p, q_res, hq_ne, hq_eq⟩ := hNishioka k hk gtilde hgtilde_alg_poly hgtilde_mahler
  let denom_poly : Polynomial Qbar := q_res * Polynomial.X ^ N
  have hdenom_ne : denom_poly ≠ 0 := mul_ne_zero hq_ne (pow_ne_zero N Polynomial.X_ne_zero)
  refine ⟨algebraMap (Polynomial Qbar) (RatFunc Qbar) p /
      algebraMap (Polynomial Qbar) (RatFunc Qbar) denom_poly, ?_⟩
  have hdenom_E_ne : ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) denom_poly) ≠ 0 := by
    intro h0
    have h1 : algebraMap (Polynomial Qbar) (RatFunc Qbar) denom_poly = 0 :=
      ratFuncToPSFrac.injective (h0.trans (map_zero ratFuncToPSFrac).symm)
    exact hdenom_ne (IsFractionRing.injective (Polynomial Qbar) (RatFunc Qbar)
      (h1.trans (map_zero _).symm))
  rw [map_div₀, div_eq_iff hdenom_E_ne]
  have hq_E := congrArg (algebraMap (PowerSeries Qbar) PSFrac) hq_eq
  rw [map_mul, ← hgtilde, hXN_eq, ← ratFuncToPSFrac_algebraMap, ← ratFuncToPSFrac_algebraMap] at hq_E
  calc
    ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) p)
        = ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) q_res) *
            (ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) (Polynomial.X ^ N)) * g) :=
          hq_E.symm
    _ = g * ratFuncToPSFrac (algebraMap (Polynomial Qbar) (RatFunc Qbar) denom_poly) := by
          simp only [denom_poly, map_mul]
          ring

/-- **Lemma 2.12(i) / AF17 Lemme 2.2 (`K_rat`-Subfield Form)**:
Inside `FractionRing (PowerSeries Qbar)`, let `K_rat = ratFuncSubfieldPSFrac` be the image of
`RatFunc Qbar` and `L_f = IntermediateField.adjoin K_rat (range f)`. Assuming
`NishiokaAlgebraicMahler`, every element `g ∈ L_f` that is algebraic over `K_rat` belongs to
`K_rat`. -/
theorem mahler_field_relAlgClosed
    (hNishioka : NishiokaAlgebraicMahler)
    {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (b : Polynomial Qbar) (hb : b ≠ 0)
    (B : Matrix (Fin m) (Fin m) (Polynomial Qbar)) (hB : B.det ≠ 0)
    (f : Fin m → PowerSeries Qbar)
    (hsys : ∀ i : Fin m, (b : PowerSeries Qbar) * f i =
      ∑ j : Fin m, (B i j : PowerSeries Qbar) * PowerSeries.expand k (by omega) (f j)) :
    ∀ g ∈ IntermediateField.adjoin ratFuncSubfieldPSFrac
        (Set.range fun i : Fin m => algebraMap (PowerSeries Qbar) PSFrac (f i)),
      IsAlgebraic ratFuncSubfieldPSFrac g → g ∈ ratFuncSubfieldPSFrac := by
  let _ : Algebra (RatFunc Qbar) PSFrac := ratFuncToPSFrac.toAlgebra
  intro g hgL hgalg
  have hgL_rat : g ∈ IntermediateField.adjoin (RatFunc Qbar)
      (Set.range fun i : Fin m => algebraMap (PowerSeries Qbar) PSFrac (f i)) := by
    have hle : (IntermediateField.adjoin ratFuncSubfieldPSFrac
          (Set.range fun i : Fin m => algebraMap (PowerSeries Qbar) PSFrac (f i))).toSubfield ≤
        (IntermediateField.adjoin (RatFunc Qbar)
          (Set.range fun i : Fin m => algebraMap (PowerSeries Qbar) PSFrac (f i))).toSubfield := by
      refine IntermediateField.adjoin_le_subfield ratFuncSubfieldPSFrac
        (Set.range fun i : Fin m => algebraMap (PowerSeries Qbar) PSFrac (f i)) ?_ ?_
      · rintro _ ⟨⟨_, ⟨r, rfl⟩⟩, rfl⟩
        exact IntermediateField.algebraMap_mem _ r
      · rintro _ ⟨i, rfl⟩
        exact IntermediateField.subset_adjoin (RatFunc Qbar) _ ⟨i, rfl⟩
    exact hle hgL
  have hgalg_rat : IsAlgebraic (RatFunc Qbar) g := by
    rcases hgalg with ⟨P, hP_ne, hP_eval⟩
    let e : RatFunc Qbar ≃+* ratFuncSubfieldPSFrac :=
      RingEquiv.ofBijective
        (ratFuncToPSFrac.codRestrict ratFuncSubfieldPSFrac fun r => ⟨r, rfl⟩)
        ⟨fun r₁ r₂ h => ratFuncToPSFrac.injective (congrArg Subtype.val h),
         fun ⟨_, r, hr⟩ => ⟨r, Subtype.ext hr⟩⟩
    refine ⟨P.map e.symm.toRingHom, ?_, ?_⟩
    · intro h0
      exact hP_ne (Polynomial.map_injective e.symm.toRingHom e.symm.injective (by simpa using h0))
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap (RatFunc Qbar) PSFrac).comp e.symm.toRingHom =
          algebraMap ratFuncSubfieldPSFrac PSFrac := by
        ext ⟨_, r, rfl⟩
        change ratFuncToPSFrac (e.symm (e r)) = ratFuncToPSFrac r
        rw [e.symm_apply_apply]
      rw [hcomp]
      exact hP_eval
  obtain ⟨r, rfl⟩ := mahler_field_relAlgClosed_ratFunc hNishioka hk hm b hb B hB f hsys g hgL_rat hgalg_rat
  exact ⟨r, rfl⟩

/-- Helper: if two polynomials over an `R`-algebra have all coefficients integral over `R`, then
their product also has all coefficients integral over `R`. -/
private lemma isIntegral_coeff_mul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {f g : Polynomial A}
    (hf : ∀ i, IsIntegral R (f.coeff i)) (hg : ∀ i, IsIntegral R (g.coeff i)) (n : ℕ) :
    IsIntegral R ((f * g).coeff n) := by
  rw [Polynomial.coeff_mul]
  have hsum : ∀ (s : Finset (ℕ × ℕ)),
      IsIntegral R (∑ ab ∈ s, f.coeff ab.1 * g.coeff ab.2) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using (isIntegral_zero : IsIntegral R (0 : A))
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact ((hf a.1).mul (hg a.2)).add ih
  exact hsum (Finset.antidiagonal n)

/-- Helper: if every element of a multiset `S` in an `R`-algebra is integral over `R`, then every
coefficient of `∏_{a ∈ S} (X - C a)` is integral over `R`. -/
private lemma isIntegral_coeff_multiset_prod_X_sub_C {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (S : Multiset A) (hS : ∀ a ∈ S, IsIntegral R a) :
    ∀ n : ℕ, IsIntegral R ((S.map fun a => Polynomial.X - Polynomial.C a).prod.coeff n) := by
  induction S using Multiset.induction_on with
  | empty =>
    intro n
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coeff_one]
    split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  | cons a s ih =>
    intro n
    rw [Multiset.map_cons, Multiset.prod_cons]
    have ha : IsIntegral R a := hS a (Multiset.mem_cons_self a s)
    have hlin : ∀ i : ℕ, IsIntegral R ((Polynomial.X - Polynomial.C a).coeff i) := by
      intro i
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      have h1 : IsIntegral R (if 1 = i then (1 : A) else 0) := by
        split_ifs
        · exact isIntegral_one
        · exact isIntegral_zero
      have h2 : IsIntegral R (if i = 0 then a else 0) := by
        split_ifs
        · exact ha
        · exact isIntegral_zero
      exact h1.sub h2
    exact isIntegral_coeff_mul hlin (ih fun b hb => hS b (Multiset.mem_cons_of_mem hb)) n

/-- **Lemma 2.12(ii) (Linear Disjointness from Relative Algebraic Closure)**:
Let `K₀ ≤ L₁` be subfields of a field `ℱ` such that `K₀` is relatively algebraically closed in
`L₁` (`∀ x ∈ L₁, IsAlgebraic K₀ x → x ∈ K₀`), and let `ψ : ℱ` be algebraic over `K₀` of degree
`δ = (minpoly K₀ ψ).natDegree`. Then `1, ψ, ..., ψ^{δ-1}` are `L₁`-linearly independent in `ℱ`. -/
theorem linear_indep_of_relAlgClosed_simple_ext {ℱ : Type*} [Field ℱ]
    (K₀ L₁ : Subfield ℱ) (hKL : K₀ ≤ L₁)
    (hrel : ∀ x : ℱ, x ∈ L₁ → IsAlgebraic K₀ x → x ∈ K₀)
    {ψ : ℱ} (hψ : IsAlgebraic K₀ ψ) :
    LinearIndependent L₁ (fun r : Fin (minpoly K₀ ψ).natDegree => ψ ^ r.1) := by
  classical
  let incl : K₀ →+* L₁ := Subfield.inclusion hKL
  let _ : Algebra K₀ L₁ := incl.toAlgebra
  have _ : IsScalarTower K₀ L₁ ℱ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let P : Polynomial K₀ := minpoly K₀ ψ
  have hψ_int : IsIntegral K₀ ψ := isAlgebraic_iff_isIntegral.mp hψ
  have hP_monic : P.Monic := minpoly.monic hψ_int
  have hP_eval : Polynomial.aeval ψ P = 0 := minpoly.aeval K₀ ψ
  have hψ_L₁ : IsIntegral L₁ ψ := hψ_int.tower_top
  let Q : Polynomial L₁ := minpoly L₁ ψ
  have hQ_monic : Q.Monic := minpoly.monic hψ_L₁
  have hQ_dvd : Q ∣ P.map incl := by
    refine minpoly.dvd L₁ ψ ?_
    change Polynomial.aeval ψ (P.map (algebraMap K₀ L₁)) = 0
    rw [Polynomial.aeval_map_algebraMap]
    exact hP_eval
  -- Show every coefficient of Q (viewed in ℱ) is algebraic over K₀ by splitting Q in AlgebraicClosure ℱ
  have hQ_coeff_alg : ∀ i : ℕ, IsAlgebraic K₀ (Q.coeff i : ℱ) := by
    let Ω := AlgebraicClosure ℱ
    let Q_Ω : Polynomial Ω := Q.map (algebraMap L₁ Ω)
    let P_Ω : Polynomial Ω := P.map (algebraMap K₀ Ω)
    have hQΩ_monic : Q_Ω.Monic := hQ_monic.map _
    have hQΩ_dvd : Q_Ω ∣ P_Ω := by
      rcases hQ_dvd with ⟨R, hR⟩
      refine ⟨R.map (algebraMap L₁ Ω), ?_⟩
      have h1 := congrArg (Polynomial.map (algebraMap L₁ Ω)) hR
      rw [Polynomial.map_mul, Polynomial.map_map] at h1
      have hcomp : (algebraMap L₁ Ω).comp incl = algebraMap K₀ Ω := by
        ext x; rfl
      rw [hcomp] at h1
      exact h1
    have hQΩ_splits : Q_Ω.Splits := IsAlgClosed.splits Q_Ω
    have hQΩ_prod : Q_Ω = (Q_Ω.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
      hQΩ_splits.eq_prod_roots_of_monic hQΩ_monic
    have hroots_int : ∀ a ∈ Q_Ω.roots, IsIntegral K₀ a := by
      intro a ha
      have ha_root : Q_Ω.eval a = 0 := (Polynomial.mem_roots hQΩ_monic.ne_zero).mp ha
      rcases hQΩ_dvd with ⟨R, hR⟩
      have hP_a : P_Ω.eval a = 0 := by
        rw [hR, Polynomial.eval_mul, ha_root, zero_mul]
      have hP_aeval : Polynomial.aeval a P = 0 := by
        rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact isAlgebraic_iff_isIntegral.mp ⟨P, hP_monic.ne_zero, hP_aeval⟩
    intro i
    have hcoeff_int : IsIntegral K₀ (Q_Ω.coeff i) := by
      rw [hQΩ_prod]
      exact isIntegral_coeff_multiset_prod_X_sub_C Q_Ω.roots hroots_int i
    have hcoeff_eq : Q_Ω.coeff i = algebraMap ℱ Ω (Q.coeff i : ℱ) := by
      rw [Polynomial.coeff_map]
      rfl
    rw [hcoeff_eq] at hcoeff_int
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom K₀ ℱ Ω)
      (algebraMap ℱ Ω).injective).mp (isAlgebraic_iff_isIntegral.mpr hcoeff_int)
  -- Descend Q to Q₀ ∈ K₀[T] using relative algebraic closure hrel
  have hQ_coeff_mem : ∀ i : ℕ, (Q.coeff i : ℱ) ∈ K₀ := fun i =>
    hrel (Q.coeff i : ℱ) (Q.coeff i).2 (hQ_coeff_alg i)
  let Q₀ : Polynomial K₀ :=
    ∑ i ∈ Q.support, Polynomial.monomial i ⟨(Q.coeff i : ℱ), hQ_coeff_mem i⟩
  have hQ₀_map : Q₀.map incl = Q := by
    ext n
    rw [Polynomial.coeff_map]
    have hQ₀_coeff : Q₀.coeff n =
        if n ∈ Q.support then ⟨(Q.coeff n : ℱ), hQ_coeff_mem n⟩ else 0 := by
      unfold Q₀
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      by_cases hn : n ∈ Q.support
      · rw [ite_eq_left hn, Finset.sum_eq_single n]
        · simp
        · intro i _ hin; simp [hin]
        · intro hnot; exact absurd hn hnot
      · rw [ite_eq_right hn, Finset.sum_eq_zero]
        intro i hi
        have hin : i ≠ n := fun h => hn (h ▸ hi)
        simp [hin]
    rw [hQ₀_coeff]
    by_cases hn : n ∈ Q.support
    · rw [ite_eq_left hn]
      rfl
    · rw [ite_eq_right hn, map_zero, Polynomial.notMem_support_iff.mp hn]
  have hQ₀_eval : Polynomial.aeval ψ Q₀ = 0 := by
    have h : Polynomial.aeval ψ Q = 0 := minpoly.aeval L₁ ψ
    rw [← hQ₀_map] at h
    change Polynomial.aeval ψ (Q₀.map (algebraMap K₀ L₁)) = 0 at h
    rwa [Polynomial.aeval_map_algebraMap] at h
  have hP_dvd_Q₀ : P ∣ Q₀ := minpoly.dvd K₀ ψ hQ₀_eval
  have hP_dvd_Q : P.map incl ∣ Q := by
    rw [← hQ₀_map]
    exact Polynomial.map_dvd incl hP_dvd_Q₀
  have hQ_eq : Q = P.map incl :=
    Polynomial.eq_of_monic_of_associated hQ_monic (hP_monic.map incl)
      (associated_of_dvd_dvd hQ_dvd hP_dvd_Q)
  have hQ_deg : Q.natDegree = P.natDegree := by
    rw [hQ_eq, hP_monic.natDegree_map]
  -- Conclude L₁-linear independence of 1, ψ, ..., ψ^{δ-1}
  rw [Fintype.linearIndependent_iff]
  intro c hc r₀
  let f : Polynomial L₁ := ∑ r : Fin P.natDegree, Polynomial.C (c r) * Polynomial.X ^ r.1
  have hf_eval : Polynomial.aeval ψ f = 0 := by
    unfold f
    rw [map_sum]
    have hsum : ∑ r : Fin P.natDegree, Polynomial.aeval ψ (Polynomial.C (c r) * Polynomial.X ^ r.1) =
        ∑ r : Fin P.natDegree, c r • ψ ^ r.1 := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]
    rw [hsum, hc]
  have hdvd : Q ∣ f := minpoly.dvd L₁ ψ hf_eval
  have hf0 : f = 0 := by
    by_contra hf_ne
    have hle : Q.natDegree ≤ f.natDegree := Polynomial.natDegree_le_of_dvd hdvd hf_ne
    have hf_lt : f.natDegree < P.natDegree := by
      have hcoeff_zero : ∀ n : ℕ, P.natDegree ≤ n → f.coeff n = 0 := by
        intro n hn
        unfold f
        rw [← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        have hne : n ≠ r.1 := by omega
        simp [hne]
      by_contra hge
      push Not at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne (hcoeff_zero f.natDegree hge)
    omega
  have hcoeff := congrArg (fun p : Polynomial L₁ => p.coeff r₀.1) hf0
  rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hcoeff
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
  have hsingle : (∑ r : Fin P.natDegree, if r₀.1 = r.1 then c r else 0) = c r₀ := by
    rw [Finset.sum_eq_single r₀]
    · simp
    · intro r _ hne
      have : r₀.1 ≠ r.1 := fun h => hne (Fin.ext h.symm)
      simp [this]
    · intro hnot
      exact absurd (Finset.mem_univ r₀) hnot
  exact hsingle.symm.trans hcoeff

/-- Convenience wrapper of `linear_indep_of_relAlgClosed_simple_ext` for `IntermediateField ℚ ℱ`. -/
theorem linear_indep_of_relAlgClosed_simple_ext_intermediate {ℱ : Type*} [Field ℱ] [Algebra ℚ ℱ]
    (K₀ L₁ : IntermediateField ℚ ℱ) (hKL : K₀ ≤ L₁)
    (hrel : ∀ x : ℱ, x ∈ L₁ → IsAlgebraic K₀ x → x ∈ K₀)
    {ψ : ℱ} (hψ : IsAlgebraic K₀ ψ) :
    LinearIndependent L₁ (fun r : Fin (minpoly K₀ ψ).natDegree => ψ ^ r.1) :=
  linear_indep_of_relAlgClosed_simple_ext K₀.toSubfield L₁.toSubfield hKL hrel hψ

end RelativeAlgClosureAndDisjointness

end DualPlaceMahler
