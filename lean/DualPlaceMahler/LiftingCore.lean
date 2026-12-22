import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Core Algebraic and Ultrametric Lemmas for the p-Adic Mahler Lifting Theorem

This module formalizes the core algebraic and ultrametric lemmas used in the proof of
Theorem 1 (p-Adic Univariate Linear Mahler Lifting Theorem) and Corollary 1.1:

1. `subfield_descent_linear_form` (Corollary 1.1 — Subfield Descent)
2. `coeff_field_index_bound` & `mahler_coeff_mem_subfield`
   (Lemma 2.1 — Finite Generation of Coefficient Field)
3. `eventual_linearity_subspace_chain` & `eventual_linearity_of_poly_embed`
   (Lemma 2.3 — Exact Eventual Linearity of `d(δ₁, δ₂)`)
4. `multideg_doubling_bound` & `multideg_doubling_iter`
   (Lemma 2.4 — Doubling Bound)
5. `column_wise_degree_bound`
   (Lemma 2.5 — Column-Wise Degree Bound under Left Multiplication)
6. `ultrametric_branch_majorant`
   (Lemma 2.7 Core — Ultrametric Implicit Series Majorant Bound)
7. `gaussNorm` properties: `gauss_norm_nonneg`, `gauss_norm_cauchy`, `gauss_norm_add_le`,
   `gauss_norm_mul_le`, `gauss_norm_xi_plus_u_pow` (Step (UB) Core)
-/

namespace DualPlaceMahler

open scoped BigOperators

/-! ### 1. Corollary 1.1 — Subfield Descent -/

section SubfieldDescent

private lemma exists_linearMap_one (K L : Type*) [Field K] [Field L] [Algebra K L] :
    ∃ φ : L →ₗ[K] K, φ 1 = 1 := by
  let S : Submodule K L := Submodule.span K {(1 : L)}
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let e : K ≃ₗ[K] S := LinearEquiv.toSpanNonzeroSingleton K L (1 : L) one_ne_zero
  refine ⟨e.symm.toLinearMap.comp (Submodule.projectionOnto S T hST), ?_⟩
  have h1 : (1 : L) ∈ S := Submodule.subset_span (Set.mem_singleton (1 : L))
  have hproj : Submodule.projectionOnto S T hST (1 : L) = ⟨1, h1⟩ :=
    Submodule.projectionOnto_apply_left hST ⟨1, h1⟩
  change e.symm (Submodule.projectionOnto S T hST (1 : L)) = 1
  rw [hproj]
  apply e.injective
  rw [e.apply_symm_apply]
  ext
  change (1 : L) = (1 : K) • (1 : L)
  simp

private noncomputable def mapPolyLinear {K L : Type*} [Field K] [Field L] [Algebra K L]
    (φ : L →ₗ[K] K) (p : Polynomial L) : Polynomial K :=
  ∑ n ∈ p.support, Polynomial.monomial n (φ (p.coeff n))

private lemma mapPolyLinear_coeff {K L : Type*} [Field K] [Field L] [Algebra K L]
    (φ : L →ₗ[K] K) (p : Polynomial L) (n : ℕ) :
    (mapPolyLinear φ p).coeff n = φ (p.coeff n) := by
  rw [mapPolyLinear, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  by_cases hn : n ∈ p.support
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn
      simp [hbn]
    · intro hnot
      exact absurd hn hnot
  · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ n := fun h => hn (h ▸ hb)
    simp [hne]

private lemma linearMap_mul_algebraMap {K L : Type*} [Field K] [Field L] [Algebra K L]
    (φ : L →ₗ[K] K) (x : L) (c : K) :
    φ (x * algebraMap K L c) = φ x * c := by
  rw [mul_comm x (algebraMap K L c), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma linearMap_algebraMap_of_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    (φ : L →ₗ[K] K) (hφ : φ 1 = 1) (c : K) :
    φ (algebraMap K L c) = c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, hφ, smul_eq_mul, mul_one]

private lemma mapPolyLinear_eval {K L : Type*} [Field K] [Field L] [Algebra K L]
    (φ : L →ₗ[K] K) (p : Polynomial L) (α : K) :
    (mapPolyLinear φ p).eval α = φ (p.eval (algebraMap K L α)) := by
  have hsub : (mapPolyLinear φ p).support ⊆ p.support := by
    intro n hn
    rw [Polynomial.mem_support_iff] at hn ⊢
    rw [mapPolyLinear_coeff] at hn
    intro h0
    exact hn (by rw [h0, map_zero])
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  rw [map_sum]
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [mapPolyLinear_coeff, ← map_pow, linearMap_mul_algebraMap]
  · intro n _ hn
    rw [Polynomial.notMem_support_iff] at hn
    rw [hn, zero_mul]

private lemma coeff_mapPolyLinear_mul {K L : Type*} [Field K] [Field L] [Algebra K L]
    (φ : L →ₗ[K] K) (p : Polynomial L) (g : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (((mapPolyLinear φ p : Polynomial K) : PowerSeries K) * g) =
      φ (PowerSeries.coeff n (((p : PowerSeries L)) * g.map (algebraMap K L))) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [Polynomial.coeff_coe, Polynomial.coeff_coe, PowerSeries.coeff_map,
    mapPolyLinear_coeff, linearMap_mul_algebraMap]

/-- **Corollary 1.1 (Subfield Descent)**: If a vector of power series `f` over a subfield `K ⊆ L`
admits a polynomial linear relation over `L` specializing at `α ∈ K` to `τ ∈ K^m`, then it admits
a polynomial linear relation over `K` with the same specialization at `α`. -/
theorem subfield_descent_linear_form {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m : ℕ} (f : Fin m → PowerSeries K) (α : K) (τ : Fin m → K)
    (Lbar : Fin m → Polynomial L)
    (hrel : ∑ i : Fin m, ((Lbar i : PowerSeries L)) * (f i).map (algebraMap K L) = 0)
    (heval : ∀ i : Fin m, (Lbar i).eval (algebraMap K L α) = algebraMap K L (τ i)) :
    ∃ LbarK : Fin m → Polynomial K,
      (∑ i : Fin m, ((LbarK i : PowerSeries K)) * f i = 0) ∧
      (∀ i : Fin m, (LbarK i).eval α = τ i) := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_one K L
  refine ⟨fun i => mapPolyLinear φ (Lbar i), ?_, ?_⟩
  · apply PowerSeries.ext
    intro n
    rw [map_sum, map_zero]
    have hsum :
        ∑ i : Fin m, PowerSeries.coeff n
          (((mapPolyLinear φ (Lbar i) : Polynomial K) : PowerSeries K) * f i) =
        φ (PowerSeries.coeff n
          (∑ i : Fin m, ((Lbar i : PowerSeries L)) * (f i).map (algebraMap K L))) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => coeff_mapPolyLinear_mul φ (Lbar i) (f i) n
    rw [hsum, hrel, map_zero, map_zero]
  · intro i
    rw [mapPolyLinear_eval, heval i, linearMap_algebraMap_of_one φ hφ]

end SubfieldDescent

/-! ### 2. Lemma 2.1 — Finite Generation of the Coefficient Field -/

section CoeffField

/-- Arithmetic index bound from Lemma 2.1: if `k ≥ 2` and `⌊v / (k - 1)⌋ < s`, then `s + v < k * s`. -/
theorem coeff_field_index_bound {k v s : ℕ} (hk : 2 ≤ k) (hs : v / (k - 1) < s) :
    s + v < k * s := by
  have hk1 : 0 < k - 1 := by omega
  have hv : v < s * (k - 1) := (Nat.div_lt_iff_lt_mul hk1).mp hs
  have hmul : s * k = s + s * (k - 1) := by
    calc
      s * k = s * (1 + (k - 1)) := by congr 1; omega
      _ = s * 1 + s * (k - 1) := Nat.mul_add s 1 (k - 1)
      _ = s + s * (k - 1) := by rw [mul_one]
  rw [mul_comm k s, hmul]
  omega

/-- **Lemma 2.1 (Finite Generation of Coefficient Field)**: If `f` solves a `k`-Mahler system
`X^v * btilde(z) * f(z) = B(z) * f(z^k)` with coefficients of `btilde`, `B` in a subfield `K`,
`btilde(0) ≠ 0`, and initial coefficients `c_s ∈ K^m` for `s ≤ ⌊v / (k - 1)⌋`, then every
coefficient of `f` lies in `K`. -/
theorem mahler_coeff_mem_subfield {L : Type*} [Field L] (K : Subfield L)
    {k m v : ℕ} (hk : 2 ≤ k)
    (btilde : Polynomial L) (hbtilde : ∀ r, btilde.coeff r ∈ K) (hbtilde0 : btilde.coeff 0 ≠ 0)
    (B : Fin m → Fin m → Polynomial L) (hB : ∀ i j r, (B i j).coeff r ∈ K)
    (f : Fin m → PowerSeries L)
    (heq : ∀ i : Fin m,
      (((Polynomial.X ^ v * btilde : Polynomial L) : PowerSeries L)) * f i =
      ∑ j : Fin m, ((B i j : Polynomial L) : PowerSeries L) *
        (PowerSeries.mk fun n => if k ∣ n then PowerSeries.coeff (n / k) (f j) else 0))
    (hbase : ∀ s ≤ v / (k - 1), ∀ i : Fin m, PowerSeries.coeff s (f i) ∈ K) :
    ∀ (s : ℕ) (i : Fin m), PowerSeries.coeff s (f i) ∈ K := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro i
    by_cases hs : s ≤ v / (k - 1)
    · exact hbase s hs i
    · have hs_gt : v / (k - 1) < s := Nat.lt_of_not_ge hs
      have hbound : s + v < k * s := coeff_field_index_bound hk hs_gt
      have hcoeff := congrArg (PowerSeries.coeff (s + v)) (heq i)
      -- Simplify the LHS: [z^{s+v}](z^v * btilde(z) * f_i(z)) = [z^s](btilde(z) * f_i(z))
      have hlhs_shift :
          PowerSeries.coeff (s + v)
            ((((Polynomial.X ^ v * btilde : Polynomial L) : PowerSeries L)) * f i) =
          PowerSeries.coeff s (((btilde : PowerSeries L)) * f i) := by
        rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc]
        exact PowerSeries.coeff_X_pow_mul (((btilde : PowerSeries L)) * f i) v s
      rw [hlhs_shift, PowerSeries.coeff_mul] at hcoeff
      have hmem0 : (0, s) ∈ Finset.antidiagonal s := by
        rw [Finset.mem_antidiagonal, zero_add]
      rw [← Finset.add_sum_erase _ _ hmem0] at hcoeff
      simp only [Polynomial.coeff_coe] at hcoeff
      -- Every remaining term on the LHS has index ab.2 < s, hence belongs to K
      have hrest_mem :
          (∑ ab ∈ (Finset.antidiagonal s).erase (0, s),
            btilde.coeff ab.1 * PowerSeries.coeff ab.2 (f i)) ∈ K := by
        refine K.sum_mem fun ab hab => ?_
        have hne : ab ≠ (0, s) := (Finset.mem_erase.mp hab).1
        have hsum : ab.1 + ab.2 = s := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hab).2
        have hlt : ab.2 < s := by
          by_contra hge
          have hab2 : ab.2 = s := by omega
          have hab1 : ab.1 = 0 := by omega
          exact hne (Prod.ext hab1 hab2)
        exact K.mul_mem (hbtilde ab.1) (ih ab.2 hlt i)
      -- Every term on the RHS has index ℓ = ab.2 / k < s, hence belongs to K
      have hrhs_mem :
          PowerSeries.coeff (s + v)
            (∑ j : Fin m, ((B i j : Polynomial L) : PowerSeries L) *
              (PowerSeries.mk fun n => if k ∣ n then PowerSeries.coeff (n / k) (f j) else 0)) ∈ K := by
        rw [map_sum]
        refine K.sum_mem fun j _ => ?_
        rw [PowerSeries.coeff_mul]
        refine K.sum_mem fun ab hab => ?_
        rw [Polynomial.coeff_coe, PowerSeries.coeff_mk]
        split_ifs with hdvd
        · have hab2_le : ab.2 ≤ s + v := by
            have := Finset.mem_antidiagonal.mp hab
            omega
          have hdiv_lt : ab.2 / k < s :=
            Nat.div_lt_of_lt_mul (lt_of_le_of_lt hab2_le hbound)
          exact K.mul_mem (hB i j ab.1) (ih (ab.2 / k) hdiv_lt j)
        · rw [mul_zero]
          exact K.zero_mem
      -- Solve for coeff s (f i) using btilde.coeff 0 ≠ 0
      have hprod_mem : btilde.coeff 0 * PowerSeries.coeff s (f i) ∈ K := by
        have hsub : btilde.coeff 0 * PowerSeries.coeff s (f i) =
            PowerSeries.coeff (s + v)
              (∑ j : Fin m, ((B i j : Polynomial L) : PowerSeries L) *
                (PowerSeries.mk fun n => if k ∣ n then PowerSeries.coeff (n / k) (f j) else 0)) -
            ∑ ab ∈ (Finset.antidiagonal s).erase (0, s),
              btilde.coeff ab.1 * PowerSeries.coeff ab.2 (f i) :=
          eq_sub_of_add_eq hcoeff
        rw [hsub]
        exact K.sub_mem hrhs_mem hrest_mem
      have hinv : (btilde.coeff 0)⁻¹ ∈ K := K.inv_mem (hbtilde 0)
      have hfinal :
          PowerSeries.coeff s (f i) =
            (btilde.coeff 0)⁻¹ * (btilde.coeff 0 * PowerSeries.coeff s (f i)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hbtilde0, one_mul]
      rw [hfinal]
      exact K.mul_mem hinv hprod_mem

end CoeffField

/-! ### 3. Lemma 2.3 — Exact Eventual Linearity of `d(δ₁, δ₂)` -/

section EventualLinearity

/-- **Lemma 2.3 (Exact Eventual Linearity of Subspace Chain Dimensions)**:
If `V₀ ≤ V₁ ≤ ...` is a chain of finite-dimensional `K`-subspaces with `V (n + 1) = V n + μ(V n)`
whose union `⨆ n, V n` is not finite-dimensional over `K`, then `finrank (V n)` is strictly
increasing and eventually an affine linear function `c1 * n + b1` with slope `c1 ≥ 1`. -/
theorem eventual_linearity_subspace_chain {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (μ : M →ₗ[K] M) (V : ℕ → Submodule K M)
    (hfin : ∀ n, FiniteDimensional K (V n))
    (hstep : ∀ n, V (n + 1) = V n ⊔ (V n).map μ)
    (hinf : ¬ FiniteDimensional K ↥(⨆ n, V n)) :
    ∃ (c1 : ℕ) (b1 : ℤ) (N1 : ℕ), 1 ≤ c1 ∧
      ∀ n ≥ N1, (Module.finrank K (V n) : ℤ) = (c1 : ℤ) * (n : ℤ) + b1 := by
  have hmono : ∀ n, V n ≤ V (n + 1) := fun n => by
    rw [hstep n]
    exact le_sup_left
  have hmono_le : ∀ {a b : ℕ}, a ≤ b → V a ≤ V b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (hmono _)
  let W : ∀ n, Submodule K (V (n + 1)) := fun n => (V n).comap (V (n + 1)).subtype
  let Δ : ℕ → ℕ := fun n => Module.finrank K (V (n + 1)) - Module.finrank K (V n)
  -- Linear equivalence V n ≃ W n and rank-nullity identification Δ n = finrank (V (n + 1) ⧸ W n)
  have hW_finrank : ∀ n, Module.finrank K (W n) = Module.finrank K (V n) := by
    intro n
    let e : V n ≃ₗ[K] W n :=
      { toFun := fun x => ⟨⟨x.1, hmono n x.2⟩, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq.symm
  have hΔ_eq : ∀ n, Module.finrank K (V (n + 1) ⧸ W n) = Δ n := by
    intro n
    have : FiniteDimensional K (V (n + 1)) := hfin (n + 1)
    have hadd := Submodule.finrank_quotient_add_finrank (W n)
    rw [hW_finrank n] at hadd
    dsimp only [Δ]
    omega
  -- Derive strict dimension growth from ¬ FiniteDimensional K ↥(⨆ n, V n):
  -- if finrank (V n) = finrank (V (n + 1)), the chain stabilizes at V n, forcing ⨆ k, V k = V n.
  have hstrict : ∀ n, Module.finrank K (V n) < Module.finrank K (V (n + 1)) := by
    intro n
    have : FiniteDimensional K (V (n + 1)) := hfin (n + 1)
    have : FiniteDimensional K (V (n + 1) ⧸ W n) :=
      Module.Finite.of_surjective (W n).mkQ (Submodule.mkQ_surjective (W n))
    have hadd := Submodule.finrank_quotient_add_finrank (W n)
    rw [hW_finrank n] at hadd
    have hle : Module.finrank K (V n) ≤ Module.finrank K (V (n + 1)) := by omega
    refine lt_of_le_of_ne hle fun heq => ?_
    have hq0 : Module.finrank K (V (n + 1) ⧸ W n) = 0 := by omega
    have hVn_eq : V (n + 1) = V n := by
      refine le_antisymm ?_ (hmono n)
      intro x hx
      by_contra hxnot
      let q : V (n + 1) ⧸ W n := (W n).mkQ ⟨x, hx⟩
      have hq_ne : q ≠ 0 := by
        intro h0
        exact hxnot ((Submodule.Quotient.mk_eq_zero (W n)).mp h0)
      have hli : LinearIndependent K (fun _ : Fin 1 => q) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc i
        have hc0 : c 0 • q = 0 := by simpa using hc
        rcases smul_eq_zero.mp hc0 with hcz | hqz
        · exact (Fin.eq_zero i).symm ▸ hcz
        · exact absurd hqz hq_ne
      have hcard := hli.fintype_card_le_finrank
      rw [Fintype.card_fin, hq0] at hcard
      omega
    have hstab : ∀ j : ℕ, V (n + j) = V n := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← Nat.add_assoc, hstep (n + j), ih, ← hstep n, hVn_eq]
    have hsup_eq : (⨆ k, V k) = V n := by
      refine le_antisymm (iSup_le fun k => ?_) (le_iSup V n)
      by_cases hkn : k ≤ n
      · exact hmono_le hkn
      · have hnk : n ≤ k := Nat.le_of_not_ge hkn
        rw [← Nat.add_sub_of_le hnk, hstab (k - n)]
    rw [hsup_eq] at hinf
    exact hinf (hfin n)
  -- Prove Δ (n + 1) ≤ Δ n via the induced surjection V (n + 1) / W n → V (n + 2) / W (n + 1)
  have hΔ_anti : ∀ n, Δ (n + 1) ≤ Δ n := by
    intro n
    rw [← hΔ_eq n, ← hΔ_eq (n + 1)]
    have : FiniteDimensional K (V (n + 1)) := hfin (n + 1)
    have : FiniteDimensional K (V (n + 1) ⧸ W n) :=
      Module.Finite.of_surjective (W n).mkQ (Submodule.mkQ_surjective (W n))
    have hμ_mem : ∀ x : V (n + 1), μ x.1 ∈ V (n + 2) := fun x => by
      have hx' : μ x.1 ∈ V (n + 1) ⊔ (V (n + 1)).map μ :=
        Submodule.mem_sup_right ⟨x.1, x.2, rfl⟩
      exact (Submodule.ext_iff.mp (hstep (n + 1)) _).mpr hx'
    let μ' : V (n + 1) →ₗ[K] V (n + 2) :=
      LinearMap.codRestrict (V (n + 2)) (μ.comp (V (n + 1)).subtype) hμ_mem
    have hker : W n ≤ LinearMap.ker ((W (n + 1)).mkQ.comp μ') := by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      have hx' : μ x.1 ∈ V n ⊔ (V n).map μ := Submodule.mem_sup_right ⟨x.1, hx, rfl⟩
      exact (Submodule.ext_iff.mp (hstep n) _).mpr hx'
    let φ : (V (n + 1) ⧸ W n) →ₗ[K] (V (n + 2) ⧸ W (n + 1)) :=
      Submodule.liftQ (W n) ((W (n + 1)).mkQ.comp μ') hker
    have hsurj : Function.Surjective φ := by
      intro q
      obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective (W (n + 1)) q
      have hy : y.1 ∈ V (n + 1) ⊔ (V (n + 1)).map μ :=
        (Submodule.ext_iff.mp (hstep (n + 1)) _).mp y.2
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
      refine ⟨(W n).mkQ ⟨x, hx⟩, ?_⟩
      change (W (n + 1)).mkQ (μ' ⟨x, hx⟩) = (W (n + 1)).mkQ y
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      change (μ' ⟨x, hx⟩ - y).1 ∈ V (n + 1)
      have hsub : (μ' ⟨x, hx⟩ - y).1 = -u := by
        change μ x - y.1 = -u
        rw [← huv]
        abel
      rw [hsub]
      exact (V (n + 1)).neg_mem hu
    exact LinearMap.finrank_le_finrank_of_surjective hsurj
  -- Any antitone sequence in ℕ is eventually constant
  have hAnti : Antitone Δ := antitone_nat_of_succ_le hΔ_anti
  have hex : ∃ k : ℕ, ∃ n : ℕ, Δ n = k := ⟨Δ 0, 0, rfl⟩
  classical
  let c1 : ℕ := Nat.find hex
  obtain ⟨N1, hN1⟩ := Nat.find_spec hex
  have hmin : ∀ n, c1 ≤ Δ n := fun n => Nat.find_min' hex ⟨n, rfl⟩
  have hconst : ∀ n ≥ N1, Δ n = c1 := fun n hn =>
    le_antisymm (le_trans (hAnti hn) (le_of_eq hN1)) (hmin n)
  have hc1_pos : 1 ≤ c1 := by
    have hlt := hstrict N1
    have hΔN : Δ N1 = c1 := hN1
    dsimp only [Δ] at hΔN
    omega
  let b1 : ℤ := (Module.finrank K (V N1) : ℤ) - (c1 : ℤ) * (N1 : ℤ)
  refine ⟨c1, b1, N1, hc1_pos, ?_⟩
  intro n hn
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction t with
  | zero =>
    simp [b1]
  | succ t iht =>
    have hge : N1 ≤ N1 + t := Nat.le_add_right N1 t
    have hΔt : Δ (N1 + t) = c1 := hconst (N1 + t) hge
    have hlt : Module.finrank K (V (N1 + t)) < Module.finrank K (V (N1 + t + 1)) :=
      hstrict (N1 + t)
    have hstep_fr :
        Module.finrank K (V (N1 + (t + 1))) = Module.finrank K (V (N1 + t)) + c1 := by
      have h1 : N1 + (t + 1) = N1 + t + 1 := by omega
      rw [h1]
      dsimp only [Δ] at hΔt
      omega
    have iht' := iht hge
    push_cast at iht'
    push_cast [hstep_fr]
    linarith

/-- **Lemma 2.3 (Polynomial-Embedding Specialization)**:
Directly matching `K[z] ↪ M_{δ₁}` from Lemma 2.3: if `K[X]` embeds `K`-linearly into `⨆ n, V n`,
then `⨆ n, V n` is infinite-dimensional and `finrank (V n)` is eventually affine linear with
positive slope `c1 ≥ 1`. -/
theorem eventual_linearity_of_poly_embed {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (μ : M →ₗ[K] M) (V : ℕ → Submodule K M)
    (hfin : ∀ n, FiniteDimensional K (V n))
    (hstep : ∀ n, V (n + 1) = V n ⊔ (V n).map μ)
    (ι : Polynomial K →ₗ[K] M) (hι : Function.Injective ι)
    (hrange : Set.range ι ⊆ (↑(⨆ n, V n) : Set M)) :
    ∃ (c1 : ℕ) (b1 : ℤ) (N1 : ℕ), 1 ≤ c1 ∧
      ∀ n ≥ N1, (Module.finrank K (V n) : ℤ) = (c1 : ℤ) * (n : ℤ) + b1 := by
  refine eventual_linearity_subspace_chain μ V hfin hstep ?_
  intro hfin_sup
  have : FiniteDimensional K ↥(⨆ n, V n) := hfin_sup
  let N : ℕ := Module.finrank K ↥(⨆ n, V n) + 1
  let v : Fin N → ↥(⨆ n, V n) := fun i =>
    ⟨ι (Polynomial.X ^ i.1), hrange ⟨Polynomial.X ^ i.1, rfl⟩⟩
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hval : ∑ i : Fin N, c i • ι (Polynomial.X ^ i.1) = 0 := by
      have := congr_arg Subtype.val hc
      simpa [v] using this
    have hpoly : ∑ i : Fin N, c i • (Polynomial.X ^ i.1 : Polynomial K) = 0 := by
      apply hι
      rw [map_sum, map_zero]
      simpa only [map_smul] using hval
    have hcoeff := congr_arg (fun p : Polynomial K => p.coeff j.1) hpoly
    rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply, Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul_X_pow] at hcoeff
    have hsingle : (∑ i : Fin N, if j.1 = i.1 then c i else 0) = c j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
        simp [hne]
      · intro hnot
        exact absurd (Finset.mem_univ j) hnot
    exact hsingle.symm.trans hcoeff
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

end EventualLinearity

/-! ### 4. Lemma 2.4 — Multidegree Doubling Bound -/

section DoublingBound

/-- The `K`-subspace of polynomials in `MvPolynomial (σ ⊕ Unit) K` of degree at most `δ₁` in each
`Y`-variable (`Sum.inl s`) and at most `δ₂` in the `z`-variable (`Sum.inr ()`). -/
def boundedDegSubspace (K : Type*) [CommSemiring K] (σ : Type*) (δ₁ δ₂ : ℕ) :
    Submodule K (MvPolynomial (σ ⊕ Unit) K) where
  carrier := {P | (∀ s : σ, P.degreeOf (Sum.inl s) ≤ δ₁) ∧ P.degreeOf (Sum.inr ()) ≤ δ₂}
  zero_mem' := by
    simp [MvPolynomial.degreeOf_zero]
  add_mem' := by
    intro P Q hP hQ
    refine ⟨fun s => ?_, ?_⟩
    · exact le_trans (MvPolynomial.degreeOf_add_le _ P Q) (max_le (hP.1 s) (hQ.1 s))
    · exact le_trans (MvPolynomial.degreeOf_add_le _ P Q) (max_le hP.2 hQ.2)
  smul_mem' := by
    intro c P hP
    refine ⟨fun s => ?_, ?_⟩
    · rw [MvPolynomial.smul_eq_C_mul]
      exact le_trans (MvPolynomial.degreeOf_C_mul_le P _ c) (hP.1 s)
    · rw [MvPolynomial.smul_eq_C_mul]
      exact le_trans (MvPolynomial.degreeOf_C_mul_le P _ c) hP.2

/-- The dimension `d(δ₁, δ₂)` of `boundedDegSubspace K σ δ₁ δ₂` modulo an ideal `I`. -/
noncomputable def boundedDegQuotientDim (K : Type*) [Field K] {σ : Type*}
    (I : Ideal (MvPolynomial (σ ⊕ Unit) K)) (δ₁ δ₂ : ℕ) : ℕ :=
  Module.finrank K
    (boundedDegSubspace K σ δ₁ δ₂ ⧸
      (I.restrictScalars K).comap (boundedDegSubspace K σ δ₁ δ₂).subtype)

private lemma degreeOf_monomial_le {R ι : Type*} [CommSemiring R]
    (d : ι →₀ ℕ) (c : R) (v : ι) :
    (MvPolynomial.monomial d c).degreeOf v ≤ d v := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  have hm' : m = d := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  rw [hm']

instance boundedDegSubspace_finiteDimensional (K : Type*) [Field K] (σ : Type*) [Fintype σ]
    (δ₁ δ₂ : ℕ) : FiniteDimensional K (boundedDegSubspace K σ δ₁ δ₂) := by
  classical
  let box : Finset ((σ ⊕ Unit) → ℕ) :=
    Fintype.piFinset fun v =>
      match v with
      | Sum.inl _ => Finset.range (δ₁ + 1)
      | Sum.inr () => Finset.range (δ₂ + 1)
  let D : Finset ((σ ⊕ Unit) →₀ ℕ) := box.image Finsupp.equivFunOnFinite.symm
  let S : Finset (MvPolynomial (σ ⊕ Unit) K) := D.image fun d => MvPolynomial.monomial d (1 : K)
  have hEq : boundedDegSubspace K σ δ₁ δ₂ =
      Submodule.span K (S : Set (MvPolynomial (σ ⊕ Unit) K)) := by
    apply le_antisymm
    · intro P hP
      rw [P.as_sum]
      refine Submodule.sum_mem _ fun d hd => ?_
      have hterm : MvPolynomial.monomial d (P.coeff d) =
          P.coeff d • MvPolynomial.monomial d (1 : K) := by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
      rw [hterm]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rw [Finset.mem_coe]
      refine Finset.mem_image.mpr ⟨d, ?_, rfl⟩
      refine Finset.mem_image.mpr ⟨⇑d, ?_, by simp⟩
      rw [Fintype.mem_piFinset]
      intro v
      cases v with
      | inl s =>
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_iff.mp (hP.1 s)) d hd)
      | inr u =>
        rcases u with ⟨⟩
        rw [Finset.mem_range]
        exact Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_iff.mp hP.2) d hd)
    · rw [Submodule.span_le]
      intro q hq
      rw [Finset.mem_coe, Finset.mem_image] at hq
      obtain ⟨d, hd, rfl⟩ := hq
      rw [Finset.mem_image] at hd
      obtain ⟨f, hf, rfl⟩ := hd
      rw [Fintype.mem_piFinset] at hf
      refine ⟨fun s => ?_, ?_⟩
      · refine le_trans (degreeOf_monomial_le _ _ _) ?_
        have hs := hf (Sum.inl s)
        rw [Finset.mem_range] at hs
        change f (Sum.inl s) ≤ δ₁
        exact Nat.lt_succ_iff.mp hs
      · refine le_trans (degreeOf_monomial_le _ _ _) ?_
        have hz := hf (Sum.inr ())
        rw [Finset.mem_range] at hz
        change f (Sum.inr ()) ≤ δ₂
        exact Nat.lt_succ_iff.mp hz
  exact Module.Finite.iff_fg.mpr ⟨S, hEq.symm⟩

/-- **Lemma 2.4 (Doubling Bound)**: `d(2 δ₁, δ₂) ≤ 2^{|σ|} d(δ₁, δ₂)`. -/
theorem multideg_doubling_bound {K : Type*} [Field K] {σ : Type*} [Fintype σ]
    (I : Ideal (MvPolynomial (σ ⊕ Unit) K)) (δ₁ δ₂ : ℕ) :
    boundedDegQuotientDim K I (2 * δ₁) δ₂ ≤
      2 ^ Fintype.card σ * boundedDegQuotientDim K I δ₁ δ₂ := by
  classical
  let E₁ := boundedDegSubspace K σ δ₁ δ₂
  let E₂ := boundedDegSubspace K σ (2 * δ₁) δ₂
  let I₁ : Submodule K E₁ := (I.restrictScalars K).comap E₁.subtype
  let I₂ : Submodule K E₂ := (I.restrictScalars K).comap E₂.subtype
  let Q₁ := E₁ ⧸ I₁
  let Q₂ := E₂ ⧸ I₂
  -- For each mask ε : σ → Bool, define the shift exponent eExp ε and monomial eMon ε
  let eExp : (σ → Bool) → ((σ ⊕ Unit) →₀ ℕ) := fun ε =>
    Finsupp.equivFunOnFinite.symm fun v =>
      match v with
      | Sum.inl s => if ε s then δ₁ else 0
      | Sum.inr () => 0
  let eMon : (σ → Bool) → MvPolynomial (σ ⊕ Unit) K := fun ε =>
    MvPolynomial.monomial (eExp ε) 1
  -- Multiplication by eMon ε sends E₁ into E₂
  have hmul_mem : ∀ (ε : σ → Bool) (P : E₁), eMon ε * P.1 ∈ E₂ := by
    intro ε P
    refine ⟨fun s => ?_, ?_⟩
    · refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
      have h1 : (eMon ε).degreeOf (Sum.inl s) ≤ δ₁ := by
        refine le_trans (degreeOf_monomial_le _ _ _) ?_
        change (if ε s then δ₁ else 0) ≤ δ₁
        split_ifs <;> omega
      have h2 : P.1.degreeOf (Sum.inl s) ≤ δ₁ := P.2.1 s
      omega
    · refine le_trans (MvPolynomial.degreeOf_mul_le _ _ _) ?_
      have h1 : (eMon ε).degreeOf (Sum.inr ()) ≤ 0 := by
        refine le_trans (degreeOf_monomial_le _ _ _) ?_
        change (0 : ℕ) ≤ 0
        exact le_rfl
      have h2 : P.1.degreeOf (Sum.inr ()) ≤ δ₂ := P.2.2
      omega
  -- Induced K-linear map ψ_ε : Q₁ →ₗ[K] Q₂
  let mulMap : (σ → Bool) → (E₁ →ₗ[K] E₂) := fun ε =>
    { toFun := fun P => ⟨eMon ε * P.1, hmul_mem ε P⟩
      map_add' := fun P Q => Subtype.ext (mul_add (eMon ε) P.1 Q.1)
      map_smul' := fun c P => Subtype.ext (by simp) }
  let ψε : (σ → Bool) → (Q₁ →ₗ[K] Q₂) := fun ε =>
    Submodule.liftQ I₁ (I₂.mkQ.comp (mulMap ε)) (by
      intro P hP
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact I.mul_mem_left (eMon ε) hP)
  -- Assemble ψ : ((σ → Bool) → Q₁) →ₗ[K] Q₂ by summing over ε
  let ψ : ((σ → Bool) → Q₁) →ₗ[K] Q₂ :=
    { toFun := fun g => ∑ ε : σ → Bool, ψε ε (g ε)
      map_add' := fun g h => by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun c g => by
        simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
  -- Prove ψ is surjective by decomposing every P ∈ E₂ by high-degree mask ε
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨P, rfl⟩ := Submodule.mkQ_surjective I₂ q
    let maskOf : ((σ ⊕ Unit) →₀ ℕ) → (σ → Bool) := fun d s => decide (δ₁ < d (Sum.inl s))
    let remExp : ((σ ⊕ Unit) →₀ ℕ) → ((σ ⊕ Unit) →₀ ℕ) := fun d =>
      Finsupp.equivFunOnFinite.symm fun v =>
        match v with
        | Sum.inl s => if δ₁ < d (Sum.inl s) then d (Sum.inl s) - δ₁ else d (Sum.inl s)
        | Sum.inr () => d (Sum.inr ())
    let piece : (σ → Bool) → MvPolynomial (σ ⊕ Unit) K := fun ε =>
      ∑ d ∈ P.1.support.filter (fun d => maskOf d = ε),
        MvPolynomial.monomial (remExp d) (P.1.coeff d)
    have hpiece_mem : ∀ ε, piece ε ∈ E₁ := by
      intro ε
      refine Submodule.sum_mem E₁ fun d hd => ?_
      have hd_supp : d ∈ P.1.support := (Finset.mem_filter.mp hd).1
      refine ⟨fun s => ?_, ?_⟩
      · refine le_trans (degreeOf_monomial_le _ _ _) ?_
        have hds : d (Sum.inl s) ≤ 2 * δ₁ :=
          (MvPolynomial.degreeOf_le_iff.mp (P.2.1 s)) d hd_supp
        change (if δ₁ < d (Sum.inl s) then d (Sum.inl s) - δ₁ else d (Sum.inl s)) ≤ δ₁
        split_ifs <;> omega
      · refine le_trans (degreeOf_monomial_le _ _ _) ?_
        have hdz : d (Sum.inr ()) ≤ δ₂ :=
          (MvPolynomial.degreeOf_le_iff.mp P.2.2) d hd_supp
        change d (Sum.inr ()) ≤ δ₂
        exact hdz
    have hdecomp : P.1 = ∑ ε : σ → Bool, eMon ε * piece ε := by
      rw [P.1.as_sum]
      have hpart :
          ∑ d ∈ P.1.support, MvPolynomial.monomial d (P.1.coeff d) =
          ∑ ε : σ → Bool, ∑ d ∈ P.1.support.filter (fun d => maskOf d = ε),
            MvPolynomial.monomial d (P.1.coeff d) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
      rw [hpart]
      refine Finset.sum_congr rfl fun ε _ => ?_
      dsimp only [piece]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hmask : maskOf d = ε := (Finset.mem_filter.mp hd).2
      dsimp only [eMon]
      rw [MvPolynomial.monomial_mul_monomial, one_mul]
      refine congrArg (fun x => MvPolynomial.monomial x (P.1.coeff d)) ?_
      ext v
      cases v with
      | inl s =>
        have hεs : ε s = decide (δ₁ < d (Sum.inl s)) := by
          rw [← hmask]
        change d (Sum.inl s) =
          (if ε s then δ₁ else 0) +
          (if δ₁ < d (Sum.inl s) then d (Sum.inl s) - δ₁ else d (Sum.inl s))
        rw [hεs]
        by_cases hlt : δ₁ < d (Sum.inl s)
        · simp [hlt]; omega
        · simp [hlt]
      | inr u =>
        rcases u with ⟨⟩
        change d (Sum.inr ()) = 0 + d (Sum.inr ())
        omega
    refine ⟨fun ε => I₁.mkQ ⟨piece ε, hpiece_mem ε⟩, ?_⟩
    change ∑ ε : σ → Bool, I₂.mkQ ⟨eMon ε * piece ε, hmul_mem ε ⟨piece ε, hpiece_mem ε⟩⟩ = I₂.mkQ P
    rw [← map_sum]
    congr 1
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact hdecomp.symm
  -- Compare finranks
  have : FiniteDimensional K Q₁ :=
    Module.Finite.of_surjective I₁.mkQ (Submodule.mkQ_surjective I₁)
  have : Module.Free K Q₁ := Module.Free.of_divisionRing K Q₁
  have hle : Module.finrank K Q₂ ≤ Module.finrank K ((σ → Bool) → Q₁) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  have hdom : Module.finrank K ((σ → Bool) → Q₁) = 2 ^ Fintype.card σ * Module.finrank K Q₁ := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_fun, Fintype.card_bool]
  exact le_trans hle (le_of_eq hdom)

/-- Iterated version of **Lemma 2.4**: `d(2^r δ₁, δ₂) ≤ 2^{r |σ|} d(δ₁, δ₂)`. -/
theorem multideg_doubling_iter {K : Type*} [Field K] {σ : Type*} [Fintype σ]
    (I : Ideal (MvPolynomial (σ ⊕ Unit) K)) (r δ₁ δ₂ : ℕ) :
    boundedDegQuotientDim K I (2 ^ r * δ₁) δ₂ ≤
      2 ^ (r * Fintype.card σ) * boundedDegQuotientDim K I δ₁ δ₂ := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    calc
      boundedDegQuotientDim K I (2 ^ (r + 1) * δ₁) δ₂
          = boundedDegQuotientDim K I (2 * (2 ^ r * δ₁)) δ₂ := by
            congr 1; ring
      _ ≤ 2 ^ Fintype.card σ * boundedDegQuotientDim K I (2 ^ r * δ₁) δ₂ :=
            multideg_doubling_bound I (2 ^ r * δ₁) δ₂
      _ ≤ 2 ^ Fintype.card σ * (2 ^ (r * Fintype.card σ) * boundedDegQuotientDim K I δ₁ δ₂) :=
            Nat.mul_le_mul_left _ ih
      _ = 2 ^ ((r + 1) * Fintype.card σ) * boundedDegQuotientDim K I δ₁ δ₂ := by
            rw [← mul_assoc, ← pow_add]
            congr 2
            ring

end DoublingBound

/-! ### 5. Lemma 2.5 — Column-Wise Degree Bound under Left Multiplication -/

section ColumnWiseDegreeBound

/-- Left multiplication substitution `Y ↦ M * Y`, `z ↦ z` on `R[Y, z]`. -/
noncomputable def leftMulSubst {R : Type*} [CommSemiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) :
    MvPolynomial ((Fin m × Fin m) ⊕ Unit) R →ₐ[R] MvPolynomial ((Fin m × Fin m) ⊕ Unit) R :=
  MvPolynomial.aeval fun v =>
    match v with
    | Sum.inl (i, j) => ∑ t : Fin m, MvPolynomial.C (M i t) * MvPolynomial.X (Sum.inl (t, j))
    | Sum.inr () => MvPolynomial.X (Sum.inr ())

private lemma degreeOf_X_le_one {R ι : Type*} [CommSemiring R] (v w : ι) :
    (MvPolynomial.X v : MvPolynomial ι R).degreeOf w ≤ 1 := by
  classical
  rw [MvPolynomial.X]
  refine le_trans (degreeOf_monomial_le (Finsupp.single v 1) (1 : R) w) ?_
  rw [Finsupp.single_apply]
  split_ifs <;> omega

private lemma leftMulSubst_var_degreeOf_z {R : Type*} [CommSemiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (v : (Fin m × Fin m) ⊕ Unit) :
    (leftMulSubst M (MvPolynomial.X v)).degreeOf (Sum.inr ()) ≤
      match v with | Sum.inl _ => 0 | Sum.inr () => 1 := by
  rw [leftMulSubst, MvPolynomial.aeval_X]
  cases v with
  | inl ij =>
    rcases ij with ⟨i, j⟩
    refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
    rw [Finset.sup_le_iff]
    intro t _
    refine le_trans (MvPolynomial.degreeOf_C_mul_le _ _ _) ?_
    rw [MvPolynomial.degreeOf_X_of_ne (by simp)]
  | inr u =>
    rcases u with ⟨⟩
    exact degreeOf_X_le_one _ _

private lemma leftMulSubst_var_degreeOf_Y {R : Type*} [CommSemiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (t₀ j₀ : Fin m) (v : (Fin m × Fin m) ⊕ Unit) :
    (leftMulSubst M (MvPolynomial.X v)).degreeOf (Sum.inl (t₀, j₀)) ≤
      match v with
      | Sum.inl (_, j) => if j = j₀ then 1 else 0
      | Sum.inr () => 0 := by
  rw [leftMulSubst, MvPolynomial.aeval_X]
  cases v with
  | inl ij =>
    rcases ij with ⟨i, j⟩
    refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
    rw [Finset.sup_le_iff]
    intro t _
    refine le_trans (MvPolynomial.degreeOf_C_mul_le _ _ _) ?_
    by_cases hj : j = j₀
    · simp only [hj, ↓reduceIte]
      exact degreeOf_X_le_one _ _
    · simp only [hj, ↓reduceIte]
      have hne : (Sum.inl (t₀, j₀) : (Fin m × Fin m) ⊕ Unit) ≠ Sum.inl (t, j) := by
        intro h
        exact hj (Prod.mk.inj (Sum.inl.inj h)).2.symm
      rw [MvPolynomial.degreeOf_X_of_ne hne]
  | inr u =>
    rcases u with ⟨⟩
    rw [MvPolynomial.degreeOf_X_of_ne (by simp)]

private lemma leftMulSubst_monomial_degreeOf {R : Type*} [CommSemiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R)
    (d : ((Fin m × Fin m) ⊕ Unit) →₀ ℕ) (c : R) (w : (Fin m × Fin m) ⊕ Unit) :
    (leftMulSubst M (MvPolynomial.monomial d c)).degreeOf w ≤
      ∑ v ∈ d.support, d v * (leftMulSubst M (MvPolynomial.X v)).degreeOf w := by
  have hmono : leftMulSubst M (MvPolynomial.monomial d c) =
      MvPolynomial.C c * ∏ v ∈ d.support, (leftMulSubst M (MvPolynomial.X v)) ^ (d v) := by
    rw [leftMulSubst, MvPolynomial.aeval_monomial, Finsupp.prod]
    simp only [Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one,
      MvPolynomial.aeval_X]
  rw [hmono]
  refine le_trans (MvPolynomial.degreeOf_C_mul_le _ _ _) ?_
  refine le_trans (MvPolynomial.degreeOf_prod_le _ _ _) ?_
  refine Finset.sum_le_sum fun v _ => ?_
  exact MvPolynomial.degreeOf_pow_le w _ (d v)

/-- **Lemma 2.5 (Column-Wise Degree Bound under Left Multiplication)**:
If `P(Y, z)` has degree `≤ δ₁` in each `Y_{i,j}` and degree `≤ δ₂` in `z`, then `P(M Y, z)` has
degree `≤ m * δ₁` in each `Y_{t,j}` and degree `≤ δ₂` in `z`. -/
theorem column_wise_degree_bound {R : Type*} [CommSemiring R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R)
    (P : MvPolynomial ((Fin m × Fin m) ⊕ Unit) R) {δ₁ δ₂ : ℕ}
    (hY : ∀ i j : Fin m, P.degreeOf (Sum.inl (i, j)) ≤ δ₁)
    (hz : P.degreeOf (Sum.inr ()) ≤ δ₂) :
    (∀ t j : Fin m, (leftMulSubst M P).degreeOf (Sum.inl (t, j)) ≤ m * δ₁) ∧
    (leftMulSubst M P).degreeOf (Sum.inr ()) ≤ δ₂ := by
  have hPsum : leftMulSubst M P =
      ∑ d ∈ P.support, leftMulSubst M (MvPolynomial.monomial d (P.coeff d)) := by
    conv_lhs => rw [P.as_sum]
    exact map_sum (leftMulSubst M) _ _
  constructor
  · intro t₀ j₀
    rw [hPsum]
    refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
    rw [Finset.sup_le_iff]
    intro d hd
    refine le_trans (leftMulSubst_monomial_degreeOf M d (P.coeff d) (Sum.inl (t₀, j₀))) ?_
    calc
      ∑ v ∈ d.support, d v * (leftMulSubst M (MvPolynomial.X v)).degreeOf (Sum.inl (t₀, j₀))
          ≤ ∑ v ∈ d.support, d v *
              (match v with | Sum.inl (_, j) => if j = j₀ then 1 else 0 | Sum.inr () => 0) :=
            Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (leftMulSubst_var_degreeOf_Y M t₀ j₀ v)
      _ ≤ ∑ v : (Fin m × Fin m) ⊕ Unit, d v *
              (match v with | Sum.inl (_, j) => if j = j₀ then 1 else 0 | Sum.inr () => 0) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = ∑ ij : Fin m × Fin m, d (Sum.inl ij) * (if ij.2 = j₀ then 1 else 0) := by
            rw [Fintype.sum_sum_type]
            simp
      _ = ∑ i : Fin m, ∑ j : Fin m, d (Sum.inl (i, j)) * (if j = j₀ then 1 else 0) :=
            Fintype.sum_prod_type _
      _ = ∑ i : Fin m, d (Sum.inl (i, j₀)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp
      _ ≤ ∑ _i : Fin m, δ₁ :=
            Finset.sum_le_sum fun i _ => (MvPolynomial.degreeOf_le_iff.mp (hY i j₀)) d hd
      _ = m * δ₁ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · rw [hPsum]
    refine le_trans (MvPolynomial.degreeOf_sum_le _ _ _) ?_
    rw [Finset.sup_le_iff]
    intro d hd
    refine le_trans (leftMulSubst_monomial_degreeOf M d (P.coeff d) (Sum.inr ())) ?_
    calc
      ∑ v ∈ d.support, d v * (leftMulSubst M (MvPolynomial.X v)).degreeOf (Sum.inr ())
          ≤ ∑ v ∈ d.support, d v * (match v with | Sum.inl _ => 0 | Sum.inr () => 1) :=
            Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (leftMulSubst_var_degreeOf_z M v)
      _ ≤ ∑ v : (Fin m × Fin m) ⊕ Unit, d v * (match v with | Sum.inl _ => 0 | Sum.inr () => 1) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = d (Sum.inr ()) := by
            rw [Fintype.sum_sum_type]
            simp
      _ ≤ δ₂ := (MvPolynomial.degreeOf_le_iff.mp hz) d hd

end ColumnWiseDegreeBound

/-! ### 6. Lemma 2.7 Core — Ultrametric Implicit Series Majorant Bound -/

section UltrametricBranchMajorant

/-- The finite set of positive `j`-tuples `(n₁, ..., nⱼ)` with `i + n₁ + ... + nⱼ = n`. -/
def branchCompositions (n i j : ℕ) : Finset (Fin j → ℕ) :=
  (Fintype.piFinset fun _ : Fin j => Finset.Icc 1 n).filter fun tup =>
    i + ∑ r : Fin j, tup r = n

theorem mem_branchCompositions {n i j : ℕ} {tup : Fin j → ℕ} :
    tup ∈ branchCompositions n i j ↔ (∀ r : Fin j, 1 ≤ tup r) ∧ i + ∑ r : Fin j, tup r = n := by
  simp only [branchCompositions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, hsum⟩
    exact ⟨fun r => (h1 r).1, hsum⟩
  · rintro ⟨hpos, hsum⟩
    refine ⟨fun r => ⟨hpos r, ?_⟩, hsum⟩
    have hle : tup r ≤ ∑ r' : Fin j, tup r' :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    omega

/-- **Lemma 2.7 Core (Ultrametric Implicit Series Majorant Bound)**:
Over any ultrametric normed field `K` (including residue characteristic `p = 2`), if `η` satisfies
the polynomial implicit-function recurrence with `‖a i j‖ ≤ M₀` (`M₀ ≥ 1`), then
`‖η n‖ ≤ M₀ ^ (2 * n - 1)` for every `n ≥ 1`. -/
theorem ultrametric_branch_majorant {K : Type*} [NormedField K] [IsUltrametricDist K]
    {M₀ : ℝ} (hM₀ : 1 ≤ M₀) (D_W : ℕ)
    (a : ℕ → ℕ → K) (ha : ∀ i j, ‖a i j‖ ≤ M₀)
    (η : ℕ → K)
    (hrec : ∀ n ≥ 1,
      η n = a n 0 +
        ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Icc 1 D_W,
          if i = 0 ∧ j = 1 then 0
          else a i j * ∑ tup ∈ branchCompositions n i j, ∏ r : Fin j, η (tup r)) :
    ∀ n ≥ 1, ‖η n‖ ≤ M₀ ^ (2 * n - 1) := by
  have hM₀_nonneg : 0 ≤ M₀ := by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hB_nonneg : 0 ≤ M₀ ^ (2 * n - 1) := pow_nonneg hM₀_nonneg _
    rw [hrec n hn]
    refine le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le ?_ ?_)
    · -- Leading term: ‖a n 0‖ ≤ M₀ ≤ M₀^(2n - 1)
      calc
        ‖a n 0‖ ≤ M₀ := ha n 0
        _ = M₀ ^ 1 := (pow_one M₀).symm
        _ ≤ M₀ ^ (2 * n - 1) := pow_le_pow_right₀ hM₀ (by omega)
    · -- Double sum over i and j
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB_nonneg fun i _ => ?_
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB_nonneg fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      split_ifs with hij
      · rw [norm_zero]
        exact hB_nonneg
      · rw [norm_mul]
        have ha_le : ‖a i j‖ ≤ M₀ := ha i j
        -- Bound the inner sum over compositions by M₀^(2n - 2)
        have hinner :
            ‖∑ tup ∈ branchCompositions n i j, ∏ r : Fin j, η (tup r)‖ ≤ M₀ ^ (2 * n - 2) := by
          refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hM₀_nonneg _)
            fun tup htup => ?_
          obtain ⟨hpos, hsum⟩ := mem_branchCompositions.mp htup
          -- Every component tup r₀ satisfies 1 ≤ tup r₀ < n
          have hlt : ∀ r₀ : Fin j, tup r₀ < n := by
            intro r₀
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
          -- Apply induction hypothesis to each factor
          rw [norm_prod]
          calc
            ∏ r : Fin j, ‖η (tup r)‖
                ≤ ∏ r : Fin j, M₀ ^ (2 * tup r - 1) :=
                  Finset.prod_le_prod₀ (fun r _ => norm_nonneg _)
                    (fun r _ => ih (tup r) (hlt r) (hpos r))
            _ = M₀ ^ (∑ r : Fin j, (2 * tup r - 1)) := by
                  rw [Finset.prod_pow_eq_pow_sum]
            _ ≤ M₀ ^ (2 * n - 2) := by
                  refine pow_le_pow_right₀ hM₀ ?_
                  have hsum_add : (∑ r : Fin j, (2 * tup r - 1)) + j = 2 * ∑ r : Fin j, tup r := by
                    calc
                      (∑ r : Fin j, (2 * tup r - 1)) + j
                          = (∑ r : Fin j, (2 * tup r - 1)) + ∑ _r : Fin j, (1 : ℕ) := by
                            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
                      _ = ∑ r : Fin j, (2 * tup r - 1 + 1) := (Finset.sum_add_distrib).symm
                      _ = ∑ r : Fin j, (2 * tup r) := by
                            refine Finset.sum_congr rfl fun r _ => ?_
                            have hr := hpos r
                            omega
                      _ = 2 * ∑ r : Fin j, tup r := (Finset.mul_sum _ _ _).symm
                  have hsum_ge : j ≤ ∑ r : Fin j, tup r := by
                    calc
                      j = ∑ _r : Fin j, (1 : ℕ) := by
                        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
                      _ ≤ ∑ r : Fin j, tup r := Finset.sum_le_sum fun r _ => hpos r
                  have h2ij : 2 ≤ 2 * i + j := by
                    by_cases hj_eq : j = 1
                    · have hi_ne : i ≠ 0 := fun hi0 => hij ⟨hi0, hj_eq⟩
                      omega
                    · omega
                  omega
        -- Combine ‖a i j‖ ≤ M₀ with the inner bound
        -- Note: if n = 1, branchCompositions 1 i j is empty since i + j ≥ 2 > 1
        by_cases hn1 : n = 1
        · subst hn1
          have hempty : branchCompositions 1 i j = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro tup htup
            obtain ⟨hpos, hsum⟩ := mem_branchCompositions.mp htup
            have hsum_ge : j ≤ ∑ r : Fin j, tup r := by
              calc
                j = ∑ _r : Fin j, (1 : ℕ) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
                _ ≤ ∑ r : Fin j, tup r := Finset.sum_le_sum fun r _ => hpos r
            have h2ij : 2 ≤ i + j := by
              by_cases hj_eq : j = 1
              · have hi_ne : i ≠ 0 := fun hi0 => hij ⟨hi0, hj_eq⟩
                omega
              · omega
            omega
          rw [hempty, Finset.sum_empty, norm_zero, mul_zero]
          exact hB_nonneg
        · have hn2 : 2 ≤ n := by omega
          calc
            ‖a i j‖ * ‖∑ tup ∈ branchCompositions n i j, ∏ r : Fin j, η (tup r)‖
                ≤ M₀ * M₀ ^ (2 * n - 2) :=
                  mul_le_mul ha_le hinner (norm_nonneg _) hM₀_nonneg
            _ = M₀ ^ (2 * n - 2 + 1) := by rw [pow_succ']
            _ = M₀ ^ (2 * n - 1) := by congr 1; omega

end UltrametricBranchMajorant

/-! ### 7. Step (UB) Core — Ultrametric Gauss Norm on Power Series -/

section GaussNorm

/-- A power series `g ∈ K⟦X⟧` is bounded at radius `ρ` if `{‖g_s‖ * ρ^s : s ∈ ℕ}` is bounded above. -/
def IsBoundedAtRadius {K : Type*} [NormedField K] (ρ : ℝ) (g : PowerSeries K) : Prop :=
  BddAbove (Set.range fun s : ℕ => ‖PowerSeries.coeff s g‖ * ρ ^ s)

/-- The `ρ`-Gauss norm `‖g‖_ρ := sup_{s ≥ 0} ‖g_s‖ * ρ^s`. -/
noncomputable def gaussNorm {K : Type*} [NormedField K] (ρ : ℝ) (g : PowerSeries K) : ℝ :=
  sSup (Set.range fun s : ℕ => ‖PowerSeries.coeff s g‖ * ρ ^ s)

theorem gauss_norm_nonneg {K : Type*} [NormedField K] (ρ : ℝ) (g : PowerSeries K) :
    0 ≤ gaussNorm ρ g := by
  by_cases hbdd : IsBoundedAtRadius ρ g
  · have h0 : (0 : ℝ) ≤ ‖PowerSeries.coeff 0 g‖ * ρ ^ 0 := by
      rw [pow_zero, mul_one]
      exact norm_nonneg _
    exact le_trans h0 (le_csSup hbdd ⟨0, rfl⟩)
  · rw [gaussNorm, Real.sSup_of_not_bddAbove hbdd]

theorem gauss_norm_cauchy {K : Type*} [NormedField K] {ρ : ℝ} {g : PowerSeries K}
    (hg : IsBoundedAtRadius ρ g) (s : ℕ) :
    ‖PowerSeries.coeff s g‖ * ρ ^ s ≤ gaussNorm ρ g :=
  le_csSup hg ⟨s, rfl⟩

theorem isBoundedAtRadius_add {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ρ : ℝ} (hρ : 0 < ρ) {g h : PowerSeries K}
    (hg : IsBoundedAtRadius ρ g) (hh : IsBoundedAtRadius ρ h) :
    IsBoundedAtRadius ρ (g + h) := by
  refine ⟨max (gaussNorm ρ g) (gaussNorm ρ h), ?_⟩
  rintro _ ⟨s, rfl⟩
  dsimp only
  rw [map_add]
  have hρs : 0 ≤ ρ ^ s := pow_nonneg hρ.le s
  calc
    ‖PowerSeries.coeff s g + PowerSeries.coeff s h‖ * ρ ^ s
        ≤ max ‖PowerSeries.coeff s g‖ ‖PowerSeries.coeff s h‖ * ρ ^ s :=
          mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hρs
    _ = max (‖PowerSeries.coeff s g‖ * ρ ^ s) (‖PowerSeries.coeff s h‖ * ρ ^ s) :=
          max_mul_of_nonneg _ _ hρs
    _ ≤ max (gaussNorm ρ g) (gaussNorm ρ h) :=
          max_le_max (gauss_norm_cauchy hg s) (gauss_norm_cauchy hh s)

theorem gauss_norm_add_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ρ : ℝ} (hρ : 0 < ρ) {g h : PowerSeries K}
    (hg : IsBoundedAtRadius ρ g) (hh : IsBoundedAtRadius ρ h) :
    gaussNorm ρ (g + h) ≤ max (gaussNorm ρ g) (gaussNorm ρ h) := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨s, rfl⟩
  dsimp only
  rw [map_add]
  have hρs : 0 ≤ ρ ^ s := pow_nonneg hρ.le s
  calc
    ‖PowerSeries.coeff s g + PowerSeries.coeff s h‖ * ρ ^ s
        ≤ max ‖PowerSeries.coeff s g‖ ‖PowerSeries.coeff s h‖ * ρ ^ s :=
          mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hρs
    _ = max (‖PowerSeries.coeff s g‖ * ρ ^ s) (‖PowerSeries.coeff s h‖ * ρ ^ s) :=
          max_mul_of_nonneg _ _ hρs
    _ ≤ max (gaussNorm ρ g) (gaussNorm ρ h) :=
          max_le_max (gauss_norm_cauchy hg s) (gauss_norm_cauchy hh s)

private lemma coeff_mul_gauss_bound {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ρ : ℝ} (hρ : 0 < ρ) {g h : PowerSeries K}
    (hg : IsBoundedAtRadius ρ g) (hh : IsBoundedAtRadius ρ h) (s : ℕ) :
    ‖PowerSeries.coeff s (g * h)‖ * ρ ^ s ≤ gaussNorm ρ g * gaussNorm ρ h := by
  rw [PowerSeries.coeff_mul]
  have hρs_pos : 0 < ρ ^ s := pow_pos hρ s
  have hB_nonneg : 0 ≤ gaussNorm ρ g * gaussNorm ρ h :=
    mul_nonneg (gauss_norm_nonneg ρ g) (gauss_norm_nonneg ρ h)
  rw [← le_div_iff₀ hρs_pos]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hB_nonneg hρs_pos.le)
    fun ab hab => ?_
  rw [le_div_iff₀ hρs_pos, norm_mul]
  have hsum : ab.1 + ab.2 = s := Finset.mem_antidiagonal.mp hab
  rw [← hsum, pow_add]
  have hrew : ‖PowerSeries.coeff ab.1 g‖ * ‖PowerSeries.coeff ab.2 h‖ * (ρ ^ ab.1 * ρ ^ ab.2) =
      (‖PowerSeries.coeff ab.1 g‖ * ρ ^ ab.1) * (‖PowerSeries.coeff ab.2 h‖ * ρ ^ ab.2) := by
    ring
  rw [hrew]
  exact mul_le_mul (gauss_norm_cauchy hg ab.1) (gauss_norm_cauchy hh ab.2)
    (mul_nonneg (norm_nonneg _) (pow_nonneg hρ.le _)) (gauss_norm_nonneg ρ g)

theorem isBoundedAtRadius_mul {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ρ : ℝ} (hρ : 0 < ρ) {g h : PowerSeries K}
    (hg : IsBoundedAtRadius ρ g) (hh : IsBoundedAtRadius ρ h) :
    IsBoundedAtRadius ρ (g * h) := by
  refine ⟨gaussNorm ρ g * gaussNorm ρ h, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact coeff_mul_gauss_bound hρ hg hh s

theorem gauss_norm_mul_le {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ρ : ℝ} (hρ : 0 < ρ) {g h : PowerSeries K}
    (hg : IsBoundedAtRadius ρ g) (hh : IsBoundedAtRadius ρ h) :
    gaussNorm ρ (g * h) ≤ gaussNorm ρ g * gaussNorm ρ h := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨s, rfl⟩
  exact coeff_mul_gauss_bound hρ hg hh s

private lemma coeff_C_add_X_pow {R : Type*} [CommSemiring R] (ξ : R) (s t : ℕ) :
    ((Polynomial.C ξ + Polynomial.X) ^ s).coeff t =
      if t ≤ s then ξ ^ (s - t) * (s.choose t : R) else 0 := by
  rw [add_comm (Polynomial.C ξ) Polynomial.X, add_pow, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  have hterm : ∀ k ∈ Finset.range (s + 1),
      (Polynomial.X ^ k * Polynomial.C ξ ^ (s - k) * ((s.choose k : ℕ) : Polynomial R)).coeff t =
        if t = k then ξ ^ (s - k) * (s.choose k : R) else 0 := by
    intro k _
    rw [← map_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← map_mul, mul_comm (Polynomial.X ^ k),
      Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  by_cases hts : t ≤ s
  · simp only [hts, ↓reduceIte]
    rw [Finset.sum_ite_eq (Finset.range (s + 1)) t]
    simp [Nat.lt_succ_of_le hts]
  · simp only [hts, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hklt : k < s + 1 := Finset.mem_range.mp hk
    have hne : t ≠ k := by omega
    simp [hne]

/-- **Step (UB) Property 4**: Over an ultrametric normed field, if `0 < ρ < ‖ξ‖`, then for every
`s : ℕ`, the `ρ`-Gauss norm of `(ξ + u)^s` equals `‖ξ‖^s`. -/
theorem gauss_norm_xi_plus_u_pow {K : Type*} [NormedField K] [IsUltrametricDist K]
    {ξ : K} {ρ : ℝ} (hρ : 0 < ρ) (hξ : ρ < ‖ξ‖) (s : ℕ) :
    gaussNorm ρ (((Polynomial.C ξ + Polynomial.X) ^ s : Polynomial K) : PowerSeries K) =
      ‖ξ‖ ^ s := by
  have hterm_le : ∀ t : ℕ,
      ‖PowerSeries.coeff t (((Polynomial.C ξ + Polynomial.X) ^ s : Polynomial K) : PowerSeries K)‖ *
        ρ ^ t ≤ ‖ξ‖ ^ s := by
    intro t
    rw [Polynomial.coeff_coe, coeff_C_add_X_pow]
    split_ifs with hts
    · rw [norm_mul, norm_pow]
      have hnat : ‖(s.choose t : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K (s.choose t)
      have hpow : ρ ^ t ≤ ‖ξ‖ ^ t := pow_le_pow_left₀ hρ.le hξ.le t
      calc
        ‖ξ‖ ^ (s - t) * ‖(s.choose t : K)‖ * ρ ^ t
            ≤ ‖ξ‖ ^ (s - t) * 1 * ‖ξ‖ ^ t := by
              have h1 : ‖ξ‖ ^ (s - t) * ‖(s.choose t : K)‖ ≤ ‖ξ‖ ^ (s - t) * 1 :=
                mul_le_mul_of_nonneg_left hnat (pow_nonneg (norm_nonneg ξ) _)
              exact mul_le_mul h1 hpow (pow_nonneg hρ.le t)
                (mul_nonneg (pow_nonneg (norm_nonneg ξ) _) zero_le_one)
        _ = ‖ξ‖ ^ (s - t + t) := by rw [mul_one, pow_add]
        _ = ‖ξ‖ ^ s := by rw [Nat.sub_add_cancel hts]
    · rw [norm_zero, zero_mul]
      exact pow_nonneg (norm_nonneg ξ) s
  have hbdd : IsBoundedAtRadius ρ
      (((Polynomial.C ξ + Polynomial.X) ^ s : Polynomial K) : PowerSeries K) := by
    refine ⟨‖ξ‖ ^ s, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hterm_le t
  apply le_antisymm
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact hterm_le t
  · have h0 :
        ‖PowerSeries.coeff 0 (((Polynomial.C ξ + Polynomial.X) ^ s : Polynomial K) : PowerSeries K)‖ *
          ρ ^ 0 = ‖ξ‖ ^ s := by
      rw [Polynomial.coeff_coe, coeff_C_add_X_pow]
      simp [norm_pow]
    rw [← h0]
    exact le_csSup hbdd ⟨0, rfl⟩

end GaussNorm

end DualPlaceMahler
