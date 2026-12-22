import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic

namespace DualPlaceMahler

open scoped BigOperators

/-- The `k`-kernel of a sequence `f : ℕ → α`, consisting of all subsequences
`n ↦ f (k ^ i * n + r)` with `0 ≤ r < k ^ i`. -/
def kKernel {α : Type*} (k : ℕ) (f : ℕ → α) : Set (ℕ → α) :=
  { g | ∃ (i r : ℕ), r < k ^ i ∧ g = fun n => f (k ^ i * n + r) }

/-- A sequence `f : ℕ → α` is `k`-automatic if its `k`-kernel is finite. -/
def IsKAutomatic {α : Type*} (k : ℕ) (f : ℕ → α) : Prop :=
  (kKernel k f).Finite

/-- The partial-sum sequence `n ↦ ∑ j ∈ range n, b j` (with `partialSum b 0 = 0`). -/
def partialSum (b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, b j

lemma partialSum_zero (b : ℕ → ℤ) : partialSum b 0 = 0 := by
  simp [partialSum]

lemma partialSum_succ (b : ℕ → ℤ) (n : ℕ) :
    partialSum b (n + 1) = partialSum b n + b n := by
  simp [partialSum, Finset.sum_range_succ]

lemma sum_range_add_eq_partialSum_sub (b : ℕ → ℤ) (a len : ℕ) :
    ∑ t ∈ Finset.range len, b (a + t) = partialSum b (a + len) - partialSum b a := by
  induction len with
  | zero =>
    simp [partialSum]
  | succ len ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_succ, partialSum_succ]
    ring

lemma partialSum_block_decomp (b : ℕ → ℤ) (k i r n : ℕ) :
    partialSum b (k ^ i * n + r) =
      (∑ m ∈ Finset.range n, ∑ t ∈ Finset.range (k ^ i), b (k ^ i * m + t)) +
        ∑ t ∈ Finset.range r, b (k ^ i * n + t) := by
  have h1 :
      ∑ m ∈ Finset.range n, ∑ t ∈ Finset.range (k ^ i), b (k ^ i * m + t) =
        partialSum b (k ^ i * n) := by
    have hterm : ∀ m,
        ∑ t ∈ Finset.range (k ^ i), b (k ^ i * m + t) =
          partialSum b (k ^ i * (m + 1)) - partialSum b (k ^ i * m) := by
      intro m
      rw [sum_range_add_eq_partialSum_sub, Nat.mul_add, Nat.mul_one]
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun m => partialSum b (k ^ i * m)) n]
    simp [partialSum_zero]
  rw [h1, sum_range_add_eq_partialSum_sub]
  ring

/-- **Lemma 4.1 (Bounded-Discrepancy Partial Sums of `k`-Automatic Sequences).**
Choice-free Myhill–Nerode proof: let `Φ m g = g.1 m` for `g ∈ kKernel k b` and `Q = Set.range Φ`.
Every kernel element `n ↦ partialSum b (k ^ i * n + r)` factors as
`(∑ m ∈ range n, β_i (Φ m)) + γ_{i,r} (Φ n)` with `|β_i q| ≤ 2 * E` and `|γ_{i,r} q| ≤ 2 * E`. -/
theorem bounded_partial_sum_kAutomatic {k : ℕ} (hk : 2 ≤ k) {b : ℕ → ℤ}
    (hb : IsKAutomatic k b) {E : ℕ} (hbound : ∀ n, |partialSum b n| ≤ (E : ℤ)) :
    IsKAutomatic k (partialSum b) := by
  have hk_pos : 0 < k := by omega
  -- Uniform bound on `b`
  have hb_bound : ∀ n, |b n| ≤ 2 * (E : ℤ) := by
    intro n
    have hbn : b n = partialSum b (n + 1) - partialSum b n := by
      rw [partialSum_succ]; ring
    rw [hbn]
    have h1 := hbound (n + 1)
    have h2 := hbound n
    have htri := abs_sub (partialSum b (n + 1)) (partialSum b n)
    linarith
  -- Bounded target box `I = [-2E, 2E] ∩ ℤ`
  let I : Set ℤ := Set.Icc (-(2 * (E : ℤ))) (2 * (E : ℤ))
  have hI_fin : I.Finite := Set.finite_Icc _ _
  have : Finite I := hI_fin.to_subtype
  have : Finite (kKernel k b) := hb.to_subtype
  -- Myhill–Nerode evaluation map `Φ : ℕ → (kKernel k b → ℤ)`
  let Φ : ℕ → (kKernel k b → ℤ) := fun m g => g.1 m
  let Q : Set (kKernel k b → ℤ) := Set.range Φ
  have hΦ_mem : ∀ m (g : kKernel k b), Φ m g ∈ I := by
    intro m g
    rcases g.2 with ⟨i, r, _, hg⟩
    have hval : Φ m g = b (k ^ i * m + r) := by
      change g.1 m = b (k ^ i * m + r)
      rw [hg]
    rw [hval]
    exact abs_le.mp (hb_bound (k ^ i * m + r))
  -- `Q` is finite since it embeds into the finite function space `kKernel k b → I`
  have hQ_fin : Q.Finite := by
    let lift : (kKernel k b → I) → (kKernel k b → ℤ) := fun f g => (f g).1
    have hsub : Q ⊆ Set.range lift := by
      rintro _ ⟨m, rfl⟩
      exact ⟨fun g => ⟨Φ m g, hΦ_mem m g⟩, rfl⟩
    exact (Set.finite_range lift).subset hsub
  have : Finite Q := hQ_fin.to_subtype
  -- Parameterization map `Ψ : (Q → I) × (Q → I) → (ℕ → ℤ)`
  let Ψ : (Q → I) × (Q → I) → (ℕ → ℤ) :=
    fun p n =>
      (∑ m ∈ Finset.range n, (p.1 ⟨Φ m, ⟨m, rfl⟩⟩ : ℤ)) + (p.2 ⟨Φ n, ⟨n, rfl⟩⟩ : ℤ)
  have hsub : kKernel k (partialSum b) ⊆ Set.range Ψ := by
    rintro g ⟨i, r, hr, rfl⟩
    -- Choice-free block sum `β_i` and remainder sum `γ_{i,r}` on `Q`
    let β_val : Q → ℤ := fun q =>
      ∑ t : Fin (k ^ i), q.1 ⟨fun m => b (k ^ i * m + t.1), i, t.1, t.2, rfl⟩
    let γ_val : Q → ℤ := fun q =>
      ∑ t : Fin r, q.1 ⟨fun m => b (k ^ i * m + t.1), i, t.1, lt_trans t.2 hr, rfl⟩
    have hβ_eval : ∀ m : ℕ,
        β_val ⟨Φ m, ⟨m, rfl⟩⟩ = ∑ t ∈ Finset.range (k ^ i), b (k ^ i * m + t) := by
      intro m
      simpa [β_val, Φ] using
        (Fin.sum_univ_eq_sum_range (fun t => b (k ^ i * m + t)) (k ^ i))
    have hγ_eval : ∀ m : ℕ,
        γ_val ⟨Φ m, ⟨m, rfl⟩⟩ = ∑ t ∈ Finset.range r, b (k ^ i * m + t) := by
      intro m
      simpa [γ_val, Φ] using
        (Fin.sum_univ_eq_sum_range (fun t => b (k ^ i * m + t)) r)
    have hβ_mem : ∀ q : Q, β_val q ∈ I := by
      intro q
      rcases q.2 with ⟨m, hm⟩
      have hqeq : q = ⟨Φ m, ⟨m, rfl⟩⟩ := Subtype.ext hm.symm
      rw [hqeq, hβ_eval m, sum_range_add_eq_partialSum_sub]
      have h1 := hbound (k ^ i * m + k ^ i)
      have h2 := hbound (k ^ i * m)
      have htri := abs_sub (partialSum b (k ^ i * m + k ^ i)) (partialSum b (k ^ i * m))
      exact abs_le.mp (by linarith)
    have hγ_mem : ∀ q : Q, γ_val q ∈ I := by
      intro q
      rcases q.2 with ⟨m, hm⟩
      have hqeq : q = ⟨Φ m, ⟨m, rfl⟩⟩ := Subtype.ext hm.symm
      rw [hqeq, hγ_eval m, sum_range_add_eq_partialSum_sub]
      have h1 := hbound (k ^ i * m + r)
      have h2 := hbound (k ^ i * m)
      have htri := abs_sub (partialSum b (k ^ i * m + r)) (partialSum b (k ^ i * m))
      exact abs_le.mp (by linarith)
    refine ⟨(fun q => ⟨β_val q, hβ_mem q⟩, fun q => ⟨γ_val q, hγ_mem q⟩), ?_⟩
    funext n
    simp only [Ψ, hβ_eval, hγ_eval]
    exact (partialSum_block_decomp b k i r n).symm
  have _ := hk_pos
  exact (Set.finite_range Ψ).subset hsub

/-- **Lemma 4.4(i)**: Any arithmetic progression `n ↦ ω (L * n + r)` of a `k`-automatic
sequence is `k`-automatic. -/
theorem arith_prog_kAutomatic {α : Type*} {k L : ℕ} (hk : 2 ≤ k) (hL : 1 ≤ L)
    {ω : ℕ → α} (hω : IsKAutomatic k ω) (r : ℕ) :
    IsKAutomatic k (fun n => ω (L * n + r)) := by
  have : Finite (kKernel k ω) := hω.to_subtype
  let Ψ : kKernel k ω × Fin (L + r) → (ℕ → α) :=
    fun p n => p.1.1 (L * n + p.2.1)
  have hsub : kKernel k (fun n => ω (L * n + r)) ⊆ Set.range Ψ := by
    rintro g ⟨i, t, ht, rfl⟩
    have hki_pos : 0 < k ^ i := pow_pos (by omega) i
    have hki_ge1 : 1 ≤ k ^ i := hki_pos
    let s : ℕ := (L * t + r) / k ^ i
    let v : ℕ := (L * t + r) % k ^ i
    have hv : v < k ^ i := Nat.mod_lt _ hki_pos
    have hdiv : k ^ i * s + v = L * t + r := Nat.div_add_mod (L * t + r) (k ^ i)
    have hs : s < L + r := by
      rw [Nat.div_lt_iff_lt_mul hki_pos]
      have h1 : L * t < L * k ^ i := Nat.mul_lt_mul_of_pos_left ht (by omega)
      have h2 : r ≤ r * k ^ i := Nat.le_mul_of_pos_right r hki_pos
      calc
        L * t + r < L * k ^ i + r := Nat.add_lt_add_right h1 r
        _ ≤ L * k ^ i + r * k ^ i := Nat.add_le_add_left h2 _
        _ = (L + r) * k ^ i := by rw [Nat.add_mul]
    refine ⟨(⟨fun m => ω (k ^ i * m + v), i, v, hv, rfl⟩, ⟨s, hs⟩), ?_⟩
    funext n
    simp only [Ψ]
    congr 1
    calc
      k ^ i * (L * n + s) + v = L * (k ^ i * n) + (k ^ i * s + v) := by ring
      _ = L * (k ^ i * n) + (L * t + r) := by rw [hdiv]
      _ = L * (k ^ i * n + t) + r := by ring
  exact (Set.finite_range Ψ).subset hsub

/-- Pointwise composition `f ∘ a` of a `k`-automatic sequence is `k`-automatic. -/
theorem comp_kAutomatic {α β : Type*} {k : ℕ} {a : ℕ → α}
    (ha : IsKAutomatic k a) (f : α → β) :
    IsKAutomatic k (f ∘ a) := by
  have hsub : kKernel k (f ∘ a) ⊆ (fun h => f ∘ h) '' kKernel k a := by
    rintro g ⟨i, r, hr, rfl⟩
    exact ⟨fun n => a (k ^ i * n + r), ⟨i, r, hr, rfl⟩, rfl⟩
  exact (ha.image _).subset hsub

/-- Dependent finite product of `k`-automatic sequences is `k`-automatic. -/
theorem pi_kAutomatic {ι : Type*} [Finite ι] {α : ι → Type*} {k : ℕ}
    {seq : ∀ j : ι, ℕ → α j} (hseq : ∀ j, IsKAutomatic k (seq j)) :
    IsKAutomatic k (fun n j => seq j n) := by
  have : ∀ j, Finite (kKernel k (seq j)) := fun j => (hseq j).to_subtype
  let Ψ : (∀ j : ι, kKernel k (seq j)) → (ℕ → ∀ j : ι, α j) :=
    fun h n j => (h j).1 n
  have hsub : kKernel k (fun n j => seq j n) ⊆ Set.range Ψ := by
    rintro g ⟨i, r, hr, rfl⟩
    refine ⟨fun j => ⟨fun n => seq j (k ^ i * n + r), i, r, hr, rfl⟩, ?_⟩
    rfl
  exact (Set.finite_range Ψ).subset hsub

/-- Finite tuple of `k`-automatic sequences is `k`-automatic. -/
theorem tuple_kAutomatic {M : ℕ} {α : Type*} {k : ℕ}
    {seq : Fin M → ℕ → α} (hseq : ∀ j : Fin M, IsKAutomatic k (seq j)) :
    IsKAutomatic k (fun n (j : Fin M) => seq j n) :=
  pi_kAutomatic hseq

/-- Pair of two `k`-automatic sequences is `k`-automatic. -/
theorem prod_kAutomatic {α β : Type*} {k : ℕ} {a : ℕ → α} {b : ℕ → β}
    (ha : IsKAutomatic k a) (hb : IsKAutomatic k b) :
    IsKAutomatic k (fun n => (a n, b n)) := by
  have : Finite (kKernel k a) := ha.to_subtype
  have : Finite (kKernel k b) := hb.to_subtype
  let Ψ : kKernel k a × kKernel k b → (ℕ → α × β) :=
    fun p n => (p.1.1 n, p.2.1 n)
  have hsub : kKernel k (fun n => (a n, b n)) ⊆ Set.range Ψ := by
    rintro g ⟨i, r, hr, rfl⟩
    exact ⟨(⟨fun n => a (k ^ i * n + r), i, r, hr, rfl⟩,
            ⟨fun n => b (k ^ i * n + r), i, r, hr, rfl⟩), rfl⟩
  exact (Set.finite_range Ψ).subset hsub

/-- Block discrepancy `e(n) = (∑ j < L * n, ω(j)) - a * n` for Theorem 4. -/
def blockDiscrepancy (ω : ℕ → ℕ) (L a n : ℕ) : ℤ :=
  (∑ j ∈ Finset.range (L * n), (ω j : ℤ)) - (a : ℤ) * n

/-- Collatz block coefficient `c_n` for Theorem 4. -/
def collatzBlockCoeff (q : ℕ) (b : ℤ) (ω : ℕ → ℕ) (L a n : ℕ) : ℚ :=
  (b : ℚ) * ∑ r ∈ Finset.range L,
    (ω (L * n + r) : ℚ) *
      ((2 : ℚ) ^ r /
        (q : ℚ) ^ (blockDiscrepancy ω L a n + ∑ u ∈ Finset.range (r + 1), (ω (L * n + u) : ℤ)))

lemma partialSum_blockStep_eq_blockDiscrepancy (ω : ℕ → ℕ) (L a n : ℕ) :
    partialSum (fun m => (∑ r ∈ Finset.range L, (ω (L * m + r) : ℤ)) - (a : ℤ)) n =
      blockDiscrepancy ω L a n := by
  induction n with
  | zero =>
    simp [partialSum, blockDiscrepancy]
  | succ n ih =>
    rw [partialSum_succ, ih]
    simp only [blockDiscrepancy, Nat.mul_add, Nat.mul_one, Finset.sum_range_add]
    push_cast
    ring

/-- **Theorem 4 Step 1**: If `ω` is `k`-automatic and `blockDiscrepancy ω L a` is uniformly
bounded by `E`, then `blockDiscrepancy ω L a` is `k`-automatic. -/
theorem blockDiscrepancy_kAutomatic {k L a : ℕ} (hk : 2 ≤ k) (hL : 1 ≤ L)
    {ω : ℕ → ℕ} (hω : IsKAutomatic k ω) {E : ℕ}
    (hbound : ∀ n, |blockDiscrepancy ω L a n| ≤ (E : ℤ)) :
    IsKAutomatic k (blockDiscrepancy ω L a) := by
  let blockStep : ℕ → ℤ := fun m => (∑ r ∈ Finset.range L, (ω (L * m + r) : ℤ)) - (a : ℤ)
  have htuple : IsKAutomatic k (fun m (j : Fin L) => ω (L * m + j.1)) :=
    tuple_kAutomatic (fun j => arith_prog_kAutomatic hk hL hω j.1)
  have hstep : IsKAutomatic k blockStep := by
    have heq : blockStep =
        (fun v : Fin L → ℕ => (∑ j : Fin L, (v j : ℤ)) - (a : ℤ)) ∘
          (fun m (j : Fin L) => ω (L * m + j.1)) := by
      funext m
      simp only [Function.comp_apply, blockStep]
      rw [Fin.sum_univ_eq_sum_range (fun r => (ω (L * m + r) : ℤ))]
    rw [heq]
    exact comp_kAutomatic htuple _
  have hps_eq : partialSum blockStep = blockDiscrepancy ω L a := by
    funext n
    exact partialSum_blockStep_eq_blockDiscrepancy ω L a n
  rw [← hps_eq]
  apply bounded_partial_sum_kAutomatic hk hstep (E := E)
  intro n
  rw [hps_eq]
  exact hbound n

/-- **Theorem 4 Step 1**: Under the same hypotheses as `blockDiscrepancy_kAutomatic`, the
Collatz block coefficient sequence `collatzBlockCoeff q b ω L a` is `k`-automatic. -/
theorem collatz_block_coeff_kAutomatic {k L a : ℕ} (hk : 2 ≤ k) (hL : 1 ≤ L)
    (q : ℕ) (b : ℤ) {ω : ℕ → ℕ} (hω : IsKAutomatic k ω) {E : ℕ}
    (hbound : ∀ n, |blockDiscrepancy ω L a n| ≤ (E : ℤ)) :
    IsKAutomatic k (collatzBlockCoeff q b ω L a) := by
  have he : IsKAutomatic k (blockDiscrepancy ω L a) :=
    blockDiscrepancy_kAutomatic hk hL hω hbound
  have htuple : IsKAutomatic k (fun n (j : Fin L) => ω (L * n + j.1)) :=
    tuple_kAutomatic (fun j => arith_prog_kAutomatic hk hL hω j.1)
  have hpair : IsKAutomatic k (fun n => (blockDiscrepancy ω L a n, fun j : Fin L => ω (L * n + j.1))) :=
    prod_kAutomatic he htuple
  let Φ : ℤ × (Fin L → ℕ) → ℚ := fun p =>
    (b : ℚ) * ∑ r : Fin L,
      (p.2 r : ℚ) *
        ((2 : ℚ) ^ r.1 /
          (q : ℚ) ^ (p.1 + ∑ u : Fin (r.1 + 1), (p.2 ⟨u.1, Nat.lt_of_lt_of_le u.2 r.2⟩ : ℤ)))
  have heq : collatzBlockCoeff q b ω L a =
      Φ ∘ (fun n => (blockDiscrepancy ω L a n, fun j : Fin L => ω (L * n + j.1))) := by
    funext n
    simp only [Function.comp_apply, collatzBlockCoeff, Φ]
    congr 1
    symm
    have hinner : ∀ r : Fin L,
        (∑ u : Fin (r.1 + 1), (ω (L * n + u.1) : ℤ)) =
          ∑ u ∈ Finset.range (r.1 + 1), (ω (L * n + u) : ℤ) := fun r =>
      Fin.sum_univ_eq_sum_range (fun u => (ω (L * n + u) : ℤ)) (r.1 + 1)
    simp_rw [hinner]
    exact Fin.sum_univ_eq_sum_range
      (fun r => (ω (L * n + r) : ℚ) *
        ((2 : ℚ) ^ r /
          (q : ℚ) ^ (blockDiscrepancy ω L a n + ∑ u ∈ Finset.range (r + 1), (ω (L * n + u) : ℤ))))
      L
  rw [heq]
  exact comp_kAutomatic hpair Φ

end DualPlaceMahler
