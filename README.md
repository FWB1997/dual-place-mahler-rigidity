# Dual-Place Mahler–Bernstein Value-Rigidity for Supercritical $(p, q)$-Affine Systems

> **AI Authorship Disclosure:** The mathematical framework, complete proofs, 5-control numerical verification suite, end-to-end Lean 4.36.0 + Mathlib formalization (12 submodules, 98 audited theorems), and research manuscripts in this repository were **predominantly developed by Gemini 4 Neon** under human research direction (`FWB1997`), and stress-tested via independent cold-start adversarial peer review.

This repository contains the complete paper (LaTeX + Markdown), an **end-to-end Lean 4.36.0 + Mathlib formalization** (13 Lean files, 98 audited theorems, zero `sorry`, zero custom axioms) proving **Theorems 1, 2, 3, Corollaries 1.1 and 3.1–3.3, and Theorem 4(a)–(b)** conditional **solely** on one classical textbook theorem (`NishiokaAlgebraicMahler : Prop`, `[Nis96, Theorem 5.1.7]`, passed as an explicit hypothesis rather than a global `axiom`), an automated axiom/hygiene audit, and a 5-control non-tautological numerical verification suite for **Dual-Place ($v = p$ vs. $v = \infty$) Mahler–Bernstein Value-Rigidity**.

---

## Core Mathematical Results

1. **Theorem 1 ($p$-Adic Univariate Linear Mahler Lifting) & Corollary 1.1 (Subfield Descent):**
   A $p$-adic lifting theorem over $\mathbb{C}_p$, self-contained modulo Nishioka's theorem on algebraic Mahler functions `[Nis96, Theorem 5.1.7]` (adapting Adamczewski–Faverjon [AF23] to non-archimedean places while resolving its printed multidegree/denominator gaps—independently documented in the complex setting by R. Stephan `[Ste26b, Appendix A]`—via exact eventual linearity, column-wise degree bounds, a single fixed number field $\mathbf{k}_0$, a single-disk ultrametric Gauss-norm upper bound, an axiom-free $p$-adic analytic branch construction, and explicit Gauss-lemma free-module descent over $\overline{\mathbb{Q}}[z]$).
2. **Theorem 2 (Dual-Place Specialization Consistency at $v = p$ vs. $v = \infty$, Including Singular Points) & Corollary 2.1:**
   Let $p$ be prime, $k \ge 2$, and $f(z) \in \mathbb{Q}[[z]]$ satisfy a nontrivial scalar $k$-Mahler equation converging on both $D_p(0, R_p)$ and $D_\infty(0, R_\infty)$. For **any** $\alpha \in \mathbb{Q}^\times$ (no regularity assumption!) with $0 < |\alpha|_p < \min(R_p, 1)$ and $0 < |\alpha|_\infty < \min(R_\infty, 1)$, and any $c \in \mathbb{Q}$:
   $$f_p(\alpha) = c \text{ in } \mathbb{Q}_p \quad \Longrightarrow \quad f_\infty(\alpha) = c \text{ in } \mathbb{R}.$$
   Singular points are handled without assuming regularity via a minimal-order cleared companion matrix, shift to a regular point $\beta = \alpha^{k^M}$, and a $(\nu + 1)m$-dimensional cleared block lower-triangular derivative Mahler system.
3. **Theorem 3 (Master Supercritical $(p, q)$-Affine Rigidity) & Corollaries 3.1–3.3:**
   Under the sharp necessary-and-sufficient condition $p < q$ and $p \nmid q$ (picking a prime $\ell$ with $v_\ell(p) > v_\ell(q)$), for any $(m_n) \subset \mathbb{Z}_{(\ell)}$ with $d_n := p m_{n+1} - q m_n$: if $(d_n)$ is $k$-regular over $\mathbb{Q}$ for some $k \ge 2$, then the limit $K := \lim_{n \to \infty} m_n (p/q)^n$ exists in $\mathbb{R}$ and equals $0$. Immediate consequences:
   - **Corollary 3.1 (Mahler $Z_{q/p}$-Numbers & $(3/2)^n$ Steering Word):** Any rounding sequence $m_n = x(q/p)^n + o((q/p)^n)$ ($x \neq 0$) — covering every Mahler $Z_{q/p}$-number $x > 0$ (even $0 < x < 1$) and the nearest-integer $(3/2)^n$ steering word — has non-$k$-regular $d_n$ for all $k \ge 2$. For the $(3/2)^n$ nearest-integer steering word, non-$k$-automaticity (and hence non-$k$-regularity, by Allouche–Shallit `[AS92, Theorem 2.3]`) is already implied by R. Stephan's superlinear subword-complexity bound in `arXiv:2607.11648`, so Corollary 3.1(ii) gives a shorter Subspace-Theorem-free independent proof via Mahler's method rather than a strictly stronger statement.
   - **Corollary 3.2 (Ceiling Map $m_{n+1} = \lceil q m_n / p \rceil$):** For sharp $2 \le p < q$ with $p \nmid q$, $m_0$ is a fixed point iff $-\frac{p-1}{q-p} \le m_0 \le 0$; for every other $m_0 \in \mathbb{Z}$, $K \neq 0$ and $(d_n)$ is non-$k$-regular (hence non-$k$-automatic) for all $k \ge 2$. In particular, for $(p, q) = (2, 3), m_0 = 1$, this **strictly improves Ralf Stephan (`arXiv:2609.19007`, Theorem B and Remark 1.7)** by unconditionally resolving the open automaticity question for $g_{3/2}$ regardless of whether $\omega_{3/2} \approx 1.6222705$ is rational, algebraic, or transcendental.
   - **Corollary 3.3 (Floor Map $m_{n+1} = \lfloor q m_n / p \rfloor$):** Exact sharp dichotomy for $2 \le p < q$, $p \nmid q$: fixed point iff $0 \le m_0 \le \frac{p-1}{q-p}$; $K \neq 0$ and non-$k$-regular for every other $m_0 \in \mathbb{Z}$ (even when $G_\ell(p/q)$ and $G_\infty(p/q)$ are both negative).
   - *(Finite-alphabet note, `[AS92, Theorem 2.3]`:)* For bounded integer-valued (finite-alphabet) words such as those in Corollaries 3.1(i)–(ii), 3.2, and 3.3, $k$-regularity is equivalent to $k$-automaticity; Theorem 3's genuine extra $k$-regular generality beyond $k$-automaticity applies to unbounded rational/integer discrepancy sequences $(d_n)$.
4. **Theorem 4 (Generalized Collatz Maps $T_{q, b}$):**
   For odd $q \ge 3$, odd $b \in \mathbb{Z}$, the compressed map $T_{q,b}(m) = m/2$ ($m$ even), $(qm+b)/2$ ($m$ odd), rational supercritical odd-step density $2^L < q^a$ ($\alpha = 2^L / q^a < 1$), bounded discrepancy $|S(Ln) - a n| \le E$, and $k$-automatic parity word $(\omega_n)$:
   - **(a)** For every odd $b \in \mathbb{Z}$ (including $3n-1$ and $5n-1$), the orbit $(m_n)$ is uniformly bounded and eventually periodic;
   - **(b)** If $m_0 b > 0$ (including $3n+1$ and $5n+1$ on $\mathbb{Z}_{>0}$), no such orbit exists at all (which also follows directly from (a)'s uniform boundedness by elementary exponential growth along supercritical blocks).
   *(Sober scope note: this is a rigidity theorem for bounded-discrepancy $k$-automatic orbits, not a resolution of the Collatz conjecture; generic divergent orbits of $5n+1$ or hypothetical divergent orbits of $3n+1$ are expected to exhibit $\Omega(\sqrt{n})$ discrepancy rather than $O(1)$.)*

---

## Repository Structure

```text
dual-place-mahler-rigidity/
├── paper/
│   ├── main.tex                               # Complete publication-grade AMS-art manuscript
│   └── dual_place_mahler_rigidity.md          # Synchronized full Markdown version
├── lean/
│   ├── lean-toolchain                         # Pinned leanprover/lean4:v4.36.0
│   ├── lakefile.toml                          # Pinned mathlib4 rev fc4f59e5..., autoImplicit=false
│   ├── lake-manifest.json                     # Portable lockfile
│   ├── DualPlaceMahler.lean                   # Root library + #print axioms audit of all 98 theorems
│   └── DualPlaceMahler/
│       ├── AutomataAndKernel.lean             # Lemma 4.1 (choice-free Myhill-Nerode), Lemma 4.4, Collatz blocks
│       ├── RegularToMahler.lean               # Lemma 4.3 (Becker iteration + universal l-adic growth), Thm 2 algebra
│       ├── LiftingCore.lean                   # Cor 1.1 & Lemmas 2.1, 2.3, 2.4, 2.5, 2.7 majorant, Gauss norm
│       ├── Applications.lean                  # Thm 3, Cors 3.1-3.3, Thm 4(a)-(b) parameterized by Thm 2 Prop
│       ├── PadicDiskEval.lean                 # Open-disk p-adic & real evaluation, termwise derivs, Leibniz factor
│       ├── Theorem2Reduction.lean             # Cleared companion/derivative Mahler systems & Thm 1 -> Thm 2 bridge
│       ├── PadicLiouville.lean                # DenomHouse + Algebra.norm p-adic Liouville bound (Step LB)
│       ├── PadicTateAlgebra.lean              # Tate algebra, Neumann inversion, substShiftPow, Identity Thm (Lem 2.11)
│       ├── PadicBranch.lean                   # Completely axiom-free p-adic analytic branch & embedding (Lemma 2.7)
│       ├── RelationMatrixAndDisjointness.lean # Nullstellensatz (Lem 2.6), K_0 base change (Lem 2.8), Gauss basis, Lem 2.12
│       ├── KeyLemma29.lean                    # Full Key Lemma 2.9: K_0, Steps (AF), (UB), (NV), (LB) contradiction
│       └── Theorem1Lifting.lean               # Full Thm 1 & end-to-end exports of Thms 1-4 from NishiokaAlgebraicMahler
├── scripts/
│   ├── verify_mahler_rigidity.py              # 5 non-tautological exact Fraction / mod 2^100 / 60-digit Decimal controls
│   └── verify_lean_audit.py                   # Static Lean/LaTeX/Markdown/privacy + live lake build & axiom audit
├── .github/workflows/ci.yml                   # GitHub Actions CI (Python controls + Lean 4.36.0 build)
├── LICENSE                                    # MIT License
└── README.md
```

---

## Honest Verification Boundary (Lean 4.36.0 + Mathlib)

Every single one of the 13 Lean files compiles cleanly under `leanprover/lean4:v4.36.0` + `mathlib4` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with `autoImplicit = false`, **zero `sorry`**, **zero `admit`**, and **zero custom `axiom` declarations** (`#print axioms` on all 98 exported theorems prints exclusively `propext`, `Classical.choice`, `Quot.sound`).

The **entire** end-to-end chain from **Theorem 1** through **Theorem 2**, **Theorem 3**, **Corollaries 3.1–3.3**, and **Theorem 4(a)–(b)** is machine-checked in Lean 4.36.0 conditional on **one single explicit `Prop` hypothesis**:

- **`NishiokaAlgebraicMahler : Prop`** (`DualPlaceMahler/RelationMatrixAndDisjointness.lean`, corresponding to `[Nis96, Theorem 5.1.7]`): every algebraic formal power series $g \in \overline{\mathbb{Q}}[[z]]$ satisfying a nontrivial linear $k$-Mahler functional equation over $\overline{\mathbb{Q}}[z]$ ($k \ge 2$) is a rational function in $\overline{\mathbb{Q}}(z)$.

| Component | Paper Reference | Verification Status | Lean Module / Key Theorems |
| :--- | :--- | :--- | :--- |
| Bounded-discrepancy partial sums, AP closure, Collatz block $k$-automaticity | Lemmas 4.1, 4.4; Thm 4 Step 1 | **100% Lean-verified** | `AutomataAndKernel.lean` (`bounded_partial_sum_kAutomatic`, `arith_prog_kAutomatic`, `collatz_block_coeff_kAutomatic`) |
| $k$-regular $\implies$ scalar $k$-Mahler + archimedean & universal $\ell$-adic poly growth; explicit derivative Mahler matrix over $\mathrm{RatFunc}\,\mathbb{Q}$ | Lemma 4.3(i)–(ii); Thm 2 Steps A, B, D | **100% Lean-verified** | `RegularToMahler.lean` (`kRegular_exists_scalar_mahler`, `kRegular_archimedean_poly_growth`, `kRegular_ultrametric_poly_growth`, `derivative_mahler_matrix_det_ratFunc`) |
| Subfield descent, finite coeff field, eventual linearity, doubling, column-wise degree, ultrametric branch majorant, Gauss norm | Cor 1.1; Lemmas 2.1, 2.3–2.5, 2.7; Step (UB) | **100% Lean-verified** | `LiftingCore.lean` (`subfield_descent_linear_form`, `mahler_coeff_mem_subfield`, `eventual_linearity_of_poly_embed`, `multideg_doubling_iter`, `column_wise_degree_bound`, `ultrametric_branch_majorant`, `gauss_norm_mul_le`) |
| Open-disk $p$-adic/real evaluation, termwise derivatives, cleared singular-point augmentation & Theorem 1 $\implies$ Theorem 2 reduction (over $\mathbb{Q}$, $v = p \implies v = \infty$) | Thm 2 (Sec. 3) | **100% Lean-verified** | `PadicDiskEval.lean`, `Theorem2Reduction.lean` (`deriv_convergesOnPadicDisk`, `cleared_augmented_deriv_mahler_system`, `theorem2_from_theorem1`) |
| Single-number-field $p$-adic Liouville lower bound (`DenomHouse` + `Algebra.norm`) | Thm 1 Step (LB) | **100% Lean-verified** | `PadicLiouville.lean` (`padic_liouville_denomHouse`, `iterated_matrix_denomHouse`, `eval_mvPoly_matrix_liouville_bound`) |
| Tate algebra, Neumann inversion, coefficient-wise shift substitution, $p$-adic Identity Theorem, and completely axiom-free $p$-adic analytic branch | Lemmas 2.7, 2.11; Step (UB) | **100% Lean-verified** | `PadicTateAlgebra.lean`, `PadicBranch.lean` (`tate_neumann_inv`, `substShiftPow_gaussNorm_le`, `padic_identity_theorem`, `padic_branch_solves_poly`, `padic_branch_embed_injective`) |
| Relation ideal, Hilbert's Nullstellensatz relation matrix, $K_0$-base change, Gauss-lemma free basis, and relative algebraic closure / linear disjointness | Lemmas 2.2, 2.6, 2.8, 2.12 | **100% Lean-verified** (Lemma 2.12 parameterized by `NishiokaAlgebraicMahler : Prop`) | `RelationMatrixAndDisjointness.lean` (`exists_relation_matrix_and_primitive`, `relationIdeal_base_change_dim`, `integral_poly_ring_free_basis`, `mahler_field_relAlgClosed`, `linear_indep_of_relAlgClosed_simple_ext`) |
| Key Lemma 2.9 & Auxiliary Function Lemma 2.10: full auxiliary function, single-disk Gauss upper bound, non-vanishing, and Liouville contradiction | Lemmas 2.9–2.10 (Sec. 2.6) | **100% Lean-verified** (zero external hypotheses) | `KeyLemma29.lean` (`exists_coeff_number_field`, `exists_single_disk_theta_bound`, `exists_auxiliary_function`, `key_lemma_F_Theta_eq_zero`) |
| Open-disk convergence bridges, prime witness, telescoping, and downstream reductions parameterized by Theorem 2 (`ceilingOrbit_fixed_iff` / `floorOrbit_fixed_iff` for exact fixed-point characterization; `ceiling_map_not_kRegular` / `floor_map_not_kRegular` for part (ii) non-$k$-regularity with $K \neq 0$ proved internally) | Thms 3–4, Cors 3.1–3.3 (Sec. 5) | **100% Lean-verified** | `Applications.lean` (19 audited theorems: `poly_growth_tendsto_padic`, `telescoping_pq_affine`, `supercritical_affine_rigidity`, `ceilingOrbit_fixed_iff`, `ceiling_map_not_kRegular`, `floorOrbit_fixed_iff`, `floor_map_not_kRegular`, `generalized_collatz_rigidity_a`, `generalized_collatz_rigidity_b`) |
| **End-to-End Main Theorems:** Theorem 1 (faithfully over `AlgebraicClosure ℚ` and `ℂ_[p]`, not a restricted subfield), Theorem 2 (over $\mathbb{Q}$, $v = p \implies v = \infty$), Theorem 3 (both $\mathbb{Z}_{(\ell)}$ and $\mathbb{Z}$), Corollaries 3.1–3.3 (non-$k$-regularity of part (ii), including $g_{3/2}$, with `ceilingOrbit_fixed_iff`/`floorOrbit_fixed_iff` giving part (i)), and Theorem 4(a)–(b) | Thms 1–4, Cors 3.1–3.3 | **100% Lean-verified** conditional solely on `NishiokaAlgebraicMahler : Prop` | `Theorem1Lifting.lean` (`theorem1_padic_mahler_lifting`, `theorem2_dual_place_consistency`, `theorem3_supercritical_affine_rigidity`, `theorem3_supercritical_affine_rigidity_int`, `corollary3_1_rounding_word_not_kRegular`, `corollary3_2_ceiling_map_not_kRegular`, `corollary3_2_mahler_3_2_minimal_word_not_kRegular`, `corollary3_3_floor_map_not_kRegular`, `theorem4_generalized_collatz_rigidity_a`, `theorem4_generalized_collatz_rigidity_b`) |
| Nishioka's theorem on algebraic $k$-Mahler power series | `[Nis96, Thm. 5.1.7]` | **External classical theorem (`NishiokaAlgebraicMahler : Prop`)** | Passed explicitly as `Prop` hypothesis in `RelationMatrixAndDisjointness.lean` & `Theorem1Lifting.lean` |
| Multi-function linear-relations generalization (Corollary 2.1) | Cor 2.1 (Sec. 3) | **Tier 2 (paper-only)** | Direct block-diagonal multi-series assembly from Theorem 2 in `paper/main.tex` Sec. 3 (not separately exported in Lean) |

### Trusted Specification Surface (Referee Quick Audit)

Because Lean's `#print axioms` certifies proof soundness rather than definition faithfulness, every custom predicate appearing in the top-level theorem statements is listed below for direct 5-minute inspection:

| Symbol | Exact Location | Mathematical Meaning Audited |
| :--- | :--- | :--- |
| `NishiokaAlgebraicMahler` | `lean/DualPlaceMahler/RelationMatrixAndDisjointness.lean:1924` | `[Nis96, Thm. 5.1.7]` for formal algebraic $k$-Mahler series over $\overline{\mathbb{Q}}[[z]]$ ($k \ge 2$) |
| `PadicLinearMahlerLifting` | `lean/DualPlaceMahler/Theorem2Reduction.lean:47` | Cleared-polynomial Theorem 1 over $\overline{\mathbb{Q}}$ and $\mathbb{C}_p$ (equivalent to $A \in \mathrm{GL}_m(\overline{\mathbb{Q}}(z))$) |
| `DualPlaceSpecializationConsistency` | `lean/DualPlaceMahler/Applications.lean:35` | Theorem 2 over $\mathbb{Q}$ ($v = p \implies v = \infty$), stated purely with Mathlib `HasSum` / `Tendsto`, no regularity assumption |
| `ConvergesOnPadicDisk`, `evalPadic` | `lean/DualPlaceMahler/PadicDiskEval.lean:144,149` | Exact ultrametric open-disk convergence `‖coeff n g‖ * r^n → 0` and `tsum` evaluation in $\mathbb{C}_p$ |
| `HasMahlerRelOfOrder` | `lean/DualPlaceMahler/RegularToMahler.lean:312` | Nontrivial scalar linear $k$-Mahler relation $\sum_{j=0}^m p_j(z) f(z^{k^j}) = 0$ over $\mathbb{Q}[z]$ |
| `IsKRegular` | `lean/DualPlaceMahler/RegularToMahler.lean:28` | Standard Allouche–Shallit linear representation over $\mathbb{Q}$ (Becker's Mahler bridge proved as theorem `kRegular_exists_scalar_mahler`, NOT assumed in definition) |
| `IsKAutomatic` | `lean/DualPlaceMahler/AutomataAndKernel.lean:21` | Standard finite $k$-kernel definition `Set.Finite (kKernel k f)` |
| `ceilingOrbit`, `floorOrbit` | `lean/DualPlaceMahler/Applications.lean:464,661` | Exact ceiling/floor iterations $m_{n+1} = \lceil q m_n / p \rceil$ and $\lfloor q m_n / p \rfloor$ over $\mathbb{Z}$ |
| `collatzOrbit`, `parityWord`, `blockDiscrepancy` | `lean/DualPlaceMahler/Applications.lean:864,873`; `AutomataAndKernel.lean:227` | Compressed generalized Collatz map $T_{q,b}$ on $\mathbb{Z}$, parity word $\omega_n = m_n \bmod 2$, and odd-step discrepancy $S(Ln) - a n$ |

---

## Non-Tautological Numerical Litmus Controls

Running `python scripts/verify_mahler_rigidity.py` executes 5 independent controls using exact `fractions.Fraction`, exact modular arithmetic mod $2^{100}$ in $\mathbb{Z}_{(2)}$, and 60-digit `decimal.Decimal` (Controls 1, 2, 4, 5b use the unnormalized forcing $d_n = p m_{n+1} - q m_n$ with $G_2 = -q m_0$; Controls 3 and 5a use the normalized Collatz block coefficients $c_n$ of Eq. (5.2) with $G_2 = -m_0$):

| Control | $\alpha$ | $G_2(\alpha) \bmod 2^{100}$ | Real sum $G_\infty(\alpha)$ | Gap / Outcome |
| :--- | :---: | :---: | :---: | :---: |
| 1. Ceiling $(2,3)$, $m_0=1$ ($g_{3/2}$) | $2/3$ | $-3$ | $1.866811508654301948$ | $4.866811508654301948$ ($= 3\omega_{3/2}$) |
| 2a. Floor $(2,3)$, $m_0=1$ (fixed) | $2/3$ | $-3$ | $-3.000000000000000$ | $0.000000000000000$ ($K = 0$) |
| 2a. Floor $(2,3)$, $m_0=2$ | $2/3$ | $-6$ | $-1.133188491345698$ | $4.866811508654302$ ($K = \omega_{3/2}$) |
| 2a. Floor $(2,3)$, $m_0=5$ | $2/3$ | $-15$ | $-2.322245986877725$ | $12.677754013122275$ ($K > 0$) |
| 2b. Steering $(3/2)^n$, $m_0=1$ | $2/3$ | $-3$ | $-3.402\times 10^{-36}$ | $3.000000000000000$ ($G_\infty = 0$) |
| 2c. Ceiling $(4,6)$, $m_0=1$ ($\gcd=2, p \nmid q$) | $2/3$ | $-6$ | $3.733623017308604$ | $9.733623017308604$ ($K = \omega_{3/2}$) |
| 3. $3n-1$ cycle $5\to 7\to 10\to 5$ ($c_n$, (5.2)) | $8/9$ | $-5$ | $-5.000000000000000000$ | $1.017\times 10^{-30}$ ($K_\omega = 0$) |
| 4. Thue–Morse $m_n = 3+t_n$ | $2/3$ | $-9$ | $-9.000000000000000000$ | $7.260\times 10^{-35}$ ($K = 0$, $P_0, P_2 \neq 0$) |
| 5a. Subcritical $1\to 2\to 1$ | $4/3$ | $-1$ | $S_{60} = 3.1356\times 10^{7}$ | Real diverges as $(4/3)^M$ |
| 5b. $p\mid q=(2,4)$, $d_n=2t_n$ | $1/2$ | diverges | $1.649816134560430$ | $K = 1.412454033640108$, finite div. |

---

## Reproducing Locally

```bash
# 1. Run all 5 non-tautological numerical litmus controls (Python stdlib only)
python scripts/verify_mahler_rigidity.py

# 2. Fetch precompiled Mathlib v4.36.0 oleans and build Lean 4 formalization
cd lean
lake exe cache get
lake build
cd ..

# 3. Run full static + live Lean/LaTeX/Markdown/privacy/axiom audit
python scripts/verify_lean_audit.py
```

## License

MIT License (see [LICENSE](LICENSE)).
