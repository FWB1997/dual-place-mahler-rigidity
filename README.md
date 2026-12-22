# Dual-Place Mahler–Bernstein Value-Rigidity for Supercritical $(p, q)$-Affine Systems

> **AI Authorship Disclosure:** The mathematical framework, complete proofs, 5-control numerical verification suite, Lean 4.36.0 + Mathlib formalization (55 distinct audited theorems), and research manuscripts in this repository were **predominantly developed by Gemini 4 Neon** under human research direction (`FWB1997`), and stress-tested via independent cold-start adversarial peer review.

This repository contains the complete paper (LaTeX + Markdown), 55-theorem Lean 4.36.0 + Mathlib formalization (covering the combinatorial, algebraic, growth-bound, lifting-core building blocks, and all downstream application reductions conditional on Theorem 2 passed as an explicit `Prop` hypothesis), automated axiom/hygiene audit, and non-tautological numerical verification suite for **Dual-Place ($v = p$ vs. $v = \infty$) Mahler–Bernstein Value-Rigidity**.

---

## Core Mathematical Results

1. **Theorem 1 ($p$-Adic Univariate Linear Mahler Lifting) & Corollary 1.1 (Subfield Descent):**
   A $p$-adic lifting theorem over $\mathbb{C}_p$, self-contained modulo Nishioka's theorem on algebraic Mahler functions `[Nis96, Theorem 5.1.7]` (adapting Adamczewski–Faverjon [AF23] to non-archimedean places while resolving its printed multidegree/denominator gaps—independently documented in the complex setting by R. Stephan `[Ste26b, Appendix A]`—via exact eventual linearity, column-wise degree bounds, a single fixed number field $\mathbf{k}_0$, a single-disk ultrametric Gauss-norm upper bound, and free-module descent over the PID $\overline{\mathbb{Q}}[z]$).
2. **Theorem 2 (Dual-Place Specialization Consistency at $v = p$ vs. $v = \infty$, Including Singular Points) & Corollary 2.1:**
   Let $p$ be prime, $k \ge 2$, and $f(z) \in \mathbb{Q}[[z]]$ satisfy a nontrivial scalar $k$-Mahler equation converging on both $D_p(0, R_p)$ and $D_\infty(0, R_\infty)$. For **any** $\alpha \in \mathbb{Q}^\times$ (no regularity assumption!) with $0 < |\alpha|_p < \min(R_p, 1)$ and $0 < |\alpha|_\infty < \min(R_\infty, 1)$, and any $c \in \mathbb{Q}$:
   $$f_p(\alpha) = c \text{ in } \mathbb{Q}_p \quad \Longrightarrow \quad f_\infty(\alpha) = c \text{ in } \mathbb{R}.$$
   Singular points are handled without assuming regularity via a minimal-order companion matrix, shift to a regular point $\beta = \alpha^{k^M}$, and a $(\nu + 1)m$-dimensional block lower-triangular derivative Mahler system.
3. **Theorem 3 (Master Supercritical $(p, q)$-Affine Rigidity) & Corollaries 3.1–3.3:**
   Under the sharp necessary-and-sufficient condition $p < q$ and $p \nmid q$ (picking a prime $\ell$ with $v_\ell(p) > v_\ell(q)$), for any $(m_n) \subset \mathbb{Z}_{(\ell)}$ with $d_n := p m_{n+1} - q m_n$: if $(d_n)$ is $k$-regular over $\mathbb{Q}$ for some $k \ge 2$, then the limit $K := \lim_{n \to \infty} m_n (p/q)^n$ exists in $\mathbb{R}$ and equals $0$. Immediate consequences:
   - **Corollary 3.1 (Mahler $Z_{q/p}$-Numbers & $(3/2)^n$ Steering Word):** Any rounding sequence $m_n = x(q/p)^n + o((q/p)^n)$ ($x \neq 0$) — covering every Mahler $Z_{q/p}$-number $x > 0$ (even $0 < x < 1$) and the nearest-integer $(3/2)^n$ steering word — has non-$k$-regular $d_n$ for all $k \ge 2$ (providing a Subspace-Theorem-free non-$k$-regularity theorem orthogonal to Stephan's superlinear complexity bound in `arXiv:2607.11648`).
   - **Corollary 3.2 (Ceiling Map $m_{n+1} = \lceil q m_n / p \rceil$):** For sharp $2 \le p < q$ with $p \nmid q$, $m_0$ is a fixed point iff $-\frac{p-1}{q-p} \le m_0 \le 0$; for every other $m_0 \in \mathbb{Z}$, $(d_n)$ is non-$k$-regular (hence non-$k$-automatic) for all $k \ge 2$. In particular, for $(p, q) = (2, 3), m_0 = 1$, this **unconditionally resolves the open automaticity question left untouched by Ralf Stephan (`arXiv:2609.19007`, Theorem B and Remark 1.7)** regardless of whether $\omega_{3/2} \approx 1.6222705$ is rational, algebraic, or transcendental.
   - **Corollary 3.3 (Floor Map $m_{n+1} = \lfloor q m_n / p \rfloor$):** Exact sharp dichotomy for $2 \le p < q$, $p \nmid q$: fixed point iff $0 \le m_0 \le \frac{p-1}{q-p}$; non-$k$-regular for every other $m_0 \in \mathbb{Z}$ (even when $G_\ell(p/q)$ and $G_\infty(p/q)$ are both negative).
4. **Theorem 4 (Generalized Collatz Maps $T_{q, b}$):**
   For odd $q \ge 3$, odd $b \in \mathbb{Z}$, rational supercritical odd-step density $2^L < q^a$ ($\alpha = 2^L / q^a < 1$), bounded discrepancy $|S(Ln) - a n| \le E$, and $k$-automatic parity word $(\omega_n)$:
   - **(a)** For every odd $b \in \mathbb{Z}$ (including $3n-1$ and $5n-1$), the orbit $(m_n)$ is uniformly bounded and eventually periodic;
   - **(b)** If $m_0 b > 0$ (including $3n+1$ and $5n+1$ on $\mathbb{Z}_{>0}$), no such orbit exists at all.
   *(Sober scope note: this is a rigidity theorem for bounded-discrepancy $k$-automatic orbits, not a resolution of the Collatz conjecture; generic divergent orbits of $5n+1$ or hypothetical divergent orbits of $3n+1$ are expected to exhibit $\Omega(\sqrt{n})$ discrepancy rather than $O(1)$.)*

---

## Repository Structure

```text
dual-place-mahler-rigidity/
├── paper/
│   ├── main.tex                         # Complete publication-grade AMS-art manuscript
│   └── dual_place_mahler_rigidity.md    # Synchronized full Markdown version
├── lean/
│   ├── lean-toolchain                   # Pinned leanprover/lean4:v4.36.0
│   ├── lakefile.toml                    # Pinned mathlib4 rev fc4f59e5..., autoImplicit=false
│   ├── lake-manifest.json               # Portable lockfile
│   ├── DualPlaceMahler.lean             # Root library + #print axioms audit of all 55 distinct theorems
│   └── DualPlaceMahler/
│       ├── AutomataAndKernel.lean       # Lemma 4.1 (choice-free Myhill-Nerode), Lemma 4.4, Collatz block coeffs
│       ├── RegularToMahler.lean         # Lemma 4.3 (Becker backward iteration + universal l-adic growth), Thm 2 algebra
│       ├── LiftingCore.lean             # Cor 1.1 & Lemmas 2.1, 2.3, 2.4, 2.5, 2.7, Step (UB) Gauss norm
│       └── Applications.lean            # Thm 3, Cors 3.1-3.3, Thm 4(a)-(b) parameterized by Thm 2 Prop
├── scripts/
│   ├── verify_mahler_rigidity.py        # 5 non-tautological exact Fraction / mod 2^100 / 60-digit Decimal controls
│   └── verify_lean_audit.py             # Static Lean/LaTeX/Markdown/privacy + live lake build & axiom audit
├── .github/workflows/ci.yml             # GitHub Actions CI (Python controls + Lean 4.36.0 build)
├── LICENSE                              # MIT License
└── README.md
```

---

## Honest Verification Boundary (Lean 4.36.0 + Mathlib)

Every single Lean file compiles cleanly under `leanprover/lean4:v4.36.0` + `mathlib4` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with `autoImplicit = false`, **zero `sorry`**, **zero `admit`**, and **zero custom axioms** (`#print axioms` on all 55 distinct exported theorems prints exclusively `propext`, `Classical.choice`, `Quot.sound`).

| Component | Paper Reference | Verification Status | Lean Module / Key Theorems |
| :--- | :--- | :--- | :--- |
| Bounded-discrepancy partial sums of $k$-automatic sequences | Lemma 4.1 | **100% Lean-verified** | `AutomataAndKernel.lean` (`bounded_partial_sum_kAutomatic`) |
| Arithmetic progression & Collatz block $k$-automaticity | Lemma 4.4, Thm 4 Step 1 | **100% Lean-verified** | `AutomataAndKernel.lean` (`arith_prog_kAutomatic`, `blockDiscrepancy_kAutomatic`, `collatz_block_coeff_kAutomatic`) |
| $k$-regular $\implies$ scalar $k$-Mahler ($A_0, A_d \neq 0$) + archimedean & universal $\ell$-adic poly growth | Lemma 4.3(i)–(ii) | **100% Lean-verified** | `RegularToMahler.lean` (`kRegular_exists_scalar_mahler`, `kRegular_archimedean_poly_growth`, `kRegular_ultrametric_poly_growth`) |
| Minimal-order $p_0 \neq 0$, companion $\det$, chain-rule $U_{j,t}^{(q)}$, explicit derivative Mahler matrix $\widetilde{A}(z)$ & $\det$ | Thm 2 Steps A, B, D | **100% Lean-verified** | `RegularToMahler.lean` (`minimal_mahler_p0_ne_zero`, `companion_matrix_det`, `formal_deriv_substPow`, `derivativeMahlerMatrix_lower`, `derivativeMahlerMatrix_diag`, `derivative_mahler_matrix_det_ratFunc`) |
| Subfield descent, finite coeff field, eventual linearity (from non-fin-dim / poly embed), doubling, column-wise degree, ultrametric branch majorant, Gauss norm | Cor 1.1; Lemmas 2.1, 2.3–2.5, 2.7; Step (UB) | **100% Lean-verified** | `LiftingCore.lean` (`subfield_descent_linear_form`, `mahler_coeff_mem_subfield`, `eventual_linearity_of_poly_embed`, `multideg_doubling_bound`, `column_wise_degree_bound`, `ultrametric_branch_majorant`, `gauss_norm_mul_le`, `gauss_norm_xi_plus_u_pow`) |
| Master $(p, q)$-affine rigidity, rounding/$Z_{q/p}$/steering, ceiling & floor sharp dichotomies, generalized Collatz $T_{q, b}$ | Thm 3, Cors 3.1–3.3, Thm 4(a)–(b) | **100% Lean-verified** (explicitly parameterized by `DualPlaceSpecializationConsistency : Prop` with open-disk radii $R_p, R_\infty$, no custom axiom) | `Applications.lean` (`poly_growth_tendsto_padic`, `supercritical_affine_rigidity_int`, `rounding_word_not_kRegular`, `ceiling_map_not_kRegular`, `floor_map_not_kRegular`, `generalized_collatz_rigidity_a`, `generalized_collatz_rigidity_b`) |
| Full analytic / Nullstellensatz / $p$-adic Liouville / Nishioka [Nis96, Thm 5.1.7] assembly of Theorem 1 & analytic bridge of Theorem 2 | Thm 1 (Sec. 2), Thm 2 (Sec. 3) | **Complete self-contained proof in manuscript** (not formalized end-to-end in Lean) | `paper/main.tex` Sections 2–3 |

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
| 3. $3n-1$ cycle $5\to 7\to 10\to 5$ ($c_n$, Eq. (5.2)) | $8/9$ | $-5$ | $-5.000000000000000000$ | $1.017\times 10^{-30}$ ($K_\omega = 0$) |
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
