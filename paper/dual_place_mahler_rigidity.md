# Dual-Place Mahler–Bernstein Value-Rigidity: $p$-Adic Lifting, Singular Points, and Applications to $(p,q)$-Affine and Generalized Collatz Dynamics

**Author:** FWB1997

**Authorship disclosure:** The mathematical proofs, numerical verification suite, Lean 4 formalization, and manuscript were predominantly developed by Gemini 4 Neon under human direction by the author.

**2020 Mathematics Subject Classification:** Primary 11J81, 11B85; Secondary 11J61, 11B37, 37P99

**Keywords:** Mahler's method, $p$-adic lifting, $k$-regular sequences, $k$-automatic sequences, rational base number systems, Mahler's $3/2$ problem, generalized Collatz maps

---

## Abstract

We establish a dual-place value-rigidity principle for scalar $k$-Mahler functions over $\mathbb{Q}$ evaluated simultaneously at a non-archimedean place $v = p$ and at the archimedean place $v = \infty$. First, we prove a $p$-adic univariate linear Mahler lifting theorem (Theorem 1) that is self-contained modulo Nishioka's theorem on algebraic Mahler functions [Nis96, Theorem 5.1.7], transposing the complex lifting method of Adamczewski and Faverjon (2023) to $\mathbb{C}_p$ while resolving two technical obstructions in the printed argument (left-multiplication degree control in the auxiliary function and free-module descent over a PID, both independently documented in the complex setting by R. Stephan [Ste26b, Appendix A]) as well as the two-field issue in the Liouville lower bound. Second, by combining minimal-order reduction with derivative-system augmentation, we remove all regularity assumptions on the evaluation point and prove our conceptual centerpiece (Theorem 2): if $f(z) \in \mathbb{Q}[[z]]$ is a scalar $k$-Mahler series converging on both $D_p(0, R_p)$ and $D_\infty(0, R_\infty)$, and $\alpha \in \mathbb{Q}^\times$ satisfies $0 < |\alpha|_p < \min(R_p, 1)$ and $0 < |\alpha|_\infty < \min(R_\infty, 1)$, then $f_p(\alpha) = c \in \mathbb{Q}$ in $\mathbb{Q}_p$ forces $f_\infty(\alpha) = c$ in $\mathbb{R}$.

Pairing Theorem 2 with Becker's Mahler embedding for $k$-regular sequences and universal unit-disk convergence at all places yields a sharp value-rigidity theorem for supercritical $(p,q)$-affine recurrences $d_n = p m_{n+1} - q m_n$ under the necessary and sufficient condition $p < q$ and $p \nmid q$ (Theorem 3). As immediate consequences: (i) the digit sequences of arbitrary rounding maps $m_n = x(q/p)^n + o((q/p)^n)$ ($x \neq 0$)—including Mahler $Z_{q/p}$-numbers and the $(3/2)^n$ nearest-integer steering word—are not $k$-regular for any $k \ge 2$; (ii) the ceiling recurrence $m_{n+1} = \lceil q m_n / p \rceil$ and floor recurrence $m_{n+1} = \lfloor q m_n / p \rfloor$ admit exact fixed-point dichotomies, unconditionally resolving R. Stephan's automaticity question for the base-$3/2$ minimal word $g_{3/2}$ regardless of whether $\omega_{3/2}$ is algebraic or transcendental; and (iii) for generalized Collatz maps $T_{q,b}$ ($q \ge 3$ and $b$ odd), any supercritical $k$-automatic parity orbit of bounded odd-step discrepancy is uniformly bounded and eventually periodic, and no such orbit exists when $m_0 b > 0$ (Theorem 4). We accompany the proofs with five non-tautological numerical litmus controls and an end-to-end Lean 4 formalization verifying Theorems 1, 2, 3, and 4 and Corollaries 1.1 and 3.1–3.3 conditional solely on Nishioka's theorem on algebraic Mahler power series (passed as an explicit `Prop` hypothesis, with zero `sorry` and zero custom axioms).

---

## 1. Introduction and Main Results

### 1.1. Motivation and Dual-Place Rigidity

A recurring phenomenon in arithmetic dynamics and Diophantine approximation is that the same formal power series $G(z) = \sum_{n=0}^\infty d_n z^n \in \mathbb{Q}[[z]]$, evaluated at a single rational point $\alpha = p/q$ that is simultaneously contractive at a finite prime $\ell$ ($|\alpha|_\ell < 1$) and at the archimedean place ($|\alpha|_\infty < 1$), can converge to an explicit rational number in $\mathbb{Q}_\ell$ while converging to a completely different real number in $\mathbb{R}$.

The prototypical instance arises from a telescoping recurrence $p m_{n+1} - q m_n = d_n$ with $m_n \in \mathbb{Z}$, $0 < p < q$, and $p \nmid q$. Choosing a prime $\ell$ with $v_\ell(p) > v_\ell(q)$, the partial sums satisfy the exact identity

$$
\sum_{n=0}^{N-1} d_n \left(\frac{p}{q}\right)^n = q\left(m_N \left(\frac{p}{q}\right)^N - m_0\right)
$$

simultaneously in $\mathbb{Q}_\ell$ and in $\mathbb{R}$. Whenever $(d_n)$ has at most polynomial growth at both places, the $\ell$-adic limit collapses unconditionally to $G_\ell(p/q) = -q m_0 \in \mathbb{Q}$ because $|m_N (p/q)^N|_\ell \le |p/q|_\ell^N \to 0$. Over $\mathbb{R}$, however, the limit $G_\infty(p/q) = q(K - m_0)$ records the asymptotic growth constant $K := \lim_{N \to \infty} m_N (p/q)^N$. Whenever $K \neq 0$, the two specializations disagree:

$$
G_\ell(p/q) = -q m_0 \neq q(K - m_0) = G_\infty(p/q).
$$

This tension underlies Mahler's $3/2$ problem [Mah68], the rational base-$3/2$ numeration system of Akiyama, Frougny, and Sakarovitch [AFS08], recent investigations by Stephan on the $(3/2)^n$ steering word [Ste26a] and the minimal word $g_{3/2}$ [Ste26b], and Bernstein's $2$-adic conjugacy for the $3n+1$ problem [Ber94, BL96, Lag85].

In Mahler's transcendence method [Nis96, Phi15, AF17, AF23], algebraic and linear relations among special values of Mahler functions at algebraic points are lifted to functional relations over $\overline{\mathbb{Q}}[z]$. Because a formal functional identity in $\mathbb{Q}[[z]]$ specializes coherently at *every* place where the series converges, a $p$-adic linear lifting theorem immediately forces a sharp *dual-place specialization consistency*: a scalar $k$-Mahler function over $\mathbb{Q}$ cannot take a rational value $c$ at $v = p$ and a different real value at $v = \infty$. In particular, any discrepancy $G_\ell(\alpha) \neq G_\infty(\alpha)$ with $G_\ell(\alpha) \in \mathbb{Q}$ acts as an unconditional obstruction to $(d_n)$ being $k$-regular (and hence $k$-automatic) for every integer $k \ge 2$, regardless of whether the real limit $G_\infty(\alpha)$ is rational, algebraic irrational, or transcendental.

### 1.2. Main Results

Let $p$ be a rational prime and let $\mathbb{C}_p$ be the completion of an algebraic closure of $\mathbb{Q}_p$, equipped with the ultrametric absolute value $|\cdot|_p$ normalized by $|p|_p = p^{-1}$. Fix an embedding $\overline{\mathbb{Q}} \hookrightarrow \mathbb{C}_p$ and identify $\overline{\mathbb{Q}}$ with its image in $\mathbb{C}_p$. For $R > 0$, write $D_p(0, R) := \{z \in \mathbb{C}_p : |z|_p < R\}$ and $D_\infty(0, R) := \{z \in \mathbb{C} : |z|_\infty < R\}$. If $g(z) = \sum_{s=0}^\infty g_s z^s \in \overline{\mathbb{Q}}[[z]]$ converges on $D_p(0, R)$ (meaning $\lim_{s \to \infty} |g_s|_p r^s = 0$ for every $0 < r < R$), we write $g_p(z) \in \mathbb{C}_p$ for its analytic sum at $z \in D_p(0, R)$, and similarly $g_\infty(z) \in \mathbb{C}$ on $D_\infty(0, R)$.

Our first result is a $p$-adic univariate linear Mahler lifting theorem, self-contained modulo Nishioka's theorem on algebraic Mahler functions [Nis96, Theorem 5.1.7]. We position it transparently as a $p$-adic transposition of the complex relation-matrix lifting framework of Adamczewski and Faverjon [AF23] (building on [Nis96, Phi15, AF17], alongside earlier $p$-adic Mahler-method developments discussed in [Bec94, Nis96]). In the complex setting, R. Stephan [Ste26b, Appendix A] independently formalized [AF23, §2] in Lean 4 (modulo two foundational Mahler inputs) and documented two printed gaps in [AF23]; our $p$-adic proof resolves both gaps cleanly—namely the degree bound under left matrix multiplication in the auxiliary function and the free-module descent over a PID avoiding denominator blow-up—and eliminates the two-field obstruction in the height lower bound by working over a single fixed number field $\mathbf{k}_0$.

**Theorem 1 ($p$-Adic Univariate Linear Mahler Lifting Theorem).** Let $k \ge 2$ and $m \ge 1$ be integers, let $A(z) \in \operatorname{GL}_m(\overline{\mathbb{Q}}(z))$, and let $\mathbf{f}(z) = (f_1(z), \dots, f_m(z))^\top \in \overline{\mathbb{Q}}[[z]]^m$ be a vector of formal power series converging on $D_p(0, R)$ ($R > 0$) and solving the $k$-Mahler system

$$
\mathbf{f}(z) = A(z)\mathbf{f}(z^k) \quad \text{in } \overline{\mathbb{Q}}((z))^m.
$$

Let $\alpha \in \overline{\mathbb{Q}}^\times$ satisfy $0 < |\alpha|_p < \min(R, 1)$ and assume that $\alpha$ is *regular* with respect to $A(z)$, meaning that for every integer $n \ge 0$, $\alpha^{k^n}$ is neither a pole of any entry of $A(z)$ nor a zero of $\det A(z)$. Let $L(\mathbf{X}) = \boldsymbol{\tau} \mathbf{X} \in \overline{\mathbb{Q}}[X_1, \dots, X_m]$ ($\boldsymbol{\tau} = (\tau_1, \dots, \tau_m) \in \overline{\mathbb{Q}}^m$) be a linear form such that

$$
L(\mathbf{f}_p(\alpha)) = 0 \quad \text{in } \mathbb{C}_p.
$$

Then there exists $\overline{L}(z, \mathbf{X}) \in \overline{\mathbb{Q}}[z, X_1, \dots, X_m]$, linear in $X_1, \dots, X_m$, such that

$$
\overline{L}(z, \mathbf{f}(z)) = 0 \quad \text{in } \overline{\mathbb{Q}}[[z]] \qquad \text{and} \qquad \overline{L}(\alpha, \mathbf{X}) = L(\mathbf{X}).
$$

**Corollary 1.1 (Subfield Descent).** In the setting of Theorem 1, if $K_f \subset \overline{\mathbb{Q}}$ is a subfield (for instance $K_f = \mathbb{Q}$) such that $\mathbf{f}(z) \in K_f[[z]]^m$, $\alpha \in K_f^\times$, and $L(\mathbf{X}) \in K_f[\mathbf{X}]$, then $\overline{L}(z, \mathbf{X})$ may be chosen in $K_f[z, \mathbf{X}]$.

The conceptual centerpiece of this paper is the following singularity-free dual-place consistency principle. Crucially, no regularity hypothesis on $\alpha$ is assumed: any singularity along the forward Mahler orbit $\{\alpha^{k^n}\}_{n \ge 0}$ is absorbed by shifting to a regular iterate $\beta = \alpha^{k^M}$ and lifting through the $(\nu + 1)m$-dimensional derivative Mahler system.

**Theorem 2 (Dual-Place Specialization Consistency at $v = p$ vs. $v = \infty$).** Let $p$ be a rational prime and $k \ge 2$ an integer. Let $f(z) \in \mathbb{Q}[[z]]$ satisfy a nontrivial scalar linear $k$-Mahler equation

$$
p_0(z) f(z) + p_1(z) f(z^k) + \dots + p_m(z) f(z^{k^m}) = 0 \quad \text{in } \mathbb{Q}[[z]],
$$

where $p_0, \dots, p_m \in \mathbb{Q}[z]$ are not all zero. Suppose that $f(z)$ converges on both a $p$-adic disk $D_p(0, R_p) \subset \mathbb{C}_p$ and a complex disk $D_\infty(0, R_\infty) \subset \mathbb{C}$ with $R_p, R_\infty > 0$, with respective sums $f_p$ and $f_\infty$. Let $\alpha \in \mathbb{Q}^\times$ satisfy

$$
0 < |\alpha|_p < \min(R_p, 1) \qquad \text{and} \qquad 0 < |\alpha|_\infty < \min(R_\infty, 1).
$$

Then for every $c \in \mathbb{Q}$,

$$
f_p(\alpha) = c \text{ in } \mathbb{Q}_p \quad \Longrightarrow \quad f_\infty(\alpha) = c \text{ in } \mathbb{R}.
$$

**Corollary 2.1 (Dual-Place Consistency of Arbitrary $\mathbb{Q}$-Linear Relations).** Let $p$ be a rational prime and $k \ge 2$ a common integer. Let $f_1(z), \dots, f_r(z) \in \mathbb{Q}[[z]]$ be scalar $k$-Mahler functions all converging on both $D_p(0, R_p)$ and $D_\infty(0, R_\infty)$ ($R_p, R_\infty > 0$), and let $\alpha \in \mathbb{Q}^\times$ satisfy $0 < |\alpha|_p < \min(R_p, 1)$ and $0 < |\alpha|_\infty < \min(R_\infty, 1)$. Then for all $\gamma_0, \gamma_1, \dots, \gamma_r \in \mathbb{Q}$,

$$
\sum_{t=1}^r \gamma_t f_{t, p}(\alpha) = \gamma_0 \text{ in } \mathbb{Q}_p \quad \Longrightarrow \quad \sum_{t=1}^r \gamma_t f_{t, \infty}(\alpha) = \gamma_0 \text{ in } \mathbb{R}.
$$

**Remark 1.1 (Dependent Bases, Independent Bases, Converse Direction, and $\overline{\mathbb{Q}}$-Coefficients).** Corollary 2.1 extends immediately to scalar $k_t$-Mahler functions $f_1, \dots, f_r$ whose bases $k_1, \dots, k_r \ge 2$ are *pairwise multiplicatively dependent*: choosing positive integers $e_1, \dots, e_r$ with a common power $k = k_1^{e_1} = \dots = k_r^{e_r}$, iterating each companion system $e_t$ times shows that every $f_t$ is $k$-Mahler, reducing to Corollary 2.1. By contrast, multiplicatively *independent* bases $k_t$ are not covered by a single block-diagonal Mahler system (for independent bases over $\mathbb{C}$, see [AF26]). Note also that the archimedean-to-$p$-adic converse $f_\infty(\alpha) = c \implies f_p(\alpha) = c$ holds by the identical singular-point reduction applied to the complex lifting theorem of [AF17, AF23]. Finally, the proofs of Theorem 2 and Corollary 2.1 carry over verbatim over $\overline{\mathbb{Q}}$ for any fixed pair of embeddings $\iota_p : \overline{\mathbb{Q}} \hookrightarrow \mathbb{C}_p$ and $\iota_\infty : \overline{\mathbb{Q}} \hookrightarrow \mathbb{C}$ (dropping Corollary 1.1 and evaluating $\overline{L} \in \overline{\mathbb{Q}}[z, X_0, \mathbf{X}]$ via $\iota_\infty$).

Combining Theorem 2 with Becker's Mahler embedding for $k$-regular sequences [Bec94] and universal unit-disk convergence at all places (Lemma 4.3), we obtain a sharp rigidity theorem for supercritical $(p,q)$-affine recurrences. Here we use $p, q \in \mathbb{Z}_{>0}$ for the recurrence parameters and $\ell$ for a witnessing prime divisor.

**Theorem 3 (Supercritical $(p,q)$-Affine Value-Rigidity).** Let $p, q \in \mathbb{Z}_{>0}$ satisfy $p < q$ and $p \nmid q$, and fix a prime $\ell$ such that $v_\ell(p) > v_\ell(q)$. Let $(m_n)_{n \ge 0}$ be a sequence in $\mathbb{Z}_{(\ell)}$ (in particular, any integer sequence), and define the discrepancy sequence

$$
d_n := p m_{n+1} - q m_n \qquad (n \ge 0).
$$

If $(d_n)_{n \ge 0}$ is $k$-regular over $\mathbb{Q}$ for some integer $k \ge 2$ (in particular, if $(d_n)_{n \ge 0}$ is $k$-automatic), then the limit

$$
K := \lim_{n \to \infty} m_n \left(\frac{p}{q}\right)^n
$$

exists in $\mathbb{R}$ and equals $0$.

The divisibility hypothesis $p \nmid q$ in Theorem 3 is sharp: if $p \mid q$, say $q/p = r \in \mathbb{Z}_{\ge 2}$, then the recurrence $m_{n+1} = r m_n + t_n$ with Thue–Morse digits $t_n \in \{0, 1\}$ has $2$-automatic digits $d_n = p t_n$ and strictly positive limit $K > 0$ (see Control 5b in Section 6).

Three sharp corollaries follow directly from Theorem 3.

**Corollary 3.1 (Arbitrary Rounding, Steering Words, and Mahler $Z_{q/p}$-Numbers).** Let $p, q \in \mathbb{Z}_{>0}$ satisfy $p < q$ and $p \nmid q$, let $x \in \mathbb{R} \setminus \{0\}$, and let $(m_n)_{n \ge 0} \subset \mathbb{Z}$ satisfy $m_n = x (q/p)^n + o((q/p)^n)$ (in particular, $m_n = \lfloor x (q/p)^n + \theta \rfloor$ for any $\theta \in \mathbb{R}$). Then the discrepancy/steering word $d_n := p m_{n+1} - q m_n$ (which is bounded whenever $m_n = x(q/p)^n + O(1)$, unlike the exponentially growing orbit $(m_n)$) is not $k$-regular (and hence not $k$-automatic) for any integer $k \ge 2$.

- (i) *Mahler $Z_{q/p}$-numbers:* If $x > 0$ is a $Z_{q/p}$-number, meaning $\{x (q/p)^n\} \in [0, 1/p)$ for all $n \ge 0$ (including $0 < x < 1$, where $m_0 = 0$ and no shifting is required), then $m_n = \lfloor x (q/p)^n \rfloor$ has digits $d_n \in \{0, \dots, \lfloor (q-1)/p \rfloor\}$ (for $q/p = 3/2$, $d_n = m_n \bmod 2 \in \{0, 1\}$) that are not $k$-regular for any $k \ge 2$.
- (ii) *$(3/2)^n$ nearest-integer steering word [Ste26a]:* Taking $(p, q) = (2, 3)$, $x = 1$, and $\theta = 1/2$, the sequence $m_n = \lfloor (3/2)^n + 1/2 \rfloor$ has signed steering digits $d_n = 2 m_{n+1} - 3 m_n \in \{-2, -1, 0, 1, 2\}$ with $G_2(2/3) = -3 \neq 0 = G_\infty(2/3)$, and $(d_n)$ is not $k$-regular for any $k \ge 2$.

Because every $k$-automatic sequence has linear subword complexity $p(n) = O(n)$ and finite-valued $k$-regularity reduces to $k$-automaticity by Allouche–Shallit [AS92, Theorem 2.3], non-$k$-automaticity (and hence non-$k$-regularity) of the $(3/2)^n$ nearest-integer steering word in Corollary 3.1(ii) is already implied by R. Stephan's superlinear subword-complexity bound $p_T(n)/n \to \infty$ in [Ste26a]. Thus Corollary 3.1(ii) provides a shorter, Subspace-Theorem-free independent proof via Mahler's method—simultaneously covering every Mahler $Z_{q/p}$-number and unbounded $o((q/p)^n)$ rounding errors—rather than a strictly stronger statement than [Ste26a].

**Corollary 3.2 (Sharp Dichotomy for the Ceiling Map $m_{n+1} = \lceil q m_n / p \rceil$).** Let $2 \le p < q$ be integers with $p \nmid q$ (equivalently, $p, q \in \mathbb{Z}_{>0}$ with $p < q$ and $p \nmid q$). For $m_0 \in \mathbb{Z}$, define $m_{n+1} := \lceil q m_n / p \rceil$ and $d_n := p m_{n+1} - q m_n \in \{0, \dots, p-1\}$.

- (i) If $-\frac{p-1}{q-p} \le m_0 \le 0$, then $m_n \equiv m_0$ is a fixed point, $d_n \equiv -(q-p)m_0$ is constant, and $K = 0$.
- (ii) For every other integer $m_0 \in \mathbb{Z}$ (in particular, every $m_0 \ge 1$), one has $K \neq 0$, and $(d_n)_{n \ge 0}$ is not $k$-regular (hence not $k$-automatic) for any integer $k \ge 2$.

Taking $(p, q) = (2, 3)$ and $m_0 = 1$ in Corollary 3.2 yields the minimal word $g_{3/2} = (d_n)_{n \ge 0} \in \{0, 1\}^{\mathbb{N}}$ of the rational base-$3/2$ numeration system [AFS08]. By contrast with Corollary 3.1(ii), Corollary 3.2 strictly improves [Ste26b, Theorem B and Remark 1.7]: it unconditionally resolves the open automaticity question for $g_{3/2}$ without assuming anything about the algebraicity or transcendence of the associated constant $\omega_{3/2} = \lim_{n \to \infty} m_n (2/3)^n \approx 1.6222705$.

**Corollary 3.3 (Sharp Dichotomy for the Floor Map $m_{n+1} = \lfloor q m_n / p \rfloor$).** Let $2 \le p < q$ be integers with $p \nmid q$ (equivalently, $p, q \in \mathbb{Z}_{>0}$ with $p < q$ and $p \nmid q$). For $m_0 \in \mathbb{Z}$, define $m_{n+1} := \lfloor q m_n / p \rfloor$ and $d_n := p m_{n+1} - q m_n \in \{-(p-1), \dots, 0\}$.

- (i) If $0 \le m_0 \le \frac{p-1}{q-p}$, then $m_n \equiv m_0$ is a fixed point, $d_n \equiv -(q-p)m_0$ is constant, and $K = 0$.
- (ii) For every other integer $m_0 \in \mathbb{Z}$ (in particular, every $m_0 > \frac{p-1}{q-p}$ and every $m_0 \le -1$), one has $K \neq 0$, and $(d_n)_{n \ge 0}$ is not $k$-regular (hence not $k$-automatic) for any integer $k \ge 2$.

Note that in Corollary 3.3(ii) when $m_0 > \frac{p-1}{q-p}$, both $G_\ell(p/q) = -q m_0 < 0$ and $G_\infty(p/q) = q(K - m_0) < 0$ share the same sign, yet remain strictly distinct ($K > 0$), illustrating that Theorem 3 operates strictly beyond sign-comparison arguments.

**Remark 1.2 (Finite-Alphabet Equivalence and Scope of $k$-Regularity).** By Allouche–Shallit [AS92, Theorem 2.3], a $k$-regular sequence taking only finitely many values (in particular, any bounded integer-valued sequence) is automatically $k$-automatic. Consequently, for bounded integer-valued discrepancy or digit words such as those in Corollaries 3.1(i)–(ii), 3.2, and 3.3, non-$k$-regularity is equivalent to non-$k$-automaticity. The genuine extra generality of Theorem 3 (and the general $o((q/p)^n)$ form of Corollary 3.1) beyond $k$-automaticity applies to *unbounded* rational or integer discrepancy sequences $(d_n)_{n \ge 0}$, where $k$-regularity is strictly more general than $k$-automaticity and Lemma 4.3(ii) still guarantees universal $\ell$-adic and archimedean unit-disk convergence.

Finally, we apply dual-place value-rigidity and our $k$-kernel partial-sum lemma (Lemma 4.1) to generalized compressed Collatz maps. Let $q \ge 3$ and $b \in \mathbb{Z}$ be *odd* integers (in particular, $b \neq 0$), and define $T_{q,b} : \mathbb{Z} \to \mathbb{Z}$ by

$$
T_{q,b}(m) := \begin{cases}
m/2 & \text{if } m \equiv 0 \pmod{2}, \\
(qm + b)/2 & \text{if } m \equiv 1 \pmod{2}.
\end{cases} \tag{1.1}
$$

For $m_0 \in \mathbb{Z}$, let $m_{n+1} := T_{q,b}(m_n)$, let $\omega_n := m_n \bmod 2 \in \{0, 1\}$ be the parity word, and let $S(n) := \sum_{j=0}^{n-1} \omega_j$ be the odd-step count.

**Theorem 4 (Supercritical Bounded-Discrepancy Rigidity for Generalized Collatz Maps).** Let $q \ge 3$ and $b \in \mathbb{Z}$ be odd integers, and let $(m_n)_{n \ge 0}$ be an orbit of the compressed generalized Collatz map $T_{q,b}(m) = m/2$ ($m$ even), $(qm+b)/2$ ($m$ odd) in (1.1), with parity word $(\omega_n)_{n \ge 0}$ and odd-step count $S(n) = \sum_{j=0}^{n-1} \omega_j$. Suppose there exist integers $1 \le a \le L$ and $E \in \mathbb{N}$ such that:

1. *Supercriticality:* $2^L < q^a$ (equivalently, $\alpha := 2^L / q^a \in (0, 1)$, i.e., rational odd-step density $a/L > \log 2 / \log q$);
2. *Bounded discrepancy:* $|S(Ln) - a n| \le E$ for all $n \ge 0$ (equivalently, $|S(N) - \frac{a}{L} N| = O(1)$);
3. *$k$-automaticity:* $(\omega_n)_{n \ge 0}$ is $k$-automatic for some integer $k \ge 2$.

Then:

- (a) For any odd $b \in \mathbb{Z}$ (including $3n-1$, $5n-1$, and $3n+1$ on $\mathbb{Z}_{<0}$), the orbit $(m_n)_{n \ge 0}$ is uniformly bounded and eventually periodic; in particular, no divergent or aperiodic orbit satisfies (1)–(3).
- (b) If $m_0 b > 0$ (including $3n+1$ and $5n+1$ on $\mathbb{Z}_{>0}$), no orbit satisfies (1)–(3) at all (neither divergent nor periodic).

Note that part (b) also follows immediately from part (a)'s uniform boundedness by elementary exponential growth along supercritical blocks (see Step 3 of the proof).

**Remark 1.3 (Scope of Theorem 4).** Theorem 4 should be read soberly as a sharp rigidity theorem for *bounded-discrepancy $k$-automatic* supercritical orbits. For $T_{5,1}$ ($5n+1$), the critical density $\log 2 / \log 5 \approx 0.43068 < 1/2$ makes generic orbits supercritical, yet generic divergent orbits of $5n+1$—as well as any hypothetical divergent orbit of $3n+1$—are heuristically expected to exhibit diffusive $\Omega(\sqrt{n})$ odd-step discrepancy rather than $O(1)$ discrepancy. By shift invariance of $k$-automaticity, Theorem 4 applies identically to any orbit whose tail eventually satisfies (1)–(3), and the same proof extends verbatim to any divisor $p \ge 2$ coprime to $q$ via any prime $\ell \mid p$.

### 1.3. Organization and Authorship Disclosure

Section 2 gives the proof of Theorem 1 and Corollary 1.1 (self-contained modulo [Nis96, Theorem 5.1.7]). Section 3 proves Theorem 2 and Corollary 2.1. Section 4 develops the choice-free $k$-kernel partial-sum lemma (Lemma 4.1), the $k$-regular Mahler and universal dual-place convergence lemma (Lemma 4.3), and arithmetic-progression closure (Lemma 4.4). Section 5 proves Theorem 3, Corollaries 3.1–3.3, and Theorem 4. Section 6 presents five non-tautological numerical litmus controls executed in exact rational, $2$-adic, and high-precision arithmetic. Section 7 documents the companion Lean 4 formalization and states its exact verification boundary.

In the interest of full scientific transparency, we note that the mathematical proofs, numerical verification suite, Lean 4 formalization, and manuscript text were predominantly developed by Gemini 4 Neon under human direction by `FWB1997`.

---

## 2. Proof of Theorem 1 and Corollary 1.1

### 2.1. Proof of Corollary 1.1 from Theorem 1

*Proof of Corollary 1.1.* Let $\overline{L}(z, \mathbf{X}) \in \overline{\mathbb{Q}}[z, \mathbf{X}]$ be given by Theorem 1. Its finitely many coefficients span a finite-dimensional $K_f$-subspace $V \subset \overline{\mathbb{Q}}$ containing $1$. Extend $\{1\}$ to a $K_f$-basis $\{1 = \theta_1, \theta_2, \dots, \theta_s\}$ of $V$ and write uniquely

$$
\overline{L}(z, \mathbf{X}) = \sum_{t=1}^s \theta_t \overline{L}_t(z, \mathbf{X}), \qquad \overline{L}_t \in K_f[z, \mathbf{X}] \text{ linear in } \mathbf{X}.
$$

For every $N \ge 0$, equating the coefficient of $z^N$ in $\overline{L}(z, \mathbf{f}(z)) = 0$ gives

$$
\sum_{t=1}^s \theta_t \bigl([z^N]\overline{L}_t(z, \mathbf{f}(z))\bigr) = 0.
$$

Since $\mathbf{f}(z) \in K_f[[z]]^m$, each $[z^N]\overline{L}_t(z, \mathbf{f}(z))$ lies in $K_f$; $K_f$-linear independence of $\theta_1, \dots, \theta_s$ forces $\overline{L}_1(z, \mathbf{f}(z)) = 0$ in $K_f[[z]]$. Likewise, since $\alpha \in K_f$ and $L \in K_f[\mathbf{X}]$, evaluating at $z = \alpha$ gives $\sum_{t=1}^s \theta_t \overline{L}_t(\alpha, \mathbf{X}) = \theta_1 L(\mathbf{X})$, whence $\overline{L}_1(\alpha, \mathbf{X}) = L(\mathbf{X})$. $\square$

### 2.2. Denominators, Iterated System, and Fixed Coefficient Field

We now begin the proof of Theorem 1. Let $b(z) \in \overline{\mathbb{Q}}[z] \setminus \{0\}$ be the monic least common multiple of the denominators of the entries of $A(z)$ (each written in lowest terms), so that $B(z) := b(z) A(z) \in M_m(\overline{\mathbb{Q}}[z])$. The zeros of $b(z)$ are precisely the poles of the entries of $A(z)$; hence by regularity of $\alpha$,

$$
b(\alpha^{k^n}) \neq 0 \qquad \forall n \ge 0.
$$

The system reads $b(z)\mathbf{f}(z) = B(z)\mathbf{f}(z^k)$ in $\overline{\mathbb{Q}}[[z]]^m$. For every $z \in D_p(0, \min(R, 1))$, we have $|z^k|_p < |z|_p < R$, so termwise evaluation in $\mathbb{C}_p$ yields $b(z)\mathbf{f}_p(z) = B(z)\mathbf{f}_p(z^k)$. Setting $A_0(z) := I_m$ and

$$
A_n(z) := A(z) A(z^k) \cdots A(z^{k^{n-1}}) \in \operatorname{GL}_m(\overline{\mathbb{Q}}(z)) \qquad (n \ge 1),
$$

we have $A_{n+\ell}(z) = A_n(z) A_\ell(z^{k^n})$, $\mathbf{f}(z) = A_n(z)\mathbf{f}(z^{k^n})$ in $\overline{\mathbb{Q}}((z))^m$, and since $b(\alpha^{k^j}) \neq 0$ for all $j \ge 0$,

$$
\mathbf{f}_p(\alpha) = A_n(\alpha) \mathbf{f}_p(\alpha^{k^n}) \quad \text{in } \mathbb{C}_p^m, \qquad \forall n \ge 0. \tag{2.1}
$$

**Lemma 2.1 (Finite Generation of the Coefficient Field of $\mathbf{f}$).** There exists a number field $\mathbf{k}_1 \subset \overline{\mathbb{Q}}$ containing the coefficients of $b(z)$ and $B(z)$ such that $\mathbf{f}(z) \in \mathbf{k}_1[[z]]^m$.

*Proof.* Write $b(z) = z^v \tilde{b}(z)$ with $v = \operatorname{ord}_{z=0} b(z) \ge 0$ and $\tilde{b}(z) = \sum_{r=0}^{d_b} \tilde{b}_r z^r$ ($\tilde{b}_0 \neq 0$), $B(z) = \sum_{r=0}^{d_B} B_r z^r$, and $\mathbf{f}(z) = \sum_{s=0}^\infty \mathbf{c}_s z^s$ ($\mathbf{c}_s \in \overline{\mathbb{Q}}^m$). Let $\mathbf{k}_A \subset \overline{\mathbb{Q}}$ be the number field generated over $\mathbb{Q}$ by the coefficients of $b(z)$ and of all entries of $B(z)$. Put $s_0 := \lfloor v / (k-1) \rfloor \ge 0$ and let $\mathbf{k}_1 := \mathbf{k}_A(\{\text{coordinates of } \mathbf{c}_s : 0 \le s \le s_0\})$. We prove $\mathbf{c}_s \in \mathbf{k}_1^m$ by strong induction on $s \ge 0$. The cases $0 \le s \le s_0$ hold by definition. For $s > s_0$, equating $[z^{s+v}]$ in $z^v \tilde{b}(z)\mathbf{f}(z) = B(z)\mathbf{f}(z^k)$ gives

$$
\tilde{b}_0 \mathbf{c}_s + \sum_{r=1}^{\min(d_b, s)} \tilde{b}_r \mathbf{c}_{s-r} = \sum_{\substack{0 \le r \le d_B,\; \ell \ge 0 \\ r + k\ell = s + v}} B_r \mathbf{c}_\ell.
$$

Since $s \ge \lfloor v/(k-1) \rfloor + 1 > v/(k-1)$, we have $(k-1)s > v$, i.e., $s + v < ks$. Thus every $\ell$ in the right-hand sum satisfies $k\ell = s + v - r \le s + v < ks$, so $\ell < s$, and every index in the left-hand sum also satisfies $s - r < s$. Because $\tilde{b}_0 \in \mathbf{k}_A^\times \subset \mathbf{k}_1^\times$, solving for $\mathbf{c}_s$ yields $\mathbf{c}_s \in \mathbf{k}_1^m$. $\square$

### 2.3. Relation Ideal, Eventual Linearity, Doubling, and Left Multiplication

Let $\mathbf{Y} = (y_{i,j})_{1 \le i,j \le m}$ be a matrix of $m^2$ indeterminates. For a field $\mathbb{K}$ and integers $\delta_1, \delta_2 \ge 0$, let $\mathbb{K}[\mathbf{Y}]_{\delta_1}$ denote the space of polynomials of degree at most $\delta_1$ in each variable $y_{i,j}$ separately, and let $\mathbb{K}[\mathbf{Y}, z]_{\delta_1, \delta_2}$ denote the space of polynomials in $\mathbb{K}[\mathbf{Y}, z]$ of degree at most $\delta_1$ in each $y_{i,j}$ and at most $\delta_2$ in $z$. For $\boldsymbol{\nu} = (\nu_{i,j}) \in M_m(\mathbb{Z}_{\ge 0})$, write $\mathbf{Y}^{\boldsymbol{\nu}} := \prod_{i,j} y_{i,j}^{\nu_{i,j}}$ and $|\boldsymbol{\nu}| := \sum_{i,j} \nu_{i,j}$.

Since $0 < |\alpha|_p < 1$ and $k \ge 2$, the sequence $|\alpha^{k^n}|_p = |\alpha|_p^{k^n}$ strictly decreases to $0$, so the points $\alpha^{k^n}$ ($n \ge 0$) are pairwise distinct. Consequently, any nonzero polynomial in $\overline{\mathbb{Q}}[z]$ vanishes at $\alpha^{k^n}$ for only finitely many $n$; in particular, every $P \in \overline{\mathbb{Q}}(z)[\mathbf{Y}]$ is well-defined at $(A_n(\alpha), \alpha^{k^n})$ for all sufficiently large $n$. Define

$$
\mathcal{I} := \bigl\{P \in \overline{\mathbb{Q}}(z)[\mathbf{Y}] : P(A_n(\alpha), \alpha^{k^n}) = 0 \text{ for all } n \gg 1\bigr\}.
$$

**Lemma 2.2 (Ideal Structure).**

- (i) $\mathcal{I}$ is a proper radical ideal of $\overline{\mathbb{Q}}(z)[\mathbf{Y}]$.
- (ii) $\overline{\mathbb{Q}}[z] \cap \mathcal{I} = \{0\}$, and $\det \mathbf{Y} \notin \mathcal{I}$.

*Proof.* (i) If $P_1, P_2 \in \mathcal{I}$ and $Q \in \overline{\mathbb{Q}}(z)[\mathbf{Y}]$, then for $n \gg 1$ all three are well-defined at $(A_n(\alpha), \alpha^{k^n})$ and $P_1, P_2$ vanish there, whence $P_1 + P_2 \in \mathcal{I}$ and $Q P_1 \in \mathcal{I}$. If $P^r \in \mathcal{I}$ ($r \ge 1$), then $P(A_n(\alpha), \alpha^{k^n})^r = 0$ forces $P(A_n(\alpha), \alpha^{k^n}) = 0$ for $n \gg 1$, so $P \in \mathcal{I}$.

(ii) Any nonzero $q(z) \in \overline{\mathbb{Q}}[z]$ has finitely many roots, so $q(\alpha^{k^n}) \neq 0$ for $n \gg 1$, hence $q \notin \mathcal{I}$ (in particular $1 \notin \mathcal{I}$, so $\mathcal{I}$ is proper). By regularity of $\alpha$, $\det A_n(\alpha) = \prod_{j=0}^{n-1} \det A(\alpha^{k^j}) \neq 0$ for all $n \ge 0$, so $\det \mathbf{Y} \notin \mathcal{I}$. $\square$

For integers $\delta_1, \delta_2 \ge 0$, set $\mathcal{I}(\delta_1, \delta_2) := \mathcal{I} \cap \overline{\mathbb{Q}}[\mathbf{Y}, z]_{\delta_1, \delta_2}$ and

$$
d(\delta_1, \delta_2) := \dim_{\overline{\mathbb{Q}}}\bigl(\overline{\mathbb{Q}}[\mathbf{Y}, z]_{\delta_1, \delta_2} / \mathcal{I}(\delta_1, \delta_2)\bigr).
$$

Immediately, $\delta_1 \le \delta_1'$ implies $d(\delta_1, \delta_2) \le d(\delta_1', \delta_2)$, since the inclusion $\overline{\mathbb{Q}}[\mathbf{Y}, z]_{\delta_1, \delta_2} \hookrightarrow \overline{\mathbb{Q}}[\mathbf{Y}, z]_{\delta_1', \delta_2}$ induces an injection modulo $\mathcal{I}$.

**Lemma 2.3 (Exact Eventual Linearity of $d(\delta_1, \cdot)$).** For every integer $\delta_1 \ge 0$, there exist integers $c_1(\delta_1) \ge 1$, $b_1(\delta_1)$, and $N_1(\delta_1) \ge 0$ such that

$$
d(\delta_1, \delta_2) = c_1(\delta_1)\delta_2 + b_1(\delta_1) \qquad \forall \delta_2 \ge N_1(\delta_1).
$$

*Proof.* Set $\mathcal{R}_{\delta_1} := \bigcup_{\delta_2 \ge 0} \overline{\mathbb{Q}}[\mathbf{Y}, z]_{\delta_1, \delta_2}$ and consider the $\overline{\mathbb{Q}}[z]$-module $M_{\delta_1} := \mathcal{R}_{\delta_1} / (\mathcal{I} \cap \mathcal{R}_{\delta_1})$. Identifying $V_{\delta_2} := \overline{\mathbb{Q}}[\mathbf{Y}, z]_{\delta_1, \delta_2} / \mathcal{I}(\delta_1, \delta_2)$ with its canonical image in $M_{\delta_1}$ gives an ascending chain $V_0 \subset V_1 \subset V_2 \subset \cdots \subset M_{\delta_1}$ with $\dim_{\overline{\mathbb{Q}}} V_{\delta_2} = d(\delta_1, \delta_2)$ and $\bigcup_{\delta_2 \ge 0} V_{\delta_2} = M_{\delta_1}$. Every $P \in \overline{\mathbb{Q}}[\mathbf{Y}, z]_{\delta_1, \delta_2 + 1}$ decomposes as $P(\mathbf{Y}, z) = P(\mathbf{Y}, 0) + z Q(\mathbf{Y}, z)$ with $P(\mathbf{Y}, 0), Q(\mathbf{Y}, z) \in \overline{\mathbb{Q}}[\mathbf{Y}, z]_{\delta_1, \delta_2}$, so

$$
V_{\delta_2 + 1} = V_{\delta_2} + z V_{\delta_2} \qquad \forall \delta_2 \ge 0.
$$

Put $\Delta(\delta_2) := d(\delta_1, \delta_2+1) - d(\delta_1, \delta_2) = \dim_{\overline{\mathbb{Q}}}(V_{\delta_2+1}/V_{\delta_2}) \ge 0$. Multiplication by $z$ sends $V_{\delta_2}$ into $V_{\delta_2+1}$ and thus induces a $\overline{\mathbb{Q}}$-linear map

$$
\bar{\mu}_z : V_{\delta_2+1}/V_{\delta_2} \longrightarrow V_{\delta_2+2}/V_{\delta_2+1}, \qquad x + V_{\delta_2} \longmapsto z x + V_{\delta_2+1},
$$

which is surjective because $V_{\delta_2+2} = V_{\delta_2+1} + z V_{\delta_2+1}$. Hence $\Delta(\delta_2 + 1) \le \Delta(\delta_2)$ for all $\delta_2 \ge 0$. Moreover, $\Delta(\delta_2) \ge 1$ for every $\delta_2 \ge 0$: if $\Delta(\delta_2) = 0$, then $V_{\delta_2+1} = V_{\delta_2}$, so $z V_{\delta_2} \subset V_{\delta_2}$ and by induction $M_{\delta_1} = V_{\delta_2}$ is finite-dimensional over $\overline{\mathbb{Q}}$, contradicting the injectivity of $\overline{\mathbb{Q}}[z] \hookrightarrow M_{\delta_1}$ guaranteed by Lemma 2.2(ii). Thus $(\Delta(\delta_2))_{\delta_2 \ge 0}$ is a non-increasing sequence of positive integers, hence eventually equal to a constant $c_1(\delta_1) \ge 1$ for all $\delta_2 \ge N_1(\delta_1)$. Summing gives the desired linear formula. $\square$

**Lemma 2.4 (Doubling Bound).** For all integers $\delta_1, \delta_2 \ge 0$,

$$
d(2\delta_1, \delta_2) \le 2^{m^2} d(\delta_1, \delta_2).
$$

Consequently, $d(2^r \delta_1, \delta_2) \le 2^{r m^2} d(\delta_1, \delta_2)$ for every integer $r \ge 0$.

*Proof.* Every integer $a \in \{0, \dots, 2\delta_1\}$ can be written $a = \varepsilon \delta_1 + b$ with $\varepsilon \in \{0, 1\}$ and $b \in \{0, \dots, \delta_1\}$. Letting $e_1(\mathbf{Y}), \dots, e_{2^{m^2}}(\mathbf{Y})$ denote the $2^{m^2}$ monomials of degree at most $1$ in each $y_{i,j}$, every $P \in \overline{\mathbb{Q}}[\mathbf{Y}, z]_{2\delta_1, \delta_2}$ decomposes as $P(\mathbf{Y}, z) = \sum_{\ell=1}^{2^{m^2}} e_\ell(\mathbf{Y})^{\delta_1} P_\ell(\mathbf{Y}, z)$ with $P_\ell \in \overline{\mathbb{Q}}[\mathbf{Y}, z]_{\delta_1, \delta_2}$. Since $P_\ell \in \mathcal{I}(\delta_1, \delta_2)$ for all $\ell$ implies $P \in \mathcal{I}(2\delta_1, \delta_2)$, the assignment $(P_\ell \bmod \mathcal{I}(\delta_1, \delta_2))_{\ell=1}^{2^{m^2}} \mapsto \sum_\ell e_\ell(\mathbf{Y})^{\delta_1} P_\ell \bmod \mathcal{I}(2\delta_1, \delta_2)$ defines a surjective $\overline{\mathbb{Q}}$-linear map from $(\overline{\mathbb{Q}}[\mathbf{Y}, z]_{\delta_1, \delta_2}/\mathcal{I}(\delta_1, \delta_2))^{2^{m^2}}$ onto $\overline{\mathbb{Q}}[\mathbf{Y}, z]_{2\delta_1, \delta_2}/\mathcal{I}(2\delta_1, \delta_2)$. Iteration gives the second inequality. $\square$

**Lemma 2.5 (Column-Wise Degree Bound under Left Multiplication).** For any matrix $M = (M_{i,t}) \in M_m(\overline{\mathbb{Q}})$ and any $P \in \overline{\mathbb{Q}}[\mathbf{Y}, z]_{\delta_1, \delta_2}$, one has $P(M\mathbf{Y}, z) \in \overline{\mathbb{Q}}[\mathbf{Y}, z]_{m\delta_1, \delta_2}$.

*Proof.* Because $M$ has constant entries, the $z$-degree of $P(M\mathbf{Y}, z)$ is at most $\delta_2$. For any monomial $\mathbf{Y}^{\boldsymbol{\nu}}$ with $0 \le \nu_{i,j} \le \delta_1$,

$$
(M\mathbf{Y})^{\boldsymbol{\nu}} = \prod_{j=1}^m \left[\prod_{i=1}^m \left(\sum_{t=1}^m M_{i,t} y_{t,j}\right)^{\nu_{i,j}}\right].
$$

A fixed variable $y_{t_0, j_0}$ appears only in the $j_0$-th bracket, whose total degree in $y_{1, j_0}, \dots, y_{m, j_0}$ is $\sum_{i=1}^m \nu_{i, j_0} \le m\delta_1$. Thus the degree in each $y_{t_0, j_0}$ is at most $m\delta_1$. $\square$

### 2.4. Relation Matrix and $p$-Adic Analytic Branch at $\xi = \alpha^{k^{n_0}}$

Let $\Omega$ be an algebraic closure of $\overline{\mathbb{Q}}(z)$.

**Lemma 2.6 (Existence and Mahler Shift Invariance of a Relation Matrix).** There exists $\boldsymbol{\phi} = (\phi_{i,j}) \in \operatorname{GL}_m(\Omega)$ such that

$$
P\bigl(\boldsymbol{\phi} A_j(z), z^{k^j}\bigr) = 0 \qquad \forall P \in \mathcal{I},\; \forall j \ge 0.
$$

*Proof.* Let $\mathcal{I}_\Omega := \mathcal{I} \cdot \Omega[\mathbf{Y}]$ be the extended ideal in $\Omega[\mathbf{Y}]$. Since the base change $\overline{\mathbb{Q}}(z)[\mathbf{Y}] \hookrightarrow \Omega[\mathbf{Y}]$ is faithfully flat, contraction satisfies $\mathcal{I}_\Omega \cap \overline{\mathbb{Q}}(z)[\mathbf{Y}] = \mathcal{I}$, so $\mathcal{I}_\Omega$ is a proper ideal of $\Omega[\mathbf{Y}]$ by Lemma 2.2(ii). By Hilbert's Nullstellensatz over the algebraically closed field $\Omega$, the zero locus $\mathcal{V}(\mathcal{I}) = \mathcal{V}(\mathcal{I}_\Omega) \subset M_m(\Omega)$ is nonempty; if $\det \boldsymbol{\phi} = 0$ for all $\boldsymbol{\phi} \in \mathcal{V}(\mathcal{I}_\Omega)$, then $\det \mathbf{Y} \in \sqrt{\mathcal{I}_\Omega}$, so $(\det \mathbf{Y})^r \in \mathcal{I}_\Omega \cap \overline{\mathbb{Q}}(z)[\mathbf{Y}] = \mathcal{I}$ for some $r \ge 1$, whence $\det \mathbf{Y} \in \sqrt{\mathcal{I}} = \mathcal{I}$ by Lemma 2.2(i), contradicting Lemma 2.2(ii). Hence there exists $\boldsymbol{\phi} \in \operatorname{GL}_m(\Omega) \cap \mathcal{V}(\mathcal{I})$. For any $P \in \mathcal{I}$ and $j \ge 0$, set $Q(\mathbf{Y}, z) := P(\mathbf{Y} A_j(z), z^{k^j}) \in \overline{\mathbb{Q}}(z)[\mathbf{Y}]$. For all $\ell \gg 1$,

$$
Q(A_\ell(\alpha), \alpha^{k^\ell}) = P\bigl(A_\ell(\alpha) A_j(\alpha^{k^\ell}), \alpha^{k^{\ell+j}}\bigr) = P(A_{\ell+j}(\alpha), \alpha^{k^{\ell+j}}) = 0,
$$

so $Q \in \mathcal{I}$, whence $P(\boldsymbol{\phi} A_j(z), z^{k^j}) = Q(\boldsymbol{\phi}, z) = 0$. $\square$

Fix such a matrix $\boldsymbol{\phi} \in \operatorname{GL}_m(\Omega)$ and set $K := \overline{\mathbb{Q}}(z)(\{\phi_{i,j} : 1 \le i,j \le m\}) \subset \Omega$. Since $\operatorname{char}(\overline{\mathbb{Q}}(z)) = 0$ and $d := [K : \overline{\mathbb{Q}}(z)] < \infty$, the Primitive Element Theorem yields $\varphi \in K$ with $K = \overline{\mathbb{Q}}(z)(\varphi)$. Clearing denominators in $\overline{\mathbb{Q}}[z]$ if necessary, we assume $\varphi$ is integral over $\overline{\mathbb{Q}}[z]$, so its minimal polynomial over $\overline{\mathbb{Q}}(z)$ is monic in $\overline{\mathbb{Q}}[z][T]$:

$$
P(z, T) = T^d + a_{d-1}(z) T^{d-1} + \dots + a_0(z) \in \overline{\mathbb{Q}}[z][T],
$$

irreducible in $\overline{\mathbb{Q}}(z)[T]$. Since $\operatorname{char}(\overline{\mathbb{Q}}(z)) = 0$, $P(z, T)$ is separable in $T$ and its discriminant $\Delta(z) := \operatorname{Disc}_T(P(z, T)) \in \overline{\mathbb{Q}}[z]$ is nonzero.

Since every $\phi_{i,j}$ and $(\det \boldsymbol{\phi})^{-1}$ lie in $K = \overline{\mathbb{Q}}(z)(\varphi)$, there exist nonzero polynomials $q_\phi(z), q_{\det}(z) \in \overline{\mathbb{Q}}[z]$ and polynomials $c_{i,j,r}(z), \tilde{c}_r(z) \in \overline{\mathbb{Q}}[z]$ ($0 \le r \le d-1$) such that

$$
\phi_{i,j} = \frac{1}{q_\phi(z)} \sum_{r=0}^{d-1} c_{i,j,r}(z) \varphi^r, \qquad (\det \boldsymbol{\phi})^{-1} = \frac{1}{q_{\det}(z)} \sum_{r=0}^{d-1} \tilde{c}_r(z) \varphi^r. \tag{2.2}
$$

Because the points $\alpha^{k^n}$ ($n \ge 0$) are pairwise distinct while $\Delta(z) q_\phi(z) q_{\det}(z) \not\equiv 0$ has finitely many roots, we fix an integer $n_0 \ge 0$ such that $\xi := \alpha^{k^{n_0}} \in \overline{\mathbb{Q}}^\times$ satisfies

$$
\Delta(\xi) \neq 0, \qquad q_\phi(\xi) \neq 0, \qquad q_{\det}(\xi) \neq 0.
$$

Note that $0 < |\xi|_p = |\alpha|_p^{k^{n_0}} \le |\alpha|_p < \min(R, 1)$.

Let $\mathbb{C}_p\{\{u\}\}$ denote the ring of power series in $u$ over $\mathbb{C}_p$ with positive $p$-adic radius of convergence, and let $\mathcal{O}_\xi := \{g(z)/h(z) \in \overline{\mathbb{Q}}(z) : h(\xi) \neq 0\}$ be the localization of $\overline{\mathbb{Q}}[z]$ at $(z - \xi)$.

**Lemma 2.7 ($p$-Adic Analytic Branch of $\boldsymbol{\phi}$ at $\xi$).** There exist a root $\eta_0 \in \overline{\mathbb{Q}}$ of $P(\xi, T) = 0$, a power series $\tilde{\varphi}(u) = \sum_{n=0}^\infty \eta_n u^n \in \overline{\mathbb{Q}}[[u]] \cap \mathbb{C}_p\{\{u\}\}$ with $\tilde{\varphi}(0) = \eta_0$ and $P(\xi+u, \tilde{\varphi}(u)) = 0$, and an injective ring homomorphism

$$
\sigma : \mathcal{O}_\xi[\varphi] \hookrightarrow \mathbb{C}_p\{\{u\}\}, \qquad z \longmapsto \xi + u, \quad \varphi \longmapsto \tilde{\varphi}(u).
$$

Moreover, every entry of $\boldsymbol{\phi}$ and $(\det \boldsymbol{\phi})^{-1}$ lies in $\mathcal{O}_\xi[\varphi]$, so $\boldsymbol{\phi}^{\mathrm{an}}(u) := \sigma(\boldsymbol{\phi}) \in M_m(\mathbb{C}_p\{\{u\}\})$ satisfies $\boldsymbol{\phi}(\xi) := \boldsymbol{\phi}^{\mathrm{an}}(0) \in \operatorname{GL}_m(\overline{\mathbb{Q}})$.

*Proof.* Since $P(\xi, T) \in \overline{\mathbb{Q}}[T]$ is monic of degree $d$ with $\Delta(\xi) \neq 0$, it has a simple root $\eta_0 \in \overline{\mathbb{Q}}$: $P(\xi, \eta_0) = 0$ and $\partial_T P(\xi, \eta_0) \neq 0$. Expanding the polynomial

$$
R(u, W) := P(\xi + u, \eta_0 + W) = \sum_{i, j \ge 0} c_{i,j} u^i W^j \in \overline{\mathbb{Q}}[u, W]
$$

(a finite sum), we have $c_{0,0} = 0$ and $c_{0,1} = \partial_T P(\xi, \eta_0) \neq 0$. Setting $a_{i,j} := -c_{i,j}/c_{0,1} \in \overline{\mathbb{Q}}$, the equation $R(u, w(u)) = 0$ for $w(u) = \sum_{n=1}^\infty \eta_n u^n \in u\overline{\mathbb{Q}}[[u]]$ is equivalent to

$$
\eta_n = a_{n, 0} + \sum_{\substack{i \ge 0,\; j \ge 1 \\ (i,j) \neq (0,1)}} a_{i,j} \sum_{\substack{n_1, \dots, n_j \ge 1 \\ i + n_1 + \dots + n_j = n}} \eta_{n_1} \cdots \eta_{n_j} \qquad (n \ge 1).
$$

For $j = 1$ we have $i \ge 1$ so $n_1 = n - i < n$; for $j \ge 2$ each $n_r \le n - (j - 1) \le n - 1 < n$. Hence this recurrence uniquely determines $\eta_n \in \overline{\mathbb{Q}}$ for all $n \ge 1$.

Set $M_0 := \max\bigl(1, \max_{i,j} |a_{i,j}|_p\bigr) \ge 1$. We show $|\eta_n|_p \le M_0^{2n-1}$ for all $n \ge 1$ by strong induction. For $n = 1$, $\eta_1 = a_{1,0}$, so $|\eta_1|_p \le M_0 = M_0^{2(1)-1}$. For $n \ge 2$, assuming $|\eta_r|_p \le M_0^{2r-1}$ for $1 \le r < n$:

- $|a_{n,0}|_p \le M_0 \le M_0^{2n-1}$;
- for $j = 1, i \ge 1$: $|a_{i,1} \eta_{n-i}|_p \le M_0 \cdot M_0^{2(n-i)-1} = M_0^{2n - 2i} \le M_0^{2n-1}$;
- for $j \ge 2, i \ge 0$: $|a_{i,j} \eta_{n_1} \cdots \eta_{n_j}|_p \le M_0 \prod_{r=1}^j M_0^{2n_r - 1} = M_0^{2n - 2i - j + 1} \le M_0^{2n-1}$ since $2i + j - 1 \ge 1$.

By the ultrametric triangle inequality, $|\eta_n|_p \le M_0^{2n-1}$ for all $n \ge 1$. Hence $\tilde{\varphi}(u) := \eta_0 + \sum_{n=1}^\infty \eta_n u^n$ converges on $\{u \in \mathbb{C}_p : |u|_p < M_0^{-2}\}$, so $\tilde{\varphi}(u) \in \mathbb{C}_p\{\{u\}\}$ and $P(\xi+u, \tilde{\varphi}(u)) = 0$.

For any $h(z) \in \overline{\mathbb{Q}}[z]$ with $h(\xi) \neq 0$, writing $h(\xi+u) = h(\xi)(1 + \tilde{h}(u))$ with $\tilde{h}(0) = 0$ shows that $h(\xi+u)$ is a unit in $\mathbb{C}_p\{\{u\}\}$ via the geometric series $h(\xi)^{-1}\sum_{s=0}^\infty (-\tilde{h}(u))^s$. Thus $z \mapsto \xi + u$ embeds $\mathcal{O}_\xi \hookrightarrow \mathbb{C}_p\{\{u\}\}$ and extends to an $\mathcal{O}_\xi$-algebra homomorphism $\widetilde{\sigma} : \mathcal{O}_\xi[T] \to \mathbb{C}_p\{\{u\}\}$ sending $T \mapsto \tilde{\varphi}(u)$ with $\widetilde{\sigma}(P(z, T)) = 0$. Because $P(z, T)$ is monic in $T$ and irreducible in $\overline{\mathbb{Q}}(z)[T]$, Euclidean division in $\mathcal{O}_\xi[T]$ shows $\ker(\mathcal{O}_\xi[T] \to \mathcal{O}_\xi[\varphi]) = (P(z, T))$, so $\widetilde{\sigma}$ descends to $\sigma : \mathcal{O}_\xi[\varphi] \to \mathbb{C}_p\{\{u\}\}$. To check injectivity, if $x \in \mathcal{O}_\xi[\varphi] \setminus \{0\}$ satisfied $\sigma(x) = 0$, then taking a minimal algebraic relation $\sum_{r=0}^s b_r(z) x^r = 0$ ($b_r \in \overline{\mathbb{Q}}[z]$, $b_0 \not\equiv 0$) and applying $\sigma$ would force $b_0(\xi+u) = 0$ in $\mathbb{C}_p\{\{u\}\}$, contradicting $b_0 \not\equiv 0$.

Finally, $q_\phi(\xi) \neq 0$ and $q_{\det}(\xi) \neq 0$ imply by (2.2) that all entries of $\boldsymbol{\phi}$ and $(\det \boldsymbol{\phi})^{-1}$ lie in $\mathcal{O}_\xi[\varphi]$. Evaluating $\sigma(\det \boldsymbol{\phi})\sigma((\det \boldsymbol{\phi})^{-1}) = 1$ at $u = 0$ gives $\det(\boldsymbol{\phi}(\xi)) \neq 0$, and (2.2) shows $\boldsymbol{\phi}(\xi) \in \operatorname{GL}_m(\overline{\mathbb{Q}})$. $\square$

### 2.5. Single Fixed Number Field $\mathbf{k}_0$, $F(\mathbf{Y}, z)$, and $\boldsymbol{\Theta}_n(u)$

Let $\mathbf{k}_0 \subset \overline{\mathbb{Q}}$ be the number field generated over $\mathbf{k}_1$ (Lemma 2.1) by $\alpha$, $\tau_1, \dots, \tau_m$, and all entries of $\boldsymbol{\phi}(\xi)$. Crucially, $\mathbf{k}_0$ is a *single fixed number field* independent of all auxiliary parameters $\delta_1, \delta_2, n$ below. Set

$$
M := A_{n_0}(\alpha) \boldsymbol{\phi}(\xi)^{-1} \in \operatorname{GL}_m(\mathbf{k}_0).
$$

**Lemma 2.8 ($\mathbf{k}_0$-Structure of $\mathcal{I}(\delta_1, \delta_2)$).** For all $\delta_1, \delta_2 \ge 0$, putting $\mathcal{I}_{\mathbf{k}_0}(\delta_1, \delta_2) := \mathcal{I} \cap \mathbf{k}_0[\mathbf{Y}, z]_{\delta_1, \delta_2}$, we have $\mathcal{I}(\delta_1, \delta_2) = \mathcal{I}_{\mathbf{k}_0}(\delta_1, \delta_2) \otimes_{\mathbf{k}_0} \overline{\mathbb{Q}}$. Consequently, any $\mathbf{k}_0$-linear complement $\mathcal{I}_{\mathbf{k}_0}^\perp(\delta_1, \delta_2)$ of $\mathcal{I}_{\mathbf{k}_0}(\delta_1, \delta_2)$ in $\mathbf{k}_0[\mathbf{Y}, z]_{\delta_1, \delta_2}$ satisfies

$$
\dim_{\mathbf{k}_0} \mathcal{I}_{\mathbf{k}_0}^\perp(\delta_1, \delta_2) = \dim_{\mathbf{k}_0}\bigl(\mathbf{k}_0[\mathbf{Y}, z]_{\delta_1, \delta_2} / \mathcal{I}_{\mathbf{k}_0}(\delta_1, \delta_2)\bigr) = d(\delta_1, \delta_2).
$$

*Proof.* For each $N \ge 0$, set $W_N := \{P \in \mathbf{k}_0[\mathbf{Y}, z]_{\delta_1, \delta_2} : P(A_n(\alpha), \alpha^{k^n}) = 0 \text{ for all } n \ge N\}$. Because all entries of $A_n(\alpha)$ and $\alpha^{k^n}$ lie in $\mathbf{k}_0$ for all $n \ge 0$, the vanishing conditions are $\mathbf{k}_0$-linear equations, so $W_N \otimes_{\mathbf{k}_0} \overline{\mathbb{Q}} = \{P \in \overline{\mathbb{Q}}[\mathbf{Y}, z]_{\delta_1, \delta_2} : P(A_n(\alpha), \alpha^{k^n}) = 0 \text{ for all } n \ge N\}$. Since $\dim_{\mathbf{k}_0} \mathbf{k}_0[\mathbf{Y}, z]_{\delta_1, \delta_2} < \infty$, the chain $W_0 \subset W_1 \subset \cdots$ stabilizes at some $N_0$, yielding $\mathcal{I}_{\mathbf{k}_0}(\delta_1, \delta_2) = W_{N_0}$ and $\mathcal{I}(\delta_1, \delta_2) = W_{N_0} \otimes_{\mathbf{k}_0} \overline{\mathbb{Q}}$. $\square$

Define the linear form in $\mathbf{Y}$:

$$
F(\mathbf{Y}, z) := \boldsymbol{\tau} \mathbf{Y} \mathbf{f}(z) = \sum_{a, b = 1}^m \tau_a f_b(z) y_{a,b} \in \mathbf{k}_0[\mathbf{Y}][[z]].
$$

By (2.1) and $L(\mathbf{f}_p(\alpha)) = 0$, we have for every $n \ge 0$:

$$
F(A_n(\alpha), \alpha^{k^n}) = \boldsymbol{\tau} A_n(\alpha) \mathbf{f}_p(\alpha^{k^n}) = \boldsymbol{\tau} \mathbf{f}_p(\alpha) = 0 \quad \text{in } \mathbb{C}_p. \tag{2.3}
$$

For any $g(z) = \sum_{s=0}^\infty g_s z^s \in \overline{\mathbb{Q}}[[z]]$ converging on $D_p(0, R)$ and any $\zeta \in D_p(0, R)$, fix $|\zeta|_p < r_1 < R$ so $|g_s|_p \le C r_1^{-s}$. Since $|\binom{s}{t}|_p \le 1$, each $b_t := \sum_{s=t}^\infty \binom{s}{t} g_s \zeta^{s-t}$ converges in $\mathbb{C}_p$ with $|b_t|_p \le C r_1^{-t}$, and for $|u|_p < r_1$ the double family $\binom{s}{t} g_s \zeta^{s-t} u^t$ tends to $0$ as $(s, t) \to \infty$; hence the Taylor re-expansion

$$
g_\zeta(u) := \sum_{t=0}^\infty b_t u^t \in \mathbb{C}_p\{\{u\}\}
$$

converges on $|u|_p < R$ and satisfies $g_\zeta(u) = g_p(\zeta + u)$ for all $|u|_p < R$.

Applying this at $\zeta = \xi$ (with $|\xi|_p < \min(R, 1)$), the identity $b(z)\mathbf{f}(z) = B(z)\mathbf{f}(z^k)$ yields $b(\xi+u)\mathbf{f}_\xi(u) = B(\xi+u)\mathbf{f}_{\xi^k}((\xi+u)^k - \xi^k)$ in $\mathbb{C}_p\{\{u\}\}^m$, which we abbreviate as $\mathbf{f}_p(\xi+u) = A(\xi+u)\mathbf{f}_p((\xi+u)^k)$ in $\mathbb{C}_p\{\{u\}\}^m$ (since $b(\xi) \neq 0$ makes $b(\xi+u)$ a unit in $\mathbb{C}_p\{\{u\}\}$). Iterating gives, for every $n \ge n_0$,

$$
\mathbf{f}_p(\xi + u) = A_{n - n_0}(\xi + u) \mathbf{f}_p\bigl((\xi + u)^{k^{n - n_0}}\bigr) \quad \text{in } \mathbb{C}_p\{\{u\}\}^m. \tag{2.4}
$$

Since $\alpha$ is regular, every entry of $A_{n - n_0}(z)$ lies in $\mathcal{O}_\xi$. For $n \ge n_0$, set

$$
\boldsymbol{\Theta}_n(u) := \sigma\bigl(M \boldsymbol{\phi} A_{n - n_0}(z)\bigr) = M \boldsymbol{\phi}^{\mathrm{an}}(u) A_{n - n_0}(\xi + u) \in M_m(\mathbb{C}_p\{\{u\}\}).
$$

Then $\boldsymbol{\Theta}_n(0) = M \boldsymbol{\phi}(\xi) A_{n - n_0}(\xi) = A_{n_0}(\alpha) A_{n - n_0}(\alpha^{k^{n_0}}) = A_n(\alpha)$, and by (2.4),

$$
F\bigl(\boldsymbol{\Theta}_n(u), (\xi + u)^{k^{n - n_0}}\bigr) = \boldsymbol{\tau} M \boldsymbol{\phi}^{\mathrm{an}}(u) A_{n-n_0}(\xi+u) \mathbf{f}_p\bigl((\xi+u)^{k^{n-n_0}}\bigr) = F\bigl(\boldsymbol{\Theta}_{n_0}(u), \xi + u\bigr) \tag{2.5}
$$

in $\mathbb{C}_p\{\{u\}\}$.

### 2.6. The Key Lemma

**Lemma 2.9 (Key Lemma).** One has $F(\boldsymbol{\Theta}_{n_0}(u), \xi + u) = 0$ in $\mathbb{C}_p\{\{u\}\}$.

We argue by contradiction, assuming $F(\boldsymbol{\Theta}_{n_0}(u), \xi + u) \neq 0$ in $\mathbb{C}_p\{\{u\}\}$, via four steps: **(AF)**, **(UB)**, **(NV)**, and **(LB)**.

#### Step (AF): Auxiliary Function over $\mathbf{k}_0$

Set $r := \lceil \log_2(m + 1) \rceil \ge 1$ and $K_m := 2^{r m^2} \ge 2$. For any $E(\mathbf{Y}, z) = \sum_{\lambda=0}^\infty e_\lambda(\mathbf{Y}) z^\lambda \in \mathbf{k}_0[\mathbf{Y}][[z]]$ and integer $T \ge 1$, denote its order-$T$ truncation in $z$ by $E_T(\mathbf{Y}, z) := \sum_{\lambda=0}^{T-1} e_\lambda(\mathbf{Y}) z^\lambda \in \mathbf{k}_0[\mathbf{Y}, z]$.

**Lemma 2.10 (Auxiliary Function).** For every integer $\delta_1 \ge 1$ and every integer $\delta_2 \gg \delta_1$, setting $T := \lfloor \frac{\delta_1 \delta_2}{4 K_m} \rfloor \ge 1$, there exist polynomials $P_0, \dots, P_{\delta_1} \in \mathcal{I}_{\mathbf{k}_0}^\perp(\delta_1, \delta_2)$, not all zero, such that

$$
E(\mathbf{Y}, z) := \sum_{j=0}^{\delta_1} P_j(\mathbf{Y}, z) F(\mathbf{Y}, z)^j \in \mathbf{k}_0[\mathbf{Y}]_{2\delta_1}[[z]]
$$

satisfies $\widehat{E}_T(\mathbf{Y}, z) := E_T(M\mathbf{Y}, z) \in \mathcal{I}_{\mathbf{k}_0}((m+1)\delta_1, T-1)$, and consequently

$$
E_T\bigl(\boldsymbol{\Theta}_n(u), (\xi + u)^{k^{n - n_0}}\bigr) = 0 \quad \text{in } \mathbb{C}_p\{\{u\}\}, \qquad \forall n \ge n_0. \tag{2.6}
$$

*Proof.* Given $(P_0, \dots, P_{\delta_1}) \in (\mathcal{I}_{\mathbf{k}_0}^\perp(\delta_1, \delta_2))^{\delta_1 + 1}$, define $E(\mathbf{Y}, z) := \sum_{j=0}^{\delta_1} P_j(\mathbf{Y}, z) F(\mathbf{Y}, z)^j$. Substituting $\mathbf{Y} \mapsto M\mathbf{Y}$ *before* truncating in $z$ gives

$$
\widehat{E}(\mathbf{Y}, z) := E(M\mathbf{Y}, z) = \sum_{j=0}^{\delta_1} P_j(M\mathbf{Y}, z) F(M\mathbf{Y}, z)^j \in \mathbf{k}_0[\mathbf{Y}][[z]].
$$

By Lemma 2.5, each $P_j(M\mathbf{Y}, z)$ lies in $\mathbf{k}_0[\mathbf{Y}, z]_{m\delta_1, \delta_2}$ (degree at most $m\delta_1$ in each $y_{a,b}$). Meanwhile, $F(M\mathbf{Y}, z) = (\boldsymbol{\tau} M)\mathbf{Y} \mathbf{f}(z)$ remains linear (total degree $1$) in $\mathbf{Y}$, so $F(M\mathbf{Y}, z)^j$ has total degree at most $j \le \delta_1$ in $\mathbf{Y}$ and hence degree at most $\delta_1$ in each $y_{a,b}$. Thus every $z$-coefficient of $\widehat{E}(\mathbf{Y}, z)$ has degree at most $m\delta_1 + \delta_1 = (m+1)\delta_1$ in each $y_{a,b}$ (while $E(\mathbf{Y}, z) \in \mathbf{k}_0[\mathbf{Y}]_{2\delta_1}[[z]]$ directly). Since $M \in \operatorname{GL}_m(\mathbf{k}_0)$ is independent of $z$, substituting $\mathbf{Y} \mapsto M\mathbf{Y}$ commutes with $z$-truncation at order $T$, yielding

$$
\widehat{E}_T(\mathbf{Y}, z) = E_T(M\mathbf{Y}, z) \in \mathbf{k}_0[\mathbf{Y}, z]_{(m+1)\delta_1, T-1}.
$$

Consider the $\mathbf{k}_0$-linear map

$$
\begin{aligned}
\Phi : \bigl(\mathcal{I}_{\mathbf{k}_0}^\perp(\delta_1, \delta_2)\bigr)^{\delta_1 + 1} &\longrightarrow \mathbf{k}_0[\mathbf{Y}, z]_{(m+1)\delta_1, T-1} / \mathcal{I}_{\mathbf{k}_0}((m+1)\delta_1, T-1), \\
(P_0, \dots, P_{\delta_1}) &\longmapsto \widehat{E}_T \bmod \mathcal{I}_{\mathbf{k}_0}.
\end{aligned}
$$

By Lemmas 2.8 and 2.3, for $\delta_2 \gg \delta_1$ (making both $\delta_2$ and $T - 1$ sufficiently large relative to $\delta_1$, with $T \ge 1$),

$$
d(\delta_1, \delta_2) \ge \frac{1}{2} c_1(\delta_1) \delta_2, \qquad d(\delta_1, T - 1) \le 2 c_1(\delta_1) T.
$$

By monotonicity and Lemma 2.4 (using $m + 1 \le 2^r$),

$$
d\bigl((m+1)\delta_1, T - 1\bigr) \le d(2^r \delta_1, T - 1) \le 2^{r m^2} d(\delta_1, T - 1) = K_m d(\delta_1, T - 1) \le 2 K_m c_1(\delta_1) T.
$$

Since $T \le \frac{\delta_1 \delta_2}{4 K_m}$ and $c_1(\delta_1) \ge 1$,

$$
\begin{aligned}
\dim_{\mathbf{k}_0}(\operatorname{codomain}(\Phi)) &\le \frac{1}{2} c_1(\delta_1) \delta_1 \delta_2 < \frac{1}{2} c_1(\delta_1)(\delta_1 + 1)\delta_2 \\
&\le (\delta_1 + 1) d(\delta_1, \delta_2) = \dim_{\mathbf{k}_0}(\operatorname{domain}(\Phi)).
\end{aligned}
$$

Hence $\ker(\Phi) \neq \{0\}$, providing $(P_0, \dots, P_{\delta_1}) \neq 0$ with $\widehat{E}_T \in \mathcal{I}_{\mathbf{k}_0}((m+1)\delta_1, T-1) \subset \mathcal{I}$. By Lemma 2.6, $\widehat{E}_T(\boldsymbol{\phi} A_{n-n_0}(z), z^{k^{n-n_0}}) = 0$ in $K$ for all $n \ge n_0$. Since all entries of $\boldsymbol{\phi} A_{n-n_0}(z)$ lie in $\mathcal{O}_\xi[\varphi]$, applying $\sigma : \mathcal{O}_\xi[\varphi] \to \mathbb{C}_p\{\{u\}\}$ yields $E_T(\boldsymbol{\Theta}_n(u), (\xi+u)^{k^{n-n_0}}) = \widehat{E}_T(\boldsymbol{\phi}^{\mathrm{an}}(u) A_{n-n_0}(\xi+u), (\xi+u)^{k^{n-n_0}}) = 0$ in $\mathbb{C}_p\{\{u\}\}$. $\square$

Let $v_0 \in \{0, \dots, \delta_1\}$ be the least index with $P_{v_0} \neq 0$, and set

$$
\mathfrak{E}(\mathbf{Y}, z) := \sum_{j=v_0}^{\delta_1} P_j(\mathbf{Y}, z) F(\mathbf{Y}, z)^{j - v_0} \in \mathbf{k}_0[\mathbf{Y}][[z]],
$$

so that $\mathfrak{E}(\mathbf{Y}, z) F(\mathbf{Y}, z)^{v_0} = E(\mathbf{Y}, z)$.

#### Step (UB): Single-Disk $p$-Adic Gauss Norm Upper Bound

For any $\rho > 0$, consider the ultrametric Banach algebra

$$
\mathcal{A}_\rho := \left\{g(u) = \sum_{s=0}^\infty g_s u^s \in \mathbb{C}_p[[u]] : \lim_{s \to \infty} |g_s|_p \rho^s = 0\right\}, \qquad \|g\|_\rho := \sup_{s \ge 0} |g_s|_p \rho^s.
$$

We use four elementary properties of $\|\cdot\|_\rho$:

1. $\|g_1 + g_2\|_\rho \le \max(\|g_1\|_\rho, \|g_2\|_\rho)$ and $\|g_1 g_2\|_\rho \le \|g_1\|_\rho \|g_2\|_\rho$.
2. *Cauchy bound:* $|g_s|_p \le \rho^{-s} \|g\|_\rho$ for all $s \ge 0$.
3. *Neumann inversion:* if $h \in \mathcal{A}_\rho$ has $\|h\|_\rho < 1$, then $(1 + h)^{-1} = \sum_{t=0}^\infty (-1)^t h^t \in \mathcal{A}_\rho$ with $\|(1 + h)^{-1}\|_\rho \le 1$.
4. *Powers of $\xi + u$ for $0 < \rho < |\xi|_p$:* since $|\binom{s}{t}|_p \le 1$ and $\rho < |\xi|_p$, every integer $s \ge 0$ satisfies

   $$
   \|(\xi + u)^s\|_\rho = \max_{0 \le t \le s} \left|\binom{s}{t}\right|_p |\xi|_p^{s-t} \rho^t = |\xi|_p^s,
   $$

   and $\|(\xi + u)^s - \xi^s\|_\rho \le |\xi|_p^{s-1} \rho < |\xi|_p^s$ ($s \ge 1$). Writing $(\xi+u)^s = \xi^s(1 + \xi^{-s}((\xi+u)^s - \xi^s))$ and applying (3) gives $(\xi+u)^{-s} \in \mathcal{A}_\rho$ with

   $$
   \|(\xi + u)^{-s}\|_\rho \le |\xi|_p^{-s} \qquad \forall s \ge 0. \tag{2.7}
   $$

For a matrix $W = (w_{a,b}) \in M_m(\mathcal{A}_\rho)$, set $\|W\|_\rho := \max_{a,b} \|w_{a,b}\|_\rho$; by the ultrametric triangle inequality, $\|W_1 W_2\|_\rho \le \|W_1\|_\rho \|W_2\|_\rho$.

Fix a real radius $r_1$ with $|\xi|_p < r_1 < \min(R, 1)$. Observe that for *any* $0 < \rho < |\xi|_p$ and any $n \ge n_0$, we have $\|(\xi + u)^{k^{n-n_0}}\|_\rho = |\xi|_p^{k^{n-n_0}} \le |\xi|_p < r_1$. Hence for every $g(z) = \sum_{s=0}^\infty g_s z^s \in \mathcal{A}_{r_1}$,

$$
\|g_s (\xi + u)^{s k^{n-n_0}}\|_\rho = |g_s|_p |\xi|_p^{s k^{n-n_0}} \le |g_s|_p r_1^s \left(\frac{|\xi|_p^{k^{n-n_0}}}{r_1}\right)^s \longrightarrow 0 \quad (s \to \infty),
$$

and the substitution $g(z) \mapsto g((\xi+u)^{k^{n-n_0}}) := \sum_{s=0}^\infty g_s (\xi + u)^{s k^{n-n_0}}$ is a continuous (in fact norm-contracting) Banach-algebra homomorphism $\mathcal{A}_{r_1} \to \mathcal{A}_\rho$ that agrees with Taylor re-expansion at $\xi^{k^{n-n_0}}$. Since every entry of $\mathbf{f}(z)$ converges on $D_p(0, R)$ and therefore lies in $\mathcal{A}_{r_1}$, this homomorphism directly justifies (2.5), the decomposition $E = E_T + G$, and the factorization (2.10) below inside $\mathcal{A}_\rho$.

Recall $b(z) = z^v \tilde{b}(z)$ with $\tilde{b}(z) = c_0 + \sum_{r=1}^{d_b} c_r z^r \in \mathbf{k}_0[z]$, $c_0 \neq 0$, and $B(z) = \sum_{r=0}^{d_B} B_r z^r \in M_m(\mathbf{k}_0[z])$.

- Since $|\xi|_p < 1$ and $k \ge 2$, choose $j_1 \ge 0$ such that $\max_{1 \le r \le d_b} |c_r/c_0|_p |\xi|_p^{r k^j} < 1$ for all $j \ge j_1$. Then for any $\rho \in (0, |\xi|_p)$ and $j \ge j_1$, writing $\tilde{b}((\xi+u)^{k^j}) = c_0(1 + h_j(u))$ gives $\|h_j\|_\rho < 1$, whence $\tilde{b}((\xi+u)^{k^j})^{-1} \in \mathcal{A}_\rho$ with $\|\tilde{b}((\xi+u)^{k^j})^{-1}\|_\rho \le |c_0|_p^{-1}$.
- For each $0 \le j < j_1$, regularity gives $\tilde{b}(\xi^{k^j}) \neq 0$, so $\tilde{b}((\xi+u)^{k^j}) = \tilde{b}(\xi^{k^j})(1 + \tilde{h}_j(u))$ with $\tilde{h}_j(0) = 0$. Likewise, $q_\phi(\xi+u) = q_\phi(\xi)(1 + \tilde{q}(u))$ with $\tilde{q}(0) = 0$.
- Fix a *single radius* $\rho > 0$ (independent of $\delta_1, \delta_2, n$) such that $0 < \rho < \min(|\xi|_p, M_0^{-2})$ (so $\tilde{\varphi}(u) \in \mathcal{A}_\rho$ by Lemma 2.7), $\|\tilde{q}\|_\rho < 1$ (so $\boldsymbol{\phi}^{\mathrm{an}}(u), \boldsymbol{\Theta}_{n_0}(u) \in M_m(\mathcal{A}_\rho)$), and $\|\tilde{h}_j\|_\rho < 1$ for all $0 \le j < j_1$.

Putting $C_{\tilde{b}} := \max\bigl(|c_0|_p^{-1}, \max_{0 \le j < j_1} |\tilde{b}(\xi^{k^j})|_p^{-1}\bigr)$ and $C_B := \max_{0 \le r \le d_B} \max_{a,b} |(B_r)_{a,b}|_p$, we obtain for all $j \ge 0$ (using $|\xi|_p < 1$ and (2.7)):

$$
\bigl\|A\bigl((\xi+u)^{k^j}\bigr)\bigr\|_\rho \le |\xi|_p^{-v k^j} C_{\tilde{b}} C_B \le C_A^{k^j}, \qquad C_A := \max(1, C_{\tilde{b}} C_B) |\xi|_p^{-v} \ge 1.
$$

With $C_0 := \max(1, \|\boldsymbol{\Theta}_{n_0}\|_\rho)$ and $C_1 := C_0 C_A^{1/(k-1)} \ge 1$ (both independent of $\delta_1, \delta_2, n$), since $\boldsymbol{\Theta}_n(u) = \boldsymbol{\Theta}_{n_0}(u) \prod_{j=0}^{n-n_0-1} A((\xi+u)^{k^j})$ and $\sum_{j=0}^{n-n_0-1} k^j < k^{n-n_0}/(k-1)$, submultiplicativity yields

$$
\|\boldsymbol{\Theta}_n\|_\rho \le C_0 C_A^{\sum_{j=0}^{n-n_0-1} k^j} \le C_1^{k^{n-n_0}} \qquad \forall n \ge n_0. \tag{2.8}
$$

Set $G(\mathbf{Y}, z) := E(\mathbf{Y}, z) - E_T(\mathbf{Y}, z) \in \mathbf{k}_0[\mathbf{Y}]_{2\delta_1}[[z]]$. Enumerating the $s := (2\delta_1 + 1)^{m^2}$ exponent matrices $\boldsymbol{\nu}_1, \dots, \boldsymbol{\nu}_s \in M_m(\{0, \dots, 2\delta_1\})$, write

$$
G(\mathbf{Y}, z) = \sum_{i=1}^s G_i(z) \mathbf{Y}^{\boldsymbol{\nu}_i}, \qquad G_i(z) = \sum_{\lambda = T}^\infty g_{\lambda, i} z^\lambda \in \mathbf{k}_0[[z]] \cap \mathcal{A}_{r_1}.
$$

Let $\gamma_1(\delta_1, \delta_2) := \max_{1 \le i \le s} \sup_{\lambda \ge T} (|g_{\lambda, i}|_p r_1^\lambda) < \infty$. For every $n \ge n_0$ and $\lambda \ge T$, because $r_1 < 1$ gives $r_1^{-1} \le r_1^{-k^{n-n_0}}$ and $|\xi|_p < r_1$,

$$
\begin{aligned}
\bigl\|g_{\lambda, i} (\xi+u)^{\lambda k^{n-n_0}}\bigr\|_\rho &= |g_{\lambda, i}|_p |\xi|_p^{\lambda k^{n-n_0}} \\
&\le \gamma_1(\delta_1, \delta_2) \left(\frac{|\xi|_p}{r_1}\right)^{\lambda k^{n-n_0}} \le \gamma_1(\delta_1, \delta_2) \left(\frac{|\xi|_p}{r_1}\right)^{T k^{n-n_0}},
\end{aligned}
$$

whence $\|G_i((\xi+u)^{k^{n-n_0}})\|_\rho \le \gamma_1(\delta_1, \delta_2) (|\xi|_p/r_1)^{T k^{n-n_0}}$. By (2.6) and the Banach-algebra homomorphism $\mathcal{A}_{r_1} \to \mathcal{A}_\rho$, we have $E(\boldsymbol{\Theta}_n(u), (\xi+u)^{k^{n-n_0}}) = G(\boldsymbol{\Theta}_n(u), (\xi+u)^{k^{n-n_0}})$ in $\mathcal{A}_\rho$. Since $|\boldsymbol{\nu}_i| \le 2 m^2 \delta_1$, combining with (2.8) gives

$$
\bigl\|E\bigl(\boldsymbol{\Theta}_n(u), (\xi+u)^{k^{n-n_0}}\bigr)\bigr\|_\rho \le \gamma_1(\delta_1, \delta_2) C_1^{2m^2 \delta_1 k^{n-n_0}} \left(\frac{|\xi|_p}{r_1}\right)^{T k^{n-n_0}} \qquad \forall n \ge n_0. \tag{2.9}
$$

Put $\kappa := \log(r_1 / |\xi|_p) > 0$ and $\kappa_1 := 2 m^2 \log C_1 \ge 0$ (independent of $\delta_1, \delta_2, n$). For $\delta_2 \gg \delta_1 \ge 1$, we have $T = \lfloor \frac{\delta_1 \delta_2}{4 K_m} \rfloor \ge \frac{\delta_1 \delta_2}{8 K_m}$ and $\kappa T - \kappa_1 \delta_1 \ge \frac{\kappa}{16 K_m} \delta_1 \delta_2$.

By (2.5) and the homomorphism $\mathcal{A}_{r_1} \to \mathcal{A}_\rho$, we have the factorization in $\mathcal{A}_\rho$:

$$
\mathfrak{E}\bigl(\boldsymbol{\Theta}_n(u), (\xi+u)^{k^{n-n_0}}\bigr) \cdot F\bigl(\boldsymbol{\Theta}_{n_0}(u), \xi+u\bigr)^{v_0} = E\bigl(\boldsymbol{\Theta}_n(u), (\xi+u)^{k^{n-n_0}}\bigr). \tag{2.10}
$$

Expand the three factors in $u$ as $\sum_{\lambda=0}^\infty e_{\lambda, n} u^\lambda$, $\sum_{\lambda=0}^\infty a_\lambda u^\lambda$, and $\sum_{\lambda=0}^\infty \epsilon_{\lambda, n} u^\lambda$. Under our contradiction hypothesis $F(\boldsymbol{\Theta}_{n_0}(u), \xi+u) \neq 0$, its $v_0$-th power is nonzero (including $v_0 = 0$, where it equals $1$), so there is a least $\lambda_0 \ge 0$ with $a_{\lambda_0} \neq 0$; both $\lambda_0$ and $a_{\lambda_0}$ are independent of $n$. Comparing $[u^{\lambda_0}]$ in (2.10) gives $e_{0, n} a_{\lambda_0} = \epsilon_{\lambda_0, n}$. Since $e_{0, n} = \mathfrak{E}(\boldsymbol{\Theta}_n(0), \xi^{k^{n-n_0}}) = \mathfrak{E}(A_n(\alpha), \alpha^{k^n})$, Cauchy's bound and (2.9) yield

$$
\bigl|\mathfrak{E}(A_n(\alpha), \alpha^{k^n})\bigr|_p = \frac{|\epsilon_{\lambda_0, n}|_p}{|a_{\lambda_0}|_p} \le \frac{\rho^{-\lambda_0} \gamma_1(\delta_1, \delta_2)}{|a_{\lambda_0}|_p} \exp\left(-\frac{\kappa}{16 K_m} \delta_1 \delta_2 k^{n-n_0}\right).
$$

Setting $c_2 := \frac{\kappa}{32 K_m k^{n_0}} > 0$ (independent of $\delta_1, \delta_2, n$) and absorbing the $n$-independent prefactor for $n \gg \delta_2 \gg \delta_1 \ge 1$ yields

$$
\bigl|\mathfrak{E}(A_n(\alpha), \alpha^{k^n})\bigr|_p \le \exp\bigl(-c_2 \delta_1 \delta_2 k^n\bigr) \qquad \forall n \gg \delta_2 \gg \delta_1 \ge 1. \tag{2.11}
$$

#### Step (NV): Non-Vanishing on an Infinite Set

By (2.3), $F(A_n(\alpha), \alpha^{k^n}) = 0$ for all $n \ge 0$, so $\mathfrak{E}(A_n(\alpha), \alpha^{k^n}) = P_{v_0}(A_n(\alpha), \alpha^{k^n})$ for all $n \ge 0$. Since $P_{v_0} \in \mathcal{I}_{\mathbf{k}_0}^\perp(\delta_1, \delta_2) \setminus \{0\}$, we have $P_{v_0} \notin \mathcal{I}$, so the set

$$
\mathcal{E} := \bigl\{n \ge n_0 : P_{v_0}(A_n(\alpha), \alpha^{k^n}) \neq 0\bigr\}
$$

is infinite.

#### Step (LB): $p$-Adic Liouville Lower Bound over $\mathbf{k}_0$

Let $M_{\mathbf{k}_0}$ be a complete set of inequivalent places of $\mathbf{k}_0$. For $w \in M_{\mathbf{k}_0}$ lying over $v \in \{\infty\} \cup \{\text{primes}\}$, let $|\cdot|_w$ be the unique absolute value extending the standard $|\cdot|_v$ on $\mathbb{Q}$, and $d_w := [\mathbf{k}_{0,w} : \mathbb{Q}_v]$. By the product formula $\prod_{w \in M_{\mathbf{k}_0}} |\beta|_w^{d_w} = 1$ ($\beta \in \mathbf{k}_0^\times$), the absolute logarithmic Weil height

$$
h(\beta) := \frac{1}{[\mathbf{k}_0 : \mathbb{Q}]} \sum_{w \in M_{\mathbf{k}_0}} d_w \log\max(1, |\beta|_w)
$$

satisfies $h(\beta^{-1}) = h(\beta)$ for $\beta \in \mathbf{k}_0^\times$, $h(\beta_1 \beta_2) \le h(\beta_1) + h(\beta_2)$, and $h(\beta^s) = |s| h(\beta)$ ($s \in \mathbb{Z}$).

1. *$p$-Adic Liouville inequality:* Letting $w_0 \in M_{\mathbf{k}_0}$ be the place induced by $\mathbf{k}_0 \hookrightarrow \mathbb{C}_p$ (so $|\cdot|_{w_0} = |\cdot|_p$ and $d_{w_0} \ge 1$), every $\beta \in \mathbf{k}_0^\times$ satisfies

   $$
   \begin{aligned}
   [\mathbf{k}_0 : \mathbb{Q}] h(\beta) &= [\mathbf{k}_0 : \mathbb{Q}] h(\beta^{-1}) = \sum_{w \in M_{\mathbf{k}_0}} d_w \log\max(1, |\beta^{-1}|_w) \\
   &\ge d_{w_0} \log\max(1, |\beta|_p^{-1}) \ge -\log|\beta|_p,
   \end{aligned}
   $$

   i.e., $\log|\beta|_p \ge -[\mathbf{k}_0 : \mathbb{Q}] h(\beta)$.

2. *Polynomial evaluation height bound:* For $Q(\mathbf{X}) = \sum_{\boldsymbol{\kappa} \in \Lambda} c_{\boldsymbol{\kappa}} \mathbf{X}^{\boldsymbol{\kappa}} \in \mathbf{k}_0[X_1, \dots, X_N]$ of degree at most $D_i$ in $X_i$ and $\beta_1, \dots, \beta_N \in \mathbf{k}_0$, at every non-archimedean $w$ we have $\max(1, |Q(\boldsymbol{\beta})|_w) \le (\prod_{\boldsymbol{\kappa}} \max(1, |c_{\boldsymbol{\kappa}}|_w)) \prod_{i=1}^N \max(1, |\beta_i|_w)^{D_i}$, while at every archimedean $w$ an extra factor $|\Lambda| \le \prod_{i=1}^N (1 + D_i)$ enters. Summing $d_w \log(\cdot) / [\mathbf{k}_0 : \mathbb{Q}]$ over $w \in M_{\mathbf{k}_0}$ (using $\sum_{w \mid \infty} d_w = [\mathbf{k}_0 : \mathbb{Q}]$) yields

   $$
   h\bigl(Q(\beta_1, \dots, \beta_N)\bigr) \le \sum_{i=1}^N \log(1 + D_i) + \sum_{\boldsymbol{\kappa} \in \Lambda} h(c_{\boldsymbol{\kappa}}) + \sum_{i=1}^N D_i h(\beta_i). \tag{2.12}
   $$

3. *Height bound for $A_n(\alpha)$:* For $W = (W_{a,b}) \in M_m(\mathbf{k}_0)$ and $w \in M_{\mathbf{k}_0}$, define $\|W\|_w := \max_{1 \le a,b \le m} |W_{a,b}|_w$. Every pair $M_1, M_2 \in M_m(\mathbf{k}_0)$ satisfies the place-by-place local matrix norm inequality

   $$
   \|M_1 M_2\|_w \le \varepsilon_w(m) \|M_1\|_w \|M_2\|_w, \qquad \varepsilon_w(m) := \begin{cases} m & \text{if } w \mid \infty, \\ 1 & \text{if } w \nmid \infty. \end{cases}
   $$

   Let $\mathcal{S} \subset M_{\mathbf{k}_0}$ be a finite set of places containing all archimedean places such that $\alpha$ and all coefficients of $B(z)$ and $b(z)$ are $\mathcal{S}$-integers ($|\cdot|_w \le 1$ for $w \notin \mathcal{S}$). Set $B_0(z) := I_m$, $B_n(z) := B(z)B(z^k)\cdots B(z^{k^{n-1}})$, and $b_n(z) := \prod_{j=0}^{n-1} b(z^{k^j})$, so $B_n(z) = b_n(z) A_n(z)$. For every $w \notin \mathcal{S}$, we have $\varepsilon_w(m) = 1$ and $\|B(\alpha^{k^j})\|_w \le 1$ for all $j \ge 0$, whence $\|B_n(\alpha)\|_w \le 1$ for all $n \ge 0$ (avoiding any $m^n$ blow-up outside $\mathcal{S}$). For each $w \in \mathcal{S}$, pick $\gamma_1(w) \ge 0$ such that $\|B(\alpha^{k^j})\|_w \le e^{\gamma_1(w) k^j}$ for all $j \ge 0$; set $\gamma_1 := \max_{w \in \mathcal{S}} \gamma_1(w)$ and $\gamma_2 := \gamma_1 + \log m$. By induction on $n \ge 0$, $\|B_n(\alpha)\|_w \le e^{\gamma_2 k^n}$ for all $w \in \mathcal{S}$: for $n \to n+1$, using $\varepsilon_w(m) \le m$ and $k^n \ge 1$,

   $$
   \begin{aligned}
   \|B_{n+1}(\alpha)\|_w &\le \varepsilon_w(m) \|B_n(\alpha)\|_w \|B(\alpha^{k^n})\|_w \\
   &\le m e^{(\gamma_2 + \gamma_1) k^n} \le e^{(\gamma_2 + \gamma_1 + \log m) k^n} \le e^{\gamma_2 k^{n+1}},
   \end{aligned}
   $$

   since $k \ge 2$ gives $\gamma_2 k \ge 2\gamma_2 = \gamma_2 + \gamma_1 + \log m$. Hence $h((B_n(\alpha))_{a,b}) \le \gamma_3 k^n$ with $\gamma_3 := \frac{\gamma_2}{[\mathbf{k}_0 : \mathbb{Q}]} \sum_{w \in \mathcal{S}} d_w$. Likewise, by (2.12), $h(b(\alpha^{k^j})) \le \gamma_4 k^j$, so $h(b_n(\alpha)) \le \gamma_4 \sum_{j=0}^{n-1} k^j \le \gamma_4 k^n$. Since $A_n(\alpha) = b_n(\alpha)^{-1} B_n(\alpha)$, every entry $a_{i,j}^{(n)}(\alpha)$ of $A_n(\alpha)$ lies in $\mathbf{k}_0$ and satisfies

   $$
   h\bigl(a_{i,j}^{(n)}(\alpha)\bigr) \le (\gamma_3 + \gamma_4) k^n =: \gamma_5 k^n \qquad \forall n \ge 0.
   $$

4. *Lower bound for $P_{v_0}(A_n(\alpha), \alpha^{k^n})$:* Writing $P_{v_0}(\mathbf{Y}, z) = \sum_{\boldsymbol{\kappa}} c_{\boldsymbol{\kappa}} \mathbf{Y}^{\boldsymbol{\nu}_{\boldsymbol{\kappa}}} z^{\lambda_{\boldsymbol{\kappa}}} \in \mathbf{k}_0[\mathbf{Y}, z]_{\delta_1, \delta_2}$ and defining $H(P_{v_0}) := \sum_{\boldsymbol{\kappa}} h(c_{\boldsymbol{\kappa}})$ (independent of $n$), applying (2.12) gives

   $$
   h\bigl(P_{v_0}(A_n(\alpha), \alpha^{k^n})\bigr) \le m^2 \log(1 + \delta_1) + \log(1 + \delta_2) + H(P_{v_0}) + m^2 \delta_1 \gamma_5 k^n + \delta_2 k^n h(\alpha).
   $$

   For $\delta_2 \ge \delta_1 \ge 1$ and $n \gg \delta_2, \delta_1$, the first three terms are bounded by $k^n$, so

   $$
   h\bigl(P_{v_0}(A_n(\alpha), \alpha^{k^n})\bigr) \le \bigl(1 + m^2 \gamma_5 + h(\alpha)\bigr) \delta_2 k^n.
   $$

   Since $P_{v_0}(A_n(\alpha), \alpha^{k^n}) \in \mathbf{k}_0^\times$ for every $n \in \mathcal{E}$, the $p$-adic Liouville inequality yields

   $$
   \bigl|\mathfrak{E}(A_n(\alpha), \alpha^{k^n})\bigr|_p = \bigl|P_{v_0}(A_n(\alpha), \alpha^{k^n})\bigr|_p \ge \exp\bigl(-c_3 \delta_2 k^n\bigr) \qquad \forall n \in \mathcal{E},\; n \gg \delta_2 \ge \delta_1 \ge 1, \tag{2.13}
   $$

   where $c_3 := [\mathbf{k}_0 : \mathbb{Q}](1 + m^2 \gamma_5 + h(\alpha)) > 0$ is independent of $\delta_1, \delta_2, n$.

*Conclusion of Lemma 2.9.* Fix $\delta_1 := \lfloor c_3 / c_2 \rfloor + 1 \ge 1$, then fix $\delta_2 \gg \delta_1$ (with $\delta_2 \ge \delta_1$ and satisfying Lemma 2.10 and (2.11)), and choose $n \in \mathcal{E}$ large enough that both (2.11) and (2.13) hold. Then $\exp(-c_3 \delta_2 k^n) \le \exp(-c_2 \delta_1 \delta_2 k^n)$, forcing $c_2 \delta_1 \le c_3$ and contradicting our choice of $\delta_1$. Thus $F(\boldsymbol{\Theta}_{n_0}(u), \xi+u) = 0$ in $\mathbb{C}_p\{\{u\}\}$. $\square$

### 2.7. Free-Module Descent, $p$-Adic Identity Theorem, and Completion

Let $v := z - \alpha$ be a local indeterminate at $\alpha$, and set $u(v) := (\alpha + v)^{k^{n_0}} - \xi \in v \overline{\mathbb{Q}}[v]$. Since $u(0) = \alpha^{k^{n_0}} - \xi = 0$, the composition $g(u) \mapsto g(u(v))$ is guaranteed to converge in $\mathbb{C}_p\{\{v\}\}$ for every $g \in \mathbb{C}_p\{\{u\}\}$; moreover, $u'(0) = k^{n_0} \alpha^{k^{n_0}-1} \neq 0$ implies that $g(u) \mapsto g(u(v))$ is an injective ring homomorphism $\mathbb{C}_p\{\{u\}\} \hookrightarrow \mathbb{C}_p\{\{v\}\}$. Put $\psi(v) := \tilde{\varphi}(u(v)) \in \mathbb{C}_p\{\{v\}\}$, so $\psi(0) = \eta_0 \in \overline{\mathbb{Q}}$ and $P((\alpha+v)^{k^{n_0}}, \psi(v)) = 0$.

Composing Lemma 2.9 with $u = u(v)$ gives

$$
\boldsymbol{\tau} M \boldsymbol{\phi}^{\mathrm{an}}(u(v)) \mathbf{f}_\xi(u(v)) = 0 \quad \text{in } \mathbb{C}_p\{\{v\}\}.
$$

By regularity of $\alpha$, $A_{n_0}(z)$ and $A_{n_0}(z)^{-1}$ have no pole at $z = \alpha$, so iterating the local functional equation at $\alpha$ yields $\mathbf{f}_\xi(u(v)) = A_{n_0}(\alpha + v)^{-1} \mathbf{f}_\alpha(v)$ in $\mathbb{C}_p\{\{v\}\}^m$, where $\mathbf{f}_\alpha(v) = (f_{1,\alpha}(v), \dots, f_{m,\alpha}(v))^\top$ is the Taylor re-expansion of $\mathbf{f}(z)$ at $\alpha$. Let $q_1(z) \in \overline{\mathbb{Q}}[z]$ be a common denominator of the entries of $A_{n_0}(z)^{-1}$ with $q_1(\alpha) \neq 0$, and define the row vector

$$
\mathbf{w}(v) = (w_1(v), \dots, w_m(v)) := \frac{q_\phi\bigl((\alpha+v)^{k^{n_0}}\bigr) q_1(\alpha+v)}{q_\phi(\xi) q_1(\alpha)} \, \boldsymbol{\tau} M \boldsymbol{\phi}^{\mathrm{an}}(u(v)) A_{n_0}(\alpha+v)^{-1} \in \mathbb{C}_p\{\{v\}\}^m.
$$

Then:

1. $\mathbf{w}(v) \cdot \mathbf{f}_\alpha(v) = 0$ in $\mathbb{C}_p\{\{v\}\}$;
2. $\mathbf{w}(0) = \boldsymbol{\tau} M \boldsymbol{\phi}(\xi) A_{n_0}(\alpha)^{-1} = \boldsymbol{\tau} A_{n_0}(\alpha) A_{n_0}(\alpha)^{-1} = \boldsymbol{\tau}$;
3. by (2.2), every entry of $q_\phi((\alpha+v)^{k^{n_0}}) \boldsymbol{\phi}^{\mathrm{an}}(u(v))$ belongs to $R_\psi := \overline{\mathbb{Q}}[\alpha + v, \psi(v)] \subset \mathbb{C}_p\{\{v\}\}$, while $q_1(\alpha+v) A_{n_0}(\alpha+v)^{-1} \in M_m(\overline{\mathbb{Q}}[\alpha+v])$, so $w_1(v), \dots, w_m(v) \in R_\psi$.

**Free-module decomposition.** Set $A_v := \overline{\mathbb{Q}}[\alpha + v] \cong \overline{\mathbb{Q}}[z]$, a principal ideal domain. Because $P(z, T)$ is monic of degree $d$ in $T$, $\psi(v)$ satisfies the monic relation $\psi(v)^d + \sum_{r=0}^{d-1} a_r((\alpha+v)^{k^{n_0}}) \psi(v)^r = 0$ over $A_v$. Hence $R_\psi = A_v[\psi(v)]$ is a finitely generated torsion-free $A_v$-module, and therefore a *free* $A_v$-module of some finite rank $\delta \ge 1$. Let $e_1(v), \dots, e_\delta(v) \in R_\psi \subset \mathbb{C}_p\{\{v\}\}$ be an $A_v$-basis of $R_\psi$. Every element of $R_\psi = \overline{\mathbb{Q}}[\alpha+v, \psi(v)]$ evaluates at $v = 0$ to an element of $\overline{\mathbb{Q}}[\alpha, \eta_0] \subset \overline{\mathbb{Q}}$, so $e_r(0) \in \overline{\mathbb{Q}}$ for all $1 \le r \le \delta$ (with no denominators to clear). Expanding each $w_i(v) \in R_\psi$ in this basis gives unique polynomials $\ell_{i,r}(z) \in \overline{\mathbb{Q}}[z]$ such that

$$
w_i(v) = \sum_{r=1}^\delta \ell_{i,r}(\alpha + v) e_r(v) \qquad (1 \le i \le m). \tag{2.14}
$$

Substituting (2.14) into $\mathbf{w}(v) \cdot \mathbf{f}_\alpha(v) = 0$ gives

$$
\sum_{r=1}^\delta \left(\sum_{i=1}^m \ell_{i,r}(\alpha + v) f_{i,\alpha}(v)\right) e_r(v) = 0 \quad \text{in } \mathcal{F} := \operatorname{Frac}(\mathbb{C}_p\{\{v\}\}). \tag{2.15}
$$

**Lemma 2.11 ($p$-Adic Identity Theorem).** The $\overline{\mathbb{Q}}$-algebra homomorphism $\overline{\mathbb{Q}}[z, f_1(z), \dots, f_m(z)] \to \mathbb{C}_p\{\{v\}\}$ sending $z \mapsto \alpha + v$ and $f_j(z) \mapsto f_{j,\alpha}(v)$ is injective, and hence induces a field embedding $\iota_\alpha : \overline{\mathbb{Q}}(z)(\mathbf{f}(z)) \hookrightarrow \mathcal{F}$.

*Proof.* Let $H(z, \mathbf{X}) \in \overline{\mathbb{Q}}[z, \mathbf{X}]$ satisfy $H(\alpha + v, \mathbf{f}_\alpha(v)) = 0$ in $\mathbb{C}_p\{\{v\}\}$, and set $h(z) := H(z, \mathbf{f}(z)) = \sum_{s=0}^\infty h_s z^s \in \overline{\mathbb{Q}}[[z]]$. Then $h(z)$ converges on $D_p(0, R)$ and its Taylor expansion at $\alpha$, $h_\alpha(v) = H(\alpha+v, \mathbf{f}_\alpha(v))$, vanishes identically in $\mathbb{C}_p\{\{v\}\}$. Fix $r_1$ with $|\alpha|_p < r_1 < R$; as shown in Section 2.5, $h_\alpha(v) = h_p(\alpha + v)$ for all $|v|_p < r_1$. For any $z \in D_p(0, r_1)$, the ultrametric inequality gives $|z - \alpha|_p \le \max(|z|_p, |\alpha|_p) < r_1$, whence $h_p(z) = h_\alpha(z - \alpha) = 0$. If $h(z) \neq 0$, let $s_0 := \min\{s \ge 0 : h_s \neq 0\}$ and pick $C > 0$ with $|h_s|_p \le C r_1^{-s}$. Choosing $z = p^N$ with $N$ large enough that $0 < |z|_p < \min(r_1, r_1 |h_{s_0}|_p r_1^{s_0} / C)$, every $s > s_0$ satisfies $|h_s z^s|_p \le C(|z|_p/r_1)^s < |h_{s_0}|_p |z|_p^{s_0}$, so by the ultrametric triangle inequality $|h_p(z)|_p = |h_{s_0}|_p |z|_p^{s_0} > 0$, contradicting $h_p(z) = 0$. Hence $h(z) = 0$ in $\overline{\mathbb{Q}}[[z]]$. $\square$

**Lemma 2.12 (Regularity and Linear Disjointness).** Set $K_0 := \iota_\alpha(\overline{\mathbb{Q}}(z))$, $L_1 := \iota_\alpha(\overline{\mathbb{Q}}(z)(\mathbf{f}(z)))$, and $L_2 := K_0(\psi(v))$ inside $\mathcal{F}$. Then:

- (i) $K_0$ is algebraically closed in $L_1$.
- (ii) $L_1$ and $L_2$ are linearly disjoint over $K_0$ inside $\mathcal{F}$; in particular, $e_1(v), \dots, e_\delta(v)$ are $L_1$-linearly independent in $\mathcal{F}$.

*Proof.* (i) It suffices to prove that $\overline{\mathbb{Q}}(z)$ is algebraically closed in $L := \overline{\mathbb{Q}}(z)(\mathbf{f}(z)) \subset \overline{\mathbb{Q}}((z))$ (cf. [AF17, Lemme 2.2]). Let $L'$ be the algebraic closure of $\overline{\mathbb{Q}}(z)$ in $L$. Choose a transcendence basis $t_1, \dots, t_s$ of $L$ over $\overline{\mathbb{Q}}(z)$. Since $L$ is finitely generated over $\overline{\mathbb{Q}}(z)$, $[L : \overline{\mathbb{Q}}(z)(t_1, \dots, t_s)] < \infty$. Because $L'/\overline{\mathbb{Q}}(z)$ is algebraic, $t_1, \dots, t_s$ remain algebraically independent over $L'$: if $x_1, \dots, x_r \in L'$ satisfy a nontrivial relation $\sum_{j=1}^r P_j(t_1, \dots, t_s) x_j = 0$ with $P_j \in \overline{\mathbb{Q}}(z)[T_1, \dots, T_s]$ not all zero, collecting coefficients of monomials in $t_1, \dots, t_s$ yields a nontrivial $\overline{\mathbb{Q}}(z)$-linear dependence among $x_1, \dots, x_r$. Hence every $\overline{\mathbb{Q}}(z)$-linearly independent subset of $L'$ stays $\overline{\mathbb{Q}}(z)(t_1, \dots, t_s)$-linearly independent, giving

$$
d' := [L' : \overline{\mathbb{Q}}(z)] \le [L : \overline{\mathbb{Q}}(z)(t_1, \dots, t_s)] < \infty.
$$

Consider the field endomorphism $\sigma_k : \overline{\mathbb{Q}}((z)) \to \overline{\mathbb{Q}}((z))$, $h(z) \mapsto h(z^k)$. Since $A(z) \in \operatorname{GL}_m(\overline{\mathbb{Q}}(z))$ and $\mathbf{f}(z) = A(z)\mathbf{f}(z^k)$, we have $\mathbf{f}(z^k) = A(z)^{-1}\mathbf{f}(z) \in L^m$, so $\sigma_k(L) \subseteq L$. Moreover, applying $\sigma_k$ to any nontrivial polynomial relation $\sum_{i=0}^e c_i(z) g(z)^i = 0$ ($c_i \in \overline{\mathbb{Q}}[z]$) shows that $\sigma_k$ preserves algebraicity over $\overline{\mathbb{Q}}(z)$, whence $\sigma_k(L') \subseteq L'$.

Take any $g(z) \in L' \subset \overline{\mathbb{Q}}((z))$; assume $g \neq 0$. Then $g(z), g(z^k), \dots, g(z^{k^{d'}}) \in L'$. Since $[L' : \overline{\mathbb{Q}}(z)] = d'$, clearing denominators yields polynomials $r_0, \dots, r_{d'} \in \overline{\mathbb{Q}}[z]$, not all zero, such that $\sum_{j=0}^{d'} r_j(z) g(z^{k^j}) = 0$. Pick $N \in \mathbb{Z}_{\ge 0}$ such that $\tilde{g}(z) := z^N g(z) \in \overline{\mathbb{Q}}[[z]] \setminus \{0\}$. Multiplying by $z^{N k^{d'}}$ shows that $\tilde{g}(z)$ is algebraic over $\overline{\mathbb{Q}}(z)$ and satisfies a nontrivial $k$-Mahler equation

$$
\sum_{j=0}^{d'} z^{N(k^{d'} - k^j)} r_j(z)\, \tilde{g}(z^{k^j}) = 0.
$$

Choosing a nontrivial equation $\sum_{j=0}^r \tilde{r}_j(z) \tilde{g}(z^{k^j}) = 0$ ($\tilde{r}_j \in \overline{\mathbb{Q}}[z]$) of minimal order $r \ge 0$, we have $r \ge 1$ and $\tilde{r}_r \not\equiv 0$; furthermore $\tilde{r}_0(z) \not\equiv 0$, because if $\tilde{r}_0 \equiv 0$, decomposing $\tilde{r}_j(z) = \sum_{u=0}^{k-1} z^u q_{j,u}(z^k)$ and extracting exponents congruent to $u \pmod{k}$ for an index $u$ with $q_{r,u} \not\equiv 0$ yields $\sum_{j=1}^r q_{j,u}(w) \tilde{g}(w^{k^{j-1}}) = 0$ of order $r - 1$, contradicting minimality.

Fix any field embedding $\overline{\mathbb{Q}} \hookrightarrow \mathbb{C}$, viewing $\tilde{g}(z) \in \mathbb{C}[[z]]$. Because $\tilde{g}(z)$ is algebraic over $\mathbb{C}(z)$, it automatically has positive complex radius of convergence; in characteristic zero, Nishioka's theorem on algebraic Mahler functions [Nis96, Theorem 5.1.7] applies to formal (equivalently, analytic near $0$) $k$-Mahler series algebraic over $\mathbb{C}(z)$, yielding $\tilde{g}(z) \in \mathbb{C}(z)$. Writing $\tilde{g}(z) = U(z)/V(z)$ with $U, V \in \mathbb{C}[z]$ and $V(0) = 1$, equating power-series coefficients in $V(z)\tilde{g}(z) = U(z)$ gives a finite-rank linear system over $\overline{\mathbb{Q}}$ solvable in $\mathbb{C}$ and therefore solvable in $\overline{\mathbb{Q}}$. Thus $\tilde{g}(z) \in \mathbb{C}(z) \cap \overline{\mathbb{Q}}[[z]] = \overline{\mathbb{Q}}(z)$, whence $g(z) = z^{-N}\tilde{g}(z) \in \overline{\mathbb{Q}}(z)$. Therefore $L' = \overline{\mathbb{Q}}(z)$.

(ii) Since $\operatorname{char}(K_0) = 0$ and $L_2 = K_0(\psi(v))$ is finite algebraic over $K_0$, let $P_\psi(T) \in K_0[T]$ and $Q_\psi(T) \in L_1[T]$ be the monic minimal polynomials of $\psi(v)$ over $K_0$ and $L_1$, respectively. Then $Q_\psi(T) \mid P_\psi(T)$ in $L_1[T]$, so every coefficient of $Q_\psi(T)$ is algebraic over $K_0$, hence lies in $K_0$ by (i). Irreducibility of $P_\psi$ forces $Q_\psi = P_\psi$, so $[L_1 L_2 : L_1] = [L_2 : K_0]$. Therefore any $K_0$-linearly independent subset of $L_2$ is $L_1$-linearly independent in $\mathcal{F}$. Clearing denominators shows that the $A_v$-basis $e_1(v), \dots, e_\delta(v)$ of $R_\psi$ is $K_0$-linearly independent in $L_2$, and hence $L_1$-linearly independent in $\mathcal{F}$. $\square$

*Completion of the Proof of Theorem 1.* In (2.15), each coefficient $\sum_{i=1}^m \ell_{i,r}(\alpha + v) f_{i,\alpha}(v)$ lies in $L_1$. By Lemma 2.12(ii),

$$
\sum_{i=1}^m \ell_{i,r}(\alpha + v) f_{i,\alpha}(v) = 0 \quad \text{in } \mathbb{C}_p\{\{v\}\}, \qquad \forall r \in \{1, \dots, \delta\}.
$$

By Lemma 2.11, $\sum_{i=1}^m \ell_{i,r}(z) f_i(z) = 0$ in $\overline{\mathbb{Q}}[[z]]$ for every $1 \le r \le \delta$. Define

$$
\overline{L}(z, \mathbf{X}) := \sum_{i=1}^m \left(\sum_{r=1}^\delta e_r(0) \ell_{i,r}(z)\right) X_i \in \overline{\mathbb{Q}}[z, \mathbf{X}].
$$

Then $\overline{L}(z, \mathbf{f}(z)) = \sum_{r=1}^\delta e_r(0)\bigl(\sum_{i=1}^m \ell_{i,r}(z) f_i(z)\bigr) = 0$ in $\overline{\mathbb{Q}}[[z]]$, and by (2.14),

$$
\overline{L}(\alpha, \mathbf{X}) = \sum_{i=1}^m \left(\sum_{r=1}^\delta \ell_{i,r}(\alpha) e_r(0)\right) X_i = \sum_{i=1}^m w_i(0) X_i = \sum_{i=1}^m \tau_i X_i = L(\mathbf{X}). \qquad \square
$$

---

## 3. Proof of Theorem 2 and Corollary 2.1

*Proof of Theorem 2.* If $f(z) \equiv 0$ in $\mathbb{Q}[[z]]$, then $f_p(\alpha) = 0 = f_\infty(\alpha)$, so the assertion is immediate. Assume henceforth that $f(z) \not\equiv 0$ in $\mathbb{Q}[[z]]$. Set $R'_p := \min(R_p, 1)$ and $R'_\infty := \min(R_\infty, 1)$, so $0 < |\alpha|_p < R'_p \le 1$ and $0 < |\alpha|_\infty < R'_\infty \le 1$.

**Step A (Minimal-order equation forces $m \ge 1$, $p_0 \not\equiv 0$, $p_m \not\equiv 0$).** Among all nontrivial equations $\sum_{j=0}^m p_j(z) f(z^{k^j}) = 0$ with $p_j \in \mathbb{Q}[z]$ not all zero, choose one of minimal order $m \ge 0$. Since $f \not\equiv 0$ and $\mathbb{Q}[[z]]$ is an integral domain, $m \ge 1$, and minimality gives $p_m(z) \not\equiv 0$. We claim $p_0(z) \not\equiv 0$. Indeed, if $p_0(z) \equiv 0$, write $p_j(z) = \sum_{r=0}^{k-1} z^r q_{j,r}(z^k)$ with $q_{j,r}(w) \in \mathbb{Q}[w]$ for $1 \le j \le m$. Then

$$
\sum_{r=0}^{k-1} z^r \left(\sum_{j=1}^m q_{j,r}(z^k) f\bigl((z^k)^{k^{j-1}}\bigr)\right) = 0 \quad \text{in } \mathbb{Q}[[z]].
$$

Because the $r$-th summand contains only exponents congruent to $r \pmod{k}$, each summand vanishes identically; replacing $z^k$ by $w$ gives $\sum_{j=1}^m q_{j,r}(w) f(w^{k^{j-1}}) = 0$ for every $0 \le r \le k-1$. Since $p_m \not\equiv 0$, some $r_0$ satisfies $q_{m, r_0} \not\equiv 0$, yielding a nontrivial $k$-Mahler equation of order $m - 1 < m$, a contradiction. Thus $p_0(z) \not\equiv 0$ and $p_m(z) \not\equiv 0$.

**Step B (Companion matrix $A(z) \in \operatorname{GL}_m(\mathbb{Q}(z))$).** Set $F_s(z) := f(z^{k^s}) \in \mathbb{Q}[[z]]$ ($0 \le s \le m - 1$) and $\mathbf{F}(z) := (F_0(z), \dots, F_{m-1}(z))^\top \in \mathbb{Q}[[z]]^m$. Define the companion matrix $A(z) \in M_m(\mathbb{Q}(z))$ by

$$
A(z) := \begin{pmatrix}
-p_1(z)/p_0(z) & -p_2(z)/p_0(z) & \cdots & -p_{m-1}(z)/p_0(z) & -p_m(z)/p_0(z) \\
1 & 0 & \cdots & 0 & 0 \\
0 & 1 & \cdots & 0 & 0 \\
\vdots & \vdots & \ddots & \vdots & \vdots \\
0 & 0 & \cdots & 1 & 0
\end{pmatrix}
$$

(for $m = 1$, $A(z) := (-p_1(z)/p_0(z))$). Directly, $\mathbf{F}(z) = A(z)\mathbf{F}(z^k)$ in $\mathbb{Q}((z))^m$. Expanding along the last column gives

$$
\det A(z) = (-1)^m \frac{p_m(z)}{p_0(z)} \not\equiv 0,
$$

so $A(z) \in \operatorname{GL}_m(\mathbb{Q}(z))$, and every pole of $A(z)$ or zero of $\det A(z)$ is a root of $p_0(z) p_m(z) \not\equiv 0$. Moreover, for each $0 \le s \le m - 1$, $R_p^{1/k^s} \ge R'_p$ and $R_\infty^{1/k^s} \ge R'_\infty$, so every $F_s(z)$ converges on both $D_p(0, R'_p)$ and $D_\infty(0, R'_\infty)$.

**Step C (Shift to a regular point $\beta = \alpha^{k^M}$).** Since $0 < |\alpha|_p < 1$ and $k \ge 2$, the points $\alpha^{k^n}$ ($n \ge 0$) are pairwise distinct while $p_0(z) p_m(z)$ has finitely many roots. Fix an integer $M \ge 0$ such that $p_0(\alpha^{k^n}) p_m(\alpha^{k^n}) \neq 0$ for all $n \ge M$, and put $\beta := \alpha^{k^M} \in \mathbb{Q}^\times$. Then $0 < |\beta|_p \le |\alpha|_p < R'_p \le 1$, $0 < |\beta|_\infty \le |\alpha|_\infty < R'_\infty \le 1$, and $\beta$ is regular for $A(z)$. From the first row of $\mathbf{F}(z) = A_M(z)\mathbf{F}(z^{k^M})$ in $\mathbb{Q}((z))^m$ (with $A_0(z) = I_m$), clearing a common denominator gives polynomials $D(z), N_0(z), \dots, N_{m-1}(z) \in \mathbb{Q}[z]$ with $D(z) \not\equiv 0$ such that

$$
D(z) f(z) = \sum_{s=0}^{m-1} N_s(z) F_s(z^{k^M}) \quad \text{in } \mathbb{Q}[[z]]. \tag{3.1}
$$

**Step D (Formal $\nu$-th derivative, derivative Mahler system, lifting, and evaluation).** Let $\nu := \operatorname{ord}_{z=\alpha} D(z) \ge 0$, so $D(z) = (z - \alpha)^\nu \widetilde{D}(z)$ with $\widetilde{D}(z) \in \mathbb{Q}[z]$ and $\widetilde{D}(\alpha) \neq 0$.

1. *Convergence of derivatives at both places:* Let $\partial := \frac{d}{dz}$ be formal differentiation on $\mathbb{Q}[[z]]$ (extended to $\mathbb{Q}((z))$ by the quotient rule). For any $g(z) = \sum_{n=0}^\infty g_n z^n \in \mathbb{Q}[[z]]$ converging on $D_p(0, R'_p)$ and $D_\infty(0, R'_\infty)$ and any $j \ge 0$, the coefficients of $g^{(j)}(z) = \sum_{n=j}^\infty n(n-1)\cdots(n-j+1) g_n z^{n-j}$ satisfy $|n\cdots(n-j+1)g_n|_p r^{n-j} \le r^{-j}|g_n|_p r^n \to 0$ for $0 < r < R'_p$, and $|n\cdots(n-j+1)g_n|_\infty r^{n-j} \le r^{-j} n^j (r/r_2)^n |g_n|_\infty r_2^n \to 0$ for $0 < r < r_2 < R'_\infty$. Hence $g^{(j)}(z)$ converges on both $D_p(0, R'_p)$ and $D_\infty(0, R'_\infty)$.

2. *Universal formal chain-rule polynomials:* For any integer $q \ge 1$ and $j \ge 0$, define $U_{j, t}^{(q)}(z) \in \mathbb{Z}[z]$ ($0 \le t \le j$) recursively by $U_{0, 0}^{(q)}(z) := 1$ and

   $$
   U_{j+1, t}^{(q)}(z) := \partial U_{j, t}^{(q)}(z) + q z^{q-1} U_{j, t-1}^{(q)}(z)
   $$

   (with $U_{j, -1}^{(q)} = U_{j, j+1}^{(q)} := 0$). By induction on $j$, $U_{j, j}^{(q)}(z) = (q z^{q-1})^j$, and every $h(z) \in \mathbb{Q}[[z]]$ satisfies

   $$
   \partial^j\bigl(h(z^q)\bigr) = \sum_{t=0}^j U_{j, t}^{(q)}(z) h^{(t)}(z^q) \quad \text{in } \mathbb{Q}[[z]]. \tag{3.2}
   $$

3. *Identical evaluation formula at $v = p$ and $v = \infty$:* Apply $\partial^\nu$ formally to (3.1). On the left-hand side, the formal Leibniz rule gives

   $$
   \partial^\nu\bigl((z-\alpha)^\nu \widetilde{D}(z) f(z)\bigr) = \nu! \, \widetilde{D}(z) f(z) + (z - \alpha) H(z),
   $$

   where $H(z) \in \mathbb{Q}[z, f(z), f'(z), \dots, f^{(\nu)}(z)]$ converges on both $D_p(0, R'_p)$ and $D_\infty(0, R'_\infty)$. On the right-hand side, the Leibniz rule and (3.2) with $q = k^M$ yield

   $$
   \begin{aligned}
   \partial^\nu\left(\sum_{s=0}^{m-1} N_s(z) F_s(z^{k^M})\right) &= \sum_{s=0}^{m-1} \sum_{j=0}^\nu R_{s, j}(z) F_s^{(j)}(z^{k^M}), \\
   R_{s, j}(z) &:= \sum_{r=j}^\nu \binom{\nu}{r} N_s^{(\nu-r)}(z) U_{r, j}^{(k^M)}(z) \in \mathbb{Q}[z].
   \end{aligned}
   $$

   Evaluating both sides at $z = \alpha$ (where $\alpha^{k^M} = \beta$) with the *same* rational numbers $c_{s, j} := R_{s, j}(\alpha) \in \mathbb{Q}$ yields

   $$
   \begin{aligned}
   \nu! \, \widetilde{D}(\alpha) f_p(\alpha) &= \sum_{s=0}^{m-1} \sum_{j=0}^\nu c_{s, j} F_{s, p}^{(j)}(\beta) \quad \text{in } \mathbb{Q}_p, \\
   \nu! \, \widetilde{D}(\alpha) f_\infty(\alpha) &= \sum_{s=0}^{m-1} \sum_{j=0}^\nu c_{s, j} F_{s, \infty}^{(j)}(\beta) \quad \text{in } \mathbb{R}.
   \end{aligned} \tag{3.3}
   $$

4. *The $(\nu+1)m$-dimensional derivative Mahler system:* Set

   $$
   \mathbf{G}(z) := \begin{pmatrix} \mathbf{F}(z) \\ \mathbf{F}'(z) \\ \vdots \\ \mathbf{F}^{(\nu)}(z) \end{pmatrix} \in \mathbb{Q}[[z]]^{(\nu+1)m}, \qquad \widehat{\mathbf{G}}(z) := \begin{pmatrix} 1 \\ \mathbf{G}(z) \end{pmatrix} \in \mathbb{Q}[[z]]^{1 + (\nu+1)m}.
   $$

   Applying $\partial^j$ ($0 \le j \le \nu$) to $\mathbf{F}(z) = A(z)\mathbf{F}(z^k)$ and using (3.2) with $q = k$ gives

   $$
   \mathbf{F}^{(j)}(z) = \sum_{r=0}^j \binom{j}{r} A^{(j-r)}(z) \sum_{t=0}^r U_{r, t}^{(k)}(z) \mathbf{F}^{(t)}(z^k) = \sum_{t=0}^j \widetilde{A}_{j, t}(z) \mathbf{F}^{(t)}(z^k),
   $$

   where $\widetilde{A}_{j, t}(z) := \sum_{r=t}^j \binom{j}{r} U_{r, t}^{(k)}(z) A^{(j-r)}(z) \in M_m(\mathbb{Q}(z))$ ($0 \le t \le j \le \nu$). Let $\widetilde{A}(z) \in M_{(\nu+1)m}(\mathbb{Q}(z))$ be the block lower-triangular matrix with $(j, t)$-block $\widetilde{A}_{j, t}(z)$ ($t \le j$) and $0$ ($t > j$), and put $\widehat{A}(z) := \operatorname{diag}(1, \widetilde{A}(z))$. Then $\widehat{\mathbf{G}}(z) = \widehat{A}(z) \widehat{\mathbf{G}}(z^k)$ in $\mathbb{Q}((z))^{1+(\nu+1)m}$. Because the diagonal blocks are $\widetilde{A}_{j, j}(z) = U_{j, j}^{(k)}(z) A(z) = (k z^{k-1})^j A(z)$,

   $$
   \det \widehat{A}(z) = \det \widetilde{A}(z) = \prod_{j=0}^\nu \det\bigl((k z^{k-1})^j A(z)\bigr) = (k z^{k-1})^{m \nu(\nu+1)/2} \bigl(\det A(z)\bigr)^{\nu+1} \not\equiv 0.
   $$

   Differentiation introduces no new poles in entries of $A(z)$ and $U_{r,t}^{(k)}(z) \in \mathbb{Z}[z]$ is polynomial, so every pole of $\widehat{A}(z)$ is a pole of $A(z)$, while every zero of $\det \widehat{A}(z)$ is either $0$ or a zero of $\det A(z)$. Since $\beta = \alpha^{k^M} \neq 0$ (so $\beta^{k^n} \neq 0$ for all $n \ge 0$) and $\beta$ is regular for $A(z)$, $\beta$ is regular for $\widehat{A}(z)$.

5. *Lifting at $v = p$ and evaluating at $v = \infty$:* Assume $f_p(\alpha) = c \in \mathbb{Q}$ in $\mathbb{Q}_p$. Define the $\mathbb{Q}$-linear form

   $$
   L(X_0, \mathbf{X}) := \nu! \, \widetilde{D}(\alpha) c \, X_0 - \sum_{s=0}^{m-1} \sum_{j=0}^\nu c_{s, j} X_{s, j} \in \mathbb{Q}\bigl[X_0, (X_{s, j})_{0 \le s < m,\; 0 \le j \le \nu}\bigr].
   $$

   By the first identity in (3.3), $L(1, \mathbf{G}_p(\beta)) = \nu! \widetilde{D}(\alpha)(c - f_p(\alpha)) = 0$ in $\mathbb{Q}_p$. Applying Theorem 1 and Corollary 1.1 (with $K_f = \mathbb{Q}$) to $\widehat{\mathbf{G}}(z) = \widehat{A}(z)\widehat{\mathbf{G}}(z^k)$ at $\beta$ yields $\overline{L}(z, X_0, \mathbf{X}) \in \mathbb{Q}[z, X_0, \mathbf{X}]$, linear in $(X_0, \mathbf{X})$, such that

   $$
   \overline{L}\bigl(z, 1, \mathbf{G}(z)\bigr) = 0 \quad \text{in } \mathbb{Q}[[z]] \qquad \text{and} \qquad \overline{L}(\beta, X_0, \mathbf{X}) = L(X_0, \mathbf{X}).
   $$

   Because every coordinate of $\mathbf{G}(z)$ converges on $D_\infty(0, R'_\infty)$ and $|\beta|_\infty < R'_\infty$, evaluating the formal identity $\overline{L}(z, 1, \mathbf{G}(z)) = 0$ at $z = \beta$ in $\mathbb{R}$ gives

   $$
   \begin{aligned}
   0 &= \overline{L}\bigl(\beta, 1, \mathbf{G}_\infty(\beta)\bigr) = L\bigl(1, \mathbf{G}_\infty(\beta)\bigr) \\
   &= \nu! \, \widetilde{D}(\alpha) c - \sum_{s=0}^{m-1} \sum_{j=0}^\nu c_{s, j} F_{s, \infty}^{(j)}(\beta).
   \end{aligned}
   $$

   Comparing with the second identity in (3.3) gives $\nu! \widetilde{D}(\alpha) f_\infty(\alpha) = \nu! \widetilde{D}(\alpha) c$ in $\mathbb{R}$. Since $\nu! \ge 1$ and $\widetilde{D}(\alpha) \neq 0$, dividing by $\nu! \widetilde{D}(\alpha) \in \mathbb{Q}^\times$ gives $f_\infty(\alpha) = c$ in $\mathbb{R}$. $\square$

*Proof of Corollary 2.1.* Discard any $f_t \equiv 0$ (if all $f_t \equiv 0$, then $\gamma_0 = 0$ immediately). For each remaining $f_t$, construct its minimal companion matrix $A^{[t]}(z) \in \operatorname{GL}_{m_t}(\mathbb{Q}(z))$ via Steps A–B of Theorem 2. Choose a single integer $M \ge 0$ large enough that $\beta := \alpha^{k^M}$ is simultaneously regular for every $A^{[t]}(z)$. For each $t$, obtain $\nu_t \ge 0$, $\widetilde{D}_t(\alpha) \in \mathbb{Q}^\times$, rational coefficients $c_{t, s, j} \in \mathbb{Q}$, and the derivative system $\mathbf{G}^{[t]}(z) = \widetilde{A}^{[t]}(z) \mathbf{G}^{[t]}(z^k)$ as in Steps C–D. Form the block-diagonal $k$-Mahler system

$$
\widehat{\mathbf{G}}(z) := \bigl(1, \mathbf{G}^{[1]}(z)^\top, \dots, \mathbf{G}^{[r]}(z)^\top\bigr)^\top = \operatorname{diag}\bigl(1, \widetilde{A}^{[1]}(z), \dots, \widetilde{A}^{[r]}(z)\bigr) \widehat{\mathbf{G}}(z^k),
$$

for which $\beta$ is regular and all coordinates converge on both $D_p(0, R'_p)$ and $D_\infty(0, R'_\infty)$. Defining the $\mathbb{Q}$-linear form

$$
L\bigl(X_0, \mathbf{X}^{[1]}, \dots, \mathbf{X}^{[r]}\bigr) := \gamma_0 X_0 - \sum_{t=1}^r \frac{\gamma_t}{\nu_t! \, \widetilde{D}_t(\alpha)} \sum_{s=0}^{m_t - 1} \sum_{j=0}^{\nu_t} c_{t, s, j} X_{t, s, j},
$$

we have $L(1, \mathbf{G}_p^{[1]}(\beta), \dots, \mathbf{G}_p^{[r]}(\beta)) = \gamma_0 - \sum_{t=1}^r \gamma_t f_{t, p}(\alpha) = 0$ in $\mathbb{Q}_p$. Lifting via Theorem 1 and Corollary 1.1 and evaluating at $z = \beta$ in $\mathbb{R}$ gives $0 = L(1, \mathbf{G}_\infty^{[1]}(\beta), \dots, \mathbf{G}_\infty^{[r]}(\beta)) = \gamma_0 - \sum_{t=1}^r \gamma_t f_{t, \infty}(\alpha)$ in $\mathbb{R}$. $\square$

---

## 4. Automata, $k$-Regular Sequences, and Scalar Mahler Equations

Fix an integer $k \ge 2$. For any sequence $c : \mathbb{N} \to S$ into a set $S$, its *$k$-kernel* is the set of subsequences

$$
\mathcal{K}_k(c) := \bigl\{n \longmapsto c(k^i n + r) : i \ge 0,\; 0 \le r < k^i\bigr\}.
$$

A sequence $c$ is *$k$-automatic* if $\mathcal{K}_k(c)$ is finite; a sequence $c : \mathbb{N} \to \mathbb{Q}$ is *$k$-regular over $\mathbb{Q}$* (see [AS92]) if the $\mathbb{Q}$-vector space $W := \operatorname{span}_{\mathbb{Q}} \mathcal{K}_k(c) \subseteq \mathbb{Q}^{\mathbb{N}}$ is finite-dimensional. Every $\mathbb{Q}$-valued $k$-automatic sequence is $k$-regular.

**Lemma 4.1 (Bounded-Discrepancy Partial Sums of $k$-Automatic Sequences).** Let $k \ge 2$, let $b : \mathbb{N} \to \mathbb{Z}$ be $k$-automatic, and define its partial-sum sequence $e(n) := \sum_{j=0}^{n-1} b(j)$ (with empty sum $e(0) = 0$). If $|e(n)| \le E$ for all $n \ge 0$ (for some $E \in \mathbb{N}$), then $e : \mathbb{N} \to \mathbb{Z}$ is $k$-automatic.

**Remark 4.2.** Lemma 4.1 can alternatively be deduced from Allouche–Shallit [AS92] by combining closure of $k$-regular sequences under partial sums with [AS92, Theorem 2.3] (a finite-valued $k$-regular sequence is $k$-automatic). Below we give a completely self-contained, elementary, choice-free proof directly via Myhill–Nerode $k$-kernel finiteness with an explicit quantitative bound $|\mathcal{K}_k(e)| \le (4E+1)^{2|Q|}$.

*Proof of Lemma 4.1.* Write $g_{i,t}(m) := b(k^i m + t)$ for $i \ge 0$ and $0 \le t < k^i$, so $\mathcal{K}_k(b) = \{g_{i,t} : i \ge 0,\, 0 \le t < k^i\}$ is finite. Since $|b(n)| = |e(n+1) - e(n)| \le 2E$, the image $\operatorname{Im}(b) \subseteq [-2E, 2E] \cap \mathbb{Z}$ is finite.

1. *Myhill–Nerode evaluation map:* Define $\Phi : \mathbb{N} \to (\mathcal{K}_k(b) \to \mathbb{Z})$ by $\Phi(m)(g) := g(m)$, and set $Q := \Phi(\mathbb{N})$. Since every $g \in \mathcal{K}_k(b)$ takes values in $\operatorname{Im}(b)$, $Q$ is finite ($|Q| \le |\operatorname{Im}(b)|^{|\mathcal{K}_k(b)|}$).

2. *Exact block decomposition:* For every $i \ge 0$, $0 \le r < k^i$, and $n \ge 0$, partitioning $\{0, \dots, k^i n + r - 1\}$ into $\{0, \dots, k^i n - 1\}$ (indexed by $j = k^i m + t$ with $0 \le m < n$, $0 \le t < k^i$) and $\{k^i n, \dots, k^i n + r - 1\}$ yields

   $$
   e(k^i n + r) = \sum_{m=0}^{n-1} \left(\sum_{t=0}^{k^i - 1} b(k^i m + t)\right) + \sum_{t=0}^{r-1} b(k^i n + t).
   $$

3. *Choice-free factorization through $Q$:* For each $i \ge 0$ and $0 \le r < k^i$, define $\beta_i, \gamma_{i,r} : Q \to \mathbb{Z}$ directly by

   $$
   \beta_i(q) := \sum_{t=0}^{k^i - 1} q(g_{i,t}), \qquad \gamma_{i,r}(q) := \sum_{t=0}^{r-1} q(g_{i,t}).
   $$

   Then for every $m, n \ge 0$, $\beta_i(\Phi(m)) = \sum_{t=0}^{k^i-1} b(k^i m + t) = e(k^i(m+1)) - e(k^i m)$ and $\gamma_{i,r}(\Phi(n)) = \sum_{t=0}^{r-1} b(k^i n + t) = e(k^i n + r) - e(k^i n)$.

4. *Uniform range bound on $Q$:* Because $Q = \Phi(\mathbb{N})$ is the exact image of $\mathbb{N}$, every $q \in Q$ has the form $\Phi(m)$ for some $m \in \mathbb{N}$, whence $\beta_i(q), \gamma_{i,r}(q) \in [-2E, 2E] \cap \mathbb{Z}$. Thus $(\beta_i, \gamma_{i,r}) \in (Q \to [-2E, 2E] \cap \mathbb{Z})^2$.

5. *Finiteness of $\mathcal{K}_k(e)$:* Define $\Psi : (Q \to [-2E, 2E] \cap \mathbb{Z})^2 \to (\mathbb{N} \to \mathbb{Z})$ by $\Psi(\beta, \gamma)(n) := \sum_{m=0}^{n-1} \beta(\Phi(m)) + \gamma(\Phi(n))$. By (2)–(3), the kernel element $n \mapsto e(k^i n + r)$ equals $\Psi(\beta_i, \gamma_{i,r})$. Hence

   $$
   \mathcal{K}_k(e) \subseteq \Psi\!\bigl((Q \to [-2E, 2E] \cap \mathbb{Z})^2\bigr), \qquad |\mathcal{K}_k(e)| \le (4E + 1)^{2|Q|} < \infty. \qquad \square
   $$

**Lemma 4.3 ($k$-Regularity Implies Scalar $k$-Mahler and Universal Unit-Disk Convergence).** Let $k \ge 2$ and let $c : \mathbb{N} \to \mathbb{Q}$ be a $k$-regular sequence over $\mathbb{Q}$, with $W := \operatorname{span}_{\mathbb{Q}} \mathcal{K}_k(c) \subseteq \mathbb{Q}^{\mathbb{N}}$ of finite dimension $D := \dim_{\mathbb{Q}} W < \infty$. Set $F(z) := \sum_{n=0}^\infty c(n) z^n \in \mathbb{Q}[[z]]$.

- (i) *(Becker [Bec94])* There exist an integer $d \ge 1$ and polynomials $A_0, \dots, A_d \in \mathbb{Q}[z]$ with $A_0(z) \not\equiv 0$ and $A_d(z) \not\equiv 0$ such that

  $$
  \sum_{\ell=0}^d A_\ell(z)\, F(z^{k^\ell}) = 0 \quad \text{in } \mathbb{Q}[[z]].
  $$

  More precisely, if $c \not\equiv 0$ then one may take $1 \le d \le D$, whereas if $c \equiv 0$ then $F(z) = 0$ satisfies $1 \cdot F(z) + 1 \cdot F(z^k) = 0$ ($d = 1$).
- (ii) *(Universal dual-place convergence)* For $v = \infty$ (Allouche–Shallit [AS92, Theorem 2.10]) and for *every prime* $v = \ell$ (without any $\ell$-integrality hypothesis on $c$), there exist constants $C_v, \alpha_v \ge 0$ such that $|c(n)|_v \le C_v (n+1)^{\alpha_v}$ for all $n \ge 0$. Consequently, $F(z)$ converges on both $D_\infty(0, 1)$ and $D_\ell(0, 1)$ ($R_\infty \ge 1$ and $R_\ell \ge 1$ for every prime $\ell$).

*Proof.* If $c \equiv 0$, then $F(z) = 0$ trivially satisfies $1 \cdot F(z) + 1 \cdot F(z^k) = 0$ (with $A_0 = A_1 = 1$) and $|c(n)|_v = 0$ for all $v$ and $n$. Assume henceforth that $c \not\equiv 0$, so $D \ge 1$.

Choose a $\mathbb{Q}$-basis $g_1, \dots, g_D$ of $W$ with $g_1 = c$. Since $h(n) = c(k^a n + b)$ implies $h(kn + r) = c(k^{a+1} n + (k^a r + b))$ with $0 \le k^a r + b < k^{a+1}$, each sequence $n \mapsto g_i(kn + r)$ lies in $W$. Hence there exist unique matrices $A_0, \dots, A_{k-1} \in M_D(\mathbb{Q})$ (with entries $\gamma_{i,r,j}$) such that the column vector $\mathbf{g}(n) := (g_1(n), \dots, g_D(n))^\top$ satisfies

$$
\mathbf{g}(kn + r) = A_r \mathbf{g}(n) \qquad \forall n \ge 0,\; \forall r \in \{0, \dots, k-1\}. \tag{4.1}
$$

*Proof of (i).* Let $G_i(z) := \sum_{n=0}^\infty g_i(n) z^n \in \mathbb{Q}[[z]]$ ($1 \le i \le D$) and $\mathbf{G}(z) := (G_1(z), \dots, G_D(z))^\top$, with $G_1(z) = F(z)$. By (4.1),

$$
G_i(z) = \sum_{r=0}^{k-1} z^r \sum_{m=0}^\infty g_i(km + r) z^{km} = \sum_{j=1}^D M_{i,j}(z)\, G_j(z^k), \qquad M_{i,j}(z) := \sum_{r=0}^{k-1} \gamma_{i,r,j} z^r \in \mathbb{Q}[z],
$$

i.e., $\mathbf{G}(z) = M(z)\mathbf{G}(z^k)$ with $M(z) \in M_D(\mathbb{Q}[z])$. Without assuming $M(z)$ is invertible, substituting $z \mapsto z^{k^j}, z^{k^{j+1}}, \dots, z^{k^{D-1}}$ yields the *backward* iteration

$$
\mathbf{G}(z^{k^j}) = M(z^{k^j}) M(z^{k^{j+1}}) \cdots M(z^{k^{D-1}}) \mathbf{G}(z^{k^D}) \qquad (0 \le j \le D)
$$

(where the empty product at $j = D$ is $I_D$). Taking the first coordinate shows that all $D + 1$ series $F(z), F(z^k), \dots, F(z^{k^D})$ belong to $\operatorname{span}_{\mathbb{Q}(z)}\{G_1(z^{k^D}), \dots, G_D(z^{k^D})\} \subseteq \mathbb{Q}((z))$, a $\mathbb{Q}(z)$-vector space of dimension at most $D$. Clearing denominators yields polynomials $P_0, \dots, P_D \in \mathbb{Q}[z]$, not all zero, such that $\sum_{j=0}^D P_j(z) F(z^{k^j}) = 0$.

Let $s \ge 0$ be minimal with $P_s(z) \not\equiv 0$. Write $P_j(z) = \sum_{u=0}^{k^s - 1} z^u Q_{j,u}(z^{k^s})$ with $Q_{j,u} \in \mathbb{Q}[X]$, and pick $u$ with $Q_{s,u}(X) \not\equiv 0$. Since every $F(z^{k^j})$ ($j \ge s$) lies in $\mathbb{Q}[[z^{k^s}]]$, extracting exponents congruent to $u \pmod{k^s}$ gives $\sum_{\ell=0}^{D-s} Q_{s+\ell, u}(X) F(X^{k^\ell}) = 0$. Let $d$ be the largest $\ell$ with $Q_{s+\ell, u} \not\equiv 0$. Since $F \neq 0$ and $\mathbb{Q}[[X]]$ is an integral domain, $Q_{s,u}(X) F(X) \neq 0$, forcing $1 \le d \le D - s \le D$. Setting $A_\ell := Q_{s+\ell, u}$ ($0 \le \ell \le d$) gives $A_0 \not\equiv 0$ and $A_d \not\equiv 0$.

*Proof of (ii).* For any integer $n \ge 1$ with base-$k$ expansion $n = \sum_{s=0}^{L-1} d_s k^s$ ($d_s \in \{0, \dots, k-1\}$, $d_{L-1} \neq 0$, so $L \le \log_k(n+1) + 1$), strong induction on $n$ via (4.1) yields

$$
\mathbf{g}(n) = A_{d_0} A_{d_1} \cdots A_{d_{L-1}} \mathbf{g}(0).
$$

- At any prime $v = \ell$: the ultrametric matrix norm $\|M\|_\ell := \max_{i,j} |M_{i,j}|_\ell$ is submultiplicative ($\|M_1 M_2\|_\ell \le \|M_1\|_\ell \|M_2\|_\ell$). Setting $B_\ell := \max(1, \max_{0 \le r < k} \|A_r\|_\ell)$ gives

  $$
  |c(n)|_\ell \le \|\mathbf{g}(0)\|_\ell B_\ell^L \le \|\mathbf{g}(0)\|_\ell B_\ell (n+1)^{\log_k B_\ell}.
  $$

- At $v = \infty$: setting $B_\infty := \max(1, D \max_{r, i, j} |(A_r)_{i,j}|_\infty)$ yields the archimedean bound of Allouche–Shallit [AS92, Theorem 2.10]:

  $$
  |c(n)|_\infty \le \|\mathbf{g}(0)\|_\infty B_\infty^L \le \|\mathbf{g}(0)\|_\infty B_\infty (n+1)^{\log_k B_\infty}.
  $$

(For $n = 0$, the same bounds hold trivially upon adjusting the constant $C_v$ to exceed $|c(0)|_v$.) At every place $v \in \{\infty\} \cup \{\text{primes}\}$, $\limsup_{n \to \infty} |c(n)|_v^{1/n} \le 1$, so $R_v \ge 1$. $\square$

We also record the elementary closure properties of $k$-automaticity needed for Theorem 4.

**Lemma 4.4 (Arithmetic Progressions and Pointwise Maps of $k$-Automatic Sequences).** Let $k \ge 2$.

- (i) If $\omega : \mathbb{N} \to S$ is $k$-automatic and $L \ge 1$, $0 \le r < L$, then $u_r(n) := \omega(Ln + r)$ is $k$-automatic with $|\mathcal{K}_k(u_r)| \le L |\mathcal{K}_k(\omega)|$.
- (ii) If $x_1, \dots, x_t$ are $k$-automatic sequences and $\Psi$ is any function on the product of their codomains, then $n \mapsto \Psi(x_1(n), \dots, x_t(n))$ is $k$-automatic with $k$-kernel size at most $\prod_{j=1}^t |\mathcal{K}_k(x_j)|$.

*Proof.* (i) For any $i \ge 0$ and $0 \le t < k^i$, we have $0 \le Lt + r \le L(k^i - 1) + L - 1 = L k^i - 1$, so Euclidean division gives $Lt + r = k^i s + v$ with $0 \le v < k^i$ and $0 \le s < L$. Thus

$$
u_r(k^i n + t) = \omega\bigl(k^i(Ln + s) + v\bigr) = g_{i, v}(Ln + s),
$$

where $g_{i, v}(m) := \omega(k^i m + v) \in \mathcal{K}_k(\omega)$. Hence every element of $\mathcal{K}_k(u_r)$ has the form $n \mapsto g(Ln + s)$ with $g \in \mathcal{K}_k(\omega)$ and $0 \le s < L$, giving $|\mathcal{K}_k(u_r)| \le L |\mathcal{K}_k(\omega)| < \infty$.

(ii) The $(i, r)$-th $k$-kernel element of $n \mapsto \Psi(x_1(n), \dots, x_t(n))$ is completely determined by the $t$-tuple $(n \mapsto x_1(k^i n + r), \dots, n \mapsto x_t(k^i n + r)) \in \prod_{j=1}^t \mathcal{K}_k(x_j)$. $\square$

---

## 5. Proofs of Theorem 3, Corollaries 3.1–3.3, and Theorem 4

*Proof of Theorem 3.* Set $\alpha := p/q \in \mathbb{Q}^\times$ and $G(z) := \sum_{n=0}^\infty d_n z^n \in \mathbb{Q}[[z]]$. Since $v_\ell(p) > v_\ell(q)$ and $0 < p < q$, we have

$$
0 < |\alpha|_\ell = \ell^{-(v_\ell(p) - v_\ell(q))} < 1 \qquad \text{and} \qquad 0 < |\alpha|_\infty = \frac{p}{q} < 1.
$$

By Lemma 4.3, $G(z)$ is a scalar $k$-Mahler series over $\mathbb{Q}$ converging on both $D_\ell(0, 1)$ and $D_\infty(0, 1)$ ($R_\ell \ge 1$ and $R_\infty \ge 1$).

For every integer $N \ge 1$, the exact algebraic telescoping identity

$$
\begin{aligned}
\sum_{n=0}^{N-1} d_n \alpha^n &= \sum_{n=0}^{N-1} \bigl(p m_{n+1} - q m_n\bigr) \left(\frac{p}{q}\right)^n \\
&= q \sum_{n=0}^{N-1} \left(m_{n+1}\alpha^{n+1} - m_n \alpha^n\right) = q\bigl(m_N \alpha^N - m_0\bigr)
\end{aligned} \tag{5.1}
$$

holds simultaneously in $\mathbb{Q}_\ell$ and in $\mathbb{R}$.

- At $v = \ell$: because $m_N \in \mathbb{Z}_{(\ell)}$, we have $|m_N \alpha^N|_\ell \le |\alpha|_\ell^N \to 0$ as $N \to \infty$, so (5.1) yields $G_\ell(\alpha) = -q m_0 \in \mathbb{Q}$ in $\mathbb{Q}_\ell$.
- At $v = \infty$: convergence of $\sum_{n=0}^\infty d_n \alpha^n$ in $\mathbb{R}$ forces the existence of $K := \lim_{N \to \infty} m_N \alpha^N \in \mathbb{R}$, with $G_\infty(\alpha) = q(K - m_0)$ in $\mathbb{R}$.

Applying Theorem 2 (with prime $\ell$ and $c = -q m_0 \in \mathbb{Q}$) gives $G_\infty(\alpha) = -q m_0$ in $\mathbb{R}$. Therefore $q(K - m_0) = -q m_0$, whence $K = 0$. $\square$

*Proof of Corollary 3.1.* By assumption, $K = \lim_{n \to \infty} m_n (p/q)^n = x \neq 0$, so Theorem 3 immediately implies that $(d_n)_{n \ge 0}$ is not $k$-regular for any $k \ge 2$.

- (i) For a $Z_{q/p}$-number $x > 0$, writing $\theta_n := \{x(q/p)^n\} \in [0, 1/p)$ and $m_n = \lfloor x(q/p)^n \rfloor = x(q/p)^n - \theta_n$ gives $m_n = x(q/p)^n + O(1) = x(q/p)^n + o((q/p)^n)$ and

  $$
  d_n = p m_{n+1} - q m_n = q \theta_n - p \theta_{n+1} \in (-1, q/p) \cap \mathbb{Z} = \{0, 1, \dots, \lfloor (q-1)/p \rfloor\}.
  $$

  When $q/p = 3/2$, $d_n \in \{0, 1\}$ and $d_n = 2 m_{n+1} - 3 m_n \equiv m_n \pmod{2}$, so $d_n = m_n \bmod 2$. Note that even when $0 < x < 1$ (so $m_0 = 0$), we directly have $G_\ell(p/q) = 0 \neq qx = G_\infty(p/q)$ without any shifting.
- (ii) For $(p, q) = (2, 3)$, $x = 1$, and $\theta = 1/2$, we have $m_0 = 1$, $m_n = (3/2)^n + \delta_n$ with $\delta_n \in (-1/2, 1/2]$, so $d_n = 2 m_{n+1} - 3 m_n = 2 \delta_{n+1} - 3 \delta_n \in (-5/2, 5/2) \cap \mathbb{Z} = \{-2, -1, 0, 1, 2\}$, $G_2(2/3) = -3$, and $G_\infty(2/3) = 3(1 - 1) = 0$. $\square$

*Proof of Corollary 3.2.* Note first that $2 \le p < q$ and $p \nmid q$ is equivalent to $p, q \in \mathbb{Z}_{>0}$ with $p < q$ and $p \nmid q$ (since $p = 1$ always divides $q$). By definition of ceiling, $q m_n / p \le m_{n+1} < q m_n / p + 1$, so $d_n = p m_{n+1} - q m_n \in \{0, \dots, p-1\}$ for all $n \ge 0$. An integer $m_0$ is a fixed point ($m_1 = m_0$) if and only if $q m_0 \le p m_0 < q m_0 + p$, i.e., $-(p-1) \le (q-p)m_0 \le 0$, equivalently $-\frac{p-1}{q-p} \le m_0 \le 0$.

- (i) If $-\frac{p-1}{q-p} \le m_0 \le 0$, induction gives $m_n = m_0$ and $d_n = -(q-p)m_0$ for all $n \ge 0$, so $K = \lim_{n \to \infty} m_0 (p/q)^n = 0$.
- (ii) Since $0 \le d_n \le p - 1$ for all $n \ge 0$, the exact telescoping identity (5.1) yields

  $$
  K = m_0 + \frac{1}{q} \sum_{n=0}^\infty d_n \left(\frac{p}{q}\right)^n \in \left[m_0,\; m_0 + \frac{p-1}{q-p}\right].
  $$

  If $m_0 \ge 1$, then $K \ge m_0 \ge 1 > 0$; if $m_0 < -\frac{p-1}{q-p}$, then $K \le m_0 + \frac{p-1}{q-p} < 0$. In every non-fixed-point case $K \neq 0$, so Theorem 3 implies that $(d_n)_{n \ge 0}$ is not $k$-regular for any $k \ge 2$. $\square$

*Proof of Corollary 3.3.* By definition of floor, $q m_n / p - 1 < m_{n+1} \le q m_n / p$, so $d_n = p m_{n+1} - q m_n \in \{-(p-1), \dots, 0\}$ for all $n \ge 0$. An integer $m_0$ is a fixed point ($m_1 = m_0$) if and only if $0 \le (q-p)m_0 \le p - 1$, equivalently $0 \le m_0 \le \frac{p-1}{q-p}$.

- (i) If $0 \le m_0 \le \frac{p-1}{q-p}$, then $m_n \equiv m_0$, $d_n \equiv -(q-p)m_0$, and $K = 0$.
- (ii) Since $-(p-1) \le d_n \le 0$ for all $n \ge 0$, telescoping (5.1) gives

  $$
  K = m_0 + \frac{1}{q} \sum_{n=0}^\infty d_n \left(\frac{p}{q}\right)^n \in \left[m_0 - \frac{p-1}{q-p},\; m_0\right].
  $$

  If $m_0 > \frac{p-1}{q-p}$, then $K \ge m_0 - \frac{p-1}{q-p} > 0$; if $m_0 \le -1$, then $K \le m_0 \le -1 < 0$. Hence $K \neq 0$ for every non-fixed-point $m_0 \in \mathbb{Z}$, and Theorem 3 implies that $(d_n)_{n \ge 0}$ is not $k$-regular for any $k \ge 2$. (Alternatively, Corollary 3.3 also follows from Corollary 3.2 via the exact involution $m_n^{\mathrm{floor}}(-m_0) = -m_n^{\mathrm{ceil}}(m_0)$.) $\square$

*Proof of Theorem 4.* Since $q \ge 3$ and $b \in \mathbb{Z}$ are both odd, $T_{q,b}(m) \in \mathbb{Z}$ for all $m \in \mathbb{Z}$, and for every $j \ge 0$ the transition (1.1) reads

$$
2 m_{j+1} = q^{\omega_j} m_j + b \omega_j.
$$

Using $S(j+1) = S(j) + \omega_j$, multiplying by $2^j / q^{S(j+1)}$ yields the step telescoping identity

$$
\frac{2^{j+1}}{q^{S(j+1)}} m_{j+1} - \frac{2^j}{q^{S(j)}} m_j = b \omega_j \frac{2^j}{q^{S(j+1)}}.
$$

Set $e(n) := S(Ln) - a n \in [-E, E] \cap \mathbb{Z}$ and $\alpha := 2^L / q^a \in \mathbb{Q}^\times$. Summing over $j = 0, \dots, LM - 1$ and grouping into $M$ blocks of length $L$ ($j = Ln + r$, where $S(Ln + r + 1) = a n + e(n) + \sum_{u=0}^r \omega_{Ln+u}$) gives the exact block telescoping identity for all $M \ge 0$:

$$
\begin{aligned}
\alpha^M q^{-e(M)} m_{LM} - m_0 &= \sum_{n=0}^{M-1} c_n \alpha^n, \\
c_n &:= b \sum_{r=0}^{L-1} \omega_{Ln+r} \frac{2^r}{q^{e(n) + \sum_{u=0}^r \omega_{Ln+u}}} \in \mathbb{Z}\!\left[\frac{1}{q}\right] \subset \mathbb{Z}_{(2)}.
\end{aligned} \tag{5.2}
$$

*Step 1: $k$-automaticity of $(c_n)_{n \ge 0}$.* By Lemma 4.4(i), each arithmetic-progression subsequence $u_r(n) := \omega_{Ln+r}$ ($0 \le r < L$) is $k$-automatic. By Lemma 4.4(ii), the block excess $B(m) := \sum_{r=0}^{L-1} \omega_{Lm+r} - a$ is $k$-automatic. Since $e(n) = \sum_{m=0}^{n-1} B(m)$ satisfies $|e(n)| \le E$ for all $n \ge 0$, Lemma 4.1 implies that $e : \mathbb{N} \to \mathbb{Z}$ is $k$-automatic. Applying Lemma 4.4(ii) once more shows that $c_n$, being an explicit function of the $(L+1)$-tuple $(e(n), u_0(n), \dots, u_{L-1}(n))$, is a finite-valued $\mathbb{Q}$-valued $k$-automatic (hence $k$-regular) sequence.

*Step 2: Dual-place evaluation.* Put $G(z) := \sum_{n=0}^\infty c_n z^n \in \mathbb{Q}[[z]]$. By Lemma 4.3, $G(z)$ is a scalar $k$-Mahler function over $\mathbb{Q}$ converging on both $D_2(0, 1)$ and $D_\infty(0, 1)$ ($R_2 \ge 1$, $R_\infty \ge 1$). Since $q$ is odd and $2^L < q^a$, we have

$$
0 < |\alpha|_2 = 2^{-L} < 1 \qquad \text{and} \qquad 0 < |\alpha|_\infty = \frac{2^L}{q^a} < 1.
$$

- At $v = 2$: because $q$ is a $2$-adic unit and $m_{LM} \in \mathbb{Z}$, we have $|\alpha^M q^{-e(M)} m_{LM}|_2 \le 2^{-LM} \to 0$ as $M \to \infty$, so (5.2) gives $G_2(\alpha) = -m_0 \in \mathbb{Q}$ in $\mathbb{Q}_2$.
- At $v = \infty$: convergence of $\sum_{n=0}^\infty c_n \alpha^n$ in $\mathbb{R}$ ensures that $K_\omega := \lim_{M \to \infty} \alpha^M q^{-e(M)} m_{LM} = m_0 + G_\infty(\alpha) \in \mathbb{R}$ exists.

By Theorem 2 (with $p = 2$ and $c = -m_0$), $G_\infty(\alpha) = G_2(\alpha) = -m_0$ in $\mathbb{R}$, forcing

$$
K_\omega = m_0 + G_\infty(\alpha) = 0. \tag{5.3}
$$

*Step 3: Proof of (a) and (b).* For part (a), combining (5.2) and (5.3) gives $\alpha^M q^{-e(M)} m_{LM} = -\sum_{n=M}^\infty c_n \alpha^n$ for every $M \ge 0$. Since $|e(n)| \le E$, we have $C_{\max} := \max_{n \ge 0} |c_n|_\infty \le |b| 2^L q^E$, and the factors $\alpha^M$ cancel identically:

$$
|m_{LM}| \le q^{e(M)} \sum_{n=M}^\infty |c_n|_\infty \alpha^{n-M} \le \frac{C_{\max}\, q^E}{1 - \alpha} \qquad \forall M \ge 0.
$$

Thus $(m_{LM})_{M \ge 0}$ takes only finitely many integer values; by the pigeonhole principle $m_{LM_1} = m_{LM_2}$ for some $0 \le M_1 < M_2$. Determinism of $T_{q,b}$ forces the full orbit $(m_n)_{n \ge 0}$ to be eventually periodic and uniformly bounded.

For part (b), suppose $m_0 b > 0$. If $m_0 > 0$ and $b > 0$, then $c_n \ge 0$ for all $n \ge 0$, so $G_\infty(\alpha) \ge 0$ and $K_\omega = m_0 + G_\infty(\alpha) \ge m_0 \ge 1 > 0$, contradicting (5.3). Symmetrically, if $m_0 < 0$ and $b < 0$, then $c_n \le 0$ for all $n \ge 0$, so $K_\omega = m_0 + G_\infty(\alpha) \le m_0 \le -1 < 0$ (equivalently, applying the symmetry $(m_n, b) \mapsto (-m_n, -b)$ reduces to the positive case), again contradicting (5.3). Hence no such orbit exists. (Equivalently, part (b) follows directly from part (a)'s uniform boundedness, since $m_0 b > 0$ preserves sign and (5.2) yields $|m_{LM}| \ge |m_0| q^{-E} (q^a / 2^L)^M \to \infty$ by elementary exponential growth along supercritical blocks.) $\square$

---

## 6. Non-Tautological Numerical Litmus Controls

To test every hypothesis, conclusion, and sharp boundary of Theorems 2, 3, and 4 against independent computations, we implemented five non-tautological numerical controls in `scripts/verify_mahler_rigidity.py`. All rational identities are verified using exact arbitrary-precision rational arithmetic (`fractions.Fraction`), all $2$-adic evaluations are computed exactly modulo $2^{100}$ in $\mathbb{Z}_{(2)}$, and all real sums are evaluated to $60$ decimal digits (`decimal.Decimal`). The exact verbatim results produced by running `scripts/verify_mahler_rigidity.py` are summarized in Table 1 and detailed below.

**Table 1.** Summary of the five non-tautological numerical litmus controls from `scripts/verify_mahler_rigidity.py`. Controls 1, 2, 4, and 5b use the unnormalized forcing $d_n = p m_{n+1} - q m_n$ of (5.1) (so $G_2 = -q m_0$), whereas Controls 3 and 5a use the normalized Collatz block coefficients $c_n$ of (5.2) (dividing by $q^{S(j+1)}$, so $G_2 = -m_0$).

| Control | $\alpha$ | $G_2(\alpha) \bmod 2^{100}$ | Real sum $G_\infty(\alpha)$ | Gap / Outcome |
| :--- | :---: | :---: | :---: | :---: |
| 1. Ceiling $(2,3)$, $m_0=1$ ($g_{3/2}$) | $2/3$ | $-3$ | $1.866811508654301948$ | $4.866811508654301948$ ($= 3\omega_{3/2}$) |
| 2a. Floor $(2,3)$, $m_0=1$ (fixed) | $2/3$ | $-3$ | $-3.000000000000000$ | $0.000000000000000$ ($K = 0$) |
| 2a. Floor $(2,3)$, $m_0=2$ | $2/3$ | $-6$ | $-1.133188491345698$ | $4.866811508654302$ ($K = \omega_{3/2}$) |
| 2a. Floor $(2,3)$, $m_0=5$ | $2/3$ | $-15$ | $-2.322245986877725$ | $12.677754013122275$ ($K > 0$) |
| 2b. Steering $(3/2)^n$, $m_0=1$ | $2/3$ | $-3$ | $-3.402\times 10^{-36}$ | $3.000000000000000$ ($G_\infty = 0$) |
| 2c. Ceiling $(4,6)$, $m_0=1$ | $2/3$ | $-6$ | $3.733623017308604$ | $9.733623017308604$ ($K = \omega_{3/2}$) |
| 3. $3n-1$ cycle $5\to 7\to 10\to 5$ ($c_n$, (5.2)) | $8/9$ | $-5$ | $-5.000000000000000000$ | $1.017\times 10^{-30}$ ($K_\omega = 0$) |
| 4. Thue–Morse $m_n = 3+t_n$ | $2/3$ | $-9$ | $-9.000000000000000000$ | $7.260\times 10^{-35}$ ($K = 0$) |
| 5a. Subcritical $1\to 2\to 1$ | $4/3$ | $-1$ | $S_{60} = 3.1356\times 10^{7}$ | Real diverges as $(4/3)^M$ |
| 5b. $p\mid q=(2,4)$, $d_n=2t_n$ | $1/2$ | diverges | $1.649816134560430$ | $K = 1.412454033640108$, finite div. |

**Control 1.** *Positive target: ceiling map $m_{n+1} = \lceil 3 m_n / 2 \rceil$, $m_0 = 1$ ($g_{3/2}$).*
The first $20$ digits of $g_{3/2}$ are `10110001101001101010`. Exact rational telescoping (5.1) holds with maximum error $0$ for $N = 1, \dots, 200$. At $N = 200$, the $2$-adic partial sum satisfies $S_{200} \equiv -3 \pmod{2^{100}}$, while the real sum is $S_{200} = 1.866811508654301948$ (giving $\omega_{3/2} = 1.622270502884767316$) and the dual-place gap is $4.866811508654301948 = 3\omega_{3/2}$. Counting distinct $k$-kernel prefixes of length $48$ confirms maximal growth without saturation: for $k = 2$, the cumulative distinct count reaches $511, 1023, 2047$ at $i = 8, 9, 10$; for $k = 3$, it reaches $121, 364, 1093$ at $i = 4, 5, 6$; and for $k = 5$, it reaches $156, 781$ at $i = 3, 4$.

**Control 2.** *Positive targets: floor map $m_{n+1} = \lfloor 3 m_n / 2 \rfloor$, nearest-integer steering word, and non-coprime $(4,6)$ ceiling.*

- *Floor map $(2,3)$:* At the fixed-point threshold $m_0 = 1$, $G_2(2/3) = -3$, $G_\infty(2/3) = -3.000000000000000$, $K = 0.000000000000000$, and gap $= 0.000000000000000$. At $m_0 = 2$ (where $m_n^{\mathrm{floor}}(2) = m_n^{\mathrm{ceil}}(1) + 1$), both values are strictly negative yet distinct: $G_2(2/3) = -6$, $G_\infty(2/3) = -1.133188491345698$, $K = 1.622270502884767$, and gap $= 4.866811508654302$. At the genuinely distinct orbit $m_0 = 5$, $G_2(2/3) = -15$, $G_\infty(2/3) = -2.322245986877725$, $K = 4.225918004374092$, and gap $= 12.677754013122275$.
- *Nearest-integer steering word $(3/2)^n$ ($m_0 = 1$):* Digits lie in $\{-2, -1, 0, 1, 2\}$, with $G_2(2/3) = -3$, $G_\infty(2/3) = -3.402\times 10^{-36}$ (exact $0$), and gap $= 3.000000000000000$.
- *Non-coprime $(p,q) = (4,6)$ ceiling ($m_0 = 1$, $\gcd(4,6) = 2$, $4 \nmid 6$):* Digits lie in $\{0, 2\}$, with $G_2(2/3) = -6$, $G_\infty(2/3) = 3.733623017308604$, and $K = 1.622270502884767$, verifying Corollary 3.2 outside the coprime regime.

**Control 3.** *Negative control: $3n-1$ supercritical positive cycle $5 \to 7 \to 10 \to 5$.*
Here $L = 3$, $a = 2$, $\alpha = 8/9$, $e(n) \equiv 0$, and under the normalized block-telescoping convention (5.2) (which divides by $q^{S(j+1)}$, so $G_2(\alpha) = -m_0$ rather than $-q^a m_0$), simulating $600$ blocks ($1{,}800$ orbit steps) yields $c_n \equiv c_0 = -5/9$. The $2$-adic sum satisfies $G_2(8/9) \equiv -5 \pmod{2^{100}}$, the real sum over all $600$ simulated blocks is $S_{600} = -5.000000000000000000$, and the dual-place gap is $1.017\times 10^{-30}$ ($K_\omega = 0$), confirming Theorem 4(a).

**Control 4.** *Negative control: aperiodic transcendental $2$-automatic bounded orbit via Thue–Morse.*
Let $t_n = s_2(n) \bmod 2$ be the Thue–Morse sequence, $T(z) = \sum_{n=0}^\infty t_n z^n$, $m_n := 3 + t_n \in \{3, 4\}$ ($m_0 = 3$), and $d_n := 2 m_{n+1} - 3 m_n = -3 + 2 t_{n+1} - 3 t_n \in \{-6, -4, -3, -1\}$. Its generating series $G(z) = -\frac{3}{1-z} + \frac{2-3z}{z} T(z)$ is transcendental over $\mathbb{Q}(z)$ and satisfies both the inhomogeneous order-$1$ equation $A(z)G(z) + B(z)G(z^2) = R(z)$ with

$$
A(z) = (2 - 3z^2)(1 - z^2), \qquad B(z) = -z(1 - z)(2 - 3z)(1 - z^2), \qquad R(z) = -2 - 6z - 12z^2 + 27z^3,
$$

and the homogeneous order-$2$ $2$-Mahler equation $P_0(z) G(z) + P_1(z) G(z^2) + P_2(z) G(z^4) = 0$ with $P_0(z) = R(z^2) A(z)$, $P_1(z) = R(z^2) B(z) - R(z) A(z^2)$, and $P_2(z) = -R(z) B(z^2)$. For $\alpha = 2/3$, both equations verify identically with coefficient error $0$ through $\deg < 200$. Moreover, $P_0(2/3) = -140/81$, $P_2(2/3) = -26000/59049$, and $P_0(\alpha^{2^r}) \neq 0$, $P_2(\alpha^{2^r}) \neq 0$ for all $r = 0, \dots, 5$ (and indeed for all $r \ge 0$, since $x = \alpha^{2^r} \in (0, 2/3]$ gives $R(2/3) = -10/3 \neq 0$ and $R(x) \le -2 < 0$ for $x \le 4/9$). Both places converge to the exact same rational value: $G_2(2/3) \equiv -9 \pmod{2^{100}}$, real $S_{200} = -9.000000000000000000$, dual-place gap $= 7.260\times 10^{-35}$ ($K = 0$), and the $2$-kernel saturates at size $6$ for $i = 3, \dots, 8$.

**Control 5.** *Negative controls: sharp breakdown of dual-place contraction hypotheses.*

- *Control 5a (failure of $|\alpha|_\infty < 1$):* For the subcritical $3n+1$ cycle $1 \to 2 \to 1$ ($L = 2, a = 1, \alpha = 4/3, c_n = 1/3$), the $2$-adic sum satisfies $G_2(4/3) \equiv -1 \pmod{2^{100}}$, whereas the real partial sum $S_{60} = 3.1356\times 10^7$ diverges as $(4/3)^M$.
- *Control 5b (failure of $p \nmid q$):* For $(p, q) = (2, 4)$ and $m_{n+1} = 2 m_n + t_n$ ($m_0 = 1$, $2$-automatic digits $d_n = 2 t_n$, $\alpha = 1/2$), the real series converges to $G_\infty(1/2) = 1.649816134560430$ with strictly positive limit $K = 1.412454033640108 > 0$, while $v_2(d_n \alpha^n) = 1 - n \to -\infty$ whenever $t_n = 1$ (and $|\alpha|_\ell = 1$ for all odd primes $\ell$), so the series diverges at every finite place.

---

## 7. Lean 4 Formalization and Honest Verification Boundary

Alongside this manuscript, we formalized the entire proof chain end-to-end in Lean 4.36.0 with Mathlib across $12$ modules under `DualPlaceMahler/` plus the root audit module `DualPlaceMahler.lean` ($13$ Lean files total), exporting $98$ distinct machine-checked theorems audited via `#print axioms` with *zero* `sorry` declarations and *zero* custom axioms (every theorem depends solely on standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`):

- `DualPlaceMahler/AutomataAndKernel.lean` ($8$ audited theorems): machine-checked proof of Lemma 4.1 via the choice-free Myhill–Nerode $k$-kernel construction (`bounded_partial_sum_kAutomatic`), closure of $k$-automaticity under arithmetic progressions and pointwise maps (`arith_prog_kAutomatic`, `comp_kAutomatic`, `pi_kAutomatic`, `tuple_kAutomatic`, `prod_kAutomatic`; Lemma 4.4), and $k$-automaticity of the block discrepancy $e(n)$ and block coefficients $c_n$ in Theorem 4 (`blockDiscrepancy_kAutomatic`, `collatz_block_coeff_kAutomatic`).
- `DualPlaceMahler/RegularToMahler.lean` ($14$ audited theorems): machine-checked proof of Lemma 4.3(i)–(ii) (`isKAutomatic_implies_isKRegular`, `kRegular_exists_scalar_mahler`, `kRegular_archimedean_poly_growth`, `kRegular_ultrametric_poly_growth`), together with the algebraic core of Theorem 2 (Steps A, B, and D: `minimal_mahler_p0_ne_zero`, `exists_minimal_mahler_rel`, `companion_matrix_det`, `chainRulePoly_diag`, `formal_deriv_substPow`, `blockLowerTriangular_det`, `derivative_mahler_det`, and the explicit construction `derivativeMahlerMatrix` over $\mathrm{RatFunc}\,\mathbb{Q}$ with proved lower-triangularity, diagonal blocks, and determinant formula `derivative_mahler_matrix_det_ratFunc`).
- `DualPlaceMahler/LiftingCore.lean` ($14$ audited theorems): Corollary 1.1 (`subfield_descent_linear_form`), Lemma 2.1 (`coeff_field_index_bound`, `mahler_coeff_mem_subfield`), Lemma 2.3 (`eventual_linearity_subspace_chain`, `eventual_linearity_of_poly_embed`), Lemma 2.4 (`multideg_doubling_bound`, `multideg_doubling_iter`), Lemma 2.5 (`column_wise_degree_bound`), the ultrametric branch majorant of Lemma 2.7 (`ultrametric_branch_majorant`), and the Step (UB) Gauss-norm bounds (`gauss_norm_nonneg`, `gauss_norm_cauchy`, `gauss_norm_add_le`, `gauss_norm_mul_le`, `gauss_norm_xi_plus_u_pow`).
- `DualPlaceMahler/Applications.lean` ($19$ audited theorems): open-disk convergence, prime-witness, and telescoping bridges together with derivations of Theorem 3, Corollaries 3.1–3.3, and Theorem 4(a)–(b) parameterized cleanly by the explicit `Prop` interface `DualPlaceSpecializationConsistency`.
- `DualPlaceMahler/PadicDiskEval.lean` ($4$ audited theorems) and `DualPlaceMahler/Theorem2Reduction.lean` ($4$ audited theorems): open-disk $p$-adic and real evaluation (`ConvergesOnPadicDisk`, `evalPadic`, `ConvergesOnRealDisk`, `evalReal`), termwise derivative convergence (`deriv_convergesOnPadicDisk`, `deriv_convergesOnRealDisk`), formal Leibniz factor evaluation, cleared polynomial companion and augmented derivative Mahler systems (`clearedCompanionMatrix_det`, `exists_regular_shift`, `cleared_augmented_deriv_mahler_system`), and the complete singular-point reduction `theorem2_from_theorem1` from Theorem 1 to Theorem 2.
- `DualPlaceMahler/PadicLiouville.lean` ($5$ audited theorems): elementary single-number-field denominator/house bounds (`DenomHouse`) combined with `Algebra.norm` to prove the full $p$-adic Liouville inequality (`padic_liouville_denomHouse`, `padic_liouville_log`) and complete Step (LB) of Theorem 1 (`iterated_matrix_denomHouse`, `eval_mvPoly_matrix_denomHouse`, `eval_mvPoly_matrix_liouville_bound`).
- `DualPlaceMahler/PadicTateAlgebra.lean` ($5$ audited theorems) and `DualPlaceMahler/PadicBranch.lean` ($4$ audited theorems): the Tate algebra `InTateAlgebra`, Neumann inversion (`tate_neumann_inv`, `tate_inv_xi_plus_u_pow`), coefficient-wise shifted power substitution and contraction (`substShiftPow_inTateAlgebra`, `substShiftPow_gaussNorm_le`), the $p$-adic Identity Theorem of Lemma 2.11 (`padic_identity_theorem`), and a completely axiom-free proof of Lemma 2.7 (`padic_branch_solves_poly`, `padic_branch_norm_bound`, `padic_branch_inTateAlgebra`, `padic_branch_embed_injective`).
- `DualPlaceMahler/RelationMatrixAndDisjointness.lean` ($7$ audited theorems): Lemmas 2.2 and 2.6 via Hilbert's Nullstellensatz over $\overline{\overline{\mathbb{Q}}(z)}$ (`polyRelationIdeal_radical`, `ratRelationIdeal_radical`, `exists_relation_matrix_and_primitive`), Lemma 2.8 (`relationIdeal_base_change_dim`), an explicit Gauss-lemma free basis over $K[z]$ (`integral_poly_ring_free_basis`), and Lemma 2.12 (`mahler_field_relAlgClosed`, `linear_indep_of_relAlgClosed_simple_ext`) parameterized by the single plain `Prop` hypothesis `NishiokaAlgebraicMahler`.
- `DualPlaceMahler/KeyLemma29.lean` ($4$ audited theorems): complete, zero-external-hypothesis machine-checked proof of Key Lemma 2.9 (`exists_coeff_number_field`, `exists_single_disk_theta_bound`, `exists_auxiliary_function`, `key_lemma_F_Theta_eq_zero`), assembling Steps (AF), (UB), (NV), and (LB) into $F(\boldsymbol{\Theta}_{n_0}(u), \xi + u) = 0$.
- `DualPlaceMahler/Theorem1Lifting.lean` ($10$ audited theorems): formal substitution $u(v) = (\alpha+v)^{k^{n_0}} - \xi$, adjugate clearing of $A_{n_0}(\alpha+v)^{-1}$, free-module descent, $p$-adic identity embedding, linear disjointness, and the unified end-to-end exports of Theorem 1 (`theorem1_padic_mahler_lifting`), Theorem 2 (`theorem2_dual_place_consistency`), Theorem 3 (`theorem3_supercritical_affine_rigidity`, `theorem3_supercritical_affine_rigidity_int`), Corollaries 3.1–3.3 (`corollary3_1_rounding_word_not_kRegular`, `corollary3_2_ceiling_map_not_kRegular`, `corollary3_2_mahler_3_2_minimal_word_not_kRegular`, `corollary3_3_floor_map_not_kRegular`), and Theorem 4(a)–(b) (`theorem4_generalized_collatz_rigidity_a`, `theorem4_generalized_collatz_rigidity_b`).

**Honest Verification Boundary.** In keeping with strict formal-verification transparency, we record the exact scope of the Lean 4.36.0 formalization:

- *Sole unformalized classical input:* The *only* unformalized classical theorem in the repository is Nishioka's theorem on algebraic $k$-Mahler formal power series [Nis96, Theorem 5.1.7]: every algebraic formal power series $g \in \overline{\mathbb{Q}}[[z]]$ satisfying a nontrivial linear $k$-Mahler equation over $\overline{\mathbb{Q}}[z]$ ($k \ge 2$) belongs to $\overline{\mathbb{Q}}(z)$. This single classical input is encoded cleanly as the plain `Prop` hypothesis `NishiokaAlgebraicMahler` in `RelationMatrixAndDisjointness.lean` (never declared as a global `axiom`), and every end-to-end theorem in `Theorem1Lifting.lean` takes `hNishioka : NishiokaAlgebraicMahler` explicitly.
- *Faithful ambient fields for Theorem 1:* The theorem `theorem1_padic_mahler_lifting` is formalized faithfully over `AlgebraicClosure ℚ` and `ℂ_[p]` (not over a restricted subfield), modulo the explicit `Prop` hypothesis `NishiokaAlgebraicMahler`.
- *Ceiling and floor dichotomies (Corollaries 3.2 and 3.3):* In `Applications.lean` and `Theorem1Lifting.lean`, `ceilingOrbit_fixed_iff` and `floorOrbit_fixed_iff` formalize the exact fixed-point characterizations of part (i), while `ceiling_map_not_kRegular` and `floor_map_not_kRegular` (and their end-to-end wrappers) formalize the non-$k$-regularity conclusion of part (ii) (proving $K \neq 0$ internally inside the same proof rather than exporting it as a separate lemma).
- *Tier 2 (paper-only) result:* The multi-function linear-relations generalization Corollary 2.1 is classified as Tier 2 (paper-only, proved in Section 3 by direct block-diagonal multi-series assembly from Theorem 2) and is not separately exported in Lean.

Every other step of Theorems 1, 2, 3, and 4 and Corollaries 1.1 and 3.1–3.3—including the $p$-adic analytic branch (Lemma 2.7), Hilbert's Nullstellensatz relation matrix (Lemma 2.6), Steps (AF), (UB), (NV), and (LB) of Key Lemma 2.9, the $p$-adic Identity Theorem (Lemma 2.11), and singular-point derivative augmentation (Theorem 2)—is verified end-to-end by the Lean 4.36.0 kernel with zero `sorry` and zero custom axioms.

---

## Acknowledgments

The mathematical proofs, numerical verification suite (`scripts/verify_mahler_rigidity.py`), Lean 4 formalization, and manuscript were predominantly developed by Gemini 4 Neon under human direction by `FWB1997`. The author also acknowledges the value of independent cold-start adversarial review in catching subtle edge cases in the singular-matrix iteration, parity assumptions, and $p$-adic exposition.

---

## References

1. **[AF17]** B. Adamczewski and C. Faverjon, *Méthode de Mahler : relations linéaires, transcendance et applications aux nombres automatiques*, Proc. Lond. Math. Soc. (3) **115** (2017), no. 1, 55–90. (`arXiv:1508.07158`)
2. **[AF23]** B. Adamczewski and C. Faverjon, *A new proof of Nishioka's theorem in Mahler's method*, C. R. Math. Acad. Sci. Paris **361** (2023), 1011–1028. (`arXiv:2210.14528`)
3. **[AF26]** B. Adamczewski and C. Faverjon, *Mahler's method in several variables and finite automata*, Ann. of Math. (2) **204** (2026), no. 2, 455–533. (`arXiv:2012.08283`)
4. **[AFS08]** S. Akiyama, C. Frougny, and J. Sakarovitch, *Powers of rationals modulo $1$ and rational base number systems*, Israel J. Math. **168** (2008), 53–91.
5. **[AS92]** J.-P. Allouche and J. Shallit, *The ring of $k$-regular sequences*, Theoret. Comput. Sci. **98** (1992), no. 2, 163–197.
6. **[Bec94]** P.-G. Becker, *$k$-regular power series and Mahler-type functional equations*, J. Number Theory **49** (1994), no. 3, 269–286.
7. **[Ber94]** D. J. Bernstein, *A non-iterative $2$-adic statement of the $3N+1$ conjecture*, Proc. Amer. Math. Soc. **121** (1994), no. 2, 405–408.
8. **[BL96]** D. J. Bernstein and J. C. Lagarias, *The $3x+1$ conjugacy map*, Canad. J. Math. **48** (1996), no. 6, 1154–1169.
9. **[Lag85]** J. C. Lagarias, *The $3x+1$ problem and its generalizations*, Amer. Math. Monthly **92** (1985), no. 1, 3–23.
10. **[Mah68]** K. Mahler, *An unsolved problem on the powers of $3/2$*, J. Austral. Math. Soc. **8** (1968), no. 2, 313–321.
11. **[Nis96]** K. Nishioka, *Mahler Functions and Transcendence*, Lecture Notes in Mathematics, vol. 1631, Springer-Verlag, Berlin, 1996.
12. **[Phi15]** P. Philippon, *Groupes de Galois et nombres automatiques*, J. Lond. Math. Soc. (2) **92** (2015), no. 3, 596–614.
13. **[Ste26a]** R. Stephan, *Superlinear complexity of the $(3/2)^n$ steering word*, preprint, July 2026. (`arXiv:2607.11648`)
14. **[Ste26b]** R. Stephan, *Transcendence criteria for the minimal word of the rational base $3/2$*, preprint, September 2026. (`arXiv:2609.19007`)
