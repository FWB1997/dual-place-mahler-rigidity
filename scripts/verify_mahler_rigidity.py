#!/usr/bin/env python3
"""
Non-tautological numerical litmus controls for Dual-Place Mahler-Bernstein Value-Rigidity.

Runs all 5 genuine positive targets and sharp negative controls using exact rational
arithmetic (fractions.Fraction), exact p-adic modular arithmetic modulo 2^100, and
high-precision decimal arithmetic (60 digits). Zero hardcoded or empty-loop outputs.
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import math

getcontext().prec = 60


def mod_pow2_frac(frac: Fraction, bits: int) -> int:
    """Return frac mod 2^bits in Z_(2), raising ValueError if 2 divides denominator."""
    mod = 1 << bits
    num, den = frac.numerator, frac.denominator
    if den % 2 == 0:
        raise ValueError(f"Denominator {den} is not a 2-adic unit")
    return (num * pow(den, -1, mod)) % mod


def signed_mod_pow2(val: int, bits: int) -> int:
    """Map residue mod 2^bits to canonical signed representative in (-2^{bits-1}, 2^{bits-1}]."""
    mod = 1 << bits
    val %= mod
    if val > (mod >> 1):
        val -= mod
    return val


def kernel_prefix_counts(seq, k: int, max_i: int, prefix_len: int = 48):
    """Count distinct truncated k-kernel elements {n -> seq[k^i * n + r] : 0 <= i <= I, 0 <= r < k^i}."""
    seen = set()
    counts = []
    for i in range(max_i + 1):
        step = k ** i
        for r in range(step):
            if step * (prefix_len - 1) + r >= len(seq):
                return counts
            seen.add(tuple(seq[step * n + r] for n in range(prefix_len)))
        counts.append((i, len(seen)))
    return counts


def thue_morse(n: int) -> int:
    return bin(n).count("1") & 1


def poly_mul(p, q):
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_add(p, q, sign=1):
    n = max(len(p), len(q))
    res = [0] * n
    for i, a in enumerate(p):
        res[i] += a
    for i, b in enumerate(q):
        res[i] += sign * b
    return res


def poly_subst_pow(p, power: int):
    res = [0] * ((len(p) - 1) * power + 1)
    for i, a in enumerate(p):
        res[i * power] = a
    return res


def poly_eval_frac(p, x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def series_subst_pow(s, power: int, length: int):
    res = [0] * length
    for i in range(length):
        if i * power >= length:
            break
        res[i * power] = s[i]
    return res


def series_poly_mul(poly, ser, length: int):
    res = [0] * length
    for i, a in enumerate(poly):
        if a == 0:
            continue
        for j in range(length - i):
            res[i + j] += a * ser[j]
    return res


def control_1_ceiling():
    print("=" * 72)
    print("CONTROL 1 (Positive Target): Ceiling Map m_{n+1} = ceil(3 m_n / 2), m_0 = 1 (g_{3/2})")
    N = 200
    bits = 100
    m = [1]
    d = []
    for _ in range(N):
        nxt = (3 * m[-1] + 1) // 2
        d.append(2 * nxt - 3 * m[-1])
        m.append(nxt)

    # Exact telescoping verification
    alpha = Fraction(2, 3)
    s_exact = Fraction(0)
    pow_a = Fraction(1)
    max_tel_err = Fraction(0)
    for n in range(N):
        s_exact += d[n] * pow_a
        pow_a *= alpha
        rhs = 3 * (m[n + 1] * pow_a - m[0])
        err = abs(s_exact - rhs)
        if err > max_tel_err:
            max_tel_err = err

    s_2adic = signed_mod_pow2(mod_pow2_frac(s_exact, bits), bits)
    # High-precision real evaluation
    alpha_d = Decimal(2) / Decimal(3)
    s_real = Decimal(0)
    p_d = Decimal(1)
    for n in range(N):
        s_real += Decimal(d[n]) * p_d
        p_d *= alpha_d
    omega_32 = Decimal(1) + s_real / Decimal(3)

    # k-kernel explosion on longer sequence
    m_long = [1]
    d_long = []
    for _ in range(250000):
        nxt = (3 * m_long[-1] + 1) // 2
        d_long.append(2 * nxt - 3 * m_long[-1])
        m_long.append(nxt)
    k2 = kernel_prefix_counts(d_long, 2, 10, 48)
    k3 = kernel_prefix_counts(d_long, 3, 6, 48)
    k5 = kernel_prefix_counts(d_long, 5, 4, 48)

    print(f"  First 20 digits d_n (g_{{3/2}}): {''.join(map(str, d[:20]))}")
    print(f"  Exact telescoping max error (N=1..{N}): {max_tel_err}")
    print(f"  2-adic partial sum S_{N} mod 2^{bits}: {s_2adic}  (expected -3*m_0 = -3)")
    print(f"  Real partial sum S_{N}: {s_real:.18f}  (omega_{{3/2}} = {omega_32:.18f})")
    print(f"  Dual-place gap G_inf(2/3) - G_2(2/3) = {s_real - Decimal(s_2adic):.18f} (= 3*omega_{{3/2}})")
    print(f"  k-kernel growth (prefix=48): k=2 -> {k2[-3:]}, k=3 -> {k3[-3:]}, k=5 -> {k5[-2:]}")
    assert max_tel_err == 0
    assert s_2adic == -3
    assert abs(s_real - Decimal(s_2adic)) > Decimal("4.8")
    assert k2[-1][1] == sum(2**i for i in range(len(k2)))  # maximal growth (all distinct!)


def control_2_floor_and_steering():
    print("=" * 72)
    print("CONTROL 2 (Positive Targets): Signed-Digit Floor Map & Nearest-Integer (3/2)^n Steering Word")
    N = 200
    bits = 100
    alpha = Fraction(2, 3)
    alpha_d = Decimal(2) / Decimal(3)

    # 2a: Floor map m_{n+1} = floor(3 m_n / 2) for m_0 = 1 (fixed), m_0 = 2, m_0 = 5
    for m0 in [1, 2, 5]:
        m = [m0]
        d = []
        for _ in range(N):
            nxt = (3 * m[-1]) // 2
            d.append(2 * nxt - 3 * m[-1])
            m.append(nxt)
        s_exact = sum(d[n] * (alpha ** n) for n in range(N))
        s_2adic = signed_mod_pow2(mod_pow2_frac(s_exact, bits), bits)
        s_real = sum(Decimal(d[n]) * (alpha_d ** n) for n in range(N))
        K_val = Decimal(m0) + s_real / Decimal(3)
        gap = s_real - Decimal(s_2adic)
        print(
            f"  Floor m_0={m0}: G_2(2/3) mod 2^{bits} = {s_2adic}, "
            f"G_inf(2/3) = {s_real:.15f}, K = {K_val:.15f}, gap = {gap:.15f}"
        )
        assert s_2adic == -3 * m0
        if m0 == 1:
            assert abs(gap) < Decimal("1e-30")
        else:
            # Both G_2 and G_inf are strictly negative yet strictly distinct!
            assert s_2adic < 0 and s_real < 0 and gap > Decimal("3.0")

    # 2b: Nearest-integer (3/2)^n steering word m_n = floor((3/2)^n + 1/2)
    m_st = []
    p3, p2 = 1, 1
    for n in range(N + 1):
        # floor(3^n / 2^n + 1/2) = floor((2*3^n + 2^n) / (2 * 2^n))
        m_st.append((2 * p3 + p2) // (2 * p2))
        p3 *= 3
        p2 *= 2
    d_st = [2 * m_st[n + 1] - 3 * m_st[n] for n in range(N)]
    s_exact = sum(d_st[n] * (alpha ** n) for n in range(N))
    s_2adic = signed_mod_pow2(mod_pow2_frac(s_exact, bits), bits)
    s_real = sum(Decimal(d_st[n]) * (alpha_d ** n) for n in range(N))
    print(
        f"  Steering (3/2)^n (m_0=1): digits range={sorted(set(d_st))}, "
        f"G_2(2/3) mod 2^{bits} = {s_2adic}, G_inf(2/3) = {s_real:.18e}, gap = {s_real - Decimal(s_2adic):.15f}"
    )
    assert s_2adic == -3
    assert abs(s_real) < Decimal("1e-30")

    # 2c: Non-coprime sharp p nmid q ceiling map (p, q) = (4, 6), m_0 = 1 (gcd(4,6)=2 != 1, v_2(4) > v_2(6))
    m_nc = [1]
    d_nc = []
    for _ in range(N):
        nxt = (6 * m_nc[-1] + 3) // 4
        d_nc.append(4 * nxt - 6 * m_nc[-1])
        m_nc.append(nxt)
    s_nc_exact = sum(d_nc[n] * (alpha ** n) for n in range(N))
    s_nc_2adic = signed_mod_pow2(mod_pow2_frac(s_nc_exact, bits), bits)
    s_nc_real = sum(Decimal(d_nc[n]) * (alpha_d ** n) for n in range(N))
    K_nc = Decimal(1) + s_nc_real / Decimal(6)
    print(
        f"  Non-coprime (p,q)=(4,6) ceiling (m_0=1, gcd=2, p nmid q): digits={sorted(set(d_nc))}, "
        f"G_2(2/3) mod 2^{bits} = {s_nc_2adic}, G_inf(2/3) = {s_nc_real:.15f}, K = {K_nc:.15f}"
    )
    assert s_nc_2adic == -6
    assert K_nc > Decimal("1.5")


def control_3_3n_minus_1_cycle():
    print("=" * 72)
    print("CONTROL 3 (Negative Control): 3n-1 Supercritical Positive Cycle 5 -> 7 -> 10 -> 5")
    bits = 100
    M_2adic = 60   # 3*M_2adic = 180 >= 100
    M_real = 600   # Full simulated 600 blocks (1800 orbit steps) for 25+ digit real convergence
    # Simulate actual compressed T_{3,-1} orbit starting from m_0 = 5
    m = [5]
    omega = []
    for _ in range(3 * M_real):
        x = m[-1]
        w = x & 1
        omega.append(w)
        m.append((3 * x - 1) // 2 if w else x // 2)
    assert m[3] == 5 and omega[:6] == [1, 1, 0, 1, 1, 0]

    # Compute normalized block coefficients c_n (Eq. 5.2, dividing by q^{S(j+1)}) from the simulated orbit
    L, a, b, q = 3, 2, -1, 3
    alpha = Fraction(2**L, q**a)  # 8/9
    S = [0]
    for w in omega:
        S.append(S[-1] + w)
    c = []
    for n in range(M_real):
        e_n = S[L * n] - a * n
        assert e_n == 0
        cn = Fraction(0)
        partial_w = 0
        for r in range(L):
            w_nr = omega[L * n + r]
            partial_w += w_nr
            if w_nr:
                cn += Fraction(b * (2**r), q ** (e_n + partial_w))
        c.append(cn)

    s_exact = sum(c[n] * (alpha ** n) for n in range(M_2adic))
    s_2adic = signed_mod_pow2(mod_pow2_frac(s_exact, bits), bits)
    alpha_d = Decimal(8) / Decimal(9)
    # Sum the actual simulated block coefficients c[n] over all M_real = 600 blocks
    s_real = Decimal(0)
    pow_a = Decimal(1)
    for n in range(M_real):
        s_real += (Decimal(c[n].numerator) / Decimal(c[n].denominator)) * pow_a
        pow_a *= alpha_d
    print(f"  Orbit prefix: {m[:10]}, normalized block coeff c_0 = {c[0]} (Eq. 5.2), alpha = {alpha}")
    print(f"  2-adic sum S_{M_2adic} mod 2^{bits}: {s_2adic}  (expected -m_0 = -5 under Eq. 5.2 normalization)")
    print(f"  Real sum S_{M_real}: {s_real:.18f}  (expected -5)")
    print(f"  Dual-place gap: {abs(s_real - Decimal(s_2adic)):.3e}  (K_omega = 0, exact equality!)")
    assert c[0] == Fraction(-5, 9)
    assert s_2adic == -5
    assert abs(s_real - Decimal(-5)) < Decimal("1e-25")


def control_4_thue_morse_bounded():
    print("=" * 72)
    print("CONTROL 4 (Negative Control): Aperiodic Transcendental 2-Automatic Bounded Orbit (Thue-Morse)")
    N = 200
    bits = 100
    m = [3 + thue_morse(n) for n in range(N + 1)]
    d = [2 * m[n + 1] - 3 * m[n] for n in range(N)]

    # Verify explicit inhomogeneous & homogeneous 2-Mahler equations up to z^{N-1}
    A = poly_mul([2, 0, -3], [1, 0, -1])             # (2 - 3z^2)(1 - z^2)
    B = poly_mul([0, -1], poly_mul([1, -1], poly_mul([2, -3], [1, 0, -1])))  # -z(1-z)(2-3z)(1-z^2)
    R = [-2, -6, -12, 27]                            # -2 - 6z - 12z^2 + 27z^3

    G = d[:]
    G2 = series_subst_pow(G, 2, N)
    G4 = series_subst_pow(G, 4, N)
    lhs_inhom = [a + b for a, b in zip(series_poly_mul(A, G, N), series_poly_mul(B, G2, N))]
    inhom_err = sum(abs(lhs_inhom[i] - (R[i] if i < len(R) else 0)) for i in range(N))

    A2 = poly_subst_pow(A, 2)
    B2 = poly_subst_pow(B, 2)
    R2 = poly_subst_pow(R, 2)
    P0 = poly_mul(R2, A)
    P1 = poly_add(poly_mul(R2, B), poly_mul(R, A2), sign=-1)
    P2 = [-x for x in poly_mul(R, B2)]
    lhs_hom = [
        a + b + c
        for a, b, c in zip(
            series_poly_mul(P0, G, N),
            series_poly_mul(P1, G2, N),
            series_poly_mul(P2, G4, N),
        )
    ]
    hom_err = sum(abs(x) for x in lhs_hom)

    # Check non-singularity of BOTH P0 and P2 at alpha^{2^r} for r = 0..5
    alpha = Fraction(2, 3)
    p0_at_alpha = poly_eval_frac(P0, alpha)
    p2_at_alpha = poly_eval_frac(P2, alpha)
    p0_nonzero_all = all(poly_eval_frac(P0, alpha ** (2**r)) != 0 for r in range(6))
    p2_nonzero_all = all(poly_eval_frac(P2, alpha ** (2**r)) != 0 for r in range(6))

    # Dual-place evaluation
    s_exact = sum(d[n] * (alpha ** n) for n in range(N))
    s_2adic = signed_mod_pow2(mod_pow2_frac(s_exact, bits), bits)
    alpha_d = Decimal(2) / Decimal(3)
    s_real = sum(Decimal(d[n]) * (alpha_d ** n) for n in range(N))

    # 2-kernel saturation check (must saturate!)
    d_long = [2 * (3 + thue_morse(n + 1)) - 3 * (3 + thue_morse(n)) for n in range(40000)]
    k2 = kernel_prefix_counts(d_long, 2, 8, 48)

    print(f"  Digits set: {sorted(set(d))}, prefix: {d[:16]}")
    print(f"  Inhomogeneous 2-Mahler coeff error (deg < {N}): {inhom_err}")
    print(f"  Homogeneous order-2 2-Mahler coeff error (deg < {N}): {hom_err}")
    print(f"  P0(2/3) = {p0_at_alpha}, P2(2/3) = {p2_at_alpha}, P0 & P2 != 0 for r=0..5: {p0_nonzero_all and p2_nonzero_all}")
    print(f"  2-adic sum S_{N} mod 2^{bits}: {s_2adic}  (expected -3*m_0 = -9)")
    print(f"  Real sum S_{N}: {s_real:.18f}  (expected -9)")
    print(f"  Dual-place gap: {abs(s_real - Decimal(s_2adic)):.3e}  (exact equality, K = 0!)")
    print(f"  2-kernel saturation (prefix=48): {k2}")
    assert inhom_err == 0 and hom_err == 0
    assert p0_at_alpha == Fraction(-140, 81) and p0_nonzero_all and p2_nonzero_all
    assert s_2adic == -9 and abs(s_real - Decimal(-9)) < Decimal("1e-30")
    assert k2[-1][1] == k2[-2][1]  # saturated!


def control_5_hypothesis_breakdown():
    print("=" * 72)
    print("CONTROL 5 (Negative Controls): Sharp Breakdown of |alpha|_inf < 1 and p nmid q")
    bits = 100
    # 5a: Subcritical Collatz cycle 1 -> 2 -> 1 (L=2, a=1, alpha=4/3 > 1) — simulated dynamically
    M = 60
    L5, a5, b5, q5 = 2, 1, 1, 3
    m5 = [1]
    w5 = []
    for _ in range(L5 * M):
        x = m5[-1]
        bit = x & 1
        w5.append(bit)
        m5.append((q5 * x + b5) // 2 if bit else x // 2)
    assert m5[:4] == [1, 2, 1, 2]
    S5 = [0]
    for bit in w5:
        S5.append(S5[-1] + bit)
    c5 = []
    for n in range(M):
        e_n = S5[L5 * n] - a5 * n
        assert e_n == 0
        cn = Fraction(0)
        partial_w = 0
        for r in range(L5):
            bit = w5[L5 * n + r]
            partial_w += bit
            if bit:
                cn += Fraction(b5 * (2**r), q5 ** (e_n + partial_w))
        c5.append(cn)
    alpha = Fraction(2**L5, q5**a5)  # 4/3
    s_exact = sum(c5[n] * (alpha ** n) for n in range(M))
    s_2adic = signed_mod_pow2(mod_pow2_frac(s_exact, bits), bits)
    s_real = float(s_exact)
    print(
        f"  5a (Subcritical 3n+1 cycle 1->2->1, c_0={c5[0]}, alpha={alpha}): "
        f"G_2 mod 2^{bits} = {s_2adic} (converges to -1), "
        f"real S_{M} = {s_real:.4e} (DIVERGES as (4/3)^M!)"
    )
    assert c5[0] == Fraction(1, 3) and s_2adic == -1 and s_real > 1e7

    # 5b: Non-coprime p | q: (p, q) = (2, 4), m_{n+1} = 2 m_n + t_n (d_n = 2 t_n >= 0, 2-automatic!)
    N = 120
    m = [1]
    d = []
    for n in range(N):
        tn = thue_morse(n)
        nxt = 2 * m[-1] + tn
        d.append(2 * nxt - 4 * m[-1])  # = 2 * tn
        m.append(nxt)
    alpha_5b = Fraction(2, 4)  # 1/2
    s_real_5b = sum(Decimal(d[n]) * (Decimal("0.5") ** n) for n in range(N))
    K_5b = Decimal(m[N]) * (Decimal("0.5") ** N)
    # Check 2-adic valuation of terms d_n * (1/2)^n for nonzero terms
    v2_terms = []
    for n in range(N):
        if d[n] != 0:
            term = d[n] * (alpha_5b ** n)
            # v_2(term) = 1 - n
            v2 = 0
            num, den = term.numerator, term.denominator
            while num % 2 == 0:
                num //= 2
                v2 += 1
            while den % 2 == 0:
                den //= 2
                v2 -= 1
            v2_terms.append((n, v2))
    print(
        f"  5b (p|q = (2,4), 2-automatic Thue-Morse digits d_n = 2*t_n): "
        f"real G_inf(1/2) = {s_real_5b:.15f}, K = {K_5b:.15f} > 0, "
        f"2-adic v_2(term_n) tail = {v2_terms[-4:]} -> -infty (DIVERGES at all primes!)"
    )
    assert K_5b > Decimal("1.4")
    assert v2_terms[-1][1] < -100


if __name__ == "__main__":
    control_1_ceiling()
    control_2_floor_and_steering()
    control_3_3n_minus_1_cycle()
    control_4_thue_morse_bounded()
    control_5_hypothesis_breakdown()
    print("=" * 72)
    print("ALL 5 NON-TAUTOLOGICAL LITMUS CONTROLS PASSED WITH EXACT PRECISION.")
