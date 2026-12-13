#!/usr/bin/env python3
"""Self-contained 65- and 95-digit FLINT/Arb numerical verification suite for
"Unconditional Harmonic Unitary One-Level Density to (-3, 3) and All-n Bilinear
Off-Diagonal Decay for Dyadic-Level Gamma_1(q) Cusp Forms via Reduced-Fraction
Parseval and the Additive Large Sieve".

Independently certifies three non-trivial exponential-sum identities and
sharpness benchmarks proved in the manuscript:
1. Exact multi-divisor reduced-fraction Parseval identity on (Z/60Z)* across
   all 10 divisors q | 60 with q >= 3 (both parities, non-constant weights);
2. Dyadic-shell energy ratio L_2 / (2 sum |W|^2) < 1 on Q = 20, Q' = 30
   (even parity k = 2) compared against the coherent chi |-> 1 blowup;
3. Direct double-sum evaluation of the h = 0 near-diagonal twisted Kloosterman
   kernel A_{11,13}(0; ell) = ell + 1 and A_{11,13}(0; ell^2) = 0 for primes
   ell in {3, 5, 7}, plus the degenerate sharpness check A_{4,7}(0; 9) = 18 != 0
   where ell = 3 divides M - N.

Every numerical assertion checks finiteness and operates strictly on `flint.arb`
and `flint.acb` ball enclosures (never casting `flint.arb` to Python `float`).
"""

from __future__ import annotations

import math
from flint import acb, arb, ctx


def arb_pow_nat(x: arb, n: int) -> arb:
    """Exact natural-number power of an `arb` ball, safe on zero-straddling balls."""
    if n < 0:
        raise ValueError(f"Expected n >= 0, got {n}")
    if n == 0:
        return arb(1)
    res = arb(1)
    base = x
    k = n
    while k > 0:
        if k & 1:
            res = res * base
        k >>= 1
        if k > 0:
            base = base * base
    return res


def e_unit(num: int, den: int) -> acb:
    """Certified enclosure of exp(2 pi i * num / den)."""
    two_pi_i = acb(0, 2) * acb(arb.pi())
    return (two_pi_i * acb(num) / acb(den)).exp()


def primitive_parity_characters(q: int, parity: int) -> list[dict[int, acb]]:
    """Construct all primitive Dirichlet characters mod q with chi(-1) = parity (+1 or -1).

    Uses prime-power cyclic structure for q >= 3 via exact CRT product of
    primitive characters on each prime-power factor p^e || q.
    """
    if q < 3:
        return []
    n = q
    factors: list[tuple[int, int]] = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            factors.append((d, e))
        d += 1
    if n > 1:
        factors.append((n, 1))

    per_factor: list[list[dict[int, acb]]] = []
    for p, e in factors:
        pe = p ** e
        if p == 2:
            if e == 1:
                return []
            if e == 2:
                per_factor.append([{1: acb(1), 3: acb(-1)}])
            else:
                ord5 = 2 ** (e - 2)
                chars_pe: list[dict[int, acb]] = []
                for sgn in (0, 1):
                    for a in range(1, ord5, 2):
                        table: dict[int, acb] = {}
                        for b in (0, 1):
                            for c in range(ord5):
                                u = (((-1) ** b) * pow(5, c, pe)) % pe
                                val = acb(-1 if (sgn * b) % 2 else 1) * e_unit(a * c, ord5)
                                table[u] = val
                        chars_pe.append(table)
                per_factor.append(chars_pe)
        else:
            phi = (p ** (e - 1)) * (p - 1)
            g = 2
            while True:
                if math.gcd(g, p) == 1:
                    seen = set()
                    cur = 1
                    for _ in range(phi):
                        seen.add(cur)
                        cur = (cur * g) % pe
                    if len(seen) == phi:
                        break
                g += 1
            chars_pe = []
            for a in range(1, phi):
                if e >= 2 and a % p == 0:
                    continue
                table = {}
                cur = 1
                for c in range(phi):
                    table[cur] = e_unit(a * c, phi)
                    cur = (cur * g) % pe
                chars_pe.append(table)
            per_factor.append(chars_pe)

    units_q = [u for u in range(1, q) if math.gcd(u, q) == 1]
    combined: list[dict[int, acb]] = [{u: acb(1) for u in units_q}]
    for (p, e), chars_pe in zip(factors, per_factor):
        pe = p ** e
        nxt: list[dict[int, acb]] = []
        for base_ch in combined:
            for ch in chars_pe:
                nxt.append({u: base_ch[u] * ch[u % pe] for u in units_q})
        combined = nxt

    target = acb(parity)
    tol = arb("1e-30")
    return [ch for ch in combined if abs(ch[q - 1] - target) < tol]


def check_parseval_and_shell_l2(dps: int) -> dict[str, arb]:
    """1 & 2. Exact multi-divisor Parseval on q' = 60 (10 divisors q >= 3) and shell L2 ratio."""
    ctx.dps = dps
    q_prime = 60
    units = [y for y in range(1, q_prime) if math.gcd(y, q_prime) == 1]
    divisors = [q for q in range(3, q_prime + 1) if q_prime % q == 0]
    assert len(divisors) == 10, f"Expected 10 divisors q >= 3 of 60, got {len(divisors)}"
    weights = {q: acb(1) / acb(q * q) * (acb(1) + acb(1) / acb(q + 1)) for q in divisors}

    tol = arb("1e-55") if dps <= 70 else arb("1e-85")
    max_err = arb(0)
    for parity in (1, -1):
        chars_by_q = {q: primitive_parity_characters(q, parity) for q in divisors}
        lhs = arb(0)
        for y in units:
            yinv = pow(y, -1, q_prime)
            s = acb(0)
            for q in divisors:
                wq = weights[q]
                for ch in chars_by_q[q]:
                    s += wq * ch[y % q]
            c_val = e_unit(yinv, q_prime) / acb(q_prime) * s
            lhs += arb_pow_nat(abs(c_val), 2)
        rhs = (arb(len(units)) / arb(q_prime * q_prime)) * sum(
            arb_pow_nat(abs(weights[q]), 2) * arb(len(chars_by_q[q])) for q in divisors
        )
        err = abs(lhs - rhs)
        assert err.is_finite() and err < tol, f"Parseval mismatch at parity={parity}, dps={dps}: {err}"
        max_err = max_err.max(err.upper())

    assert max_err.is_finite() and max_err < tol, f"Parseval max error mismatch at dps={dps}: {max_err}"

    # Dyadic shell ratio on Q = 20, Q' = 30 (even parity k = 2) vs coherent chi |-> 1 blowup
    Q, Qp = 20, 30
    Qset = list(range(Q, 2 * Q))
    W = {q: arb(1) / arb(Q * Q) for q in Qset}
    sum_W_sq = sum(arb_pow_nat(W[q], 2) for q in Qset)
    L2_exact = arb(0)
    L2_coherent = arb(0)
    phi_star_cache = {q: len(primitive_parity_characters(q, 1)) for q in Qset}
    for qp in range(Qp, 2 * Qp):
        phi_qp = sum(1 for y in range(1, qp) if math.gcd(y, qp) == 1)
        divs_in = [q for q in Qset if qp % q == 0]
        if not divs_in:
            continue
        L2_exact += (arb(phi_qp) / arb(qp * qp)) * sum(
            arb_pow_nat(W[q], 2) * arb(phi_star_cache[q]) for q in divs_in
        )
        coh_amp = sum(W[q] * arb(phi_star_cache[q]) for q in divs_in)
        L2_coherent += (arb(phi_qp) / arb(qp * qp)) * arb_pow_nat(coh_amp, 2)

    shell_ratio = L2_exact / (arb(2) * sum_W_sq)
    coherent_blowup = L2_coherent / L2_exact
    assert shell_ratio.is_finite() and shell_ratio < arb(1), f"Shell ratio exceeded 1: {shell_ratio}"
    assert coherent_blowup.is_finite() and coherent_blowup > arb(5), (
        f"Coherent blowup too small: {coherent_blowup}"
    )
    return {
        "parseval_max_err": max_err,
        "shell_ratio": shell_ratio,
        "coherent_blowup": coherent_blowup,
    }


def eval_A0(M: int, N: int, c: int) -> acb:
    """Direct double-sum evaluation of the h = 0 near-diagonal twisted Kloosterman kernel."""
    units = [u for u in range(1, c) if math.gcd(u, c) == 1]
    invs = {u: pow(u, -1, c) for u in units}
    e_tab = [e_unit(r, c) for r in range(c)]
    total = acb(0)
    for m in units:
        mbar = invs[m]
        mbar2 = (mbar * mbar) % c
        pref = e_tab[(-mbar * (M + N)) % c]
        kl = acb(0)
        for x in units:
            xbar = invs[x]
            kl += e_tab[(M * x + N * mbar2 * xbar) % c]
        total += pref * kl
    return total


def check_near_diag_kernel(dps: int) -> dict[str, arb]:
    """3. Near-diagonal kernel A_{11,13}(0; ell) = ell + 1, A_{11,13}(0; ell^2) = 0, and sharpness."""
    ctx.dps = dps
    M, N = 11, 13
    max_prime_err = arb(0)
    max_sq_err = arb(0)

    tol = arb("1e-55") if dps <= 70 else arb("1e-85")
    for ell in (3, 5, 7):
        v_p = eval_A0(M, N, ell)
        v_sq = eval_A0(M, N, ell * ell)
        e_p = abs(v_p - acb(ell + 1))
        e_sq = abs(v_sq)
        assert e_p.is_finite() and e_p < tol, f"A0({ell}) mismatch at dps={dps}: {e_p}"
        assert e_sq.is_finite() and e_sq < tol, f"A0({ell}^2) mismatch at dps={dps}: {e_sq}"
        max_prime_err = max_prime_err.max(e_p.upper())
        max_sq_err = max_sq_err.max(e_sq.upper())

    assert max_prime_err.is_finite() and max_prime_err < tol, (
        f"A0(ell) max error mismatch at dps={dps}: {max_prime_err}"
    )
    assert max_sq_err.is_finite() and max_sq_err < tol, (
        f"A0(ell^2) max error mismatch at dps={dps}: {max_sq_err}"
    )

    # Sharpness check: ell = 3 divides M - N for (M, N) = (4, 7), so A_{4,7}(0; 9) != 0.
    v_deg = eval_A0(4, 7, 9)
    deg_err = abs(v_deg - acb(18))
    assert deg_err.is_finite() and deg_err < tol, (
        f"Degenerate sharpness check A_{{4,7}}(0; 9) != 18 at dps={dps}: got {v_deg}"
    )
    assert abs(v_deg) > arb(17), f"Degenerate A_{{4,7}}(0; 9) unexpectedly small: {v_deg}"

    return {
        "A0_prime_max_err": max_prime_err,
        "A0_sq_max_err": max_sq_err,
        "A0_deg_4_7_9": v_deg.real,
        "A0_deg_4_7_9_err": deg_err.upper(),
    }


def run_all(dps: int) -> dict[str, arb]:
    res: dict[str, arb] = {}
    res.update(check_parseval_and_shell_l2(dps))
    res.update(check_near_diag_kernel(dps))
    return res


def main() -> int:
    print("Running 65-digit FLINT/Arb verification suite...")
    r65 = run_all(65)
    print("Running 95-digit FLINT/Arb verification suite...")
    r95 = run_all(95)

    print("\n=== Cross-Precision Overlap Check (65 dps vs 95 dps) ===")
    for key in ("shell_ratio", "coherent_blowup", "A0_deg_4_7_9"):
        assert r65[key].is_finite() and r95[key].is_finite(), f"Non-finite value for {key}"
        assert r65[key].overlaps(r95[key]), f"65/95 precision mismatch on {key}"
        print(f"  {key:24s} = {r95[key].str(22, radius=False)}")

    print("\n=== Certified Error Enclosures (95 dps) ===")
    for key in ("parseval_max_err", "A0_prime_max_err", "A0_sq_max_err", "A0_deg_4_7_9_err"):
        assert r95[key].is_finite(), f"Non-finite error for {key}"
        print(f"  {key:24s} <= {r95[key].str(8)}")

    print("\nALL 65- AND 95-DIGIT FLINT/ARB VERIFICATIONS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
