#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
verify_part31_single_irred_dilation.py -- Pure-stdlib numerical verifier for
Char2Chowla.Part31SingleIrredDilationFq over F_2[X] and F_4[X].

Checks (all exact, zero external dependencies):
  1. Exact CRT factorization (`muK_single_irred_eq_oddInfSign_mul_chiLocal1K` and
     `muK_rough_composite_factorization`) and strict R-periodicity of the cofactor
     weight (`roughCofactorWeightK_periodic`) over F_2[X] (m = 4, 5, 6; irreducible,
     squarefree-cofactor, and squarefull-cofactor fibres) and F_4[X] (m = 4; r0 = 0, 1).
  2. Elementary 8th-moment reciprocal character bound (`sum_reciprocal_char_pow_eight_le`)
     over F_{2^3} and F_{2^4}.
  3. Polynomial dilation collision bound M_2 <= 3 (h + 1) q^{alpha + beta + h}
     (`dilation_collision_M2_le`) over F_2[X] (m = 4..7) and F_4[X] (m = 4).
  4. Row-L^1 local-phase bound (`cor_localPhiSimpleK_row_L1_bound`), single-irreducible
     power saving (`thm_single_irred_oddFibreSumK_power_saving`), rough-composite power
     saving (`thm_rough_composite_oddFibreSumK_power_saving`), and exact saving-exponent
     arithmetic across all 4 <= m <= 200 and 0 <= r0 <= (m - 1) // 2.

Usage:
    python3 -B -I python/verify_part31_single_irred_dilation.py
"""

from __future__ import annotations

import itertools
import sys
from collections import Counter


# --------------------------------------------------------------------------- #
# Finite field arithmetic for F_2 (r = 1) and F_4 = F_2[w]/(w^2 + w + 1) (r = 2)
# --------------------------------------------------------------------------- #
class Char2Field:
    def __init__(self, r: int):
        assert r in (1, 2)
        self.r = r
        self.q = 1 << r
        self.elems = list(range(self.q))
        # Multiplication table for F_2 or F_4 (w^2 = w + 1, so 2*2 = 3, 2*3 = 1, 3*3 = 2)
        if r == 1:
            self._mul = [[0, 0], [0, 1]]
            self._inv = [0, 1]
            self._tr = [0, 1]
        else:
            self._mul = [
                [0, 0, 0, 0],
                [0, 1, 2, 3],
                [0, 2, 3, 1],
                [0, 3, 1, 2],
            ]
            self._inv = [0, 1, 3, 2]
            # Tr_{F_4/F_2}(x) = x + x^2: 0->0, 1->0, 2->2^3=1, 3->3^2=1
            self._tr = [0, 0, 1, 1]

    def add(self, a: int, b: int) -> int:
        return a ^ b

    def mul(self, a: int, b: int) -> int:
        return self._mul[a][b]

    def inv(self, a: int) -> int:
        if a == 0:
            raise ZeroDivisionError
        return self._inv[a]

    def sq(self, a: int) -> int:
        return self._mul[a][a]

    def sqrt(self, a: int) -> int:
        # In F_{2^r}, x -> x^{2^{r-1}} is the Frobenius square root
        return a if self.r == 1 else self._mul[a][a]

    def tr(self, a: int) -> int:
        return self._tr[a]


# Polynomials over K as trimmed tuples of ints (c_0, c_1, ..., c_d) with c_d != 0; () is 0.
def p_trim(cs) -> tuple[int, ...]:
    lst = list(cs)
    while lst and lst[-1] == 0:
        lst.pop()
    return tuple(lst)


def p_deg(a: tuple[int, ...]) -> int:
    return len(a) - 1


def p_add(a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) ^ (b[i] if i < len(b) else 0)) for i in range(n)]
    return p_trim(out)


def p_mul(K: Char2Field, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    if not a or not b:
        return ()
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] ^= K.mul(ai, bj)
    return p_trim(out)


def p_divmod(K: Char2Field, a: tuple[int, ...], b: tuple[int, ...]):
    if not b:
        raise ZeroDivisionError
    rem = list(a)
    db = len(b) - 1
    inv_lc = K.inv(b[-1])
    if len(rem) - 1 < db:
        return (), a
    q = [0] * (len(rem) - db)
    while len(rem) - 1 >= db:
        d = len(rem) - 1 - db
        c = K.mul(rem[-1], inv_lc)
        q[d] ^= c
        for i in range(db + 1):
            rem[d + i] ^= K.mul(c, b[i])
        while rem and rem[-1] == 0:
            rem.pop()
    return p_trim(q), p_trim(rem)


def p_mod(K: Char2Field, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    return p_divmod(K, a, b)[1]


def p_monic(K: Char2Field, a: tuple[int, ...]) -> tuple[int, ...]:
    if not a:
        return ()
    inv_lc = K.inv(a[-1])
    return tuple(K.mul(c, inv_lc) for c in a)


def p_gcd(K: Char2Field, a: tuple[int, ...], b: tuple[int, ...]) -> tuple[int, ...]:
    while b:
        a, b = b, p_mod(K, a, b)
    return p_monic(K, a)


def p_deriv(a: tuple[int, ...]) -> tuple[int, ...]:
    # Char 2 derivative: only odd indices survive
    out = [a[i] if (i & 1) else 0 for i in range(1, len(a))]
    return p_trim(out)


def p_sq(K: Char2Field, a: tuple[int, ...]) -> tuple[int, ...]:
    if not a:
        return ()
    out = [0] * (2 * len(a) - 1)
    for i, c in enumerate(a):
        out[2 * i] = K.sq(c)
    return p_trim(out)


def p_pow_mod(K: Char2Field, base: tuple[int, ...], exp: int, mod: tuple[int, ...]) -> tuple[int, ...]:
    res: tuple[int, ...] = (1,)
    b = p_mod(K, base, mod)
    while exp > 0:
        if exp & 1:
            res = p_mod(K, p_mul(K, res, b), mod)
        b = p_mod(K, p_sq(K, b), mod)
        exp >>= 1
    return res


def p_is_irred(K: Char2Field, P: tuple[int, ...]) -> bool:
    d = p_deg(P)
    if d <= 0:
        return False
    X = (0, 1)
    xp = X
    for k in range(1, d // 2 + 1):
        xp = p_pow_mod(K, xp, K.q, P)
        if p_gcd(K, p_add(xp, X), P) != (1,):
            return False
    return True


def mu_K(K: Char2Field, F: tuple[int, ...]) -> int:
    if not F:
        return 0
    if p_gcd(K, F, p_deriv(F)) != (1,):
        return 0
    rem = p_monic(K, F)
    X = (0, 1)
    xp = X
    omega = 0
    d = 1
    while p_deg(rem) > 0:
        xp = p_pow_mod(K, xp, K.q, rem)
        g = p_gcd(K, p_add(xp, X), rem)
        if p_deg(g) > 0:
            omega += p_deg(g) // d
            rem, r = p_divmod(K, rem, g)
            assert not r
            xp = p_mod(K, xp, rem) if p_deg(rem) > 0 else ()
        d += 1
    return -1 if (omega & 1) else 1


def split_frob(K: Char2Field, F: tuple[int, ...]):
    # F = a^2 + X * b^2  =>  a_i = sqrt(F_{2i}), b_i = sqrt(F_{2i+1})
    a = [K.sqrt(F[i]) for i in range(0, len(F), 2)]
    b = [K.sqrt(F[i]) for i in range(1, len(F), 2)]
    return p_trim(a), p_trim(b)


def iter_degreeLT(K: Char2Field, d: int):
    for coeffs in itertools.product(K.elems, repeat=d):
        yield p_trim(coeffs)


def iter_monic_deg(K: Char2Field, d: int):
    for coeffs in itertools.product(K.elems, repeat=d):
        yield p_trim(coeffs + (1,))


# --------------------------------------------------------------------------- #
# Extension field E = K[X]/(P) and exact Part27/Part31 local objects
# --------------------------------------------------------------------------- #
class ExtField:
    def __init__(self, K: Char2Field, P: tuple[int, ...]):
        self.K = K
        self.P = P
        self.mP = p_deg(P)
        self.q = K.q
        self.card = K.q ** self.mP
        self.X = p_mod(K, (0, 1), P)
        # Precompute Frobenius inverse x -> x^{card/2} and trace Tr_{E/F_2}
        self._trace_vec = [self._tr_basis(i) for i in range(self.mP)]
        # sigma = X^{1/4} in E (satisfies sigma^4 = X)
        self.sigma = self.sqrt(self.sqrt(self.X))
        assert self.pow(self.sigma, 4) == self.X

    def mk(self, a: tuple[int, ...]) -> tuple[int, ...]:
        return p_mod(self.K, a, self.P)

    def add(self, a, b):
        return p_add(a, b)

    def mul(self, a, b):
        return p_mod(self.K, p_mul(self.K, a, b), self.P)

    def pow(self, a, e: int):
        return p_pow_mod(self.K, a, e, self.P)

    def inv(self, a):
        if not a:
            raise ZeroDivisionError
        return self.pow(a, self.card - 2)

    def sqrt(self, a):
        return self.pow(a, self.card >> 1)

    def _tr_basis(self, i: int) -> int:
        # Tr_{E/F_2}(X^i) = sum_{j=0}^{r*mP - 1} (X^i)^{2^j} in F_2
        cur = tuple([0] * i + [1])
        s = ()
        for _ in range(self.K.r * self.mP):
            s = p_add(s, cur)
            cur = self.mul(cur, cur)
        assert len(s) <= 1 and (not s or s[0] == 1)
        return s[0] if s else 0

    def tr_F2(self, a: tuple[int, ...]) -> int:
        # Compute directly via Tr_{K/F_2} o Tr_{E/K} or Frobenius sum; use Frobenius sum directly
        cur = a
        s = ()
        for _ in range(self.K.r * self.mP):
            s = p_add(s, cur)
            cur = self.mul(cur, cur)
        assert len(s) <= 1 and (not s or s[0] in (0, 1))
        return s[0] if s else 0

    def d_local(self, M: tuple[int, ...]):
        # dLocalK P M = sqrt(M' mod P) in E (Part27a3A)
        return self.sqrt(self.mk(p_deriv(M)))

    def chi_local(self, M: tuple[int, ...], a: tuple[int, ...], b: tuple[int, ...]) -> int:
        d = self.d_local(M)
        sig2 = self.mul(self.sigma, self.sigma)
        denom = self.add(self.mk(a), self.mul(sig2, self.mk(b)))
        if not denom:
            return 0
        num = self.pow(self.add(self.mk(b), self.mul(self.sigma, d)), 3)
        val = self.mul(num, self.inv(self.mul(self.mul(d, d), denom)))
        return -1 if self.tr_F2(val) else 1


def rough_saving_exp(m: int, r0: int) -> int:
    return min((m + 2 - 3 * r0) // 4 + r0 + 1, m + 3 - 2 * r0)


# --------------------------------------------------------------------------- #
# Test 1: Exact CRT factorization & R-periodicity over F_2[X] and F_4[X]
# --------------------------------------------------------------------------- #
def test_crt_factorization_and_periodicity():
    print("[Test 1] Exact CRT factorization & R-periodicity (F_2[X] and F_4[X])")
    # 1a. F_2[X] for m = 4, 5, 6
    F2 = Char2Field(1)
    for m in (4, 5, 6):
        alpha, beta = (m + 2) // 2, (m + 1) // 2
        # Check single irreducible (r0 = 0): mu(F0^2 + X P^2) = eps * chi_P(a, b) with CONSTANT eps in {+-1}
        P = next(p for p in iter_monic_deg(F2, m) if p_is_irred(F2, p))
        E = ExtField(F2, P)
        P2 = p_sq(F2, P)
        eps_seen = set()
        for a in iter_degreeLT(F2, alpha):
            for b in iter_degreeLT(F2, beta):
                F0 = p_add(p_sq(F2, a), p_mul(F2, (0, 1), p_sq(F2, b)))
                F = p_add(p_sq(F2, F0), p_mul(F2, (0, 1), P2))
                muv = mu_K(F2, F)
                chiv = E.chi_local(P, a, b)
                if chiv == 0:
                    assert muv == 0, f"Pole mismatch at m={m}, a={a}, b={b}"
                else:
                    assert muv in (-1, 1)
                    eps_seen.add(muv * chiv)
        assert len(eps_seen) == 1, f"Non-constant oddInfSign at m={m}: {eps_seen}"
        eps = next(iter(eps_seen))
        # Check rough composite F1 = P_r * R (including squarefull R = X^2 and squarefree R)
        for r0 in range(1, (m - 1) // 2 + 1):
            mP = m - r0
            Pr = next(p for p in iter_monic_deg(F2, mP) if p_is_irred(F2, p))
            Er = ExtField(F2, Pr)
            Rs = [tuple([0] * r0 + [1]), p_add(tuple([0] * r0 + [1]), (1,))]
            for R in Rs:
                M = p_mul(F2, Pr, R)
                M2 = p_sq(F2, M)
                # Extract empirical cofactor weight g(a, b) = eps * mu / chi where chi != 0
                # and verify strict R-periodicity g(a + R*k, b) == g(a, b)!
                g_map = {}
                for a in iter_degreeLT(F2, alpha):
                    for b in iter_degreeLT(F2, beta):
                        F0 = p_add(p_sq(F2, a), p_mul(F2, (0, 1), p_sq(F2, b)))
                        F = p_add(p_sq(F2, F0), p_mul(F2, (0, 1), M2))
                        muv = mu_K(F2, F)
                        chiv = Er.chi_local(M, a, b)
                        if chiv == 0:
                            assert muv == 0
                        else:
                            gv = eps * muv * chiv
                            assert gv in (-1, 0, 1)
                            key = (p_mod(F2, a, R), b)
                            if key in g_map:
                                assert g_map[key] == gv, (
                                    f"R-periodicity failed: m={m}, r0={r0}, R={R}, a={a}, b={b}"
                                )
                            else:
                                g_map[key] = gv
        print(f"  PASS F_2[X] m={m}: oddInfSign={eps:+d}, exact match & R-periodicity for all r0 <= {(m-1)//2}")

    # 1b. F_4[X] for m = 4 (r0 = 0 and r0 = 1)
    F4 = Char2Field(2)
    m = 4
    alpha, beta = 3, 2
    P4 = next(p for p in iter_monic_deg(F4, 4) if p_is_irred(F4, p))
    E4 = ExtField(F4, P4)
    P4_sq = p_sq(F4, P4)
    eps4_seen = set()
    for a in iter_degreeLT(F4, alpha):
        for b in iter_degreeLT(F4, beta):
            F0 = p_add(p_sq(F4, a), p_mul(F4, (0, 1), p_sq(F4, b)))
            F = p_add(p_sq(F4, F0), p_mul(F4, (0, 1), P4_sq))
            muv = mu_K(F4, F)
            chiv = E4.chi_local(P4, a, b)
            if chiv == 0:
                assert muv == 0
            else:
                eps4_seen.add(muv * chiv)
    assert len(eps4_seen) == 1
    eps4 = next(iter(eps4_seen))
    # Rough composite over F_4[X]: deg P = 3, R = X + w (deg 1)
    P3 = next(p for p in iter_monic_deg(F4, 3) if p_is_irred(F4, p))
    E3 = ExtField(F4, P3)
    R1 = (2, 1)  # X + w
    M4 = p_mul(F4, P3, R1)
    M4_sq = p_sq(F4, M4)
    g4_map = {}
    for a in iter_degreeLT(F4, alpha):
        for b in iter_degreeLT(F4, beta):
            F0 = p_add(p_sq(F4, a), p_mul(F4, (0, 1), p_sq(F4, b)))
            F = p_add(p_sq(F4, F0), p_mul(F4, (0, 1), M4_sq))
            muv = mu_K(F4, F)
            chiv = E3.chi_local(M4, a, b)
            if chiv == 0:
                assert muv == 0
            else:
                gv = eps4 * muv * chiv
                key = (p_mod(F4, a, R1), b)
                if key in g4_map:
                    assert g4_map[key] == gv
                else:
                    g4_map[key] = gv
    print(f"  PASS F_4[X] m=4: oddInfSign={eps4:+d}, exact match (r0=0) & R-periodicity (r0=1) across 4^5=1024 fibres")


# --------------------------------------------------------------------------- #
# Test 2: Elementary 8th-moment reciprocal character bound
# --------------------------------------------------------------------------- #
def test_reciprocal_char_pow8():
    print("[Test 2] 8th-moment reciprocal character sum bound (F_{2^3} and F_{2^4})")
    F2 = Char2Field(1)
    for deg in (3, 4):
        P = next(p for p in iter_monic_deg(F2, deg) if p_is_irred(F2, p))
        E = ExtField(F2, P)
        all_E = list(iter_degreeLT(F2, deg))
        for w_dim in range(1, deg):
            W = list(iter_degreeLT(F2, w_dim))
            mt = 0
            for xi in all_E:
                for zeta in all_E:
                    s = 0
                    for w in W:
                        den = E.add(xi, w)
                        if den:
                            s += -1 if E.tr_F2(E.mul(zeta, E.inv(den))) else 1
                    mt += s ** 8
            rhs = E.card * (105 * E.card * (len(W) ** 4) + 7 * (len(W) ** 8))
            assert mt <= rhs, f"M_T bound failed for deg={deg}, |W|={len(W)}: {mt} > {rhs}"
            print(f"  PASS F_{{2^{deg}}} |W|={len(W):2d}: M_T={mt:10d} <= {rhs:10d} (ratio={mt/rhs:.4f})")


# --------------------------------------------------------------------------- #
# Test 3: Dilation collision bound M_2 <= 3 (h + 1) q^{alpha + beta + h}
# --------------------------------------------------------------------------- #
def test_dilation_collision_M2():
    print("[Test 3] Dilation collision bound M_2 <= 3 (h + 1) q^{alpha + beta + h}")
    F2 = Char2Field(1)
    for m in (4, 5, 6, 7):
        alpha, beta = (m + 2) // 2, (m + 1) // 2
        h = alpha // 2
        P = next(p for p in iter_monic_deg(F2, m) if p_is_irred(F2, p))
        E = ExtField(F2, P)
        d = E.d_local(P)
        sig, sig2 = E.sigma, E.mul(E.sigma, E.sigma)
        d2_inv = E.inv(E.mul(d, d))
        sig_d = E.mul(sig, d)
        V_A = list(iter_degreeLT(F2, alpha))
        V_Bstar = [b for b in iter_degreeLT(F2, beta) if E.add(E.mk(b), sig_d)]
        U = list(iter_monic_deg(F2, h))
        counts: Counter = Counter()
        for u in U:
            u_inv = E.inv(E.mk(u))
            for b in V_Bstar:
                b_mk = E.mk(b)
                sig2_b = E.mul(sig2, b_mk)
                z2 = E.mul(E.mul(E.pow(E.add(b_mk, sig_d), 3), d2_inv), u_inv)
                for a in V_A:
                    z1 = E.mul(E.add(E.mk(a), sig2_b), u_inv)
                    counts[(z1, z2)] += 1
        m2 = sum(c * c for c in counts.values())
        rhs = 3 * (h + 1) * (2 ** (alpha + beta + h))
        assert m2 <= rhs, f"M_2 failed at m={m}: {m2} > {rhs}"
        print(f"  PASS F_2[X] m={m} (alpha={alpha},beta={beta},h={h}): M_2={m2:7d} <= {rhs:7d} (ratio={m2/rhs:.4f})")

    # Also test F_4[X] at m = 4
    F4 = Char2Field(2)
    m, alpha, beta, h = 4, 3, 2, 1
    P4 = next(p for p in iter_monic_deg(F4, 4) if p_is_irred(F4, p))
    E4 = ExtField(F4, P4)
    d = E4.d_local(P4)
    sig, sig2 = E4.sigma, E4.mul(E4.sigma, E4.sigma)
    d2_inv = E4.inv(E4.mul(d, d))
    sig_d = E4.mul(sig, d)
    V_A = list(iter_degreeLT(F4, alpha))
    V_Bstar = [b for b in iter_degreeLT(F4, beta) if E4.add(E4.mk(b), sig_d)]
    U = list(iter_monic_deg(F4, h))
    counts = Counter()
    for u in U:
        u_inv = E4.inv(E4.mk(u))
        for b in V_Bstar:
            b_mk = E4.mk(b)
            sig2_b = E4.mul(sig2, b_mk)
            z2 = E4.mul(E4.mul(E4.pow(E4.add(b_mk, sig_d), 3), d2_inv), u_inv)
            for a in V_A:
                z1 = E4.mul(E4.add(E4.mk(a), sig2_b), u_inv)
                counts[(z1, z2)] += 1
    m2 = sum(c * c for c in counts.values())
    rhs = 3 * (h + 1) * (4 ** (alpha + beta + h))
    assert m2 <= rhs
    print(f"  PASS F_4[X] m=4 (alpha=3,beta=2,h=1): M_2={m2:7d} <= {rhs:7d} (ratio={m2/rhs:.4f})")


# --------------------------------------------------------------------------- #
# Test 4: Row-L^1, single-irred, rough-composite, and saving-exponent checks
# --------------------------------------------------------------------------- #
def test_power_saving_bounds():
    print("[Test 4] Row-L^1, single-irred, rough-composite & saving-exponent checks")
    # 4a. Exhaustive arithmetic check of roughSavingExp for 4 <= m <= 200, 0 <= r0 <= (m-1)//2
    for m in range(4, 201):
        alpha, beta = (m + 2) // 2, (m + 1) // 2
        for r0 in range(0, (m - 1) // 2 + 1):
            mP = m - r0
            h = max(0, (m + 2 - 3 * r0) // 4)
            S = rough_saving_exp(m, r0)
            assert h + alpha <= mP and beta <= mP and h + r0 <= alpha
            e1 = 2 * mP + 3 * alpha + 7 * beta + 3 * h + 4 * r0
            e2 = mP + 7 * alpha + 7 * beta - h
            assert e1 <= 8 * (m + 1) - S and e2 <= 8 * (m + 1) - S
            assert S >= 2
            if 3 * r0 <= m + 2:
                assert 4 * S >= m + 3 + r0
            else:
                assert S == m + 3 - 2 * r0
    print("  PASS saving-exponent inequalities for all 4 <= m <= 200 and 0 <= r0 <= (m-1)//2")

    # 4b. Exhaustive check over ALL monic irreducibles P in F_2[X] for m = 4, 5, 6
    F2 = Char2Field(1)
    for m in (4, 5, 6):
        alpha, beta = (m + 2) // 2, (m + 1) // 2
        h = alpha // 2
        irreds = [p for p in iter_monic_deg(F2, m) if p_is_irred(F2, p)]
        max_row_l1 = 0
        max_fibre = 0
        row_rhs = (2 ** alpha) + (
            3 * (h + 1) * (105 * (2 ** (2 * m + 3 * alpha + 7 * beta + 3 * h))
                           + 7 * (2 ** (m + 7 * alpha + 7 * beta - h)))
        ) ** (1 / 8)
        fibre_rhs = (2 ** (-beta)) + 3 * ((m + 1) ** (1 / 8)) * (2 ** (-h / 8))
        for P in irreds:
            E = ExtField(F2, P)
            row_l1 = 0
            total = 0
            for b in iter_degreeLT(F2, beta):
                inner = sum(E.chi_local(P, a, b) for a in iter_degreeLT(F2, alpha))
                row_l1 += abs(inner)
                total += inner
            assert row_l1 <= row_rhs
            assert abs(total) / (2 ** (m + 1)) <= fibre_rhs
            max_row_l1 = max(max_row_l1, row_l1)
            max_fibre = max(max_fibre, abs(total))
        print(
            f"  PASS F_2[X] m={m} (all {len(irreds):2d} irreducibles): "
            f"max row-L1={max_row_l1}/{2**(m+1)} (bound {row_rhs/(2**(m+1)):.4f}), "
            f"max |S|/2^(m+1)={max_fibre/(2**(m+1)):.4f} <= {fibre_rhs:.4f}"
        )

    # 4c. Rough composite fibres over F_2[X] (m = 4..7, all r0 <= (m-1)//2) and F_4[X] (m = 4, r0 = 0, 1)
    for m in (4, 5, 6, 7):
        beta = (m + 1) // 2
        for r0 in range(0, (m - 1) // 2 + 1):
            P = next(p for p in iter_monic_deg(F2, m - r0) if p_is_irred(F2, p))
            R = tuple([0] * r0 + [1])  # X^{r0} (squarefull for r0 >= 2)
            F1 = p_mul(F2, P, R)
            F1_sq = p_sq(F2, F1)
            s = sum(mu_K(F2, p_add(p_sq(F2, F0), p_mul(F2, (0, 1), F1_sq)))
                    for F0 in iter_degreeLT(F2, m + 1))
            norm = abs(s) / (2 ** (m + 1))
            S = rough_saving_exp(m, r0)
            rhs = (2 ** (-beta)) + 3 * ((m + 1) ** (1 / 8)) * (2 ** (-S / 8))
            assert norm <= rhs
    print("  PASS F_2[X] rough composites (m=4..7, all r0 <= (m-1)//2, incl. squarefull R=X^{r0})")

    F4 = Char2Field(2)
    for r0 in (0, 1):
        P = next(p for p in iter_monic_deg(F4, 4 - r0) if p_is_irred(F4, p))
        R = (1,) if r0 == 0 else (2, 1)
        F1 = p_mul(F4, P, R)
        F1_sq = p_sq(F4, F1)
        s = sum(mu_K(F4, p_add(p_sq(F4, F0), p_mul(F4, (0, 1), F1_sq)))
                for F0 in iter_degreeLT(F4, 5))
        norm = abs(s) / (4 ** 5)
        S = rough_saving_exp(4, r0)
        rhs = (4 ** (-2)) + 3 * (5 ** (1 / 8)) * (4 ** (-S / 8))
        assert norm <= rhs
        print(f"  PASS F_4[X] m=4 r0={r0}: |S|/4^5={norm:.5f} <= {rhs:.5f}")


def main() -> int:
    print("=" * 78)
    print("Part 31 Numerical Verifier -- Single Irreducible & >1/2-Rough Dilation Collapse")
    print("=" * 78)
    test_crt_factorization_and_periodicity()
    test_reciprocal_char_pow8()
    test_dilation_collision_M2()
    test_power_saving_bounds()
    print("-" * 78)
    print("ALL PART 31 NUMERICAL CHECKS PASSED | EXIT=0")
    print("=" * 78)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
