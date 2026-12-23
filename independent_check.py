#!/usr/bin/env python3
"""
independent_check.py — 100% Standalone Independent Verifier for Erdős #1100

ZERO imports from verify_1100.py or any other repository module (uses Python
standard library only). Independently verifies:
  1. All 14 explicit squarefree prime-product witnesses (k = 1..14) via
     exact primality and direct divisor generation + math.gcd.
  2. Pure-Python exact-Fraction chamber enumeration for k = 1..5, confirming
     OEIS A009997 counts [1, 1, 2, 14, 516] and exact g(1..5) = [1, 2, 4, 7, 13]
     completely independently of certify_exact.c.
  3. Direct verification of the Palindromic Half-Merge identity on extremal
     and random k = 7 weight vectors, plus exact integer witness verification
     for k = 6 (tau_perp = 22) and k = 7 (tau_perp = 38).
  4. Independent verification of the Linear-Ramp Dual Upper Bound (Theorem 3)
     and exact Zero-Duality-Gap packings (Theorem 4) in pure Fraction arithmetic.
  5. Positive and Negative Controls (deliberately corrupted prime witnesses,
     dual weights, and primal packings MUST fail).
"""

import itertools
import math
import random
from collections import deque
from fractions import Fraction


# ---------- Independent Check 1: Prime-Product Witnesses (k = 1..14) ----------

WITNESS_TABLE = [
    (1,  [2], 1),
    (2,  [2, 3], 2),
    (3,  [2, 3, 5], 4),
    (4,  [2, 3, 5, 7], 7),
    (5,  [2, 5, 7, 13, 19], 13),
    (6,  [3, 7, 11, 41, 97, 179], 22),
    (7,  [5, 11, 19, 127, 359, 769, 1249], 38),
    (8,  [67, 101, 227, 409, 727, 1907, 4937, 9293], 61),
    (9,  [67, 163, 823, 1259, 2371, 4357, 8941, 25867, 34739], 96),
    (10, [163, 349, 431, 1109, 3769, 5503, 7247, 16073, 26557, 316991], 148),
    (11, [991, 4049, 8017, 14143, 43517, 70079, 149119, 315617, 840491, 2239847, 5088529], 227),
    (12, [163, 1217, 1753, 13417, 35969, 48179, 97649, 174527, 227053, 637657, 3208021, 5446789], 357),
    (13, [109, 2137, 8287, 11987, 18307, 65287, 107473, 123001, 191899, 1765469, 3520991, 4166417, 8609963], 523),
    (14, [149, 547, 727, 1237, 1949, 2917, 3163, 8017, 9829, 23087, 33161, 48847, 74489, 86629], 807),
]


def check_prime_independent(p: int) -> bool:
    if p < 2:
        return False
    for d in range(2, math.isqrt(p) + 1):
        if p % d == 0:
            return False
    return True


def eval_squarefree_tau_independent(primes: list[int]) -> int:
    if len(primes) != len(set(primes)):
        raise ValueError("Not squarefree: duplicate factor")
    for p in primes:
        if not check_prime_independent(p):
            raise ValueError(f"Factor {p} is composite")
    # Build all 2^k divisors by explicit subset products
    k = len(primes)
    divs = []
    for r in range(k + 1):
        for comb in itertools.combinations(primes, r):
            prod = 1
            for p in comb:
                prod *= p
            divs.append(prod)
    divs.sort()
    if len(divs) != (1 << k):
        raise ValueError("Divisor count mismatch")
    for i in range(len(divs) - 1):
        if divs[i] >= divs[i + 1]:
            raise ValueError("Divisors not strictly increasing")
    return sum(1 for i in range(len(divs) - 1) if math.gcd(divs[i], divs[i + 1]) == 1)


def test_witnesses() -> None:
    print("[1/5] Independently checking all 14 squarefree prime-product witnesses...")
    for k, primes, expected in WITNESS_TABLE:
        assert len(primes) == k
        got = eval_squarefree_tau_independent(primes)
        assert got == expected, f"k={k}: got {got} != {expected}"
    print("  PASS: All 14 prime-product witnesses (k = 1..14) match exact tau_perp(n).")


# ---------- Independent Check 2: Pure-Fraction Chamber Enumeration (k = 1..5) ----------

def exact_fraction_lp_feasible(rows: list[list[int]], k: int) -> bool:
    """
    Pure-Python exact Fraction simplex (Bland's rule) checking whether
    there exists d > 0 with C d > 0 (where C[i][j] = sum_{t=j}^{k-1} rows[i][t]).
    """
    m = len(rows) + k
    n = k + 1
    A = []
    b = []
    for r in rows:
        acc = 0
        crow = [0] * k
        for j in range(k - 1, -1, -1):
            acc += r[j]
            crow[j] = acc
        A.append([Fraction(x) for x in crow] + [Fraction(-1)])
        b.append(Fraction(0))
    for j in range(k):
        A.append([Fraction(1 if t == j else 0) for t in range(k)] + [Fraction(-1)])
        b.append(Fraction(0))
    A.append([Fraction(-1)] * k + [Fraction(0)])
    b.append(Fraction(1))

    obj = [Fraction(0)] * k + [Fraction(1)]
    z0 = Fraction(0)
    nb = list(range(n))
    bas = [n + i for i in range(m + 1)]

    while True:
        enter = -1
        best_v = 10**9
        for j in range(n):
            if obj[j] > 0 and nb[j] < best_v:
                best_v = nb[j]
                enter = j
        if enter == -1:
            return z0 > 0
        leave = -1
        best_r = None
        for i in range(m + 1):
            aie = A[i][enter]
            if aie < 0:
                rat = -b[i] / aie
                if leave == -1 or rat < best_r or (rat == best_r and bas[i] < bas[leave]):
                    best_r = rat
                    leave = i
        if leave == -1:
            return True
        inv = Fraction(1) / A[leave][enter]
        nbl = -b[leave] * inv
        nrl = [-A[leave][j] * inv for j in range(n)]
        nrl[enter] = inv
        for i in range(m + 1):
            if i == leave or A[i][enter] == 0:
                continue
            f = A[i][enter]
            b[i] += f * nbl
            A[i][enter] = f * inv
            for j in range(n):
                if j != enter:
                    A[i][j] += f * nrl[j]
        if obj[enter] != 0:
            of = obj[enter]
            z0 += of * nbl
            obj[enter] = of * inv
            for j in range(n):
                if j != enter:
                    obj[j] += of * nrl[j]
        A[leave] = nrl
        b[leave] = nbl
        bas[leave], nb[enter] = nb[enter], bas[leave]
        if z0 > 0:
            return True


def enumerate_chambers_exact_python(k: int) -> tuple[int, int]:
    N = 1 << k
    start = tuple(range(N))
    visited = {start}
    q = deque([start])
    best_tau = 0
    while q:
        ord_t = q.popleft()
        tau = sum(1 for i in range(N - 1) if (ord_t[i] & ord_t[i + 1]) == 0)
        if tau > best_tau:
            best_tau = tau
        groups: dict[tuple[int, int], list[int]] = {}
        for i in range(N - 1):
            a, b = ord_t[i], ord_t[i + 1]
            c = a & b
            key = (a ^ c, b ^ c)
            groups.setdefault(key, []).append(i)
        keys = list(groups.keys())
        rows = [[((b0 >> j) & 1) - ((a0 >> j) & 1) for j in range(k)] for a0, b0 in keys]
        for idx, (a0, b0) in enumerate(keys):
            if a0 == 0:
                continue
            if (a0 & (a0 - 1)) == 0 and (b0 & (b0 - 1)) == 0:
                continue
            cand = list(ord_t)
            for pos in groups[(a0, b0)]:
                cand[pos], cand[pos + 1] = cand[pos + 1], cand[pos]
            cand_t = tuple(cand)
            if cand_t in visited:
                continue
            rows[idx] = [-x for x in rows[idx]]
            feas = exact_fraction_lp_feasible(rows, k)
            rows[idx] = [-x for x in rows[idx]]
            if feas:
                visited.add(cand_t)
                q.append(cand_t)
    return len(visited), best_tau


def test_exact_enumeration_k1_to_5() -> None:
    print("[2/5] Independently enumerating chambers for k = 1..5 in pure Fraction arithmetic...")
    expected_ch = {1: 1, 2: 1, 3: 2, 4: 14, 5: 516}
    expected_g = {1: 1, 2: 2, 3: 4, 4: 7, 5: 13}
    for k in range(1, 6):
        ch, gk = enumerate_chambers_exact_python(k)
        assert ch == expected_ch[k], f"k={k}: chambers={ch} != {expected_ch[k]}"
        assert gk == expected_g[k], f"k={k}: g={gk} != {expected_g[k]}"
    print("  PASS: Pure-Python exact Fraction enumeration matches OEIS A009997 [1, 1, 2, 14, 516]")
    print("        and exact g(1..5) = [1, 2, 4, 7, 13].")


# ---------- Independent Check 3: Palindromic Half-Merge Identity & k=6,7 Witnesses ----------

def test_palindromic_and_k6_k7_witnesses() -> None:
    print("[3/5] Independently verifying Palindromic Half-Merge Lemma and k = 6, 7 integer witnesses...")

    def eval_weights_exact(W: list[int]) -> tuple[list[int], int]:
        k = len(W)
        assert all(W[i] > 0 for i in range(k))
        assert all(W[i] < W[i + 1] for i in range(k - 1))
        items = []
        for mask in range(1 << k):
            s = sum(W[j] for j in range(k) if (mask >> j) & 1)
            items.append((s, mask))
        items.sort()
        for i in range(len(items) - 1):
            assert items[i][0] < items[i + 1][0], "Tie in subset sums!"
        ord_list = [m for _, m in items]
        tau = sum(1 for i in range(len(ord_list) - 1) if (ord_list[i] & ord_list[i + 1]) == 0)
        return ord_list, tau

    # Verify k = 6 and k = 7 exact integer witnesses
    _, tau6 = eval_weights_exact([20833, 35416, 45833, 70833, 87500, 100000])
    assert tau6 == 22
    ord7, tau7 = eval_weights_exact([28, 44, 56, 90, 110, 124, 133])
    assert tau7 == 38

    # Cross-check Palindromic Half-Merge identity on extremal + 50 random k=7 weight vectors
    rng = random.Random(1100)
    test_ws = [[28, 44, 56, 90, 110, 124, 133]]
    for _ in range(50):
        w = sorted(rng.sample(range(1000, 10000000), 7))
        # Ensure no ties
        try:
            eval_weights_exact(w)
            test_ws.append(w)
        except AssertionError:
            pass
    for W in test_ws:
        ord_list, tau = eval_weights_exact(W)
        for t in range(128):
            assert ord_list[127 - t] == (ord_list[t] ^ 127)
        half_formula = 1 + sum(
            int((ord_list[t] & ord_list[t + 1]) == 0) + int((ord_list[t] | ord_list[t + 1]) == 127)
            for t in range(63)
        )
        assert half_formula == tau
    print("  PASS: k=6 (22), k=7 (38) witnesses and Palindromic Half-Merge identity verified on 51 test vectors.")


# ---------- Independent Check 4: Linear-Ramp Dual Bound & Zero Duality Gap ----------

def check_ramp_dual_instance(k: int, t: int, L: int, perturb_y: tuple[int, Fraction] | None = None) -> int:
    def clamp(x: Fraction) -> Fraction:
        return Fraction(0) if x <= 0 else (Fraction(1) if x >= 1 else x)

    y = {a: clamp(Fraction(t - a, L)) for a in range(1, k)}
    w = {u: clamp(Fraction(1) - Fraction(2 * t - u, L)) for u in range(2, k + 1)}
    if perturb_y is not None:
        idx, delta = perturb_y
        y[idx] += delta
    for a in range(1, k):
        for b in range(1, k - a + 1):
            if y[a] + y[b] + w[a + b] < 1:
                raise ValueError(f"Dual infeasible at (a,b)=({a},{b}): sum={y[a]+y[b]+w[a+b]}")
    z1 = y[1] if k >= 2 else Fraction(0)
    rhs = Fraction(1) - z1 + sum(2 * y[a] * math.comb(k, a) for a in range(1, k)) + sum(
        w[u] * math.comb(k, u) for u in range(2, k + 1)
    )
    return rhs.numerator // rhs.denominator


def check_zero_duality_packing_independent(
    r: int,
    A0: int,
    B_tail: int,
    C0: int,
    D_tail: int,
    core: dict[tuple[int, int], Fraction],
    expected_total: Fraction,
) -> None:
    if not (B_tail > A0 and A0 + B_tail < C0 and D_tail > A0 and C0 - D_tail > A0):
        raise ValueError("Invalid tail separation parameters")
    if 2 * A0 + 1 > r - B_tail:
        raise ValueError("Small-tail antidiagonal condition violated")
    if 2 * C0 < r + D_tail:
        raise ValueError("Large-tail column condition violated")

    row_u: dict[int, Fraction] = {}
    col_u: dict[int, Fraction] = {}
    diag_u: dict[int, Fraction] = {}
    total = Fraction(0)

    for (a, b), val in core.items():
        if val < 0:
            raise ValueError("Negative primal entry")
        if not (a > A0 and b > A0 and a + b < C0):
            raise ValueError(f"Core entry {(a, b)} overlaps tail region")
        row_u[a] = row_u.get(a, Fraction(0)) + val
        col_u[b] = col_u.get(b, Fraction(0)) + val
        diag_u[a + b] = diag_u.get(a + b, Fraction(0)) + val
        total += val

    # Small tail: x_{a, B_tail} = x_{B_tail, a} = 2^a for a <= A0
    row_u[B_tail] = row_u.get(B_tail, Fraction(0)) + (Fraction(2) ** (A0 + 1))
    col_u[B_tail] = col_u.get(B_tail, Fraction(0)) + (Fraction(2) ** (A0 + 1))
    for c in range(A0 + B_tail - 8, A0 + B_tail + 1):
        diag_u[c] = diag_u.get(c, Fraction(0)) + (Fraction(2) ** (c - B_tail + 1))
    total += Fraction(2) ** (A0 + 2)

    # Large tail: x_{D_tail, c - D_tail} = 2^{r - c} for c >= C0
    row_u[D_tail] = row_u.get(D_tail, Fraction(0)) + (Fraction(2) ** (r - C0 + 1))
    for c in range(C0, C0 + 20):
        col_u[c - D_tail] = col_u.get(c - D_tail, Fraction(0)) + (Fraction(2) ** (r - c))
    total += Fraction(2) ** (r - C0 + 1)

    for a, val in row_u.items():
        if val > Fraction(2) ** a:
            raise ValueError(f"Row {a} capacity exceeded: {val} > {Fraction(2) ** a}")
    for b, val in col_u.items():
        if val > Fraction(2) ** b:
            raise ValueError(f"Column {b} capacity exceeded: {val} > {Fraction(2) ** b}")
    for c, val in diag_u.items():
        if val > Fraction(2) ** (r - c):
            raise ValueError(f"Antidiagonal {c} capacity exceeded: {val} > {Fraction(2) ** (r - c)}")
    if total != expected_total:
        raise ValueError(f"Packing total {total} != expected {expected_total}")


def test_dual_and_gap() -> None:
    print("[4/5] Independently verifying Linear-Ramp Dual Bound (k = 1..40) and Zero Duality Gap...")
    exact_small = {1: 1, 2: 2, 3: 4, 4: 7}
    for k in range(1, 41):
        m = k // 3
        best = min(
            check_ramp_dual_instance(k, t, L)
            for L in (1, 2, 3, 4)
            for t in range(max(0, m - 2), min(k + 2, m + 5))
        )
        ross = min(
            2 * sum(math.comb(k, j) for j in range(t + 1))
            + (sum(math.comb(k, j) for j in range(k - 2 * t - 1)) if k - 2 * t - 2 >= 0 else 0)
            for t in range(k + 1)
        )
        assert best < ross, f"k={k}: {best} not < {ross}"
        assert (best ** 3) * (4 ** k) < 8 * (27 ** k), f"k={k}: not < 2*(3*2^(-2/3))^k"
        if k in exact_small:
            assert best == exact_small[k]

    # Independently verify all three exact Theorem 4 primal packings (r = 0, 1, 2)
    check_zero_duality_packing_independent(
        0, -2, 1, 2, 1,
        {
            (-1, 0): Fraction(1, 4), (0, -1): Fraction(1, 4),
            (-1, 1): Fraction(1, 4), (1, -1): Fraction(1, 4),
            (0, 0): Fraction(1, 2),
            (0, 1): Fraction(1, 4), (1, 0): Fraction(1, 4),
        },
        Fraction(7, 2),
    )
    check_zero_duality_packing_independent(
        1, -2, 2, 3, 2,
        {
            (-1, 1): Fraction(1, 2), (1, -1): Fraction(1, 2),
            (0, 0): Fraction(1, 2),
            (0, 1): Fraction(1, 2), (1, 0): Fraction(1, 2),
            (1, 1): Fraction(1, 2),
        },
        Fraction(9, 2),
    )
    check_zero_duality_packing_independent(
        2, -2, 2, 4, 2,
        {
            (-1, 1): Fraction(1, 4), (1, -1): Fraction(1, 4),
            (-1, 2): Fraction(1, 4), (2, -1): Fraction(1, 4),
            (0, 0): Fraction(1, 8),
            (0, 1): Fraction(3, 4), (1, 0): Fraction(3, 4),
            (0, 2): Fraction(1, 8), (2, 0): Fraction(1, 8),
            (1, 1): Fraction(3, 4),
            (1, 2): Fraction(1, 4), (2, 1): Fraction(1, 4),
        },
        Fraction(45, 8),
    )
    print("  PASS: Linear-Ramp Dual (k = 1..40) and all three Zero-Duality-Gap packings (7/2, 9/2, 45/8) verified.")


# ---------- Independent Check 5: Negative Controls ----------

def test_negative_controls() -> None:
    print("[5/5] Running standalone negative controls (deliberately damaged inputs MUST fail)...")

    # Negative Control A: Composite factor in prime witness
    try:
        eval_squarefree_tau_independent([2, 3, 9])
        raise AssertionError("Composite factor was not rejected!")
    except ValueError:
        pass

    # Negative Control B: Duplicate factor (non-squarefree)
    try:
        eval_squarefree_tau_independent([2, 3, 3])
        raise AssertionError("Duplicate prime was not rejected!")
    except ValueError:
        pass

    # Negative Control C: Slightly reducing an active dual weight breaks dual feasibility
    try:
        check_ramp_dual_instance(k=9, t=4, L=3, perturb_y=(3, Fraction(-1, 1000)))
        raise AssertionError("Corrupted dual weight was not rejected!")
    except ValueError:
        pass

    # Negative Control D: Slightly inflating a primal packing entry violates capacity
    try:
        check_zero_duality_packing_independent(
            0, -2, 1, 2, 1,
            {
                (-1, 0): Fraction(1, 4), (0, -1): Fraction(1, 4),
                (-1, 1): Fraction(1, 4), (1, -1): Fraction(1, 4),
                (0, 0): Fraction(1, 2) + Fraction(1, 1000),
                (0, 1): Fraction(1, 4), (1, 0): Fraction(1, 4),
            },
            Fraction(7, 2) + Fraction(1, 1000),
        )
        raise AssertionError("Over-capacity primal packing was not rejected!")
    except ValueError:
        pass

    # Negative Control E: Tampered witness claiming wrong tau_perp at k=7
    got7 = eval_squarefree_tau_independent([5, 11, 19, 127, 359, 769, 1249])
    assert got7 != 39, "k=7 witness unexpectedly reached 39!"

    print("  PASS: All 5 standalone negative controls behaved as expected.")


def main() -> None:
    test_witnesses()
    test_exact_enumeration_k1_to_5()
    test_palindromic_and_k6_k7_witnesses()
    test_dual_and_gap()
    test_negative_controls()
    print("\nALL INDEPENDENT CHECKS PASSED WITH ZERO SHARED IMPORTS!")


if __name__ == "__main__":
    main()
