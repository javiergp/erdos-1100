# Erdős Problem #1100 (Part iii) — Exact Values $`g(1) \dots g(7)`$, Sharp Dual Upper Bounds & Prime Witnesses

Verified partial results toward **Erdős Problem #1100 (Part iii)** ([erdosproblems.com/1100](https://www.erdosproblems.com/1100), `FormalConjectures/ErdosProblems/1100.lean`, OEIS A325864):

For squarefree $`n`$ with $`\omega(n) = k`$ distinct prime factors and sorted divisors $`1 = d_1 \lt \dots \lt d_{2^k} = n`$, let

```math
\tau_\perp(n) = \lvert \lbrace i : \gcd(d_i, d_{i+1}) = 1 \rbrace \rvert
\qquad\text{and}\qquad
g(k) = \max_{\substack{\omega(n) = k \\ n \text{ squarefree}}} \tau_\perp(n).
```

> **Honest Scope:** Part (iii) asks for the exact asymptotic growth rate of $`g(k)`$, currently bounded between $`\varphi^k/\sqrt{k}`$ and $`O(k^{-1/2}(3 \cdot 2^{-2/3})^k)`$. That asymptotic question **remains open**. This repository establishes verified exact values for $`k = 1 \dots 7`$, a strictly sharper uniform upper bound for all $`k \ge 1`$ with exact zero duality gap in the 3-constraint LP, and new explicit squarefree prime-product lower bounds for $`k = 8 \dots 14`$.

## Main Results

1. **Exact Values $`g(1) \dots g(7)`$ (Zero-Float Certified + Explicit Prime Witnesses):**

   ```math
   g(1) = 1,\quad g(2) = 2,\quad g(3) = 4,\quad g(4) = 7,\quad g(5) = 13,\quad g(6) = 22,\quad g(7) = 38.
   ```

   - $`k = 1 \dots 4`$ are proved purely by hand (Theorem 3 gives exact equality $`U^*(k) = g(k)`$).
   - $`k = 5, 6, 7`$ are certified in `certify_exact.c` with **zero floating-point trust**: every feasible chamber has a verified exact integer witness $`W \in \mathbb{Z}_{\gt 0}^k`$, and every pruned wall/branch has a verified exact integer Farkas certificate $`\lambda \in \mathbb{Z}_{\ge 0}^m \setminus \lbrace 0 \rbrace`$ with $`\lambda^T C = 0`$ in `__int128` (**830,032** exact Farkas certificates and **254,938** exact primal witnesses, 0 fallbacks, ~11s runtime).
   - Chamber counts for $`k = 1 \dots 6`$ match OEIS A009997 (`1, 1, 2, 14, 516, 124187`).
   - All lower bounds are witnessed by explicit squarefree prime products (e.g. $`g(7) = 38`$ is attained by $`n = 5 \cdot 11 \cdot 19 \cdot 127 \cdot 359 \cdot 769 \cdot 1249 = 45{,}761{,}814{,}693{,}485`$), so $`g(1 \dots 7)`$ does not even depend on the Prime Number Theorem.

2. **Sharp Linear-Ramp Dual Upper Bound for All $`k \ge 1`$ (Theorem 3) & Zero Duality Gap (Theorem 4):**
   - For every $`k \ge 1`$, $`t \in \mathbb{Z}`$, $`L \gt 0`$, setting $`y_a = \mathrm{clamp}((t-a)/L)`$ and $`w_u = \mathrm{clamp}(1-(2t-u)/L)`$ yields

     ```math
     g(k) \le \left\lfloor 1 - y_1 + 2\sum_{a=1}^{k-1} y_a \binom{k}{a} + \sum_{u=2}^{k} w_u \binom{k}{u} \right\rfloor.
     ```

   - Strictly improves both Erdős–Tenenbaum (1989) $`3(3 \cdot 2^{-2/3})^k`$ and Ross (June 2026) $`R(k)`$ for **every $`k \ge 1`$**, attaining exact equality for $`k = 1, 2, 3, 4`$.
   - Improves the asymptotic constant in front of $`\binom{k}{\lfloor k/3 \rfloor}`$ from $`(4, 5, 6)`$ to $`(\frac{7}{2}, \frac{9}{2}, \frac{45}{8})`$ for $`k \equiv 0, 1, 2 \pmod 3`$ ($`-12.5\%`$, $`-10.0\%`$, $`-6.25\%`$), yielding

     ```math
     g(k) \le \left(\frac{27}{2^{7/3}\sqrt{\pi}} + o(1)\right) k^{-1/2} \left(3 \cdot 2^{-2/3}\right)^k.
     ```

   - Theorem 4 exhibits exact rational primal packings achieving $`(\frac{7}{2}, \frac{9}{2}, \frac{45}{8})`$, proving **zero duality gap** in the 3-constraint asymptotic LP.

3. **Explicit Squarefree Prime-Product Lower Bounds for $`k = 8 \dots 14`$ (Theorem 5):**
   - $`g(8) \ge 61`$, $`g(9) \ge 96`$, $`g(10) \ge 148`$, $`g(11) \ge 227`$, **$`g(12) \ge 357`$** (improving Ross 2026's $`293`$ by $`+64`$), $`g(13) \ge 523`$, **$`g(14) \ge 807`$**.

## Files

- [`PROOF.md`](PROOF.md) — Full mathematical proof with explicit rigor grades `(a)`, `(b)`, `(d)` and open-problem boundaries.
- [`certify_exact.c`](certify_exact.c) — Zero-float exact integer C certifier for $`|\mathcal{C}_1| \dots |\mathcal{C}_6|`$ and $`g(1) \dots g(7)`$ with built-in positive and negative controls.
- [`verify_1100.py`](verify_1100.py) — Exact `int`/`Fraction` verifier for all 14 prime-product witnesses, Theorem 3 dual bounds ($`k = 1 \dots 152`$), and Theorem 4 zero-duality-gap packings.
- [`independent_check.py`](independent_check.py) — 100% standalone independent cross-checker (**zero imports** from any other repository file) with pure-Python `Fraction` chamber enumeration for $`k = 1 \dots 5`$, prime-witness verification, Palindromic Half-Merge checks, dual-bound checks, zero-duality-gap packings, and negative controls.

## Reproduction

```bash
# 1. Compile and run the zero-float exact C certifier (~11s)
gcc -O3 -Wall -Wextra -Werror certify_exact.c -o certify_exact -lm
./certify_exact

# 2. Run the exact Python verifier (prime witnesses, dual bounds, zero duality gap)
python3 verify_1100.py

# 3. Run the 100% standalone independent cross-checker (zero shared imports)
python3 independent_check.py
```

## Attribution

Developed by **javiergp** with **Gemini Neon High (Google Antigravity)** for mathematical exploration, proof drafting, zero-float Farkas certification, and independent verification.
