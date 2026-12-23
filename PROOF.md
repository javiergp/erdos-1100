# Erdős Problem #1100 (Part iii): Exact Values $`g(1)\dots g(7)`$, Sharp Linear-Ramp Dual Upper Bounds, and Explicit Prime-Product Lower Bounds

## 1. Problem Statement and Formal Alignment

Following `FormalConjectures/ErdosProblems/1100.lean` (Erdős–Hall [ErHa78], Erdős [Er81h], Erdős–Tenenbaum [ErTe89]):

For a positive integer $`n`$, let $`1 = d_1 \lt d_2 \lt \dots \lt d_{\tau(n)} = n`$ be its positive divisors in strictly increasing order, and define

```math
\tau_\perp(n) = \lvert\lbrace 1 \le i \le \tau(n) - 1 : \gcd(d_i, d_{i+1}) = 1 \rbrace\rvert.
```

For each integer $`k \ge 1`$, define

```math
g(k) = \max\bigl\lbrace\tau_\perp(n) : n \in \mathbb{N},\quad  n \text{ squarefree},\quad  \omega(n) = k\bigr\rbrace,
```

where $`\omega(n)`$ is the number of distinct prime divisors of $`n`$. (This sequence is OEIS A325864; note that $`g(0) = 0`$ by convention since $`n = 1`$ has no consecutive divisor pairs.)

**Erdős Problem #1100, Part (iii)** asks to determine the growth rate of $`g(k)`$. Known bounds are:
- Erdős–Simonovits [Er81h]: $`(\sqrt{2} + o(1))^k \lt g(k) \lt (2 - c)^k`$.
- Erdős–Tenenbaum [ErTe89, Theorem 1]: $`g(k) \le 3 \cdot (3 \cdot 2^{-2/3})^k`$ where $`3 \cdot 2^{-2/3} \approx 1.88988`$.
- Ross (June–August 2026 notes, Zenodo `20767146`, `20769000`, `21790847`): $`g(k) \gg \varphi^k / \sqrt{k}`$ ($`\varphi = (1+\sqrt{5})/2 \approx 1.61803`$) and the elementary binomial bound

  ```math
  g(k) \le R(k) := \min_{0 \le t \le k} \left(2\sum_{j=0}^{t} \binom{k}{j} + \sum_{j=0}^{k-2t-2} \binom{k}{j}\right).
  ```

**Scope and Honesty Notice:** This work proves **verified partial results** toward Part (iii) — exact certified values for $`k = 1 \dots 7`$, a strictly sharper uniform upper bound beating both [ErTe89] and Ross (2026) for every $`k \ge 1`$ (with exact zero duality gap in the 3-constraint asymptotic LP), and new explicit squarefree prime-product lower bounds for $`k = 8 \dots 14`$. **Part (iii) itself remains open**: determining the exponential growth rate (with $`\varphi \le \liminf_{k\to\infty} g(k)^{1/k} \le \limsup_{k\to\infty} g(k)^{1/k} \le 3 \cdot 2^{-2/3}`$) is not resolved here.

---

## 2. Summary of Main Results and Rigor Grades

Every claim below is labeled using the verification grades:
- **(a)** Elementary, self-contained rigorous proof;
- **(b)** Rigorous modulo a standard named theorem (explicitly identified);
- **(d)** Exact finite computation with zero floating-point trust (`int`, `__int128`, `fractions.Fraction`, and exact integer Farkas certificates).

| Result | Statement | Rigor Grade |
|---|---|---|
| **Theorem 1** | Prime-realizability equivalence: $`g(k) = \max_{C \in \mathcal{C}_k} \tau_\perp(C)`$ for all $`k \ge 1`$ | **(a)** upper bound; **(b)** equality modulo Prime Number Theorem |
| **Theorem 2** | Exact values $`g(1)=1,\  g(2)=2,\  g(3)=4,\  g(4)=7,\  g(5)=13,\  g(6)=22,\  g(7)=38`$ | **(a)** for $`k \le 4`$; **(a)+(d)** for $`k = 5, 6, 7`$ (zero-float exact integer primal + Farkas certification; no PNT required!) |
| **Theorem 3** | Linear-Ramp Dual Upper Bound $`U^*(k)`$ strictly improving both Erdős–Tenenbaum (1989) and Ross (2026) for every $`k \ge 1`$, exact for $`k = 1, 2, 3, 4`$, and asymptotically $`C_r^* \binom{k}{\lfloor k/3\rfloor}`$ with $`C_0^* = \frac{7}{2}`$, $`C_1^* = \frac{9}{2}`$, $`C_2^* = \frac{45}{8}`$ | **(a)** |
| **Theorem 4** | Exact zero duality gap of the 3-constraint asymptotic LP for all $`k \equiv 0, 1, 2 \pmod 3`$, proving that $`C_0^* = \frac{7}{2}`$, $`C_1^* = \frac{9}{2}`$, $`C_2^* = \frac{45}{8}`$ cannot be improved using left/right endpoint uniqueness and union injection alone | **(a)** |
| **Theorem 5** | Explicit squarefree prime-product lower-bound records for $`k = 8 \dots 14`$, including $`\tau_\perp \ge 357`$ at $`k = 12`$ (improving Ross 2026's $`293`$ by $`+64`$) and $`\tau_\perp \ge 807`$ at $`k = 14`$ | **(a)+(d)** |

---

## 3. Theorem 1: Hyperplane Arrangement Formulation and Prime Realizability

Let $`W_k = \lbrace w \in \mathbb{R}^k : 0 \lt w_1 \lt w_2 \lt \dots \lt w_k \rbrace`$ be the positive open Weyl cone. Define the central subset-sum hyperplane arrangement

```math
\mathcal{H}_k = \bigl\lbrace H_v : v \in \lbrace -1, 0, +1 \rbrace^k \setminus \lbrace 0 \rbrace\bigr\rbrace, \qquad H_v = \lbrace w \in \mathbb{R}^k : w \cdot v = 0 \rbrace.
```

An **open chamber** $`C \in \mathcal{C}_k`$ is a connected component of $`W_k \setminus \bigcup \mathcal{H}_k`$.

For any $`w \in C`$, the $`2^k`$ subset sums $`w(S) = \sum_{j \in S} w_j`$ ($`S \subseteq [k]`$) are pairwise distinct (otherwise $`w \cdot (\mathbf{1}_S - \mathbf{1}_T) = 0`$ for some $`S \ne T`$, contradicting $`w \notin \bigcup \mathcal{H}_k`$). Thus every point $`w \in C`$ induces the same strict total order $`\pi(C) = (S_0, S_1, \dots, S_{2^k - 1})`$ of $`2^{[k]}`$, and we define

```math
\tau_\perp(C) = \lvert\lbrace 0 \le i \le 2^k - 2 : S_i \cap S_{i+1} = \emptyset \rbrace\rvert.
```

**Theorem 1.** *For every integer $`k \ge 1`$:*
1. *(Grade (a)):* $`g(k) \le \max_{C \in \mathcal{C}_k} \tau_\perp(C)`$.
2. *(Grade (b), modulo the Prime Number Theorem):* Every open chamber $`C \in \mathcal{C}_k`$ is realized by infinitely many prime tuples $`p_1 \lt \dots \lt p_k`$, and consequently

   ```math
   g(k) = \max_{C \in \mathcal{C}_k} \tau_\perp(C).
   ```

*Proof.*
**Part 1 (Elementary upper bound):** Let $`n = p_1 p_2 \cdots p_k`$ be any squarefree integer with distinct primes $`p_1 \lt p_2 \lt \dots \lt p_k`$, and set $`w_j = \log p_j`$ for $`1 \le j \le k`$. Clearly $`0 \lt w_1 \lt \dots \lt w_k`$, so $`w \in W_k`$. For any two distinct subsets $`S, T \subseteq [k]`$, the Fundamental Theorem of Arithmetic implies $`\prod_{j \in S} p_j \ne \prod_{j \in T} p_j`$, hence $`w(S) \ne w(T)`$. Therefore $`w \in W_k \setminus \bigcup \mathcal{H}_k`$ lies in a unique open chamber $`C \in \mathcal{C}_k`$. Because $`\log`$ is strictly increasing on $`(0, \infty)`$, the sorted order of the divisors $`d_S = \prod_{j \in S} p_j`$ coincides with $`\pi(C)`$, and $`\gcd(d_S, d_T) = 1 \iff S \cap T = \emptyset`$. Thus $`\tau_\perp(n) = \tau_\perp(C) \le \max_{C' \in \mathcal{C}_k} \tau_\perp(C')`$.

**Part 2 (Prime realizability of every open chamber):** Let $`C \in \mathcal{C}_k`$ be any open chamber and choose $`w \in C`$. Since $`C`$ is open in $`\mathbb{R}^k`$, there exists $`\delta \gt 0`$ such that the $`\ell_\infty`$-ball $`B_\infty(w, \delta) \subset C`$. Fix any $`\varepsilon \gt 0`$ (e.g., $`\varepsilon = 1/2`$). By the Prime Number Theorem, $`\pi((1+\varepsilon)X) - \pi(X) \sim \varepsilon X / \log X \to \infty`$ as $`X \to \infty`$, so there exists $`X_0 \gt 0`$ such that every interval $`[X, (1+\varepsilon)X]`$ with $`X \ge X_0`$ contains a prime.

For any scaling parameter $`\alpha \gt 0`$ large enough that $`e^{\alpha w_1} \ge X_0`$ and $`\alpha \delta \gt \log(1 + \varepsilon)`$, pick for each $`j \in \lbrace 1, \dots, k \rbrace`$ a prime $`p_j \in [e^{\alpha w_j}, (1+\varepsilon) e^{\alpha w_j}]`$. Then

```math
0 \le \frac{\log p_j}{\alpha} - w_j \le \frac{\log(1+\varepsilon)}{\alpha} \lt \delta \qquad (1 \le j \le k).
```

Hence $`\alpha^{-1}(\log p_1, \dots, \log p_k) \in B_\infty(w, \delta) \subset C`$. Since $`C`$ is a cone, $`(\log p_1, \dots, \log p_k) \in C`$, which forces $`p_1 \lt \dots \lt p_k`$ (as $`C \subset W_k`$) and $`\tau_\perp(p_1 \cdots p_k) = \tau_\perp(C)`$. Varying $`\alpha \to \infty`$ produces infinitely many such squarefree integers. $`\blacksquare`$

---

## 4. Theorem 2: Exact Certification of $`g(1)`$ through $`g(7)`$

**Theorem 2 (Grade (a) for $`k \le 4`$; Grade (a)+(d) for $`k = 5, 6, 7`$).**

```math
g(1) = 1,\quad g(2) = 2,\quad g(3) = 4,\quad g(4) = 7,\quad g(5) = 13,\quad g(6) = 22,\quad g(7) = 38.
```

Notice that for $`k = 1 \dots 7`$, **the Prime Number Theorem is NOT needed**: the upper bounds follow from Part 1 of Theorem 1 (unique prime factorization alone) together with exact chamber certification, and the lower bounds are exhibited by explicit squarefree products of proven primes.

### 4.1 Explicit Squarefree Prime-Product Witnesses (Lower Bounds, Grade (a)+(d))

Every factor below is verified prime by exact trial division, and $`\tau_\perp(n)`$ is verified directly by generating all $`2^k`$ integer divisors of $`n`$, sorting them in exact integer arithmetic, and counting adjacent pairs with $`\gcd(d_i, d_{i+1}) = 1`$ (see `verify_1100.py` and `independent_check.py`):

| $`k`$ | Exact $`g(k)`$ | Explicit prime tuple $`p_1 \lt \dots \lt p_k`$ | Squarefree integer $`n = \prod p_i`$ | Primorial $`\tau_\perp(P_k)`$ |
|---:|---:|---|---:|---:|
| 1 | **1** | `[2]` | $`2`$ | $`1`$ |
| 2 | **2** | `[2, 3]` | $`6`$ | $`2`$ |
| 3 | **4** | `[2, 3, 5]` | $`30`$ | $`4`$ |
| 4 | **7** | `[2, 3, 5, 7]` | $`210`$ | $`7`$ |
| 5 | **13** | `[2, 5, 7, 13, 19]` | $`17{,}290`$ | $`12`$ (first failure!) |
| 6 | **22** | `[3, 7, 11, 41, 97, 179]` | $`164{,}444{,}973`$ | $`17`$ |
| 7 | **38** | `[5, 11, 19, 127, 359, 769, 1249]` | $`45{,}761{,}814{,}693{,}485`$ | $`29`$ |

### 4.2 Exact Chamber Enumeration for $`k = 1 \dots 6`$ (Upper Bounds, Grade (a)+(d))

We first establish two elementary structural lemmas justifying our exact BFS over $`\mathcal{C}_k`$:

**Lemma 2.1 (Wall-Flip Structure, Grade (a)).** *Let $`C \in \mathcal{C}_k`$ have ordering $`\pi = (S_0, \dots, S_{2^k - 1})`$, and let $`R(C)`$ be the set of distinct reduced difference vectors $`v_i = \mathbf{1}_{S_{i+1} \setminus S_i} - \mathbf{1}_{S_i \setminus S_{i+1}} \in \lbrace -1, 0, +1 \rbrace^k \setminus \lbrace 0 \rbrace`$ over adjacent pairs $`0 \le i \le 2^k - 2`$. Then:*
1. *$`C = \lbrace w \in W_k : v \cdot w \gt 0 \text{ for all } v \in R(C) \rbrace`$.*
2. *If $`C'`$ is adjacent to $`C`$ across a codimension-1 wall $`H_v`$ ($`v \in R(C)`$), then at any interior point $`p \in H_v \cap \overline{C} \cap \overline{C'}`$, no three distinct subsets can tie simultaneously (since $`\mathbf{1}_{S_3} - \mathbf{1}_{S_1} = \pm 2v`$ is impossible in $`\lbrace -1,0,+1 \rbrace^k`$). Hence every tied pair $`(S, T)`$ at $`p`$ is adjacent in $`\pi`$, these pairs are pairwise disjoint, and $`\pi(C')`$ is obtained from $`\pi(C)`$ by simultaneously swapping all adjacent pairs with reduced difference $`v`$.*
3. *A wall $`H_v`$ ($`v \in R(C)`$) separates $`C`$ from an adjacent chamber $`C' \subset W_k`$ if and only if the system $`(R(C) \setminus \lbrace v \rbrace) \cup \lbrace -v \rbrace`$ is feasible on $`W_k`$.*
4. *The wall-adjacency graph on $`\mathcal{C}_k`$ is connected (for any $`x \in C_1`$ and open ball $`B \subset C_2`$, $`W_k`$ is convex and the cone from $`x`$ over the finite union of codimension-2 intersections $`H_1 \cap H_2`$ cannot cover $`B`$; picking $`y \in B`$ outside that cone yields a segment $`[x, y] \subset W_k`$ crossing walls one at a time at interior points).*

*Proof of (3):* Necessity is immediate by picking $`w' \in C'`$ close to $`p \in H_v \cap \overline{C} \cap \overline{C'}`$. For sufficiency, let $`w_1 \in C`$ and let $`w_2 \in W_k`$ satisfy $`(R(C) \setminus \lbrace v \rbrace) \cup \lbrace -v \rbrace`$. On the segment $`w(t) = (1-t)w_1 + t w_2 \in W_k`$, every $`r \in R(C) \setminus \lbrace v \rbrace`$ satisfies $`r \cdot w(t) \gt 0`$ for all $`t \in [0, 1]`$, while $`v \cdot w(t^*) = 0`$ at a unique $`t^* \in (0, 1)`$. Thus $`w(t^* + \varepsilon)`$ for sufficiently small $`\varepsilon \gt 0`$ lies strictly in the chamber $`C'`$ whose ordering swaps all $`v`$-pairs of $`\pi(C)`$. $`\blacksquare`$

**Zero-Float Certification Protocol (`certify_exact.c`):**
Change coordinates to $`d_0 = w_1 \gt 0`$ and $`d_j = w_{j+1} - w_j \gt 0`$ ($`1 \le j \le k-1`$), so $`w \in W_k \iff d \gt 0`$ and every row $`r \cdot w \gt 0`$ becomes an integer row $`c \cdot d \gt 0`$ where $`c_j = \sum_{t=j}^{k-1} r_t`$. Together with the $`k`$ identity rows $`d_j \gt 0`$, feasibility of $`C d \gt 0`$ is certified with **zero floating-point trust**:
- **Feasible:** An explicit integer vector $`D \in \mathbb{Z}_{\gt 0}^k`$ is verified in exact `__int128` arithmetic to satisfy $`C D \gt 0`$, AND for every newly inserted chamber $`\pi'`$, its own integer witness $`W' \in \mathbb{Z}_{\gt 0}^k`$ is verified directly to sort all $`2^k`$ subset sums strictly to $`\pi'`$ with zero ties.
- **Infeasible:** By Gordan's Theorem (homogeneous Farkas Lemma), $`C d \gt 0`$ has no solution if and only if there exists $`\lambda \in \mathbb{Z}_{\ge 0}^m \setminus \lbrace 0 \rbrace`$ such that $`\lambda^T C = 0`$. Every rejected wall flip is backed by an explicit integer vector $`\lambda`$ verified in exact `__int128` arithmetic (for $`\lambda \ge 0`$, $`\sum \lambda_i \gt 0`$, $`\lambda^T C = 0`$, the existence of $`d`$ with $`C d \gt 0`$ yields the immediate contradiction $`0 = (\lambda^T C) d = \lambda^T(Cd) \gt 0`$).
- Note that floating-point simplex is used **only** as an untrusted oracle to propose either a primal candidate or a dual support (extracted via exact integer row-echelon nullspace + Carathéodory support reduction), with an exact `__int128` rational simplex fallback if the oracle ever fails.

Starting from the binary-weight chamber $`W = (1, 2, 4, \dots, 2^{k-1})`$ ($`\pi = (0, 1, \dots, 2^k - 1)`$), `certify_exact.c` certifies:

| $`k`$ | Certified $`\lvert \mathcal{C}_k \rvert`$ (OEIS A009997) | Certified $`g(k)`$ | Optimal chambers |
|---:|---:|---:|---:|
| 1 | 1 | **1** | 1 |
| 2 | 1 | **2** | 1 |
| 3 | 2 | **4** | 1 |
| 4 | 14 | **7** | 3 |
| 5 | 516 | **13** | 4 |
| 6 | 124,187 | **22** | 66 |

Cumulative $`k = 1 \dots 6`$ zero-float certificates verified: **249,430** exact primal witnesses, **690,094** exact integer Farkas certificates, **0** fallbacks, **0** uncertified decisions. Independently, `independent_check.py` re-enumerates $`k = 1 \dots 5`$ in pure-Python `Fraction` arithmetic and reproduces `[1, 1, 2, 14, 516]` and `[1, 2, 4, 7, 13]`.

### 4.3 Exact Certification of $`g(7) = 38`$ (Grade (a)+(d))

Directly enumerating all $`k = 7`$ chambers ($`|\mathcal{C}_7| = 264{,}282{,}062`$, OEIS A009997) is unnecessary. Instead, we exploit the exact projection $`\mathcal{C}_7 \to \mathcal{C}_6`$ and palindromic complement symmetry:

**Lemma 2.2 (Palindromic Half-Merge Reduction, Grade (a)).** *Let $`w \in C_7 \in \mathcal{C}_7`$, and let $`C_6 \in \mathcal{C}_6`$ be the unique chamber containing $`(w_1, \dots, w_6)`$, with ordering $`\pi_6 = (A_0, \dots, A_{63})`$ of $`2^{[6]}`$. Let $`\pi_7 = (B_0, \dots, B_{127})`$ be the ordering of $`C_7`$. Then:*
1. *(Complement symmetry):* For every $`0 \le t \le 127`$, $`B_{127 - t} = [7] \setminus B_t`$ (since $`w(S) + w([7]\setminus S) = w([7])`$ is constant).
2. *(Exact half-merge score):* The first half $`(B_0, \dots, B_{63})`$ is an interleaving of a prefix $`L_0[0 \dots i-1]`$ of $`L_0 = (A_0, \dots, A_{63})`$ and a prefix $`L_1[0 \dots j-1]`$ of $`L_1 = (A_0 \cup \lbrace 7 \rbrace, \dots, A_{63} \cup \lbrace 7 \rbrace)`$ with $`i + j = 64`$, and

   ```math
   \tau_\perp(\pi_7) = 1 + \sum_{t=0}^{62} \Bigl(\mathbf{1}[B_t \cap B_{t+1} = \emptyset] + \mathbf{1}[B_t \cup B_{t+1} = [7]]\Bigr).
   ```

   *(Proof:* The midpoint pair $`(B_{63}, B_{64}) = (B_{63}, [7]\setminus B_{63})`$ is always disjoint ($`+1`$). For each $`0 \le t \le 62`$, the mirror pair $`(B_{126-t}, B_{127-t}) = ([7]\setminus B_{t+1}, [7]\setminus B_t)`$ is disjoint if and only if $`B_t \cup B_{t+1} = [7]`$.)
3. *(Necessary monotonicity from $`w_7 \gt w_6 \gt 0`$):* For every $`0 \le j \le 63`$, emitting $`L_1[j] = A_j \cup \lbrace 7 \rbrace`$ requires $`A_j`$ to have already appeared in $`L_0`$ (so $`i \ge j + 1`$), and whenever $`6 \notin A_j`$, $`w(A_j \cup \lbrace 7 \rbrace) \gt w(A_j \cup \lbrace 6 \rbrace)`$ requires $`A_j \cup \lbrace 6 \rbrace`$ to have already appeared in $`L_0`$ (so $`i \ge \mathrm{pos}_{\pi_6}(A_j \cup \lbrace 6 \rbrace) + 1`$). Furthermore, at $`s = i + j = 64`$, if $`B_{63} = L_0[i-1]`$ then $`B_{64} = [7] \setminus B_{63} = ([6] \setminus A_{i-1}) \cup \lbrace 7 \rbrace = A_{64-i} \cup \lbrace 7 \rbrace = L_1[j]`$ (using palindromy of $`\pi_6`$: $`A_{63-r} = [6]\setminus A_r`$), so $`L_1[j]`$ must be legal at $`i`$ ($`j \lt 64`$ and $`i \ge \mathrm{min\_i}[j+1]`$); if $`B_{63} = L_1[j-1]`$, then $`B_{64} = L_0[i]`$ requires $`i \lt 64`$.

**Exhaustive Branch-and-Bound Proof of $`g(7) \le 38`$:**
For each of the 124,187 certified parent chambers $`\pi_6 \in \mathcal{C}_6`$:
1. Compute the exact backward dynamic-programming suffix bound $`\mathrm{suf}[i][j][\mathrm{last}]`$ over all legal $`(i, j)`$ with $`i + j \le 64`$. Because this relaxes the linear realizability constraints while keeping all legal interleavings, $`\mathrm{suf}[1][0][0] \lt 39`$ immediately proves $`\tau_\perp(C_7) \le 38`$ for every $`C_7`$ projecting to $`\pi_6`$.
   - **122,528 of 124,187** parent chambers (98.66%) are eliminated purely by this exact integer DP!
2. For the remaining **1,659** parent chambers, DFS explores all legal half-merges $`(B_0, \dots, B_{63})`$ whose exact DP upper bound reaches $`\ge 39`$. At depths $`s \in \lbrace 28, 44, 54 \rbrace`$ and at leaves $`s = 64`$, we assemble a subset of **necessary** strict linear inequalities (the 63 adjacent-pair inequalities of $`\pi_6`$, the cross-list adjacent-pair inequalities of $`B_0 \lt \dots \lt B_{s-1}`$, the Weyl cone $`d \gt 0`$, and at $`s = 64`$ the midpoint inequality $`w([7] \setminus B_{63}) - w(B_{63}) \gt 0`$).
   - **Every single LP-pruned branch** is certified infeasible by an **exact integer Farkas certificate** verified in `__int128` arithmetic.
   - Results across all 124,187 parent chambers at target $`\ge 39`$: **145,446** LP calls, **960** leaves reached, **139,938** exact integer Farkas certificates verified, **5,508** exact primal witnesses (at intermediate depths, continuing recursion), **0** leaves feasible, **0** exact-simplex fallbacks, elapsed time **10.82s**.
3. **Built-in negative controls (`certify_exact.c`):** Lowering the target from 39 to 38 immediately recovers a certified integer witness attaining $`\tau_\perp = 38`$, and tampering with any Farkas certificate is immediately rejected.

Combining $`g(7) \le 38`$ with the explicit squarefree prime witness $`n = 5 \cdot 11 \cdot 19 \cdot 127 \cdot 359 \cdot 769 \cdot 1249`$ ($`\tau_\perp(n) = 38`$) completes the proof of $`g(7) = 38`$. $`\blacksquare`$

---

## 5. Theorem 3: Sharp Linear-Ramp Dual Upper Bound for All $`k \ge 1`$

Let $`n = p_1 \cdots p_k`$ ($`p_1 \lt \dots \lt p_k`$) be any squarefree integer with $`\omega(n) = k \ge 1`$, and identify each divisor $`d_i`$ with its subset $`S_i \subseteq [k]`$. Let $`\mathcal{P} = \lbrace (S_i, S_{i+1}) : 1 \le i \le 2^k - 1,\  S_i \cap S_{i+1} = \emptyset \rbrace`$, so $`|\mathcal{P}| = \tau_\perp(n)`$, and let

```math
N(a, b) = \lvert\lbrace (S, T) \in \mathcal{P} : |S| = a,\quad |T| = b \rbrace\rvert \qquad (0 \le a, b \le k).
```

**Lemma 3.1 (Pair-Cardinality Constraints, Grade (a)).**
1. *(Boundary pairs):* Since $`S_1 = \emptyset`$ and $`S_2 = \lbrace 1 \rbrace`$, we have $`N(0, 1) = 1`$, $`N(0, b) = 0`$ for $`b \ne 1`$, $`N(a, 0) = 0`$ for all $`a`$, and $`N(a, b) = 0`$ whenever $`a + b \gt k`$ (as $`S \cap T = \emptyset \implies |S| + |T| = |S \cup T| \le k`$).
2. *(Left-endpoint uniqueness):* For every $`1 \le a \le k - 1`$, $`\sum_{b=1}^{k-a} N(a, b) \le \binom{k}{a}`$.
3. *(Right-endpoint uniqueness with singleton saving):* Since $`\lbrace 1 \rbrace`$ is already used as the right endpoint of $`(\emptyset, \lbrace 1 \rbrace)`$,

   ```math
   \sum_{a=1}^{k-1} N(a, 1) \le \binom{k}{1} - 1, \qquad \sum_{a=1}^{k-b} N(a, b) \le \binom{k}{b} \quad (2 \le b \le k - 1).
   ```

4. *(Union injection [ErTe89]):* The map $`(S_i, S_{i+1}) \mapsto S_i \cup S_{i+1}`$ is injective on $`\mathcal{P}`$. Indeed, if $`i \lt j`$ and $`S_i \cup S_{i+1} = S_j \cup S_{j+1} = U`$, then $`S_i \cap S_{i+1} = S_j \cap S_{j+1} = \emptyset`$ implies $`d_i d_{i+1} = \prod_{p \in U} p = d_j d_{j+1}`$, contradicting $`d_i \lt d_{i+1} \le d_j \lt d_{j+1}`$. Consequently, for every $`2 \le u \le k`$,

   ```math
   \sum_{\substack{a, b \ge 1 \\ a + b = u}} N(a, b) \le \binom{k}{u}.
   ```

**Theorem 3 (Linear-Ramp Dual Upper Bound, Grade (a)).** *For every integer $`k \ge 1`$, every integer $`t \in \mathbb{Z}`$, and every real number $`L \gt 0`$, define $`\mathrm{clamp}(x) = \min(1, \max(0, x))`$ and*

```math
y_a = \mathrm{clamp}\left(\frac{t - a}{L}\right) \quad (1 \le a \le k-1), \qquad w_u = \mathrm{clamp}\left(1 - \frac{2t - u}{L}\right) \quad (2 \le u \le k).
```

*Then (with $`y_1 := 0`$ when $`k = 1`$):*

```math
g(k) \le U(k; t, L) := \left\lfloor 1 - y_1 + 2\sum_{a=1}^{k-1} y_a \binom{k}{a} + \sum_{u=2}^{k} w_u \binom{k}{u} \right\rfloor.
```

*In particular, setting $`U^*(k) = \min_{t \in \mathbb{Z},\  L \in \lbrace 1, 2, 3, 4 \rbrace} U(k; t, L)`$:*
1. *(Exactness for $`k \le 4`$):* $`U^*(1) = 1 = g(1)`$, $`U^*(2) = 2 = g(2)`$, $`U^*(3) = 4 = g(3)`$, and $`U^*(4) = 7 = g(4)`$.
2. *(Strict improvement over Ross 2026 for ALL $`k \ge 1`$):* $`U^*(k) \le R(k) - 1 \lt R(k)`$ for every integer $`k \ge 1`$.
3. *(Strict improvement over Erdős–Tenenbaum 1989 for ALL $`k \ge 1`$):* $`U^*(k) \lt 2(3 \cdot 2^{-2/3})^k \lt 3(3 \cdot 2^{-2/3})^k`$ for every integer $`k \ge 1`$.
4. *(Sharp residue-class asymptotics):* Write $`k = 3m + r`$ with $`m = \lfloor k/3 \rfloor`$ and $`r \in \lbrace 0, 1, 2 \rbrace`$. Choosing $`(t, L) = (m+1, 3)`$ for $`r = 0`$, $`(m+1, 2)`$ for $`r = 1`$, and $`(m+2, 4)`$ for $`r = 2`$ gives, as $`k \to \infty`$:

   ```math
   g(k) \le \bigl(C_r^* + o(1)\bigr)\binom{k}{\lfloor k/3 \rfloor}, \qquad C_0^* = \frac{7}{2},\quad C_1^* = \frac{9}{2},\quad C_2^* = \frac{45}{8},
   ```

   improving Ross's asymptotic constants $`(4, 5, 6)`$ by **12.5%**, **10.0%**, and **6.25%** respectively. On the uniform Stirling scale $`k^{-1/2}(3\cdot 2^{-2/3})^k`$ (since $`\binom{3m+r}{m} \sim \frac{3}{2\sqrt{\pi k}} 2^{-r/3} (3\cdot 2^{-2/3})^k`$), this yields

   ```math
   g(k) \le \left(\frac{27}{2^{7/3}\sqrt{\pi}} + o(1)\right) k^{-1/2}\left(3 \cdot 2^{-2/3}\right)^k \approx (3.02263 + o(1))\  k^{-1/2}\left(3 \cdot 2^{-2/3}\right)^k.
   ```

*Proof.*
**Step 1 (Dual feasibility in 2 lines):** Let $`a, b \ge 1`$ with $`a + b \le k`$. If $`y_a = 1`$ or $`y_b = 1`$, then $`y_a + y_b + w_{a+b} \ge 1`$ immediately since $`y, w \ge 0`$. Otherwise $`y_a \lt 1`$ and $`y_b \lt 1`$, which implies $`y_a = \max(0, (t-a)/L) \ge (t-a)/L`$ and $`y_b \ge (t-b)/L`$, hence $`y_a + y_b \ge (2t - a - b)/L`$. Since $`w_{a+b} = \mathrm{clamp}(1 - (2t-a-b)/L) \ge 1 - (2t-a-b)/L`$ whenever $`2t - a - b \ge 0`$ (and $`w_{a+b} = 1`$ whenever $`2t - a - b \le 0`$), we obtain

```math
y_a + y_b + w_{a+b} \ge 1 \qquad \text{for all } a, b \ge 1 \text{ with } a + b \le k.
```

**Step 2 (Weak duality):** Summing over all $`a, b \ge 1`$ with $`a + b \le k`$ and applying Lemma 3.1:

```math
\tau_\perp(n) = 1 + \sum_{a, b \ge 1} N(a, b) \le 1 + \sum_{a, b \ge 1} (y_a + y_b + w_{a+b}) N(a, b)
```

```math
= 1 + \sum_{a=1}^{k-1} y_a \sum_{b=1}^{k-a} N(a, b) + \sum_{b=1}^{k-1} y_b \sum_{a=1}^{k-b} N(a, b) + \sum_{u=2}^{k} w_u \sum_{a+b=u} N(a, b)
```

```math
\le 1 - y_1 + 2\sum_{a=1}^{k-1} y_a \binom{k}{a} + \sum_{u=2}^{k} w_u \binom{k}{u}.
```

Since $`\tau_\perp(n) \in \mathbb{Z}`$, taking the floor gives $`\tau_\perp(n) \le U(k; t, L)`$.

**Step 3 (Exactness for $`k \le 4`$):**
- $`k = 1`$: $`(t, L) = (0, 1)`$ gives $`U = 1`$.
- $`k = 2`$: $`(t, L) = (0, 1)`$ gives $`y_1 = 0, w_2 = 1`$, $`U = 1 + 1 = 2`$.
- $`k = 3`$: $`(t, L) = (2, 2)`$ gives $`y_1 = 1/2, y_2 = 0, w_2 = 0, w_3 = 1/2`$, $`U = \lfloor 1 - \frac{1}{2} + 2(\frac{1}{2})(3) + \frac{1}{2}(1) \rfloor = 4`$.
- $`k = 4`$: $`(t, L) = (2, 2)`$ gives $`y_1 = 1/2, y_2 = y_3 = 0, w_2 = 0, w_3 = 1/2, w_4 = 1`$, $`U = \lfloor 1 - \frac{1}{2} + 2(\frac{1}{2})(4) + \frac{1}{2}(4) + 1(1) \rfloor = \lfloor 7.5 \rfloor = 7`$.

**Step 4 (Strict improvement over Ross 2026 for all $`k \ge 1`$):** For any $`0 \le t_0 \le k`$, set $`L = 1`$ and $`t = t_0 + 1`$. Then $`y_a = 1`$ for $`1 \le a \le \min(t_0, k-1)`$ and $`0`$ for $`a \gt t_0`$, while $`w_u = 1`$ for $`u \ge 2t_0 + 2`$ and $`0`$ for $`u \le 2t_0 + 1`$. Using $`\sum_{u=2t_0+2}^k \binom{k}{u} = \sum_{j=0}^{k-2t_0-2} \binom{k}{j}`$ and $`2\sum_{j=0}^{t_0} \binom{k}{j} = 2 + 2\sum_{a=1}^{t_0} \binom{k}{a} \ge 2 + 2\sum_{a=1}^{\min(t_0, k-1)} \binom{k}{a}`$, we obtain

```math
U(k; t_0 + 1, 1) \le (1 - y_1) + 2\sum_{a=1}^{t_0} \binom{k}{a} + \sum_{j=0}^{k-2t_0-2} \binom{k}{j} = \left(2\sum_{j=0}^{t_0} \binom{k}{j} + \sum_{j=0}^{k-2t_0-2} \binom{k}{j}\right) - 1 - y_1.
```

Choosing $`t_0 \in \lbrace 0, \dots, k \rbrace`$ that attains the minimum $`R(k)`$ gives $`U^*(k) \le U(k; t_0+1, 1) \le R(k) - 1 \lt R(k)`$.

**Step 5 (Uniform bound below Erdős–Tenenbaum 1989 for all $`k \ge 1`$):** For $`k = 1`$ and $`k = 2`$, directly $`U^*(1) = 1 \lt 2(3\cdot 2^{-2/3})`$ and $`U^*(2) = 2 \lt 2(3\cdot 2^{-2/3})^2`$. Now let $`k \ge 3`$ (so $`m = \lfloor k/3 \rfloor \ge 1`$). For any $`0 \le s \lt k`$, taking $`x = 1/2`$ gives $`\sum_{j=0}^{s} \binom{k}{j} \le 2^s \sum_{j=0}^s \binom{k}{j} 2^{-j} \lt 2^s (3/2)^k = 2^{s-k} 3^k`$. Applying Step 4 with $`L = 1`$ and $`t_0 = m - 1`$ for $`k = 3m`$, and $`t_0 = m`$ for $`k = 3m + 1, 3m + 2`$ (all upper limits satisfy $`0 \le s \lt k`$ since $`m \ge 1`$), yields:
- $`k = 3m`$: $`U^*(k) \lt (2 \cdot 2^{(m-1) - 3m} + 2^{m - 3m}) 3^{3m} = 2 \cdot 2^{-2m} 3^{3m} = 2 (3 \cdot 2^{-2/3})^k`$.
- $`k = 3m+1`$: $`U^*(k) \lt (2 \cdot 2^{m - (3m+1)} + 2^{m-1 - (3m+1)}) 3^{3m+1} = \frac{5}{4} 2^{2/3} (3 \cdot 2^{-2/3})^k \lt 2 (3 \cdot 2^{-2/3})^k`$.
- $`k = 3m+2`$: $`U^*(k) \lt (2 \cdot 2^{m - (3m+2)} + 2^{m - (3m+2)}) 3^{3m+2} = \frac{3}{4} 2^{4/3} (3 \cdot 2^{-2/3})^k \lt 2 (3 \cdot 2^{-2/3})^k`$.

**Step 6 (Sharp residue-class asymptotics):** Write $`k = 3m + r`$ ($`r \in \lbrace 0, 1, 2 \rbrace`$). For every fixed integer $`c \in \mathbb{Z}`$, $`\binom{k}{m+c} / \binom{k}{m} \to 2^c`$ as $`m \to \infty`$, and by dominated convergence (since $`\binom{k}{j-1}/\binom{k}{j} = j/(k-j+1) \le 1/2`$ for all $`j \le m`$, and $`\binom{k}{m+c}/\binom{k}{m}`$ decays geometrically for $`c \to -\infty`$), $`\sum_{a=1}^{m+c} \binom{k}{a} / \binom{k}{m} \to \sum_{i \le c} 2^i = 2^{c+1}`$. Similarly, using $`\binom{k}{2m + d} = \binom{k}{m + r - d}`$, $`\sum_{u = 2m + d}^{k} \binom{k}{u} / \binom{k}{m} \to 2^{r - d + 1}`$. Evaluating the three explicit choices:
- **$`r = 0`$, $`(t, L) = (m+1, 3)`$:** $`y_a = 1`$ ($`a \le m-2`$), $`y_{m-1} = \frac{2}{3}`$, $`y_m = \frac{1}{3}`$; $`w_{2m} = \frac{1}{3}`$, $`w_{2m+1} = \frac{2}{3}`$, $`w_u = 1`$ ($`u \ge 2m+2`$).

  ```math
  \frac{U(3m; m+1, 3)}{\binom{3m}{m}} \longrightarrow 2\left(2^{-1} + \frac{2}{3}\cdot 2^{-1} + \frac{1}{3}\cdot 2^0\right) + \left(\frac{1}{3}\cdot 2^0 + \frac{2}{3}\cdot 2^{-1} + 2^{-1}\right) = \frac{7}{3} + \frac{7}{6} = \frac{7}{2}.
  ```

- **$`r = 1`$, $`(t, L) = (m+1, 2)`$:** $`y_a = 1`$ ($`a \le m-1`$), $`y_m = \frac{1}{2}`$; $`w_{2m+1} = \frac{1}{2}`$, $`w_u = 1`$ ($`u \ge 2m+2`$).

  ```math
  \frac{U(3m+1; m+1, 2)}{\binom{3m+1}{m}} \longrightarrow 2\left(2^0 + \frac{1}{2}\cdot 2^0\right) + \left(\frac{1}{2}\cdot 2^0 + 2^0\right) = 3 + \frac{3}{2} = \frac{9}{2}.
  ```

- **$`r = 2`$, $`(t, L) = (m+2, 4)`$:** $`y_a = 1`$ ($`a \le m-2`$), $`y_{m-1} = \frac{3}{4}`$, $`y_m = \frac{1}{2}`$, $`y_{m+1} = \frac{1}{4}`$; $`w_{2m+1} = \frac{1}{4}`$, $`w_{2m+2} = \frac{1}{2}`$, $`w_{2m+3} = \frac{3}{4}`$, $`w_u = 1`$ ($`u \ge 2m+4`$).

  ```math
  \frac{U(3m+2; m+2, 4)}{\binom{3m+2}{m}} \longrightarrow 2\left(2^{-1} + \frac{3}{4}\cdot 2^{-1} + \frac{1}{2}\cdot 2^0 + \frac{1}{4}\cdot 2^1\right) + \left(\frac{1}{4}\cdot 2^1 + \frac{1}{2}\cdot 2^0 + \frac{3}{4}\cdot 2^{-1} + 2^{-1}\right) = \frac{15}{4} + \frac{15}{8} = \frac{45}{8}.
  ```

Finally, by Stirling's formula,

```math
\binom{3m}{m} \sim \frac{\sqrt{6\pi m}}{\sqrt{2\pi m}\sqrt{4\pi m}} \left(\frac{27}{4}\right)^m = \frac{\sqrt{3}}{2\sqrt{\pi m}} \left(3 \cdot 2^{-2/3}\right)^{3m} = \frac{3}{2\sqrt{\pi k}}\left(3 \cdot 2^{-2/3}\right)^k,
```

and $`\binom{3m+r}{m} \sim (3/2)^r \binom{3m}{m} \sim 2^{-r/3} \frac{3}{2\sqrt{\pi k}}(3\cdot 2^{-2/3})^{3m+r}`$. Thus the three leading constants in front of $`k^{-1/2}(3\cdot 2^{-2/3})^k`$ are $`\frac{21}{4\sqrt{\pi}} \approx 2.96200`$ ($`r=0`$), $`\frac{27}{2^{7/3}\sqrt{\pi}} \approx 3.02263`$ ($`r=1`$), and $`\frac{135}{2^{14/3}\sqrt{\pi}} \approx 2.99883`$ ($`r=2`$), with maximum $`\frac{27}{2^{7/3}\sqrt{\pi}}`$. $`\blacksquare`$

---

## 6. Theorem 4: Exact Zero Duality Gap of the 3-Constraint Asymptotic LP

A natural question is whether a more intricate dual vector $`(y_a, z_b, w_u)`$ could further reduce $`C_r^*`$ using the same three constraint families of Lemma 3.1. We prove that the answer is **no**.

Consider the limiting infinite linear program $`\mathrm{LP}_r`$ ($`r \in \lbrace 0, 1, 2 \rbrace`$) in variables $`x_{a,b} \ge 0`$ ($`a, b \in \mathbb{Z}`$, representing $`N(m+a, m+b)/\binom{k}{m}`$):

```math
\mathrm{OPT}_r = \sup \sum_{a, b \in \mathbb{Z}} x_{a, b} \quad \text{s.t.}\quad \sum_b x_{a,b} \le 2^a,\quad \sum_a x_{a,b} \le 2^b,\quad \sum_{a+b=c} x_{a,b} \le 2^{r-c}.
```

**Theorem 4 (Exact Optimality / Zero Duality Gap, Grade (a)).** *For each $`r \in \lbrace 0, 1, 2 \rbrace`$,*

```math
\mathrm{OPT}_0 = \frac{7}{2},\qquad \mathrm{OPT}_1 = \frac{9}{2},\qquad \mathrm{OPT}_2 = \frac{45}{8}.
```

*Proof.* The upper bounds $`\mathrm{OPT}_r \le C_r^*`$ follow from weak duality with the linear-ramp dual vectors of Theorem 3. For the matching lower bounds, we exhibit explicit feasible primal packings $`x_{a,b} \ge 0`$ attaining $`C_r^*`$ (verified in exact `Fraction` arithmetic in `verify_1100.py` and `independent_check.py`):

Each packing decomposes into three disjoint index regions: (i) a small-index tail $`x_{a, B} = x_{B, a} = 2^a`$ ($`a \le -2`$, contributing $`\sum_{a \le -2} 2 \cdot 2^a = 1`$, using $`\frac{1}{2}`$ of row $`B`$ and $`\frac{1}{2}`$ of column $`B`$, and $`2^{a+1}`$ on antidiagonal $`a+B`$, which alone satisfies $`2^{a+1} \le 2^{r-a-B}`$ for all $`a \le -2`$ since $`-3 \le r - B`$; at the boundary antidiagonal $`c = B - 2`$, its contribution $`2^{-1}`$ combines with core mass without exceeding $`2^{r-c}`$), (ii) a large-antidiagonal tail $`x_{D, c-D} = 2^{r-c}`$ ($`c \ge C_0`$, contributing $`2^{r - C_0 + 1}`$, using $`2^{r-C_0+1}`$ of row $`D`$ and $`2^{r-c} \le 2^{c-D}`$ on column $`c - D`$), and (iii) a finite core on $`a, b \gt -2`$, $`a+b \lt C_0`$:

- **$`r = 0`$ ($`B = 1, C_0 = 2, D = 1`$; tails contribute $`1 + \frac{1}{2} = \frac{3}{2}`$):**
  Core $`x_{-1,0} = x_{0,-1} = x_{-1,1} = x_{1,-1} = x_{0,1} = x_{1,0} = \frac{1}{4}`$, $`x_{0,0} = \frac{1}{2}`$ (core sum $`= 2`$). Total $`= \frac{7}{2}`$.
- **$`r = 1`$ ($`B = 2, C_0 = 3, D = 2`$; tails contribute $`1 + \frac{1}{2} = \frac{3}{2}`$):**
  Core $`x_{-1,1} = x_{1,-1} = x_{0,0} = x_{0,1} = x_{1,0} = x_{1,1} = \frac{1}{2}`$ (core sum $`= 3`$; note antidiagonal $`c = 0`$ is tight at $`\frac{1}{2} + \frac{3}{2} = 2`$). Total $`= \frac{9}{2}`$.
- **$`r = 2`$ ($`B = 2, C_0 = 4, D = 2`$; tails contribute $`1 + \frac{1}{2} = \frac{3}{2}`$):**
  Core $`x_{-1,1} = x_{1,-1} = x_{-1,2} = x_{2,-1} = x_{1,2} = x_{2,1} = \frac{1}{4}`$, $`x_{0,0} = x_{0,2} = x_{2,0} = \frac{1}{8}`$, $`x_{0,1} = x_{1,0} = x_{1,1} = \frac{3}{4}`$ (core sum $`= \frac{33}{8}`$). Total $`= \frac{45}{8}`$.

Every row, column, and antidiagonal capacity (including combined tail + core sums) is directly checked to hold in exact rational arithmetic. $`\blacksquare`$

**Structural implication:** Any future improvement to the exponential base $`3 \cdot 2^{-2/3} \approx 1.88988`$ (or even to the leading constants $`C_r^*`$ in front of $`\binom{k}{\lfloor k/3 \rfloor}`$) MUST go beyond pair-cardinality uniqueness and union injection, incorporating genuine order-theoretic or additive obstructions among subset sums near $`\frac{1}{3}\sum w_j`$.

---

## 7. Theorem 5: Explicit Squarefree Prime-Product Lower Bounds for $`k = 8 \dots 14`$

**Theorem 5 (Grade (a)+(d)).** *The following explicit squarefree prime products $`n = \prod_{i=1}^k p_i`$ (all factors proven prime by trial division; $`\tau_\perp(n)`$ computed directly by exact integer divisor sorting and $`\gcd`$) establish the lower bounds:*

| $`k`$ | Verified lower bound $`g(k) \ge`$ | Explicit prime tuple $`p_1 \lt \dots \lt p_k`$ | $`(\tau_\perp(n))^{1/k}`$ |
|---:|---:|---|---:|
| 8 | **61** | `[67, 101, 227, 409, 727, 1907, 4937, 9293]` | 1.6717 |
| 9 | **96** | `[67, 163, 823, 1259, 2371, 4357, 8941, 25867, 34739]` | 1.6606 |
| 10 | **148** | `[163, 349, 431, 1109, 3769, 5503, 7247, 16073, 26557, 316991]` | 1.6483 |
| 11 | **227** | `[991, 4049, 8017, 14143, 43517, 70079, 149119, 315617, 840491, 2239847, 5088529]` | 1.6375 |
| 12 | **357** | `[163, 1217, 1753, 13417, 35969, 48179, 97649, 174527, 227053, 637657, 3208021, 5446789]` | 1.6320 |
| 13 | **523** | `[109, 2137, 8287, 11987, 18307, 65287, 107473, 123001, 191899, 1765469, 3520991, 4166417, 8609963]` | 1.6185 |
| 14 | **807** | `[149, 547, 727, 1237, 1949, 2917, 3163, 8017, 9829, 23087, 33161, 48847, 74489, 86629]` | 1.6130 |

At $`k = 12`$, the witness achieves $`\tau_\perp(n) = 357`$, improving Ross's published `floor_search` record of $`293`$ by $`+64`$ ($`+21.8\%`$).

---

## 8. What Remains Open

1. **Exact exponential growth rate of $`g(k)`$:** Currently $`\varphi \le \liminf_{k\to\infty} g(k)^{1/k} \le \limsup_{k\to\infty} g(k)^{1/k} \le 3\cdot 2^{-2/3}`$ ($`[1.61803\dots, 1.88988\dots]`$); even the existence of $`\lim_{k\to\infty} g(k)^{1/k}`$ is unproved. Our exact values $`g(1..7) = [1, 2, 4, 7, 13, 22, 38]`$ have consecutive ratios $`g(k)/g(k-1) \in [1.69, 2.00]`$ (and our heuristic lower bounds for $`k = 8 \dots 14`$ have ratios in $`[1.46, 1.61]`$); whether $`\limsup g(k)^{1/k} = \varphi`$ or strictly exceeds $`\varphi`$ remains open.
2. **Exact value $`g(8)`$:** Our lower bound is $`g(8) \ge 61`$ and Theorem 3 gives $`g(8) \le 103`$. Extending our palindromic DP + Farkas branch-and-bound to $`k = 8`$ over $`|\mathcal{C}_7| = 264{,}282{,}062`$ parent chambers is computationally feasible on a cluster but beyond single-core seconds.
3. **Breaking the $`3 \cdot 2^{-2/3}`$ exponential base:** By Theorem 4, breaking $`3 \cdot 2^{-2/3}`$ requires constraints beyond left/right endpoint uniqueness and union injection.
