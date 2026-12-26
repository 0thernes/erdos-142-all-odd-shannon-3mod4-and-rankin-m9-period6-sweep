# Mathematical Statement Fidelity Audit (`STATEMENT_FIDELITY.md`)

**Repository:** `0thernes/erdos-142-all-odd-shannon-3mod4-and-rankin-m9-period6-sweep`  
**Toolchain:** `leanprover/lean4:v4.36.0` (Zero Mathlib, `0 sorry`, `0 native_decide`, `autoImplicit = false`)

This audit verifies that every formal Lean 4 definition and theorem faithfully encodes the literal textbook/literature mathematical statement without vacuous preconditions, hidden encoding tricks, or silent weakenings.

---

## 1. Pillar 1 — Odd-Cycle Strong Product & Shannon Capacity (`Wave9Apex.ShannonAllOdd`)

| Textbook Concept | Formal Lean Definition | Fidelity Check |
|---|---|---|
| Adjacency or equality in $C_n$ ($\mathbb{Z}/n\mathbb{Z}$) | `CycleNear n a b := a.val = b.val ∨ (a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val` | Exact closed neighborhood in the cyclic graph $C_n$ on `Fin n`. |
| Independent set of size $M$ in strong power $C_n^{\boxtimes D}$ | `HasCycleStrongPowIndep n D M := ∃ enc : Fin M → (Fin D → Fin n), ∀ i j, i ≠ j → ¬ (∀ t, CycleNear n (enc i t) (enc j t))` | Two codewords are non-adjacent in the strong product $C_n^{\boxtimes D}$ iff they are distinct and NOT `CycleNear` in at least one coordinate $t \in \mathrm{Fin}\;D$. Since `CycleNear` is reflexive, injectivity of `enc` follows automatically from `i ≠ j → ¬ ∀ t, CycleNear ...`. |
| Hales (1973) odd-cycle $D=8$ baseline for $C_{2m+1}$ | `(m * m + m / 2) ^ 4 < S` | Hales proves $\alpha(C_{2m+1}^{\boxtimes 2}) \ge m^2 + \lfloor m/2 \rfloor$, hence $\alpha(C_{2m+1}^{\boxtimes 8}) \ge (m^2 + \lfloor m/2 \rfloor)^4$. Strict inequality `^ 4 < S` implies $\Theta(C_{2m+1}) \ge S^{1/8} > (m^2 + \lfloor m/2 \rfloor)^{1/2}$. |
| Uniform 6-decimal lower bound $\Theta(C_{4q+3}) > 2q + 1.327577$ | `(2000000 * q + 1327577) ^ 8 < 10 ^ 48 * shannon3Mod4_bern q` | Exact cleared-denominator integer equivalence to $(2q + 1.327577)^8 < \alpha(C_{4q+3}^{\boxtimes 8})$ since $(10^6)^8 = 10^{48}$. Paired with `next_millionth_fails_3mod4_univ_12m` proving `327578` fails at $q=7$ ($C_{31}$), confirming sharpness of the 6th decimal place. |
| Exact pair-weight sum $W_n(z)$ | `pairWeightSum n z = rangeSum (fun u => baumertWeight n u * baumertWeight n ((2*u+z)%n)) 0 n` | Directly sums the product of Baumert vertex expansion weights across all $u \in \{0, \dots, n-1\}$ and proves equality to `if z ∈ {0, 1, 2, n-1} then n + 5 else n + 4` for every odd $n \ge 5$ and every $z < n$. |

---

## 2. Pillar 2 — Mod-9 Period-Six Quadratic Exclusion & Rankin Bounds (`Wave9Apex.RankinM9`)

| Literature Concept | Formal Lean Definition | Fidelity Check |
|---|---|---|
| Period-six congruence lift modulo $m$ (`oPat = (0, 3, 4, 3, 0, 7)`) | `SatisfiesPeriod6Cong m s b := ∀ i, (b (i + 3) - 3 * b (i + 2) + 3 * b (i + 1) - b i) % m = (jumpStep s i) % m` | Encodes the exact integer third forward difference $\Delta^3 b_i \equiv \Delta^3(s \cdot o_i)/12 \pmod m$ for the scaled period-6 quadratic orbit $12 o = (0, 3, 4, 3, 0, 7)$. Verified identically by `oPat_third_diff_div12`. |
| Two distinct cut hits within $59 \le 62$ progression terms | `∃ j₁ j₂, j₁ < j₂ ∧ j₂ ≤ 48 ∧ j₁ % 6 = 0 ∧ j₂ % 6 = 0 ∧ 18 ≤ j₂ - j₁ ∧ (b j₁ % 9 ∈ {0, 3}) ∧ (b j₂ % 9 ∈ {0, 3})` | Because $j_2 \le 48$, sampling the quadratic at $j_1, j_1 + 2, j_2, j_2 + 2$ requires at most index $50 + 5 = 55$ (and full period-6 phase coverage $54 + 5 = 59 \le 62$), strictly valid for all $k \ge 62$, with separation $L = j_2 - j_1 \ge 18 \ge 6$. |
| 4-node concentric midpoint-secant contradiction | `general_midpoint_secant_contradiction` | Uses the exact concentric-midpoint quadratic identity $(L-5)(P(j_2+5)-P(j_1)) = (L+5)(P(j_2)-P(j_1+5))$ ($L = j_2 - j_1 \ge 6$) to prove `¬(d0 ≤ P j₁ ∧ d0 ≤ P j₂ ∧ P(j₁+5) < d0 ∧ P(j₂+5) < d0) ∧ ¬(P j₁ < H ∧ P j₂ < H ∧ H ≤ P(j₁+5) ∧ H ≤ P(j₂+5))` directly over $\mathbb{Z}$ for every quadratic $P(x) = ax^2 + bx + c$. |
| Certified rational bounds on $\log_2(1/\rho)$ | `Log2UpperCert num den p q := 2 ^ p * num ^ q ≥ den ^ q` (Wait: `den ^ q ≤ 2 ^ p * num ^ q` iff $(den/num)^q \le 2^p$ iff $\log_2(den/num) \le p/q$) | Exact cleared-denominator integer powering certificate verified with `decide` (`0 native_decide`, `0 Real`). |
| Strict flagship bounds $C_k < B_k$ for $k = 62..67$ | `6^6 * 32 * 3 * prod5M9Num * 10000^6 < 5 * prod5M9Den * 147586^6`, etc. | Exact integer $n$-th power inequalities matching O'Bryant/Rankin's $C_k^n = n^n 2^{n-1} \gamma(k) \prod_{j=1}^{n-1} \log_2(1/\rho_{2^{j-1}})$. |
| Negative controls | `next_millionth_fails_3mod4_univ_12m`, `negative_control_m9_single_cut_fails` | Proves non-vacuity and sharpness directly inside the Lean 4.36.0 kernel (plus live tamper rejection in `scripts/verify_wave9_apex.py --tamper-test`). |
