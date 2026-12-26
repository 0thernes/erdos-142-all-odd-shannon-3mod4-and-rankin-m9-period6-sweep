# Verification Claims, Epistemic Boundaries, and Scope (`CLAIMS.md`)

**Repository:** `0thernes/erdos-142-all-odd-shannon-3mod4-and-rankin-m9-period6-sweep`  
**Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)  
**Lean Toolchain:** `leanprover/lean4:v4.36.0` (zero Mathlib, `autoImplicit = false`, `warningAsError = true`)

---

## 1. Epistemic Classification of Every Result

Every theorem in this repository falls into one of two verified categories — **Machine-Checked Zero-Mathlib Lean 4.36.0 Proofs** or **Independent Zero-Float Rational Computations** — and is strictly separated from open mathematical conjectures:

| Pillar | Result | Verification Tier | Exact Lean Theorem(s) |
|---|---|---|---|
| **Pillar 1 (`M31` / `F11`)** | Universal Baumert–McEliece / Ahmed interval expansion for all $n \ge 5$, $D \ge 1$ | **Kernel-checked Lean 4.36.0** | `Wave9Apex.ShannonAllOdd.baumert_interval_expansion_strong_pow` |
| **Pillar 1** | Universal exact pair-weight identity $W_n(z) = n + 5$ iff $z \in \{0,1,2,n-1\}$ else $n + 4$ (all odd $n \ge 5$) | **Kernel-checked Lean 4.36.0** | `Wave9Apex.ShannonAllOdd.pair_weight_exact_all_odd` |
| **Pillar 1** | Shift-invariant $D=8$ pair-block expansion & $O(1)$ $\gcd$-orbit Bernoulli bound ($3M \le n \cdot \mathrm{orbitHits}$) | **Kernel-checked Lean 4.36.0** | `shifted_pairblock_baumert_expansion`, `bernoulli_orbit_lower_bound`, `orbitHits_ge_three_M` |
| **Pillar 1** | **First Unified All-Odd-Cycle ($\forall m \ge 8$, $n = 2m+1 \ge 17$) $D=8$ Closure Beating Hales** (combining $1 \bmod 4$ and $3 \bmod 4$) | **Kernel-checked Lean 4.36.0** | `all_1mod4_d8_shannon_beats_hales`, `all_3mod4_d8_shannon_beats_hales`, `all_odd_cycles_d8_shannon_closure` |
| **Pillar 1** | **Sharp 6-Decimal Uniform Envelope** $\Theta(C_{4q+3}) > 2q + 1.327577$ ($\forall q \ge 4$) + `327578` negative control at $q=7$ ($C_{31}$) | **Kernel-checked Lean 4.36.0** | `all_3mod4_uniform_envelope_sharp`, `next_millionth_fails_3mod4_univ_12m` |
| **Pillar 1** | **14/14 Takeover of Mustafa Ahmed's `C_31..C_83` Leads** + 13 further records `C_87..C_135` ($> 424.4\text{T}$) + exact shift-optimized `C_19, C_23, C_27, C_31` | **Kernel-checked Lean 4.36.0** | `shannon_3mod4_beats_all_14_ahmed_c31_to_c83`, `shannon_3mod4_records_c87_to_c135`, `shannon_3mod4_exact_shift_c19_c23_c27_c31` |
| **Pillar 2 (`M39` / `M40`)** | Independent symmetric-cut (`S = {0, 3}`) algebraic mod-9 period-six exclusion forcing 2 hits in $59 \le 62$ terms + universal 4-node midpoint-secant contradiction | **Kernel-checked Lean 4.36.0** | `period6_mod9_second_diff`, `period6_mod9_stride18`, `period6_m9_two_hits_in_59`, `general_midpoint_secant_contradiction` |
| **Pillar 2** | Exhaustive 1,458-state pure-kernel verification + exact density leap $\rho_2 = 211/351 > 139/234$ (`+5/702`) | **Kernel-checked Lean 4.36.0** | `period6_m9_exhaustive_1458_states`, `period6_m9_density_and_optimality` |
| **Pillar 2** | **Period-13 Unique Quadratic Arc Wall** ($8/13$ unique below $7/11$ across $q = 9..13$, $K(2, 13) = 176$) | **Kernel-checked Lean 4.36.0** | `period13_unique_wall_below_7_11` |
| **Pillar 2** | Pure-integer $\log_2$ powering certificates, flagship $k = 62..67$ records beating `ZachL111/period-six-lifts`, all-$k \ge 62$ strict stage dominance, and single-cut negative control | **Kernel-checked Lean 4.36.0** | `rankin_m9_stage_log2_certs`, `rankin_m9_flagship_k62_to_k67_records`, `rankin_all_k62_strict_stage_dominance`, `negative_control_m9_single_cut_fails` |
| **Pillar 2** | Exact 14-term rational `atanh` sweep over all $963/963$ lengths $k = 62..1024$ beating `ZachL111/period-six-lifts` | **Independent AST zero-float Python oracle** | `scripts/verify_wave9_apex.py` (`verify_pillar2`) |

---

## 2. Explicit Attribution & Companion Repository Cross-References

- **Odd-Cycle Shannon Capacity (`M31`):** Builds upon Baumert, McEliece, Rodemich, Rumsey, Stanley, and Taylor (1971), Hales (1973), Mustafa Ahmed (`mustafa-sec/shannon-capacity-odd-cycles`, `v1.0.0`, 2026), and our prior unified $n \equiv 1 \pmod 4$ parent construction in `0thernes/erdos-142-kelleymeka-f5-gt12-nilbohr-allk-sa2-lasserre-and-shannon-1mod4` (`0TH-2026-107`, 2026). We explicitly credit Mustafa Ahmed for `C_21`, `C_23 = 274,626,751`, `C_25`, and `C_27 = 1,002,840,214` (exact matches reproduced here with `δ = (0,0,0,0)` and `δ = (0,0,4,0)`), while proving strict kernel-checked improvements over all 14 of Ahmed's `C_31..C_83` records and closing ALL odd cycles $n \ge 17$.
- **Rankin Period-Six Exclusion (`M39` / `M40`):** Builds upon Rankin (1961), O'Bryant (2011), and Zachary Lewis (`ZachL111/erdos-142/period-six-lifts`, `dfe780e9`, Dec 2026). Companion repository `0thernes/erdos-142-base9-cyclotomic-alltier-rankin-crowns` (`bde4db3`, Dec 2026) independently establishes $\rho_2 = 211/351$ using the adjacent cut set $S = \{0, 1\}$ with third divided-differences alongside repeated-root cyclotomic-$\Delta$ lifting and asymptotic barrier collapse ($< 0.38431$). The present repository provides an **independent elementary proof** of $\rho_2 = 211/351$ via the symmetric cut set $S = \{0, 3\}$ and the universal 4-node midpoint-secant contradiction (`general_midpoint_secant_contradiction`), plus the new **period-13 unique quadratic arc wall classification** (`period13_unique_wall_below_7_11`).

---

## 3. Honest Open Boundaries & Limitations

1. **Erdős Problem #142 (\$10,000 prize)** — determining an asymptotic formula for $r_k(N)$ for any $k \ge 3$ — remains **STRICTLY OPEN WORLDWIDE**.
2. **Exact Shannon capacity $\Theta(C_n)$ for odd $n \ge 7$** remains **OPEN WORLDWIDE**; our theorems establish strictly sharper lower bounds for all odd $n \ge 17$, and do not improve the specialized small-cycle $C_7$ frontier (`teorth/optimizationproblems` Table `9a`, where external `[Champagne2026-9a-sixty]` leads).
3. **Asymptotic Rankin exponent $1/\lceil \log_2 k \rceil$** is **unchanged** by our Pillar 2 constant improvements; our Pillar 2 Lean theorems formally certify the algebraic mod-9 exclusion, midpoint-secant contradiction, 1,458-state exhaustiveness, period-13 wall, integer $\log_2$ bounds, and stagewise inequalities, while the full $963$-length numerical sweep $k = 62..1024$ is independently certified by our zero-float rational oracle (`scripts/verify_wave9_apex.py`).
4. **No external peer review or priority claim:** All code, proofs, and manuscripts are unrefereed public research artifacts (`doi: null` unless/until an independent Zenodo deposit is issued). AI coding/proof assistants were used in proof engineering and manuscript drafting under human authorship, verification, and audit; mathematical validity rests solely on the Lean 4.36.0 kernel, `leanchecker --fresh`, and the independent zero-float oracle.
