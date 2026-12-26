# Unified All-Odd-Cycle $D=8$ Shannon Capacity Closure ($n \ge 17$), Complete $n \equiv 3 \pmod 4$ Record Sweep ($C_{19}\text{--}C_{135}$), and Symmetric-Cut Mod-9 Period-Six Exclusion ($k \ge 62$)

**Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Contact:** `0_0@0thernes.art`  
**Lean Toolchain:** `leanprover/lean4:v4.36.0` (Zero Mathlib · `autoImplicit = false` · `warningAsError = true`)  
**Licenses:** Code [Apache-2.0](LICENSE) · Documentation & Monograph [CC-BY-4.0](LICENSE-DOCS)

---

## Executive Highlights

This repository provides a completely self-contained, zero-Mathlib Lean 4.36.0 formalization (`Wave9Apex`) verified with **zero `sorry`**, **zero `admit`**, **zero `native_decide`**, **zero custom axioms**, independent fresh kernel verification (`lake env leanchecker --fresh Wave9Apex` and `Solution`), `12` Palomar `Challenge`/`Solution` crown targets (`C1`–`C12`), an AST-audited zero-float / zero-`ast.Div` Python rational oracle with live Lean kernel negative tamper rejection (`scripts/verify_wave9_apex.py`), and a 0-warning AMS-LaTeX monograph ([paper/main.pdf](paper/main.pdf)).

### Pillar 1 (`M31` / `F11`) — Unified All-Odd-Cycle $D=8$ Shannon Capacity Closure & Complete $n \equiv 3 \pmod 4$ Takeover
- **Universal Baumert–McEliece (1971) / Ahmed (2026) Interval Expansion (`baumert_interval_expansion_strong_pow`):** For every $n \ge 5$, every $D \ge 1$, and every independent set $\mathrm{enc} : \mathrm{Fin}\;M \to (\mathrm{Fin}\;D \to \mathrm{Fin}\;n)$ in $C_n^{\boxtimes D}$, closing-edge vertex splitting constructs an explicit independent set in $C_{n+2}^{\boxtimes D}$ of exact cardinality $\sum_{i < M} \prod_{t < D} \mathrm{wt}_n(\mathrm{enc}(i)_t)$.
- **Universal Exact Pair-Weight Identity (`pair_weight_exact_all_odd`):** For every odd $n \ge 5$ and every tag $z < n$, $\sum_{u < n} \mathrm{wt}_n(u)\,\mathrm{wt}_n((2u+z)\bmod n) = n+5$ iff $z \in \{0,1,2,n-1\}$ else $n+4$.
- **Shift-Invariant $D=8$ Expansion & $O(1)$ $\gcd$-Orbit Bernoulli Lower Bound (`shifted_pairblock_baumert_expansion`, `bernoulli_orbit_lower_bound`, `orbitHits_ge_three_M`):** Certifies arbitrary 4-coordinate tag shifts $\delta$ and proves the closed-form $O(1)$ lower bound $M(n+4)^4 + (n+4)^3 \sum_{k=0}^{3} \mathrm{orbitHits}(n,M,c_k)$ with $3M \le n \cdot \mathrm{orbitHits}$.
- **First Unified All-Odd-Cycle ($\forall m \ge 8$, $n = 2m+1 \ge 17$) $D=8$ Closure Beating Hales (`all_odd_cycles_d8_shannon_closure`):** Combines `all_1mod4_d8_shannon_beats_hales` ($n = 4q+1 \ge 17$) and `all_3mod4_d8_shannon_beats_hales` ($n = 4q+3 \ge 19$) to beat Hales's quadratic baseline $(m^2 + \lfloor m/2 \rfloor)^4$ for **every** odd $n \ge 17$.
- **Sharp 6-Decimal Uniform $n \equiv 3 \pmod 4$ Envelope (`all_3mod4_uniform_envelope_sharp` + `next_millionth_fails_3mod4_univ_12m`):** Proves $(2{,}000{,}000 q + 1{,}327{,}577)^8 < 10^{48} \alpha(C_{4q+3}^{\boxtimes 8})$ ($\Theta(C_{4q+3}) > 2q + 1.327577$) for every $q \ge 4$, paired with a zero-axiom negative control proving `327578` fails at $q = 7$ ($C_{31}$) for the universal $12M/n$ bound.
- **14/14 Takeover of Mustafa Ahmed's `C_31..C_83` Leads + `C_87..C_135` (`> 424.4T`) + Exact Shifts (`shannon_3mod4_beats_all_14_ahmed_c31_to_c83`, `shannon_3mod4_records_c87_to_c135`, `shannon_3mod4_exact_shift_c19_c23_c27_c31`):** Strictly surpasses all 14/14 of Mustafa Ahmed's published $n \equiv 3 \pmod 4$ records ($C_{31}\text{--}C_{83}$) by $+27.7\text{M}$ to $+41.2\text{B}$ codewords, extends pure-kernel verified $n \equiv 3 \pmod 4$ records to $C_{135} > 424.4\text{ trillion}$, reproduces exact matches for $C_{23} = 274{,}626{,}751$ and shift-optimized $C_{27} = 1{,}002{,}840{,}214$ ($\delta=(0,0,4,0)$, explicitly crediting Ahmed), and certifies $C_{19} = 58{,}767{,}556$ and shift-improved $C_{31} = 3{,}059{,}459{,}305$ ($\delta=(0,2,0,0)$).

### Pillar 2 (`M39` / `M40` / `M14`) — Independent Symmetric-Cut Mod-9 Period-Six Exclusion & Period-13 Arc Wall
- **Independent Symmetric-Cut (`S = {0, 3}`) Algebraic Proof (`period6_mod9_second_diff`, `period6_mod9_stride18`, `period6_m9_two_hits_in_59`, `general_midpoint_secant_contradiction`):** Proves $b_{i+12} - 2b_{i+6} + b_i \equiv 3s \pmod 9$ and $b_{i+18} - b_i \equiv -3s \pmod 9$, forcing two cut hits $j_1 < j_2 \le 48$ ($18 \le j_2 - j_1$) in $\{0, 3\} \pmod 9$ within $59 \le 62$ terms, ruled out by the universal 4-node concentric midpoint-secant identity $(L-5)(P(j_2+5)-P(j_1)) = (L+5)(P(j_2)-P(j_1+5))$ for all $L \ge 6$. This independently corroborates the adjacent-cut $\{0,1\}$ third-divided-difference derivation in companion repository [`0thernes/erdos-142-base9-cyclotomic-alltier-rankin-crowns`](https://github.com/0thernes/erdos-142-base9-cyclotomic-alltier-rankin-crowns).
- **Zero-Axiom Exhaustive 1,458-State Verification & Exact Density Leap (`period6_m9_exhaustive_1458_states`, `period6_m9_density_and_optimality`):** Verifies all $2 \cdot 9^3 = 1{,}458$ initial states with zero axioms (`[]`), raising $\rho_2$ from Lewis's $139/234$ to **$211/351$ (`+5/702`)**.
- **Period-13 Unique Quadratic Arc Wall (`period13_unique_wall_below_7_11`):** Pure-kernel classification showing $q = 13$ ($16/26 = 8/13 < 7/11$, $K(2, 13) = 176$) is the unique period in $9 \le q \le 13$ strictly below $7/11$.
- **All-$k \ge 62$ Strict Dominance & Flagship `k = 62..67` Bounds (`rankin_m9_stage_log2_certs`, `rankin_m9_flagship_k62_to_k67_records`, `rankin_all_k62_strict_stage_dominance`, `negative_control_m9_single_cut_fails`):** Pure-integer kernel bounds $C_{62} < 14.7586$, $C_{63} < 14.6390$, $C_{64} < 14.3168$, $C_{65}, C_{66} < 29.5030$, $C_{67} < 29.3736$ strictly below `ZachL111/period-six-lifts`, universal stagewise dominance for all $k \ge 62$, single-cut `{0}` negative control, plus an exact 14-term rational `atanh` sweep in `scripts/verify_wave9_apex.py` confirming `963/963` strict wins across $k = 62..1024$.

---

## Reproducing All Checks Locally

```bash
# 1. Build all zero-Mathlib Lean 4.36.0 targets
lake build Wave9Apex Challenge Solution VerifyAxioms

# 2. Independent fresh kernel check
lake env leanchecker --fresh Wave9Apex
lake env leanchecker --fresh Solution

# 3. Audit exact #print axioms parity with README.md
lake env lean VerifyAxioms.lean
python3 scripts/check_readme_axioms.py

# 4. Run AST zero-float / zero-ast.Div oracle & live Lean kernel tamper test
python3 scripts/verify_wave9_apex.py --tamper-test

# 5. Verify SHA-256 manifest
sha256sum --strict -c CHECKSUMS.sha256
```

---

## Verbatim Lean 4.36.0 `#print axioms` Audit (`49 / 49` Declarations)

Every declaration below is audited by `lake env lean VerifyAxioms.lean` and enforced byte-for-byte in CI by `scripts/check_readme_axioms.py`. All 49 declarations depend strictly on a subset of `{propext, Classical.choice, Quot.sound}` (`6` declarations depend on **no axioms** `[]`), with **zero `sorryAx`**, **zero `Lean.ofReduceBool`**, **zero `Lean.trustCompiler`**, and **zero custom axioms**:

<!-- VERIFY_AXIOMS_START -->
```text
'Wave9Apex.ShannonAllOdd.hasCycleStrongPowIndep_mono' does not depend on any axioms
'Wave9Apex.ShannonAllOdd.cycle_strong_pow_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.ShannonAllOdd.baumert_fiber_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.ShannonAllOdd.baumertProj_reflects_near' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.ShannonAllOdd.baumert_interval_expansion_strong_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Apex.ShannonAllOdd.pair_weight_exact_all_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.ShannonAllOdd.shifted_pairblock_baumert_expansion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.ShannonAllOdd.orbitHits_ge_three_M' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.ShannonAllOdd.mod_mul_orbit_sum_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.ShannonAllOdd.orbitHits_le_tag_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.ShannonAllOdd.bernoulli_orbit_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.ShannonAllOdd.cyclic_quotient_packing_d8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.ShannonAllOdd.unified_1mod4_wide_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.ShannonAllOdd.all_3mod4_d8_exact_and_bernoulli' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.ShannonAllOdd.all_1mod4_d8_shannon_beats_hales' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.ShannonAllOdd.all_3mod4_d8_shannon_beats_hales' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.ShannonAllOdd.all_odd_cycles_d8_shannon_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.ShannonAllOdd.all_3mod4_uniform_envelope_sharp' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.ShannonAllOdd.next_millionth_fails_3mod4_univ_12m' does not depend on any axioms
'Wave9Apex.ShannonAllOdd.shannon_3mod4_beats_all_14_ahmed_c31_to_c83' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Apex.ShannonAllOdd.shannon_3mod4_records_c87_to_c135' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.ShannonAllOdd.shannon_3mod4_exact_shift_c19_c23_c27_c31' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Wave9Apex.RankinM9.oPat_third_diff_div12' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.RankinM9.period6_six_step_mod_m' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.RankinM9.period6_mod9_second_diff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.RankinM9.period6_mod9_stride18' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.RankinM9.period6_m9_two_hits_in_59' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.RankinM9.quadratic_midpoint_secant_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.RankinM9.general_midpoint_secant_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Wave9Apex.RankinM9.period6_m9_exhaustive_1458_states' does not depend on any axioms
'Wave9Apex.RankinM9.period6_m9_density_and_optimality' does not depend on any axioms
'Wave9Apex.RankinM9.period13_unique_wall_below_7_11' depends on axioms: [propext]
'Wave9Apex.RankinM9.rankin_m9_stage_log2_certs' depends on axioms: [propext, Quot.sound]
'Wave9Apex.RankinM9.rankin_m9_flagship_k62_to_k67_records' does not depend on any axioms
'Wave9Apex.RankinM9.rankin_all_k62_strict_stage_dominance' depends on axioms: [propext]
'Wave9Apex.RankinM9.negative_control_m9_single_cut_fails' depends on axioms: [propext, Quot.sound]
'Wave9Apex.wave9_apex_master_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C4' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C6' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C8' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.solve_C9' does not depend on any axioms
'Solution.solve_C10' depends on axioms: [propext]
'Solution.solve_C11' depends on axioms: [propext, Quot.sound]
'Solution.solve_C12' depends on axioms: [propext, Quot.sound]
```
<!-- VERIFY_AXIOMS_END -->

---

## Honest Scope & Attribution

- See [CLAIMS.md](CLAIMS.md) and [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md) for the complete verification boundary and literal-statement audit.
- **Open Problems Unchanged:** Erdős Problem #142 (\$10,000), exact $\Theta(C_n)$ ($n \ge 7$), and improvement of the asymptotic Rankin exponent $1/\lceil \log_2 k \rceil$ remain strictly **open worldwide** (`0 / 2,000` grand open problems retired). This work is an unrefereed public research artifact with transparent AI-assistance disclosure.
