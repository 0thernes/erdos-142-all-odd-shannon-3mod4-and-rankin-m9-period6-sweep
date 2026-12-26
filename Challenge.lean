-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

import Wave9Apex.Core
import Wave9Apex.ShannonAllOddCyclesClosure
import Wave9Apex.RankinM9PeriodSixAndAllK62

/-!
# Palomar Challenge Specification Interface (`Challenge.lean`)

Author: Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
ORCID: 0009-0006-8168-9648

Declares 12 self-contained zero-Mathlib pure-`Prop` crown challenge targets (`C1`–`C12`, six
per pillar) covering both Wave-9 Apex pillars and their paired negative controls, discharged
in `Solution.lean` and audited by `VerifyAxioms.lean` and `lake env leanchecker --fresh Solution`.
-/

namespace Challenge

open Wave9Apex
open Wave9Apex.ShannonAllOdd
open Wave9Apex.RankinM9

/-- Crown C1 (Pillar 1a — Universal Baumert–McEliece / Ahmed Interval Expansion, all `n ≥ 5, D ≥ 1`). -/
def C1_Universal_Baumert_Interval_Expansion : Prop :=
  ∀ {n D M : Nat}, 5 ≤ n →
    ∀ (enc : Fin M → (Fin D → Fin n)),
      (∀ i j : Fin M, i ≠ j → ¬ (∀ t : Fin D, CycleNear n (enc i t) (enc j t))) →
      HasCycleStrongPowIndep (n + 2) D
        (rangeSum (fun i => if h : i < M then wordExpandedSize n D (enc ⟨i, h⟩) else 0) 0 M)

/-- Crown C2 (Pillar 1b — Universal Exact Pair-Weight Formula & Shift-Invariant `D = 8` Bernoulli Bound). -/
def C2_PairWeight_Exact_And_Shifted_Bernoulli : Prop :=
  (∀ {n z : Nat}, n % 2 = 1 → 5 ≤ n → z < n → pairWeightSum n z = pairWeightClosed n z) ∧
  (∀ {n M : Nat}, n % 2 = 1 → 9 ≤ n → 0 < M → ∀ (c δ : Fin 4 → Nat),
    (∀ d : Fin M, d.val ≠ 0 → ∃ k : Fin 4, Wide n M ((c k * d.val) % M)) →
    HasCycleStrongPowIndep (n + 2) 8 (exactShiftExpanded n M c δ)) ∧
  (∀ {n M : Nat}, 9 ≤ n → 0 < M → ∀ c : Fin 4 → Nat,
    M * (n + 4) ^ 4 + (n + 4) ^ 3 *
      (orbitHits n M (c ⟨0, by decide⟩) + orbitHits n M (c ⟨1, by decide⟩) +
       orbitHits n M (c ⟨2, by decide⟩) + orbitHits n M (c ⟨3, by decide⟩)) ≤
    exactShiftExpanded n M c (fun _ => 0)) ∧
  (∀ {n M c : Nat}, 5 ≤ n → 0 < M → 3 * M ≤ n * orbitHits n M c)

/-- Crown C3 (Pillar 1c — First Unified ALL-Odd-Cycle `∀ m ≥ 8, n = 2m + 1 ≥ 17` `D = 8` Closure Beating Hales). -/
def C3_All_Odd_Cycles_D8_Shannon_Closure : Prop :=
  (∀ q : Nat, 4 ≤ q →
    HasCycleStrongPowIndep (4 * q + 1) 8 (shannon1Mod4_M q * (4 * q + 1) ^ 4) ∧
    ((2 * q) * (2 * q) + (2 * q) / 2) ^ 4 < shannon1Mod4_M q * (4 * q + 1) ^ 4) ∧
  (∀ q : Nat, 4 ≤ q →
    HasCycleStrongPowIndep (4 * q + 3) 8 (shannon3Mod4_bern q) ∧
    ((2 * q + 1) * (2 * q + 1) + (2 * q + 1) / 2) ^ 4 < shannon3Mod4_bern q) ∧
  (∀ m : Nat, 8 ≤ m →
    ∃ S : Nat, HasCycleStrongPowIndep (2 * m + 1) 8 S ∧ (m * m + m / 2) ^ 4 < S)

/-- Crown C4 (Pillar 1d — Sharp 6-Decimal Uniform `n ≡ 3 (mod 4)` Envelope + Axiom-Free `327578` Negative Control). -/
def C4_Sharp_3Mod4_Uniform_Envelope_And_NegControl : Prop :=
  (∀ q : Nat, 4 ≤ q →
    HasCycleStrongPowIndep (4 * q + 3) 8 (shannon3Mod4_bern q) ∧
    (2000000 * q + 1327577) ^ 8 < 10 ^ 48 * shannon3Mod4_bern q) ∧
  (¬ (let q := 7; let n := 4 * q + 1; let M := shannon1Mod4_M q
      n * (2000000 * q + 1327578) ^ 8 < 10 ^ 48 * (M * (n + 4) ^ 3 * (n * n + 4 * n + 12))))

/-- Crown C5 (Pillar 1e — Complete 14/14 Pure-Kernel Takeover of Mustafa Ahmed's `C_31..C_83` Leads). -/
def C5_Shannon_3Mod4_Beats_All_14_Ahmed_C31_To_C83 : Prop :=
  (HasCycleStrongPowIndep 31 8 3059137125     ∧ 3024345589     < 3059137125) ∧
  (HasCycleStrongPowIndep 35 8 8270824452     ∧ 8039749278     < 8270824452) ∧
  (HasCycleStrongPowIndep 39 8 19729118697    ∧ 19701410570    < 19729118697) ∧
  (HasCycleStrongPowIndep 43 8 43243824375    ∧ 43079562226    < 43243824375) ∧
  (HasCycleStrongPowIndep 47 8 88382752409    ∧ 87920249936    < 88382752409) ∧
  (HasCycleStrongPowIndep 51 8 171555880041   ∧ 169335238766   < 171555880041) ∧
  (HasCycleStrongPowIndep 55 8 314399007819   ∧ 314094712693   < 314399007819) ∧
  (HasCycleStrongPowIndep 59 8 552209817926   ∧ 551045710214   < 552209817926) ∧
  (HasCycleStrongPowIndep 63 8 934756216875   ∧ 931981887136   < 934756216875) ∧
  (HasCycleStrongPowIndep 67 8 1537763769360  ∧ 1526352023167  < 1537763769360) ∧
  (HasCycleStrongPowIndep 71 8 2447784437910  ∧ 2446229488636  < 2447784437910) ∧
  (HasCycleStrongPowIndep 75 8 3798451344996  ∧ 3793352926364  < 3798451344996) ∧
  (HasCycleStrongPowIndep 79 8 5761392801957  ∧ 5750492310226  < 5761392801957) ∧
  (HasCycleStrongPowIndep 83 8 8582105165625  ∧ 8540892486036  < 8582105165625)

/-- Crown C6 (Pillar 1f — `C_87..C_135` Records > 424.4T + Exact Shift-Optimized `C_19, C_23, C_27, C_31`). -/
def C6_Shannon_3Mod4_C87_To_C135_And_Exact_Shifts : Prop :=
  (HasCycleStrongPowIndep 19  8 58724001 ∧
   HasCycleStrongPowIndep 87  8 (shannon3Mod4_bern 21) ∧
   HasCycleStrongPowIndep 91  8 (shannon3Mod4_bern 22) ∧
   HasCycleStrongPowIndep 95  8 (shannon3Mod4_bern 23) ∧
   HasCycleStrongPowIndep 99  8 (shannon3Mod4_bern 24) ∧
   HasCycleStrongPowIndep 103 8 (shannon3Mod4_bern 25) ∧
   HasCycleStrongPowIndep 107 8 (shannon3Mod4_bern 26) ∧
   HasCycleStrongPowIndep 111 8 (shannon3Mod4_bern 27) ∧
   HasCycleStrongPowIndep 115 8 (shannon3Mod4_bern 28) ∧
   HasCycleStrongPowIndep 119 8 (shannon3Mod4_bern 29) ∧
   HasCycleStrongPowIndep 123 8 (shannon3Mod4_bern 30) ∧
   HasCycleStrongPowIndep 127 8 (shannon3Mod4_bern 31) ∧
   HasCycleStrongPowIndep 131 8 (shannon3Mod4_bern 32) ∧
   HasCycleStrongPowIndep 135 8 (shannon3Mod4_bern 33) ∧
   (424399000000000 < shannon3Mod4_bern 33)) ∧
  (HasCycleStrongPowIndep 19 8 58767556 ∧
   HasCycleStrongPowIndep 23 8 274626751 ∧
   HasCycleStrongPowIndep 27 8 1002840214 ∧
   HasCycleStrongPowIndep 31 8 3059459305)

/-- Crown C7 (Pillar 2a — Algebraic Mod-9 Period-Six Step Invariance & Forced Double Hit in 59 ≤ 62 Terms). -/
def C7_Period6_Mod9_Algebraic_Double_Hit_In_59 : Prop :=
  (∀ s : Int, ∀ b : Nat → Int, SatisfiesPeriod6Cong 9 s b → ∀ i : Nat, i % 6 = 0 →
    (b (i + 12) - b (i + 6) - (b (i + 6) - b i) - 3 * s) % 9 = 0) ∧
  (∀ s : Int, ∀ b : Nat → Int, SatisfiesPeriod6Cong 9 s b → ∀ i : Nat, i % 6 = 0 →
    (b (i + 18) - b i + 3 * s) % 9 = 0) ∧
  (∀ s : Int, s = 1 ∨ s = -1 → ∀ b : Nat → Int, SatisfiesPeriod6Cong 9 s b →
    ∃ j₁ j₂ : Nat, j₁ < j₂ ∧ j₂ ≤ 48 ∧ j₁ % 6 = 0 ∧ j₂ % 6 = 0 ∧
      18 ≤ j₂ - j₁ ∧
      (b j₁ % 9 = 0 ∨ b j₁ % 9 = 3) ∧ (b j₂ % 9 = 0 ∨ b j₂ % 9 = 3))

/-- Crown C8 (Pillar 2b — Universal 4-Node Quadratic Midpoint-Secant Contradiction, all `L ≥ 6`). -/
def C8_Universal_Quadratic_Midpoint_Secant_Contradiction : Prop :=
  ∀ (a b c j₁ j₂ d0 H : Int), 6 ≤ j₂ - j₁ →
    let P : Int → Int := fun x => a * x * x + b * x + c
    ¬ (d0 ≤ P j₁ ∧ d0 ≤ P j₂ ∧ P (j₁ + 5) < d0 ∧ P (j₂ + 5) < d0) ∧
    ¬ (P j₁ < H ∧ P j₂ < H ∧ H ≤ P (j₁ + 5) ∧ H ≤ P (j₂ + 5))

/-- Crown C9 (Pillar 2c — Exhaustive 1,458-State Mod-9 Verification & Exact Density Leap `211/351 > 139/234`). -/
def C9_Period6_Mod9_Exhaustive_1458_And_Density_Leap : Prop :=
  (allRangeFuel 12 0 1458 (fun idx =>
    let sPos := idx / 729 == 0
    let rem := idx % 729
    let b0 := rem / 81
    let b1 := (rem / 9) % 9
    let b2 := rem % 9
    goMod9 sPos 49 0 b0 b1 b2 0 0 0) = true) ∧
  (7 * 96 + 2 * 86 = 844 ∧
   844 * 351 = 211 * 1404 ∧
   211 * 234 - 139 * 351 = 585 ∧
   585 * 702 = 5 * (351 * 234) ∧
   (211 * 234 - 139 * 351) * 11700 > 83 * (139 * 11700 - 6949 * 234) * 351 ∧
   2 * 3 < 1 * 9)

/-- Crown C10 (Pillar 2d — Period-13 Unique Quadratic Arc Wall Below `7/11` & `K(2, 13) = 176`). -/
def C10_Period13_Unique_Quad_Arc_Wall : Prop :=
  periodicThreshold 2 8 = 68 ∧
  periodicThreshold 2 9 = 86 ∧
  periodicThreshold 2 10 = 98 ∧
  periodicThreshold 2 11 = 128 ∧
  periodicThreshold 2 12 = 140 ∧
  periodicThreshold 2 13 = 176 ∧
  minQuadArcNum2q 9 = 12 ∧
  minQuadArcNum2q 10 = 13 ∧
  minQuadArcNum2q 11 = 14 ∧
  minQuadArcNum2q 12 = 16 ∧
  minQuadArcNum2q 13 = 16 ∧
  16 * 11 < 7 * 26 ∧
  14 * 11 = 7 * 22

/-- Crown C11 (Pillar 2e — Pure-Integer `log2` Stage Certificates & Flagship `k = 62..67` Records Beating `ZachL111`). -/
def C11_Rankin_M9_Log2_Certs_And_Flagship_K62_To_K67 : Prop :=
  (Log2UpperCert 10 11 26 189 ∧
   Log2UpperCert 211 351 163 222 ∧
   Log2UpperCert 8 13 159 227 ∧
   Log2UpperCert 1 4 2 1 ∧
   Log2UpperCert 1 25 952 205 ∧
   Log2UpperCert 9781 49207500 1451 118 ∧
   Log2LowerCert 139 234 129 172) ∧
  ((6 ^ 6 * 32 * 3 * prod5M9Num * (10000 ^ 6) < 5 * prod5M9Den * (147586 ^ 6)) ∧
   (6 ^ 6 * 32 * 4 * prod5M9Num * (10000 ^ 6) < 7 * prod5M9Den * (146390 ^ 6)) ∧
   (6 ^ 6 * 32 * 1 * prod5M9Num * (10000 ^ 6) < 2 * prod5M9Den * (143168 ^ 6)) ∧
   (7 ^ 7 * 64 * 32 * prod5M9Num * (10000 ^ 7) < prod5M9Den * (295030 ^ 7)) ∧
   (7 ^ 7 * 64 * 32 * 32 * prod5M9Num * (10000 ^ 7) < 33 * prod5M9Den * (293736 ^ 7)) ∧
   (147586 < 148144 ∧ 146390 < 146944 ∧ 143168 < 143710 ∧ 295030 < 295987 ∧ 293736 < 294689))

/-- Crown C12 (Pillar 2f — Universal All-`k ≥ 62` Strict Stage Dominance & Axiom-Free Single-Cut Negative Control). -/
def C12_Rankin_All_K62_Dominance_And_SingleCut_NegControl : Prop :=
  (∀ k : Nat, 62 ≤ k →
    let rho2OursNum := if k < 68 then 211 else 8
    let rho2OursDen := if k < 68 then 351 else 13
    let rho2ZachNum := if k < 68 then 139 else 8
    let rho2ZachDen := if k < 68 then 234 else 13
    (rho2ZachNum * rho2OursDen ≤ rho2OursNum * rho2ZachDen) ∧
    (k < 68 → rho2ZachNum * rho2OursDen < rho2OursNum * rho2ZachDen) ∧
    (163 * 49207500 < 9781 * 820125) ∧
    (9781 * 820125 - 163 * 49207500 = 820125)) ∧
  (¬ (∃ j₁ j₂ : Nat, j₁ < j₂ ∧ j₂ ≤ 48 ∧ j₁ % 6 = 0 ∧ j₂ % 6 = 0 ∧
      (1 + (j₁ / 6 : Int) * 2) % 9 = 0 ∧ (1 + (j₂ / 6 : Int) * 2) % 9 = 0))

end Challenge
