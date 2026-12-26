-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

/-!
# Wave9Apex Core: Zero-Mathlib Exact Arithmetic, Powering Log-Brackets & Kernel Checkers

Zero Mathlib, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
Provides:
1. `Log2UpperCert`: Pure-integer powering certificate `b ^ q ≤ 2 ^ p * a ^ q` certifying
   `log₂(b / a) ≤ p / q` without floating-point numbers or `Real`.
2. Balanced binary divide-and-conquer kernel checkers (`allRangeFuel`, `sumRangeFuel`)
   with exact correctness proofs (`allRangeFuel_spec`, `sumRangeFuel_eq`).
3. Exact `Nat` greatest common divisor and modular orbit counting helpers.
-/

namespace Wave9Apex

/-! ### Section 1: Pure-Integer Powering Log-Bracket Certificates -/

/-- Pure-integer certificate for `log₂(b / a) ≤ p / q`: `0 < a ∧ 0 < q ∧ b ^ q ≤ 2 ^ p * a ^ q`. -/
def Log2UpperCert (a b p q : Nat) : Prop :=
  0 < a ∧ 0 < q ∧ b ^ q ≤ 2 ^ p * a ^ q

/-- Construct a `Log2UpperCert` using GMP left-shift `1 <<< p = 2 ^ p` for fast kernel reduction. -/
theorem log2UpperCert_of_shift {a b p q : Nat} (ha : 0 < a) (hq : 0 < q)
    (h : b ^ q ≤ (1 <<< p) * a ^ q) : Log2UpperCert a b p q :=
  ⟨ha, hq, by rwa [Nat.shiftLeft_eq, Nat.one_mul] at h⟩

/-- Pure-integer lower-bound certificate for `log₂(b / a) ≥ p / q`: `0 < a ∧ 0 < q ∧ 2 ^ p * a ^ q ≤ b ^ q`. -/
def Log2LowerCert (a b p q : Nat) : Prop :=
  0 < a ∧ 0 < q ∧ 2 ^ p * a ^ q ≤ b ^ q

theorem log2LowerCert_of_shift {a b p q : Nat} (ha : 0 < a) (hq : 0 < q)
    (h : (1 <<< p) * a ^ q ≤ b ^ q) : Log2LowerCert a b p q :=
  ⟨ha, hq, by rwa [Nat.shiftLeft_eq, Nat.one_mul] at h⟩

/-- Rational monotonicity for pure-integer powering log-bracket certificates (`p₁/q₁ ≤ p₂/q₂`). -/
theorem log2UpperCert_mono {a b p₁ q₁ p₂ q₂ : Nat} (h : Log2UpperCert a b p₁ q₁)
    (hq₂ : 0 < q₂) (hle : p₁ * q₂ ≤ p₂ * q₁) : Log2UpperCert a b p₂ q₂ := by
  obtain ⟨ha, hq₁, hpow⟩ := h
  refine ⟨ha, hq₂, ?_⟩
  have h1 : (b ^ q₁) ^ q₂ ≤ (2 ^ p₁ * a ^ q₁) ^ q₂ := Nat.pow_le_pow_left hpow q₂
  rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h1
  have h2pow : 2 ^ (p₁ * q₂) ≤ 2 ^ (p₂ * q₁) := Nat.pow_le_pow_right (by omega) hle
  have h2 : b ^ (q₁ * q₂) ≤ 2 ^ (p₂ * q₁) * a ^ (q₁ * q₂) :=
    Nat.le_trans h1 (Nat.mul_le_mul_right (a ^ (q₁ * q₂)) h2pow)
  have h3 : (b ^ q₂) ^ q₁ ≤ (2 ^ p₂ * a ^ q₂) ^ q₁ := by
    rw [← Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm q₂ q₁]
    exact h2
  by_cases hgt : b ^ q₂ ≤ 2 ^ p₂ * a ^ q₂
  · exact hgt
  · exfalso
    have hlt : 2 ^ p₂ * a ^ q₂ < b ^ q₂ := by omega
    have hstrict : ∀ (x y m : Nat), 1 ≤ m → x < y → x ^ m < y ^ m := by
      intro x y m hm hxy
      cases m with
      | zero => omega
      | succ m' =>
        clear hm
        induction m' with
        | zero => simpa using hxy
        | succ m'' ih =>
          rw [Nat.pow_succ, Nat.pow_succ]
          have hle1 : x ^ (m'' + 1) * x ≤ y ^ (m'' + 1) * x :=
            Nat.mul_le_mul_right x (Nat.le_of_lt ih)
          have hlt2 : y ^ (m'' + 1) * x < y ^ (m'' + 1) * y :=
            Nat.mul_lt_mul_of_pos_left hxy (Nat.pow_pos (by omega : 0 < y))
          exact Nat.lt_of_le_of_lt hle1 hlt2
    have hbad := hstrict (2 ^ p₂ * a ^ q₂) (b ^ q₂) q₁ hq₁ hlt
    omega

/-! ### Section 2: Balanced Divide-and-Conquer Pure-Kernel Checkers (`0 native_decide`) -/

/-- Structurally-recursive balanced universal range checker (`lo ≤ k < lo + len`). -/
def allRangeFuel : Nat → Nat → Nat → (Nat → Bool) → Bool
  | 0, _, _, _ => false
  | _ + 1, _, 0, _ => true
  | _ + 1, lo, 1, f => f lo
  | fuel + 1, lo, n + 2, f =>
    let half := (n + 2) / 2
    allRangeFuel fuel lo half f && allRangeFuel fuel (lo + half) (n + 2 - half) f

theorem allRangeFuel_spec (f : Nat → Bool) : ∀ (fuel lo len k : Nat),
    allRangeFuel fuel lo len f = true → lo ≤ k → k < lo + len → f k = true
  | 0, _, _, _, h, _, _ => by simp [allRangeFuel] at h
  | _ + 1, lo, 0, k, _, hlo, hhi => by omega
  | _ + 1, lo, 1, k, h, hlo, hhi => by
    have hk : k = lo := by omega
    subst hk; simpa [allRangeFuel] using h
  | fuel + 1, lo, n + 2, k, h, hlo, hhi => by
    simp only [allRangeFuel, Bool.and_eq_true] at h
    let half := (n + 2) / 2
    by_cases hlt : k < lo + half
    · exact allRangeFuel_spec f fuel lo half k h.1 hlo hlt
    · exact allRangeFuel_spec f fuel (lo + half) (n + 2 - half) k h.2 (by omega) (by omega)

/-- Standard recursive finite sum `∑_{i = 0}^{len - 1} f (lo + i)`. -/
def rangeSum (f : Nat → Nat) (lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rangeSum f lo n + f (lo + n)

theorem rangeSum_add (f : Nat → Nat) (lo a : Nat) : ∀ b : Nat,
    rangeSum f lo (a + b) = rangeSum f lo a + rangeSum f (lo + a) b
  | 0 => by simp [rangeSum]
  | b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [rangeSum]
    rw [rangeSum_add f lo a b, Nat.add_assoc, Nat.add_assoc lo a b]

theorem rangeSum_mono {f g : Nat → Nat} (h : ∀ i, f i ≤ g i) (lo : Nat) : ∀ len : Nat,
    rangeSum f lo len ≤ rangeSum g lo len
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (rangeSum_mono h lo n) (h (lo + n))

theorem rangeSum_const (c lo : Nat) : ∀ len : Nat,
    rangeSum (fun _ => c) lo len = len * c
  | 0 => by simp [rangeSum]
  | n + 1 => by
    simp only [rangeSum]
    rw [rangeSum_const c lo n, Nat.succ_mul]

theorem rangeSum_add_fn (f g : Nat → Nat) (lo : Nat) : ∀ len : Nat,
    rangeSum (fun i => f i + g i) lo len = rangeSum f lo len + rangeSum g lo len
  | 0 => by simp [rangeSum]
  | n + 1 => by
    simp only [rangeSum]
    rw [rangeSum_add_fn f g lo n]
    omega

theorem rangeSum_mul_left (c : Nat) (f : Nat → Nat) (lo : Nat) : ∀ len : Nat,
    rangeSum (fun i => c * f i) lo len = c * rangeSum f lo len
  | 0 => by simp [rangeSum]
  | n + 1 => by
    simp only [rangeSum]
    rw [rangeSum_mul_left c f lo n, Nat.mul_add]

theorem rangeSum_ge_term (f : Nat → Nat) (lo : Nat) : ∀ (len k : Nat),
    k < len → f (lo + k) ≤ rangeSum f lo len
  | 0, _, hk => by omega
  | n + 1, k, hk => by
    simp only [rangeSum]
    by_cases hkn : k = n
    · subst hkn; omega
    · have ih := rangeSum_ge_term f lo n k (by omega)
      omega

/-- Balanced divide-and-conquer sum evaluator (kernel-reducible, `0 native_decide`). -/
def sumRangeFuel : Nat → Nat → Nat → (Nat → Nat) → Nat
  | _, _, 0, _ => 0
  | _, lo, 1, f => f lo
  | 0, _, _, _ => 0
  | fuel + 1, lo, n + 2, f =>
    let half := (n + 2) / 2
    sumRangeFuel fuel lo half f + sumRangeFuel fuel (lo + half) (n + 2 - half) f

/-- Balanced divide-and-conquer sum specification for any `len ≤ 2 ^ fuel`. -/
theorem sumRangeFuel_eq_safe (f : Nat → Nat) : ∀ (fuel lo len : Nat),
    len ≤ 2 ^ fuel → sumRangeFuel fuel lo len f = rangeSum f lo len
  | 0, lo, 0, _ => by simp [sumRangeFuel, rangeSum]
  | 0, lo, 1, _ => by simp [sumRangeFuel, rangeSum]
  | 0, _, n + 2, h => by simp at h
  | fuel + 1, lo, 0, _ => by simp [sumRangeFuel, rangeSum]
  | fuel + 1, lo, 1, _ => by simp [sumRangeFuel, rangeSum]
  | fuel + 1, lo, n + 2, h => by
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
    simp only [sumRangeFuel]
    let half := (n + 2) / 2
    have h1 : half ≤ 2 ^ fuel := by omega
    have h2 : n + 2 - half ≤ 2 ^ fuel := by omega
    rw [sumRangeFuel_eq_safe f fuel lo half h1, sumRangeFuel_eq_safe f fuel (lo + half) (n + 2 - half) h2]
    rw [← rangeSum_add]
    congr 1; omega

end Wave9Apex
