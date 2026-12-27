module

public import RsaMoments.GeneralCost
public import RsaMoments.LayerCode
public import RsaMoments.RationalApprox
public import RsaMoments.GraphLaw
import all RsaMoments.GeneralCost
import all RsaMoments.RationalApprox
import all RsaMoments.Law

public section
namespace RsaMoments.GeneralAlgorithm

open Finset RsaMoments RsaMoments.Law RsaMoments.GeneralCost
open RsaMoments.LayerCode RsaMoments.RationalApprox

/-! ## Section 1: Primitive bit lengths, bit costs, and unreduced rational arithmetic -/

/-- Bit length of a natural number: `Nat.log 2 n + 1` (at least `1`). -/
@[expose] def natBits (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Bit length of an integer (sign bit plus magnitude bits). -/
@[expose] def intBits (z : ℤ) : ℕ := natBits z.natAbs + 1

/-- Schoolbook bit cost of adding or subtracting numbers of bit lengths `l₁, l₂`. -/
@[expose] def addCost (l₁ l₂ : ℕ) : ℕ := max l₁ l₂ + 1

/-- Schoolbook bit cost of multiplying numbers of bit lengths `l₁, l₂`. -/
@[expose] def mulCost (l₁ l₂ : ℕ) : ℕ := (l₁ + 1) * (l₂ + 1)

/-- Bit cost of comparing two binary strings of lengths `l₁, l₂`. -/
@[expose] def cmpBitsCost (l₁ l₂ : ℕ) : ℕ := l₁ + l₂ + 1

/-- Bit cost of copying a binary string of length `l`. -/
@[expose] def copyCost (l : ℕ) : ℕ := l + 1

theorem natBits_pos (n : ℕ) : 1 ≤ natBits n := Nat.succ_le_succ (Nat.zero_le _)

theorem natBits_mono {a b : ℕ} (h : a ≤ b) : natBits a ≤ natBits b :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

theorem natBits_le_of_lt_pow {a k : ℕ} (hk : 1 ≤ k) (h : a < 2 ^ k) : natBits a ≤ k := by
  unfold natBits
  by_cases ha : a = 0
  · subst ha; simp; omega
  · have hlt : Nat.log 2 a < k := (Nat.log_lt_iff_lt_pow (by omega) ha).mpr h
    omega

theorem natBits_le_of_le_pow {a k : ℕ} (h : a ≤ 2 ^ k) : natBits a ≤ k + 1 := by
  unfold natBits
  have hle : Nat.log 2 a ≤ Nat.log 2 (2 ^ k) := Nat.log_mono_right h
  rw [Nat.log_pow (by omega)] at hle
  omega

theorem natBits_add_le (a b : ℕ) : natBits (a + b) ≤ max (natBits a) (natBits b) + 1 := by
  have ha : a < 2 ^ natBits a := Nat.lt_pow_succ_log_self (by omega) a
  have hb : b < 2 ^ natBits b := Nat.lt_pow_succ_log_self (by omega) b
  set m := max (natBits a) (natBits b)
  have ha' : a < 2 ^ m := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hb' : b < 2 ^ m := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hsum : a + b < 2 ^ (m + 1) := by
    rw [pow_succ]; omega
  exact natBits_le_of_lt_pow (by omega) hsum

theorem natBits_mul_le (a b : ℕ) : natBits (a * b) ≤ natBits a + natBits b := by
  by_cases hab : a * b = 0
  · rw [hab]; unfold natBits; simp; omega
  · have ha : a < 2 ^ natBits a := Nat.lt_pow_succ_log_self (by omega) a
    have hb : b < 2 ^ natBits b := Nat.lt_pow_succ_log_self (by omega) b
    have hmul : a * b < 2 ^ (natBits a + natBits b) := by
      rw [pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt ha hb
    have hlt : Nat.log 2 (a * b) < natBits a + natBits b :=
      (Nat.log_lt_iff_lt_pow (by omega) hab).mpr hmul
    unfold natBits at hlt ⊢
    omega

theorem natBits_pow_le (a k : ℕ) : natBits (a ^ k) ≤ k * natBits a + 1 := by
  induction k with
  | zero => simp [natBits]
  | succ k ih =>
    rw [pow_succ]
    calc natBits (a ^ k * a) ≤ natBits (a ^ k) + natBits a := natBits_mul_le _ _
      _ ≤ (k * natBits a + 1) + natBits a := Nat.add_le_add_right ih _
      _ = (k + 1) * natBits a + 1 := by ring

theorem natBits_le_self_add_one (n : ℕ) : natBits n ≤ n + 1 := by
  unfold natBits
  have : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  omega

theorem intBits_ofNat (n : ℕ) : intBits (n : ℤ) = natBits n + 1 := rfl

theorem intBits_neg (z : ℤ) : intBits (-z) = intBits z := by
  simp [intBits]

theorem intBits_add_le (a b : ℤ) : intBits (a + b) ≤ max (intBits a) (intBits b) + 1 := by
  unfold intBits
  have h1 : (a + b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_add_le a b
  have h2 := (natBits_mono h1).trans (natBits_add_le a.natAbs b.natAbs)
  omega

theorem intBits_sub_le (a b : ℤ) : intBits (a - b) ≤ max (intBits a) (intBits b) + 1 := by
  rw [sub_eq_add_neg]
  simpa [intBits_neg] using intBits_add_le a (-b)

theorem intBits_mul_le (a b : ℤ) : intBits (a * b) ≤ intBits a + intBits b := by
  unfold intBits
  rw [Int.natAbs_mul]
  have h := natBits_mul_le a.natAbs b.natAbs
  omega

theorem intBits_le_of_natAbs_le {z : ℤ} {n : ℕ} (h : z.natAbs ≤ n) :
    intBits z ≤ natBits n + 1 :=
  Nat.add_le_add_right (natBits_mono h) 1

theorem addCost_mono {a₁ a₂ b₁ b₂ : ℕ} (h₁ : a₁ ≤ a₂) (h₂ : b₁ ≤ b₂) :
    addCost a₁ b₁ ≤ addCost a₂ b₂ := by
  unfold addCost; omega

theorem mulCost_mono {a₁ a₂ b₁ b₂ : ℕ} (h₁ : a₁ ≤ a₂) (h₂ : b₁ ≤ b₂) :
    mulCost a₁ b₁ ≤ mulCost a₂ b₂ := by
  unfold mulCost
  exact Nat.mul_le_mul (Nat.add_le_add_right h₁ 1) (Nat.add_le_add_right h₂ 1)

/-- Unreduced rational pair `(num, den)` representing `num / den` with `den > 0`. -/
structure QPair where
  num : ℤ
  den : ℕ
  deriving DecidableEq

/-- Value of a `QPair` in `ℚ`. -/
@[expose] def QPair.toRat (x : QPair) : ℚ := (x.num : ℚ) / (x.den : ℚ)

/-- Validity predicate: positive denominator. -/
@[expose] def QPair.Valid (x : QPair) : Prop := 0 < x.den

/-- Max component bit length of an unreduced rational pair. -/
@[expose] def QPair.bits (x : QPair) : ℕ := max (intBits x.num) (natBits x.den)

@[expose] def qOfNat (n : ℕ) : QPair := ⟨n, 1⟩
@[expose] def qOfInt (z : ℤ) : QPair := ⟨z, 1⟩

/-- Addition of unreduced rationals with exact schoolbook bit cost. -/
@[expose] def qAdd (a b : QPair) : QPair × ℕ :=
  (⟨a.num * (b.den : ℤ) + b.num * (a.den : ℤ), a.den * b.den⟩,
   mulCost (intBits a.num) (natBits b.den) +
   mulCost (intBits b.num) (natBits a.den) +
   addCost (intBits a.num + natBits b.den) (intBits b.num + natBits a.den) +
   mulCost (natBits a.den) (natBits b.den))

/-- Subtraction of unreduced rationals with exact schoolbook bit cost. -/
@[expose] def qSub (a b : QPair) : QPair × ℕ :=
  (⟨a.num * (b.den : ℤ) - b.num * (a.den : ℤ), a.den * b.den⟩,
   mulCost (intBits a.num) (natBits b.den) +
   mulCost (intBits b.num) (natBits a.den) +
   addCost (intBits a.num + natBits b.den) (intBits b.num + natBits a.den) +
   mulCost (natBits a.den) (natBits b.den))

/-- Multiplication of unreduced rationals with exact schoolbook bit cost. -/
@[expose] def qMul (a b : QPair) : QPair × ℕ :=
  (⟨a.num * b.num, a.den * b.den⟩,
   mulCost (intBits a.num) (intBits b.num) +
   mulCost (natBits a.den) (natBits b.den))

/-- Division of an unreduced rational by a strictly positive one (`0 < b.num`). -/
@[expose] def qDivPos (a b : QPair) : QPair × ℕ :=
  (⟨a.num * (b.den : ℤ), a.den * b.num.natAbs⟩,
   mulCost (intBits a.num) (natBits b.den) +
   mulCost (natBits a.den) (natBits b.num.natAbs))

/-- Exact `≤` comparison on valid `QPair`s with bit cost. -/
@[expose] def qLe (a b : QPair) : Bool × ℕ :=
  (decide (a.num * (b.den : ℤ) ≤ b.num * (a.den : ℤ)),
   mulCost (intBits a.num) (natBits b.den) +
   mulCost (intBits b.num) (natBits a.den) +
   addCost (intBits a.num + natBits b.den) (intBits b.num + natBits a.den))

/-- Repeated multiplication for `a ^ k` on `QPair` with exact bit cost. -/
@[expose] def qPow (a : QPair) : ℕ → QPair × ℕ
  | 0 => (qOfNat 1, 0)
  | k + 1 =>
    let (p, c₁) := qPow a k
    let (r, c₂) := qMul p a
    (r, c₁ + c₂)

/-- Summation `∑ k ∈ range m, f k` on `QPair` with exact bit cost. -/
@[expose] def qSum (f : ℕ → QPair × ℕ) : ℕ → QPair × ℕ
  | 0 => (qOfNat 0, 0)
  | m + 1 =>
    let (acc, c₁) := qSum f m
    let (term, c₂) := f m
    let (res, c₃) := qAdd acc term
    (res, c₁ + c₂ + c₃)

theorem qOfNat_valid (n : ℕ) : (qOfNat n).Valid := Nat.one_pos
theorem qOfNat_toRat (n : ℕ) : (qOfNat n).toRat = (n : ℚ) := by simp [qOfNat, QPair.toRat]
theorem qOfNat_bits (n : ℕ) : (qOfNat n).bits = natBits n + 1 := by
  simp [qOfNat, QPair.bits, intBits, natBits]

theorem qOfInt_valid (z : ℤ) : (qOfInt z).Valid := Nat.one_pos
theorem qOfInt_toRat (z : ℤ) : (qOfInt z).toRat = (z : ℚ) := by simp [qOfInt, QPair.toRat]

theorem qAdd_valid {a b : QPair} (ha : a.Valid) (hb : b.Valid) : (qAdd a b).1.Valid :=
  Nat.mul_pos ha hb

theorem qAdd_toRat {a b : QPair} (ha : a.Valid) (hb : b.Valid) :
    (qAdd a b).1.toRat = a.toRat + b.toRat := by
  have ha' : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hb' : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  simp only [qAdd, QPair.toRat]
  push_cast
  field_simp

theorem qAdd_bits (a b : QPair) : (qAdd a b).1.bits ≤ a.bits + b.bits + 2 := by
  simp only [qAdd, QPair.bits]
  have h1 := intBits_add_le (a.num * (b.den : ℤ)) (b.num * (a.den : ℤ))
  have h2 := intBits_mul_le a.num (b.den : ℤ)
  have h3 := intBits_mul_le b.num (a.den : ℤ)
  have h4 := natBits_mul_le a.den b.den
  rw [intBits_ofNat] at h2 h3
  omega

theorem qAdd_cost_le (a b : QPair) : (qAdd a b).2 ≤ 4 * (a.bits + b.bits + 2) ^ 2 := by
  simp only [qAdd, QPair.bits, mulCost, addCost]
  set x := max (intBits a.num) (natBits a.den) + max (intBits b.num) (natBits b.den) + 2
  have h1 : (intBits a.num + 1) * (natBits b.den + 1) ≤ x * x :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (intBits b.num + 1) * (natBits a.den + 1) ≤ x * x :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : max (intBits a.num + natBits b.den) (intBits b.num + natBits a.den) + 1 ≤ x * x := by
    have : max (intBits a.num + natBits b.den) (intBits b.num + natBits a.den) + 1 ≤ x := by omega
    exact this.trans (Nat.le_mul_self x)
  have h4 : (natBits a.den + 1) * (natBits b.den + 1) ≤ x * x :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [sq]
  omega

theorem qSub_valid {a b : QPair} (ha : a.Valid) (hb : b.Valid) : (qSub a b).1.Valid :=
  Nat.mul_pos ha hb

theorem qSub_toRat {a b : QPair} (ha : a.Valid) (hb : b.Valid) :
    (qSub a b).1.toRat = a.toRat - b.toRat := by
  have ha' : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha)
  have hb' : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  simp only [qSub, QPair.toRat]
  push_cast
  field_simp

theorem qSub_bits (a b : QPair) : (qSub a b).1.bits ≤ a.bits + b.bits + 2 := by
  simp only [qSub, QPair.bits]
  have h1 := intBits_sub_le (a.num * (b.den : ℤ)) (b.num * (a.den : ℤ))
  have h2 := intBits_mul_le a.num (b.den : ℤ)
  have h3 := intBits_mul_le b.num (a.den : ℤ)
  have h4 := natBits_mul_le a.den b.den
  rw [intBits_ofNat] at h2 h3
  omega

theorem qSub_cost_le (a b : QPair) : (qSub a b).2 ≤ 4 * (a.bits + b.bits + 2) ^ 2 :=
  qAdd_cost_le a b

theorem qMul_valid {a b : QPair} (ha : a.Valid) (hb : b.Valid) : (qMul a b).1.Valid :=
  Nat.mul_pos ha hb

theorem qMul_toRat (a b : QPair) : (qMul a b).1.toRat = a.toRat * b.toRat := by
  simp only [qMul, QPair.toRat]
  push_cast
  ring

theorem qMul_bits (a b : QPair) : (qMul a b).1.bits ≤ a.bits + b.bits := by
  simp only [qMul, QPair.bits]
  have h1 := intBits_mul_le a.num b.num
  have h2 := natBits_mul_le a.den b.den
  omega

theorem qMul_cost_le (a b : QPair) : (qMul a b).2 ≤ 2 * (a.bits + b.bits + 2) ^ 2 := by
  simp only [qMul, QPair.bits, mulCost]
  set x := max (intBits a.num) (natBits a.den) + max (intBits b.num) (natBits b.den) + 2
  have h1 : (intBits a.num + 1) * (intBits b.num + 1) ≤ x * x :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (natBits a.den + 1) * (natBits b.den + 1) ≤ x * x :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [sq]
  omega

theorem qDivPos_valid {a b : QPair} (ha : a.Valid) (hbn : 0 < b.num) :
    (qDivPos a b).1.Valid := by
  simp only [qDivPos, QPair.Valid]
  exact Nat.mul_pos ha (Int.natAbs_pos.mpr (ne_of_gt hbn))

theorem qDivPos_toRat {a b : QPair} (hb : b.Valid) (hbn : 0 < b.num) :
    (qDivPos a b).1.toRat = a.toRat / b.toRat := by
  have hbd : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hbn_eq : (b.num.natAbs : ℤ) = b.num := Int.natAbs_of_nonneg (le_of_lt hbn)
  have hbn' : (b.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hbn)
  simp only [qDivPos, QPair.toRat]
  have hcast : ((b.num.natAbs : ℕ) : ℚ) = (b.num : ℚ) := by
    rw [← Int.cast_natCast, hbn_eq]
  push_cast
  rw [hcast]
  field_simp

theorem qDivPos_bits (a b : QPair) : (qDivPos a b).1.bits ≤ a.bits + b.bits + 1 := by
  simp only [qDivPos, QPair.bits]
  have h1 := intBits_mul_le a.num (b.den : ℤ)
  have h2 := natBits_mul_le a.den b.num.natAbs
  rw [intBits_ofNat] at h1
  have h3 : natBits b.num.natAbs ≤ intBits b.num := by unfold intBits; omega
  omega

theorem qDivPos_cost_le (a b : QPair) : (qDivPos a b).2 ≤ 2 * (a.bits + b.bits + 2) ^ 2 := by
  simp only [qDivPos, QPair.bits, mulCost]
  set x := max (intBits a.num) (natBits a.den) + max (intBits b.num) (natBits b.den) + 2
  have h1 : (intBits a.num + 1) * (natBits b.den + 1) ≤ x * x :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : natBits b.num.natAbs ≤ intBits b.num := by unfold intBits; omega
  have h2 : (natBits a.den + 1) * (natBits b.num.natAbs + 1) ≤ x * x :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [sq]
  omega

theorem qLe_iff {a b : QPair} (ha : a.Valid) (hb : b.Valid) :
    (qLe a b).1 = true ↔ a.toRat ≤ b.toRat := by
  simp only [qLe, decide_eq_true_eq, QPair.toRat]
  have ha' : (0 : ℚ) < (a.den : ℚ) := Nat.cast_pos.mpr ha
  have hb' : (0 : ℚ) < (b.den : ℚ) := Nat.cast_pos.mpr hb
  rw [div_le_div_iff₀ ha' hb']
  exact_mod_cast Iff.rfl

theorem qLe_cost_le (a b : QPair) : (qLe a b).2 ≤ 3 * (a.bits + b.bits + 2) ^ 2 := by
  simp only [qLe, QPair.bits, mulCost, addCost]
  set x := max (intBits a.num) (natBits a.den) + max (intBits b.num) (natBits b.den) + 2
  have h1 : (intBits a.num + 1) * (natBits b.den + 1) ≤ x * x :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (intBits b.num + 1) * (natBits a.den + 1) ≤ x * x :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 : max (intBits a.num + natBits b.den) (intBits b.num + natBits a.den) + 1 ≤ x * x := by
    have : max (intBits a.num + natBits b.den) (intBits b.num + natBits a.den) + 1 ≤ x := by omega
    exact this.trans (Nat.le_mul_self x)
  rw [sq]
  omega

theorem qPow_valid {a : QPair} (ha : a.Valid) (k : ℕ) : (qPow a k).1.Valid := by
  induction k with
  | zero => exact qOfNat_valid 1
  | succ k ih => exact qMul_valid ih ha

theorem qPow_toRat (a : QPair) (k : ℕ) : (qPow a k).1.toRat = a.toRat ^ k := by
  induction k with
  | zero => simp [qPow, qOfNat_toRat]
  | succ k ih => simp [qPow, qMul_toRat, ih, pow_succ]

theorem qPow_bits (a : QPair) (k : ℕ) : (qPow a k).1.bits ≤ k * a.bits + 3 := by
  induction k with
  | zero => simp [qPow, qOfNat_bits, natBits]
  | succ k ih =>
    simp only [qPow]
    calc (qMul (qPow a k).1 a).1.bits
        ≤ (qPow a k).1.bits + a.bits := qMul_bits _ _
      _ ≤ (k * a.bits + 3) + a.bits := Nat.add_le_add_right ih _
      _ = (k + 1) * a.bits + 3 := by ring

theorem qPow_cost_le (a : QPair) (k : ℕ) :
    (qPow a k).2 ≤ 2 * k * ((k + 1) * a.bits + 5) ^ 2 := by
  induction k with
  | zero => simp [qPow]
  | succ k ih =>
    simp only [qPow]
    have hmul := qMul_cost_le (qPow a k).1 a
    have hbits := qPow_bits a k
    have h1 : (qPow a k).1.bits + a.bits + 2 ≤ (k + 1 + 1) * a.bits + 5 := by nlinarith
    have h2 : ((qPow a k).1.bits + a.bits + 2) ^ 2 ≤ ((k + 1 + 1) * a.bits + 5) ^ 2 :=
      Nat.pow_le_pow_left h1 2
    have h3 : ((k + 1) * a.bits + 5) ^ 2 ≤ ((k + 1 + 1) * a.bits + 5) ^ 2 :=
      Nat.pow_le_pow_left (by nlinarith) 2
    have h4 : 2 * k * ((k + 1) * a.bits + 5) ^ 2 ≤ 2 * k * ((k + 1 + 1) * a.bits + 5) ^ 2 :=
      Nat.mul_le_mul_left _ h3
    calc (qPow a k).2 + (qMul (qPow a k).1 a).2
        ≤ 2 * k * ((k + 1 + 1) * a.bits + 5) ^ 2 + 2 * ((k + 1 + 1) * a.bits + 5) ^ 2 :=
          Nat.add_le_add (ih.trans h4) (hmul.trans (Nat.mul_le_mul_left 2 h2))
      _ = 2 * (k + 1) * ((k + 1 + 1) * a.bits + 5) ^ 2 := by ring

theorem qSum_valid {f : ℕ → QPair × ℕ} {m : ℕ} (hf : ∀ k < m, (f k).1.Valid) :
    (qSum f m).1.Valid := by
  induction m with
  | zero => exact qOfNat_valid 0
  | succ m ih =>
    exact qAdd_valid (ih fun k hk => hf k (Nat.lt_succ_of_lt hk)) (hf m (Nat.lt_succ_self m))

theorem qSum_toRat {f : ℕ → QPair × ℕ} {m : ℕ} (hf : ∀ k < m, (f k).1.Valid) :
    (qSum f m).1.toRat = ∑ k ∈ range m, (f k).1.toRat := by
  induction m with
  | zero => simp [qSum, qOfNat_toRat]
  | succ m ih =>
    have hprev := ih fun k hk => hf k (Nat.lt_succ_of_lt hk)
    have hv := qSum_valid (f := f) (m := m) fun k hk => hf k (Nat.lt_succ_of_lt hk)
    simp only [qSum, sum_range_succ]
    rw [qAdd_toRat hv (hf m (Nat.lt_succ_self m)), hprev]

theorem qSum_bits {f : ℕ → QPair × ℕ} {m B : ℕ} (hf : ∀ k < m, (f k).1.bits ≤ B) :
    (qSum f m).1.bits ≤ m * (B + 2) + 3 := by
  induction m with
  | zero => simp [qSum, qOfNat_bits, natBits]
  | succ m ih =>
    simp only [qSum]
    have hprev := ih fun k hk => hf k (Nat.lt_succ_of_lt hk)
    have hcurr := hf m (Nat.lt_succ_self m)
    have hadd := qAdd_bits (qSum f m).1 (f m).1
    nlinarith

theorem qSum_cost_le {f : ℕ → QPair × ℕ} {m B T : ℕ}
    (hb : ∀ k < m, (f k).1.bits ≤ B) (hc : ∀ k < m, (f k).2 ≤ T) :
    (qSum f m).2 ≤ m * T + 4 * m * ((m + 1) * (B + 2) + 5) ^ 2 := by
  induction m with
  | zero => simp [qSum]
  | succ m ih =>
    simp only [qSum]
    have hprev := ih (fun k hk => hb k (Nat.lt_succ_of_lt hk))
                     (fun k hk => hc k (Nat.lt_succ_of_lt hk))
    have hsb := qSum_bits (f := f) (m := m) (B := B) fun k hk => hb k (Nat.lt_succ_of_lt hk)
    have hfb := hb m (Nat.lt_succ_self m)
    have hfc := hc m (Nat.lt_succ_self m)
    have hadd := qAdd_cost_le (qSum f m).1 (f m).1
    have h1 : (qSum f m).1.bits + (f m).1.bits + 2 ≤ (m + 1 + 1) * (B + 2) + 5 := by nlinarith
    have h2 : ((qSum f m).1.bits + (f m).1.bits + 2) ^ 2 ≤ ((m + 1 + 1) * (B + 2) + 5) ^ 2 :=
      Nat.pow_le_pow_left h1 2
    have h3 : ((m + 1) * (B + 2) + 5) ^ 2 ≤ ((m + 1 + 1) * (B + 2) + 5) ^ 2 :=
      Nat.pow_le_pow_left (by nlinarith) 2
    have h4 : 4 * m * ((m + 1) * (B + 2) + 5) ^ 2 ≤ 4 * m * ((m + 1 + 1) * (B + 2) + 5) ^ 2 :=
      Nat.mul_le_mul_left _ h3
    calc (qSum f m).2 + (f m).2 + (qAdd (qSum f m).1 (f m).1).2
        ≤ (m * T + 4 * m * ((m + 1 + 1) * (B + 2) + 5) ^ 2) + T +
            4 * ((m + 1 + 1) * (B + 2) + 5) ^ 2 := by omega
      _ = (m + 1) * T + 4 * (m + 1) * ((m + 1 + 1) * (B + 2) + 5) ^ 2 := by ring

/-! ## Section 2: Uniform local access oracle and history aggregation with bit cost -/

/-- Uniform local access oracle for a graph of maximum degree `≤ d` with
    family-uniform local-access polynomial parameters `(C, degree)`. -/
structure LocalGraphOracle (V : Type*) [DecidableEq V] (d C degree : ℕ) where
  root : V
  neighbors : V → List V
  neighbors_nodup : ∀ v, (neighbors v).Nodup
  symm : ∀ u v, u ∈ neighbors v → v ∈ neighbors u
  irrefl : ∀ v, v ∉ neighbors v
  deg : ∀ v, (neighbors v).length ≤ d
  name : V → List Bool
  unique : Function.Injective name
  bits : V → ℕ
  bound : ∀ j, ∀ s ∈ layer (fun v => (neighbors v).toFinset) root j, ∀ v ∈ s,
    (name v).length + bits v ≤ C * (j + 1) ^ degree

/-- Adjacency finset induced by `LocalGraphOracle.neighbors`. -/
@[expose] def LocalGraphOracle.adj {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (v : V) : Finset V :=
  (G.neighbors v).toFinset

theorem LocalGraphOracle.adj_symm {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) {u v : V} (h : u ∈ G.adj v) : v ∈ G.adj u := by
  simp only [LocalGraphOracle.adj, List.mem_toFinset] at h ⊢
  exact G.symm u v h

theorem LocalGraphOracle.adj_irrefl {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (v : V) : v ∉ G.adj v := by
  simp only [LocalGraphOracle.adj, List.mem_toFinset]
  exact G.irrefl v

theorem LocalGraphOracle.adj_deg {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (v : V) : (G.adj v).card ≤ d := by
  rw [LocalGraphOracle.adj, List.toFinset_card_of_nodup (G.neighbors_nodup v)]
  exact G.deg v

/-- Convert a `LocalGraphOracle` into `GeneralCost.LocalAccess`. -/
@[expose] def LocalGraphOracle.toLocalAccess {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) : LocalAccess G.adj G.root where
  name := G.name
  unique := G.unique
  bits := G.bits
  C := C
  degree := degree
  bound := G.bound

/-- Layer cardinality bound from the layer encoding (`LayerCode.layer_card_bound_of_localAccess`). -/
theorem LocalGraphOracle.layer_card_bound {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (hd : 3 ≤ d) (j : ℕ) :
    ((layer G.adj G.root j).card : ℝ) ≤ (((d : ℝ) - 1) / (d - 2)) ^ d * growth d ^ j :=
  LayerCode.layer_card_bound_of_localAccess G.adj G.root hd
    (fun _ _ h => G.adj_symm h) G.adj_irrefl G.adj_deg G.toLocalAccess j

/-! ### Lexicographic order on binary names and vertex lists -/

/-- Three-way lexicographic comparison on `List Bool`. -/
@[expose] def listBoolCmp : List Bool → List Bool → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
    if a == b then listBoolCmp as bs
    else if !a then .lt else .gt

private theorem listBoolCmp_eq_iff : ∀ {l₁ l₂ : List Bool},
    listBoolCmp l₁ l₂ = .eq ↔ l₁ = l₂
  | [], [] => by simp [listBoolCmp]
  | [], _ :: _ => by simp [listBoolCmp]
  | _ :: _, [] => by simp [listBoolCmp]
  | a :: as, b :: bs => by
    cases a <;> cases b <;> simp [listBoolCmp, listBoolCmp_eq_iff]

private theorem listBoolCmp_lt_trans : ∀ {l₁ l₂ l₃ : List Bool},
    listBoolCmp l₁ l₂ = .lt → listBoolCmp l₂ l₃ = .lt → listBoolCmp l₁ l₃ = .lt
  | [], [], _, h, _ => by simp [listBoolCmp] at h
  | [], _ :: _, [], _, h => by simp [listBoolCmp] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [listBoolCmp] at h
  | _ :: _, _ :: _, [], _, h => by simp [listBoolCmp] at h
  | a :: as, b :: bs, c :: cs, h₁, h₂ => by
    cases a <;> cases b <;> cases c <;> simp [listBoolCmp] at h₁ h₂ ⊢
    · exact listBoolCmp_lt_trans h₁ h₂
    · exact listBoolCmp_lt_trans h₁ h₂

private theorem listBoolCmp_gt_iff : ∀ {l₁ l₂ : List Bool},
    listBoolCmp l₁ l₂ = .gt ↔ listBoolCmp l₂ l₁ = .lt
  | [], [] => by simp [listBoolCmp]
  | [], _ :: _ => by simp [listBoolCmp]
  | _ :: _, [] => by simp [listBoolCmp]
  | a :: as, b :: bs => by
    cases a <;> cases b <;> simp [listBoolCmp, listBoolCmp_gt_iff]

private theorem listBoolCmp_lt_irrefl (l : List Bool) : listBoolCmp l l ≠ .lt := by
  have h : listBoolCmp l l = .eq := listBoolCmp_eq_iff.mpr rfl
  rw [h]; decide

/-- Three-way comparison of vertices by their binary names. -/
@[expose] def nameCmp {V : Type*} (name : V → List Bool) (u v : V) : Ordering :=
  listBoolCmp (name u) (name v)

/-- Strict total order on vertices induced by `name`. -/
@[expose] def nameLt {V : Type*} (name : V → List Bool) (u v : V) : Prop :=
  nameCmp name u v = .lt

theorem nameCmp_eq_iff {V : Type*} {name : V → List Bool} (hname : Function.Injective name)
    {u v : V} : nameCmp name u v = .eq ↔ u = v := by
  simp only [nameCmp, listBoolCmp_eq_iff, hname.eq_iff]

theorem nameLt_trans {V : Type*} {name : V → List Bool} {u v w : V}
    (h₁ : nameLt name u v) (h₂ : nameLt name v w) : nameLt name u w :=
  listBoolCmp_lt_trans h₁ h₂

theorem nameLt_irrefl {V : Type*} {name : V → List Bool} (u : V) : ¬ nameLt name u u :=
  listBoolCmp_lt_irrefl (name u)

theorem nameCmp_gt_iff {V : Type*} {name : V → List Bool} {u v : V} :
    nameCmp name u v = .gt ↔ nameLt name v u :=
  listBoolCmp_gt_iff

theorem sorted_eq_of_toFinset_eq {V : Type*} [DecidableEq V] {name : V → List Bool}
    (hname : Function.Injective name) :
    ∀ {l₁ l₂ : List V}, l₁.Pairwise (nameLt name) → l₂.Pairwise (nameLt name) →
      l₁.toFinset = l₂.toFinset → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], v :: vs, _, _, h => by
    have hv : v ∈ ([] : List V).toFinset := h ▸ List.mem_toFinset.mpr (by simp)
    simp at hv
  | u :: us, [], _, _, h => by
    have hu : u ∈ ([] : List V).toFinset := h.symm ▸ List.mem_toFinset.mpr (by simp)
    simp at hu
  | u :: us, v :: vs, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hu_in : u ∈ v :: vs := by
      have : u ∈ (v :: vs).toFinset := h ▸ List.mem_toFinset.mpr (by simp)
      exact List.mem_toFinset.mp this
    have hv_in : v ∈ u :: us := by
      have : v ∈ (u :: us).toFinset := h.symm ▸ List.mem_toFinset.mpr (by simp)
      exact List.mem_toFinset.mp this
    have huv : u = v := by
      rcases List.mem_cons.mp hu_in with rfl | hu_vs
      · rfl
      · rcases List.mem_cons.mp hv_in with rfl | hv_us
        · rfl
        · exfalso
          exact nameLt_irrefl u (nameLt_trans (h₁.1 v hv_us) (h₂.1 u hu_vs))
    subst huv
    congr 1
    apply sorted_eq_of_toFinset_eq hname h₁.2 h₂.2
    ext x
    simp only [List.mem_toFinset]
    have hmem : x ∈ u :: us ↔ x ∈ u :: vs := by
      simpa only [List.mem_toFinset] using Finset.ext_iff.mp h x
    constructor
    · intro hx
      have hne : x ≠ u := fun heq => nameLt_irrefl u (heq ▸ h₁.1 x hx)
      rcases List.mem_cons.mp (hmem.mp (List.mem_cons_of_mem u hx)) with rfl | h'
      · exact absurd rfl hne
      · exact h'
    · intro hx
      have hne : x ≠ u := fun heq => nameLt_irrefl u (heq ▸ h₂.1 x hx)
      rcases List.mem_cons.mp (hmem.mpr (List.mem_cons_of_mem u hx)) with rfl | h'
      · exact absurd rfl hne
      · exact h'

/-- Three-way lexicographic comparison of vertex lists with exact bit cost. -/
@[expose] def setCmp {V : Type*} (name : V → List Bool) :
    List V → List V → Ordering × ℕ
  | [], [] => (.eq, 1)
  | [], _ :: _ => (.lt, 1)
  | _ :: _, [] => (.gt, 1)
  | u :: us, v :: vs =>
    let c := cmpBitsCost (name u).length (name v).length
    match nameCmp name u v with
    | .eq =>
      let (o, c') := setCmp name us vs
      (o, c + c')
    | .lt => (.lt, c)
    | .gt => (.gt, c)

/-- Strict total order on `List V` induced by `setCmp`. -/
@[expose] def setLt {V : Type*} (name : V → List Bool) (l₁ l₂ : List V) : Prop :=
  (setCmp name l₁ l₂).1 = .lt

theorem setCmp_eq_iff {V : Type*} {name : V → List Bool} (hname : Function.Injective name) :
    ∀ {l₁ l₂ : List V}, (setCmp name l₁ l₂).1 = .eq ↔ l₁ = l₂
  | [], [] => by simp [setCmp]
  | [], _ :: _ => by simp [setCmp]
  | _ :: _, [] => by simp [setCmp]
  | u :: us, v :: vs => by
    simp only [setCmp]
    cases h : nameCmp name u v with
    | lt =>
      simp only [reduceCtorEq, false_iff]
      intro heq
      have : u = v := (List.cons.inj heq).1
      subst this
      exact nameLt_irrefl u h
    | gt =>
      simp only [reduceCtorEq, false_iff]
      intro heq
      have : u = v := (List.cons.inj heq).1
      subst this
      exact nameLt_irrefl u (nameCmp_gt_iff.mp h)
    | eq =>
      have huv : u = v := (nameCmp_eq_iff hname).mp h
      subst huv
      simp [setCmp_eq_iff hname]

theorem setCmp_gt_iff {V : Type*} {name : V → List Bool} :
    ∀ {l₁ l₂ : List V}, (setCmp name l₁ l₂).1 = .gt ↔ setLt name l₂ l₁
  | [], [] => by simp [setLt, setCmp]
  | [], _ :: _ => by simp [setLt, setCmp]
  | _ :: _, [] => by simp [setLt, setCmp]
  | u :: us, v :: vs => by
    simp only [setLt, setCmp]
    cases h : nameCmp name u v with
    | lt =>
      have h' : nameCmp name v u = .gt := nameCmp_gt_iff.mpr h
      simp [h']
    | gt =>
      have h' : nameCmp name v u = .lt := nameCmp_gt_iff.mp h
      simp [h']
    | eq =>
      have h' : nameCmp name v u = .eq := by
        simp only [nameCmp, listBoolCmp_eq_iff] at h ⊢; exact h.symm
      simp [h', setCmp_gt_iff, setLt]

theorem setLt_trans {V : Type*} {name : V → List Bool} :
    ∀ {l₁ l₂ l₃ : List V}, setLt name l₁ l₂ → setLt name l₂ l₃ → setLt name l₁ l₃
  | [], [], _, h, _ => by simp [setLt, setCmp] at h
  | [], _ :: _, [], _, h => by simp [setLt, setCmp] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [setLt, setCmp] at h
  | _ :: _, _ :: _, [], _, h => by simp [setLt, setCmp] at h
  | u :: us, v :: vs, w :: ws, h₁, h₂ => by
    simp only [setLt, setCmp] at h₁ h₂ ⊢
    cases huv : nameCmp name u v <;> rw [huv] at h₁
    · cases hvw : nameCmp name v w <;> rw [hvw] at h₂
      · have huw : nameCmp name u w = .lt := nameLt_trans huv hvw
        rw [huw]
      · have hvw_eq : name v = name w := listBoolCmp_eq_iff.mp hvw
        have huw : nameCmp name u w = .lt := by simpa [nameCmp, hvw_eq] using huv
        rw [huw]
      · simp at h₂
    · have huv_eq : name u = name v := listBoolCmp_eq_iff.mp huv
      cases hvw : nameCmp name v w <;> rw [hvw] at h₂
      · have huw : nameCmp name u w = .lt := by simpa [nameCmp, huv_eq] using hvw
        rw [huw]
      · have hvw_eq : name v = name w := listBoolCmp_eq_iff.mp hvw
        have huw : nameCmp name u w = .eq := listBoolCmp_eq_iff.mpr (huv_eq.trans hvw_eq)
        rw [huw]
        exact setLt_trans h₁ h₂
      · simp at h₂
    · simp at h₁

theorem setLt_irrefl {V : Type*} {name : V → List Bool} (hname : Function.Injective name)
    (l : List V) : ¬ setLt name l l := by
  have h : (setCmp name l l).1 = .eq := (setCmp_eq_iff hname).mpr rfl
  simp [setLt, h]

theorem setCmp_cost_le {V : Type*} {name : V → List Bool} {M : ℕ} :
    ∀ {l₁ l₂ : List V},
      (∀ u ∈ l₁, (name u).length ≤ M) →
      (∀ v ∈ l₂, (name v).length ≤ M) →
      (setCmp name l₁ l₂).2 ≤ (l₁.length + 1) * (2 * M + 1)
  | [], [], _, _ => by simp [setCmp]
  | [], _ :: _, _, _ => by simp [setCmp]
  | _ :: _, [], _, _ => by simp [setCmp]; nlinarith
  | u :: us, v :: vs, h₁, h₂ => by
    simp only [setCmp]
    have hu : (name u).length ≤ M := h₁ u (by simp)
    have hv : (name v).length ≤ M := h₂ v (by simp)
    have hc : cmpBitsCost (name u).length (name v).length ≤ 2 * M + 1 := by
      unfold cmpBitsCost; omega
    cases nameCmp name u v with
    | lt => simp only [List.length_cons]; nlinarith
    | gt => simp only [List.length_cons]; nlinarith
    | eq =>
      have ih := setCmp_cost_le (M := M) (l₁ := us) (l₂ := vs)
        (fun x hx => h₁ x (by simp [hx]))
        (fun x hx => h₂ x (by simp [hx]))
      simp only [List.length_cons]
      nlinarith

/-! ### Sorted vertex list membership, deduplicated insertion, and boundary enumeration -/

/-- Linear membership check on a vertex list using binary name comparison with bit cost. -/
@[expose] def memSorted {V : Type*} (name : V → List Bool) (u : V) : List V → Bool × ℕ
  | [] => (false, 1)
  | v :: vs =>
    let c := cmpBitsCost (name u).length (name v).length
    match nameCmp name u v with
    | .eq => (true, c)
    | _ =>
      let (b, c') := memSorted name u vs
      (b, c + c')

theorem memSorted_iff {V : Type*} {name : V → List Bool} (hname : Function.Injective name)
    (u : V) : ∀ l : List V, (memSorted name u l).1 = true ↔ u ∈ l
  | [] => by simp [memSorted]
  | v :: vs => by
    simp only [memSorted]
    cases h : nameCmp name u v with
    | eq =>
      have huv : u = v := (nameCmp_eq_iff hname).mp h
      subst huv; simp
    | lt =>
      have hne : u ≠ v := fun heq => by subst heq; exact nameLt_irrefl u h
      simp [memSorted_iff hname u vs, hne]
    | gt =>
      have hne : u ≠ v := fun heq => by subst heq; exact nameLt_irrefl u (nameCmp_gt_iff.mp h)
      simp [memSorted_iff hname u vs, hne]

theorem memSorted_cost_le {V : Type*} {name : V → List Bool} {M : ℕ} {u : V}
    (hu : (name u).length ≤ M) :
    ∀ {l : List V}, (∀ v ∈ l, (name v).length ≤ M) →
      (memSorted name u l).2 ≤ (l.length + 1) * (2 * M + 1)
  | [], _ => by simp [memSorted]
  | v :: vs, hl => by
    simp only [memSorted]
    have hv : (name v).length ≤ M := hl v (by simp)
    have hc : cmpBitsCost (name u).length (name v).length ≤ 2 * M + 1 := by
      unfold cmpBitsCost; omega
    have ih := memSorted_cost_le (l := vs) hu (fun x hx => hl x (by simp [hx]))
    cases nameCmp name u v <;> simp only [List.length_cons] <;> nlinarith

/-- Insert `u` into a strictly sorted vertex list without duplicates, tracking bit cost. -/
@[expose] def insertVertDedup {V : Type*} (name : V → List Bool) (u : V) :
    List V → List V × ℕ
  | [] => ([u], copyCost (name u).length)
  | v :: vs =>
    let c := cmpBitsCost (name u).length (name v).length
    match nameCmp name u v with
    | .lt => (u :: v :: vs, c + copyCost (name u).length)
    | .eq => (v :: vs, c)
    | .gt =>
      let (vs', c') := insertVertDedup name u vs
      (v :: vs', c + copyCost (name v).length + c')

theorem insertVertDedup_mem {V : Type*} {name : V → List Bool} (hname : Function.Injective name)
    (u : V) : ∀ (l : List V) (x : V),
      x ∈ (insertVertDedup name u l).1 ↔ x = u ∨ x ∈ l
  | [], x => by simp [insertVertDedup]
  | v :: vs, x => by
    simp only [insertVertDedup]
    cases h : nameCmp name u v with
    | lt => simp
    | eq =>
      have huv : u = v := (nameCmp_eq_iff hname).mp h
      subst huv; simp
    | gt =>
      simp only [List.mem_cons, insertVertDedup_mem hname u vs x]
      tauto

theorem insertVertDedup_toFinset {V : Type*} [DecidableEq V] {name : V → List Bool}
    (hname : Function.Injective name) (u : V) (l : List V) :
    (insertVertDedup name u l).1.toFinset = insert u l.toFinset := by
  ext x
  simp [List.mem_toFinset, insertVertDedup_mem hname u l x]

theorem insertVertDedup_pairwise {V : Type*} {name : V → List Bool}
    (hname : Function.Injective name) (u : V) :
    ∀ {l : List V}, l.Pairwise (nameLt name) →
      (insertVertDedup name u l).1.Pairwise (nameLt name)
  | [], _ => by simp [insertVertDedup]
  | v :: vs, hl => by
    rw [List.pairwise_cons] at hl
    simp only [insertVertDedup]
    cases h : nameCmp name u v with
    | lt =>
      rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun x hx => ?_, hl.1, hl.2⟩
      rcases List.mem_cons.mp hx with rfl | hvs
      · exact h
      · exact nameLt_trans h (hl.1 x hvs)
    | eq =>
      rw [List.pairwise_cons]; exact hl
    | gt =>
      rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, insertVertDedup_pairwise hname u hl.2⟩
      rcases (insertVertDedup_mem hname u vs x).mp hx with rfl | hvs
      · exact nameCmp_gt_iff.mp h
      · exact hl.1 x hvs

theorem insertVertDedup_length_le {V : Type*} (name : V → List Bool) (u : V) :
    ∀ l : List V, (insertVertDedup name u l).1.length ≤ l.length + 1
  | [] => by simp [insertVertDedup]
  | v :: vs => by
    simp only [insertVertDedup]
    cases nameCmp name u v with
    | lt => simp
    | eq => simp
    | gt =>
      have ih := insertVertDedup_length_le name u vs
      simp only [List.length_cons]
      omega

theorem insertVertDedup_cost_le {V : Type*} {name : V → List Bool} {M : ℕ} {u : V}
    (hu : (name u).length ≤ M) :
    ∀ {l : List V}, (∀ v ∈ l, (name v).length ≤ M) →
      (insertVertDedup name u l).2 ≤ (l.length + 1) * (3 * M + 2)
  | [], _ => by simp [insertVertDedup, copyCost]; omega
  | v :: vs, hl => by
    simp only [insertVertDedup]
    have hv : (name v).length ≤ M := hl v (by simp)
    have hc : cmpBitsCost (name u).length (name v).length ≤ 2 * M + 1 := by
      unfold cmpBitsCost; omega
    have hcu : copyCost (name u).length ≤ M + 1 := by unfold copyCost; omega
    have hcv : copyCost (name v).length ≤ M + 1 := by unfold copyCost; omega
    cases nameCmp name u v with
    | lt => simp only [List.length_cons]; nlinarith
    | eq => simp only [List.length_cons]; nlinarith
    | gt =>
      have ih := insertVertDedup_cost_le (l := vs) hu (fun x hx => hl x (by simp [hx]))
      simp only [List.length_cons]
      nlinarith

/-- Add all vertices in `nbrs` not in `l` into the sorted accumulator `acc`. -/
@[expose] def addNeighborsBoundary {V : Type*} (name : V → List Bool) (l : List V) :
    List V → List V → List V × ℕ
  | [], acc => (acc, 0)
  | u :: us, acc =>
    let (inL, c₁) := memSorted name u l
    if inL then
      let (acc', c₂) := addNeighborsBoundary name l us acc
      (acc', c₁ + c₂)
    else
      let (acc₁, c₂) := insertVertDedup name u acc
      let (acc', c₃) := addNeighborsBoundary name l us acc₁
      (acc', c₁ + c₂ + c₃)

theorem addNeighborsBoundary_mem {V : Type*} {name : V → List Bool}
    (hname : Function.Injective name) (l : List V) :
    ∀ (nbrs acc : List V) (x : V),
      x ∈ (addNeighborsBoundary name l nbrs acc).1 ↔ x ∈ acc ∨ (x ∈ nbrs ∧ x ∉ l)
  | [], acc, x => by simp [addNeighborsBoundary]
  | u :: us, acc, x => by
    simp only [addNeighborsBoundary]
    cases h : (memSorted name u l).1 with
    | true =>
      have hu : u ∈ l := (memSorted_iff hname u l).mp h
      simp only [ite_true, addNeighborsBoundary_mem hname l us acc x, List.mem_cons]
      constructor
      · rintro (hx | ⟨hx, hxl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨Or.inr hx, hxl⟩
      · rintro (hx | ⟨rfl | hx, hxl⟩)
        · exact Or.inl hx
        · exact absurd hu hxl
        · exact Or.inr ⟨hx, hxl⟩
    | false =>
      have hu : u ∉ l := fun hmem => by
        have := (memSorted_iff hname u l).mpr hmem
        rw [h] at this; exact Bool.false_ne_true this
      simp only [Bool.false_eq_true, ite_false, addNeighborsBoundary_mem hname l us _ x,
        insertVertDedup_mem hname u acc x, List.mem_cons]
      constructor
      · rintro ((rfl | hx) | ⟨hx, hxl⟩)
        · exact Or.inr ⟨Or.inl rfl, hu⟩
        · exact Or.inl hx
        · exact Or.inr ⟨Or.inr hx, hxl⟩
      · rintro (hx | ⟨rfl | hx, hxl⟩)
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨hx, hxl⟩

theorem addNeighborsBoundary_pairwise {V : Type*} {name : V → List Bool}
    (hname : Function.Injective name) (l : List V) :
    ∀ (nbrs : List V) {acc : List V}, acc.Pairwise (nameLt name) →
      (addNeighborsBoundary name l nbrs acc).1.Pairwise (nameLt name)
  | [], _, hacc => hacc
  | u :: us, acc, hacc => by
    simp only [addNeighborsBoundary]
    split
    · exact addNeighborsBoundary_pairwise hname l us hacc
    · exact addNeighborsBoundary_pairwise hname l us (insertVertDedup_pairwise hname u hacc)

theorem addNeighborsBoundary_length_le {V : Type*} (name : V → List Bool) (l : List V) :
    ∀ (nbrs acc : List V),
      (addNeighborsBoundary name l nbrs acc).1.length ≤ acc.length + nbrs.length
  | [], acc => by simp [addNeighborsBoundary]
  | u :: us, acc => by
    simp only [addNeighborsBoundary]
    split
    · have ih := addNeighborsBoundary_length_le name l us acc
      simp only [List.length_cons]; omega
    · have h1 := insertVertDedup_length_le name u acc
      have ih := addNeighborsBoundary_length_le name l us (insertVertDedup name u acc).1
      simp only [List.length_cons]; omega

theorem addNeighborsBoundary_cost_le {V : Type*} {name : V → List Bool}
    (hname : Function.Injective name) {M : ℕ} {l : List V}
    (hl : ∀ v ∈ l, (name v).length ≤ M) :
    ∀ (nbrs acc : List V),
      (∀ u ∈ nbrs, (name u).length ≤ M) →
      (∀ v ∈ acc, (name v).length ≤ M) →
      (addNeighborsBoundary name l nbrs acc).2 ≤
        nbrs.length * ((l.length + 1) * (2 * M + 1) +
          (acc.length + nbrs.length + 1) * (3 * M + 2))
  | [], _, _, _ => by simp [addNeighborsBoundary]
  | u :: us, acc, hnbrs, hacc => by
    simp only [addNeighborsBoundary]
    have hu : (name u).length ≤ M := hnbrs u (by simp)
    have hus : ∀ x ∈ us, (name x).length ≤ M := fun x hx => hnbrs x (by simp [hx])
    have hc1 := memSorted_cost_le hu hl
    split
    · have ih := addNeighborsBoundary_cost_le hname hl us acc hus hacc
      have hmono : us.length * ((l.length + 1) * (2 * M + 1) +
          (acc.length + us.length + 1) * (3 * M + 2)) ≤
          us.length * ((l.length + 1) * (2 * M + 1) +
          (acc.length + (us.length + 1) + 1) * (3 * M + 2)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
      simp only [List.length_cons]
      nlinarith
    · have hc2 := insertVertDedup_cost_le hu hacc
      have hacc1 : ∀ v ∈ (insertVertDedup name u acc).1, (name v).length ≤ M := by
        intro v hv
        rcases (insertVertDedup_mem hname u acc v).mp hv with rfl | hmem
        · exact hu
        · exact hacc v hmem
      have hlen1 := insertVertDedup_length_le name u acc
      have ih := addNeighborsBoundary_cost_le hname hl us (insertVertDedup name u acc).1 hus hacc1
      have hmono : (insertVertDedup name u acc).1.length + us.length + 1 ≤
          acc.length + (us.length + 1) + 1 := by omega
      have hih' : (addNeighborsBoundary name l us (insertVertDedup name u acc).1).2 ≤
          us.length * ((l.length + 1) * (2 * M + 1) +
          (acc.length + (us.length + 1) + 1) * (3 * M + 2)) :=
        ih.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hmono) _))
      have hc2' : (insertVertDedup name u acc).2 ≤
          (acc.length + (us.length + 1) + 1) * (3 * M + 2) :=
        hc2.trans (Nat.mul_le_mul_right _ (by omega))
      simp only [List.length_cons]
      nlinarith

/-- Enumerate the sorted deduplicated boundary of `l` by scanning `vs ⊆ l`. -/
@[expose] def boundaryListAux {V : Type*} (neighbors : V → List V) (name : V → List Bool)
    (bits : V → ℕ) (l : List V) : List V → List V → List V × ℕ
  | [], acc => (acc, 0)
  | v :: vs, acc =>
    let (acc₁, c₁) := addNeighborsBoundary name l (neighbors v) acc
    let (acc', c₂) := boundaryListAux neighbors name bits l vs acc₁
    (acc', bits v + c₁ + c₂)

/-- Sorted deduplicated boundary list of `l` with exact bit cost (including `bits v`). -/
@[expose] def boundaryList {V : Type*} (neighbors : V → List V) (name : V → List Bool)
    (bits : V → ℕ) (l : List V) : List V × ℕ :=
  boundaryListAux neighbors name bits l l []

theorem boundaryListAux_mem {V : Type*} {neighbors : V → List V} {name : V → List Bool}
    (hname : Function.Injective name) (bits : V → ℕ) (l : List V) :
    ∀ (vs acc : List V) (x : V),
      x ∈ (boundaryListAux neighbors name bits l vs acc).1 ↔
        x ∈ acc ∨ (∃ v ∈ vs, x ∈ neighbors v) ∧ x ∉ l
  | [], acc, x => by simp [boundaryListAux]
  | v :: vs, acc, x => by
    simp only [boundaryListAux, boundaryListAux_mem hname bits l vs _ x,
      addNeighborsBoundary_mem hname l (neighbors v) acc x, List.mem_cons]
    constructor
    · rintro ((hx | ⟨hx, hxl⟩) | ⟨⟨w, hw, hxw⟩, hxl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨⟨v, Or.inl rfl, hx⟩, hxl⟩
      · exact Or.inr ⟨⟨w, Or.inr hw, hxw⟩, hxl⟩
    · rintro (hx | ⟨⟨w, rfl | hw, hxw⟩, hxl⟩)
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr ⟨hxw, hxl⟩)
      · exact Or.inr ⟨⟨w, hw, hxw⟩, hxl⟩

theorem boundaryList_toFinset {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (l : List V) :
    (boundaryList G.neighbors G.name G.bits l).1.toFinset = boundary G.adj l.toFinset := by
  ext x
  simp only [boundaryList, List.mem_toFinset, boundaryListAux_mem G.unique G.bits l l [] x,
    List.not_mem_nil, false_or, mem_boundary, LocalGraphOracle.adj]

theorem boundaryListAux_pairwise {V : Type*} {neighbors : V → List V} {name : V → List Bool}
    (hname : Function.Injective name) (bits : V → ℕ) (l : List V) :
    ∀ (vs : List V) {acc : List V}, acc.Pairwise (nameLt name) →
      (boundaryListAux neighbors name bits l vs acc).1.Pairwise (nameLt name)
  | [], _, hacc => hacc
  | v :: vs, acc, hacc =>
    boundaryListAux_pairwise hname bits l vs
      (addNeighborsBoundary_pairwise hname l (neighbors v) hacc)

theorem boundaryList_pairwise {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (l : List V) :
    (boundaryList G.neighbors G.name G.bits l).1.Pairwise (nameLt G.name) :=
  boundaryListAux_pairwise G.unique G.bits l l List.Pairwise.nil

theorem boundaryListAux_length_le {V : Type*} {neighbors : V → List V} (name : V → List Bool)
    (bits : V → ℕ) (l : List V) {d : ℕ} (hdeg : ∀ v, (neighbors v).length ≤ d) :
    ∀ (vs acc : List V),
      (boundaryListAux neighbors name bits l vs acc).1.length ≤ acc.length + d * vs.length
  | [], _acc => by simp [boundaryListAux]
  | v :: vs, acc => by
    simp only [boundaryListAux]
    have h1 := addNeighborsBoundary_length_le name l (neighbors v) acc
    have h2 := boundaryListAux_length_le name bits l hdeg vs
      (addNeighborsBoundary name l (neighbors v) acc).1
    have hd := hdeg v
    simp only [List.length_cons]
    nlinarith

theorem boundaryList_length_le {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (l : List V) :
    (boundaryList G.neighbors G.name G.bits l).1.length ≤ d * l.length := by
  simpa [boundaryList] using boundaryListAux_length_le G.name G.bits l G.deg l []

theorem boundaryListAux_cost_le {V : Type*} {neighbors : V → List V} {name : V → List Bool}
    (hname : Function.Injective name) (bits : V → ℕ) {d M : ℕ}
    (hdeg : ∀ v, (neighbors v).length ≤ d)
    {l : List V} (hl : ∀ v ∈ l, (name v).length ≤ M) :
    ∀ (vs acc : List V),
      (∀ v ∈ vs, bits v ≤ M ∧ ∀ u ∈ neighbors v, (name u).length ≤ M) →
      (∀ v ∈ acc, (name v).length ≤ M) →
      (boundaryListAux neighbors name bits l vs acc).2 ≤
        vs.length * (M + d * ((l.length + 1) * (2 * M + 1) +
          (acc.length + d * vs.length + 1) * (3 * M + 2)))
  | [], _, _, _ => by simp [boundaryListAux]
  | v :: vs, acc, hvs, hacc => by
    simp only [boundaryListAux]
    have hv := hvs v (by simp)
    have hvs' : ∀ w ∈ vs, bits w ≤ M ∧ ∀ u ∈ neighbors w, (name u).length ≤ M :=
      fun w hw => hvs w (by simp [hw])
    have hc1 := addNeighborsBoundary_cost_le hname hl (neighbors v) acc hv.2 hacc
    have hacc1 : ∀ x ∈ (addNeighborsBoundary name l (neighbors v) acc).1, (name x).length ≤ M := by
      intro x hx
      rcases (addNeighborsBoundary_mem hname l (neighbors v) acc x).mp hx with h | ⟨h, _⟩
      · exact hacc x h
      · exact hv.2 x h
    have hlen1 := addNeighborsBoundary_length_le name l (neighbors v) acc
    have ih := boundaryListAux_cost_le hname bits hdeg hl vs
      (addNeighborsBoundary name l (neighbors v) acc).1 hvs' hacc1
    have hd := hdeg v
    have hbound1 : acc.length + (neighbors v).length + 1 ≤
        acc.length + d * (vs.length + 1) + 1 := by nlinarith
    have hc1' : (addNeighborsBoundary name l (neighbors v) acc).2 ≤
        d * ((l.length + 1) * (2 * M + 1) +
          (acc.length + d * (vs.length + 1) + 1) * (3 * M + 2)) := by
      calc (addNeighborsBoundary name l (neighbors v) acc).2
          ≤ (neighbors v).length * ((l.length + 1) * (2 * M + 1) +
              (acc.length + (neighbors v).length + 1) * (3 * M + 2)) := hc1
        _ ≤ d * ((l.length + 1) * (2 * M + 1) +
              (acc.length + d * (vs.length + 1) + 1) * (3 * M + 2)) :=
            Nat.mul_le_mul hd (Nat.add_le_add_left (Nat.mul_le_mul_right _ hbound1) _)
    have hbound2 : (addNeighborsBoundary name l (neighbors v) acc).1.length + d * vs.length + 1 ≤
        acc.length + d * (vs.length + 1) + 1 := by nlinarith
    have ih' : (boundaryListAux neighbors name bits l vs
        (addNeighborsBoundary name l (neighbors v) acc).1).2 ≤
        vs.length * (M + d * ((l.length + 1) * (2 * M + 1) +
          (acc.length + d * (vs.length + 1) + 1) * (3 * M + 2))) :=
      ih.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hbound2) _)) _))
    simp only [List.length_cons]
    have hbv : bits v ≤ M := hv.1
    nlinarith

/-! ### Extending a layer and merge-sort aggregation -/

/-- Emit `(insertVertDedup name u l, w)` for each `u ∈ bd`, tracking bit cost. -/
@[expose] def emitExtensions {V : Type*} (name : V → List Bool) (l : List V) (w : ℕ) :
    List V → List (List V × ℕ) × ℕ
  | [] => ([], 0)
  | u :: us =>
    let (l', c₁) := insertVertDedup name u l
    let (rest, c₂) := emitExtensions name l w us
    ((l', w) :: rest, c₁ + copyCost (natBits w) + c₂)

/-- Extend a single layer entry `(l, w)` to all its boundary extensions with bit cost. -/
@[expose] def extendEntry {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (entry : List V × ℕ) :
    List (List V × ℕ) × ℕ :=
  let (bd, c₁) := boundaryList G.neighbors G.name G.bits entry.1
  let (ext, c₂) := emitExtensions G.name entry.1 entry.2 bd
  (ext, c₁ + c₂)

/-- Extend every entry in a layer list `L`, concatenating results and summing bit costs. -/
@[expose] def extendLayer {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) :
    List (List V × ℕ) → List (List V × ℕ) × ℕ
  | [] => ([], 0)
  | e :: es =>
    let (ext₁, c₁) := extendEntry G e
    let (ext₂, c₂) := extendLayer G es
    (ext₁ ++ ext₂, c₁ + c₂)

/-- Total weight associated with key `k` in an association list `L`. -/
@[expose] def sumWeightOf {V : Type*} [DecidableEq V] (k : List V) :
    List (List V × ℕ) → ℕ
  | [] => 0
  | (k', w) :: rest => (if k' = k then w else 0) + sumWeightOf k rest

/-- Total sum of all weights in an association list `L`. -/
@[expose] def totalWeight {V : Type*} : List (List V × ℕ) → ℕ
  | [] => 0
  | p :: rest => p.2 + totalWeight rest

theorem sumWeightOf_append {V : Type*} [DecidableEq V] (k : List V)
    (xs ys : List (List V × ℕ)) :
    sumWeightOf k (xs ++ ys) = sumWeightOf k xs + sumWeightOf k ys := by
  induction xs with
  | nil => simp [sumWeightOf]
  | cons p ps ih => simp [sumWeightOf, ih, Nat.add_assoc]

theorem totalWeight_append {V : Type*} (xs ys : List (List V × ℕ)) :
    totalWeight (xs ++ ys) = totalWeight xs + totalWeight ys := by
  induction xs with
  | nil => simp [totalWeight]
  | cons p ps ih => simp [totalWeight, ih, Nat.add_assoc]

theorem weight_le_totalWeight {V : Type*} :
    ∀ {xs : List (List V × ℕ)} {p : List V × ℕ}, p ∈ xs → p.2 ≤ totalWeight xs
  | [], _, hp => by simp at hp
  | q :: qs, p, hp => by
    simp only [totalWeight]
    rcases List.mem_cons.mp hp with rfl | hmem
    · omega
    · have := weight_le_totalWeight hmem; omega

/-- Merge two strictly sorted weighted lists, summing weights of equal keys, with bit cost. -/
@[expose] def mergeAgg {V : Type*} (name : V → List Bool) :
    List (List V × ℕ) → List (List V × ℕ) → List (List V × ℕ) × ℕ
  | [], ys => (ys, 0)
  | xs, [] => (xs, 0)
  | (k₁, w₁) :: xs, (k₂, w₂) :: ys =>
    let c₁ := (setCmp name k₁ k₂).2
    match (setCmp name k₁ k₂).1 with
    | .lt =>
      let (res, c₂) := mergeAgg name xs ((k₂, w₂) :: ys)
      ((k₁, w₁) :: res, c₁ + c₂)
    | .gt =>
      let (res, c₂) := mergeAgg name ((k₁, w₁) :: xs) ys
      ((k₂, w₂) :: res, c₁ + c₂)
    | .eq =>
      let (res, c₂) := mergeAgg name xs ys
      ((k₁, w₁ + w₂) :: res, c₁ + addCost (natBits w₁) (natBits w₂) + c₂)
termination_by xs ys => xs.length + ys.length

/-- Top-down merge-sort with key aggregation by addition and exact bit cost. -/
@[expose] def mergeSortAgg {V : Type*} (name : V → List Bool) (xs : List (List V × ℕ)) :
    List (List V × ℕ) × ℕ :=
  if _h : xs.length ≤ 1 then
    (xs, 0)
  else
    let mid := xs.length / 2
    let (left, c₁) := mergeSortAgg name (xs.take mid)
    let (right, c₂) := mergeSortAgg name (xs.drop mid)
    let (res, c₃) := mergeAgg name left right
    (res, c₁ + c₂ + c₃)
termination_by xs.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop]; omega

theorem mergeAgg_sumWeightOf {V : Type*} [DecidableEq V] {name : V → List Bool}
    (hname : Function.Injective name) (k : List V) :
    ∀ (xs ys : List (List V × ℕ)),
      sumWeightOf k (mergeAgg name xs ys).1 = sumWeightOf k xs + sumWeightOf k ys
  | [], ys => by simp [mergeAgg, sumWeightOf]
  | (k₁, w₁) :: xs, [] => by simp [mergeAgg, sumWeightOf]
  | (k₁, w₁) :: xs, (k₂, w₂) :: ys => by
    unfold mergeAgg
    dsimp only
    cases h : (setCmp name k₁ k₂).1 with
    | lt =>
      have ih := mergeAgg_sumWeightOf hname k xs ((k₂, w₂) :: ys)
      simp only [sumWeightOf] at ih ⊢
      omega
    | gt =>
      have ih := mergeAgg_sumWeightOf hname k ((k₁, w₁) :: xs) ys
      simp only [sumWeightOf] at ih ⊢
      omega
    | eq =>
      have hk : k₁ = k₂ := (setCmp_eq_iff hname).mp h
      subst hk
      have ih := mergeAgg_sumWeightOf hname k xs ys
      simp only [sumWeightOf] at ih ⊢
      split <;> omega
termination_by xs ys => xs.length + ys.length

theorem mergeAgg_totalWeight {V : Type*} (name : V → List Bool) :
    ∀ (xs ys : List (List V × ℕ)),
      totalWeight (mergeAgg name xs ys).1 = totalWeight xs + totalWeight ys
  | [], ys => by simp [mergeAgg, totalWeight]
  | (k₁, w₁) :: xs, [] => by simp [mergeAgg, totalWeight]
  | (k₁, w₁) :: xs, (k₂, w₂) :: ys => by
    unfold mergeAgg
    dsimp only
    cases (setCmp name k₁ k₂).1 with
    | lt =>
      have ih := mergeAgg_totalWeight name xs ((k₂, w₂) :: ys)
      simp only [totalWeight] at ih ⊢; omega
    | gt =>
      have ih := mergeAgg_totalWeight name ((k₁, w₁) :: xs) ys
      simp only [totalWeight] at ih ⊢; omega
    | eq =>
      have ih := mergeAgg_totalWeight name xs ys
      simp only [totalWeight] at ih ⊢; omega
termination_by xs ys => xs.length + ys.length

theorem mergeAgg_length_le {V : Type*} (name : V → List Bool) :
    ∀ (xs ys : List (List V × ℕ)),
      (mergeAgg name xs ys).1.length ≤ xs.length + ys.length
  | [], ys => by simp [mergeAgg]
  | (k₁, w₁) :: xs, [] => by simp [mergeAgg]
  | (k₁, w₁) :: xs, (k₂, w₂) :: ys => by
    unfold mergeAgg
    dsimp only
    cases (setCmp name k₁ k₂).1 with
    | lt =>
      have ih := mergeAgg_length_le name xs ((k₂, w₂) :: ys)
      simp only [List.length_cons] at ih ⊢; omega
    | gt =>
      have ih := mergeAgg_length_le name ((k₁, w₁) :: xs) ys
      simp only [List.length_cons] at ih ⊢; omega
    | eq =>
      have ih := mergeAgg_length_le name xs ys
      simp only [List.length_cons] at ih ⊢; omega
termination_by xs ys => xs.length + ys.length

theorem mergeAgg_keys_sub {V : Type*} (name : V → List Bool) :
    ∀ (xs ys : List (List V × ℕ)) (p : List V × ℕ),
      p ∈ (mergeAgg name xs ys).1 →
        (∃ q ∈ xs, q.1 = p.1) ∨ (∃ q ∈ ys, q.1 = p.1)
  | [], ys, p, hp => by
    simp only [mergeAgg] at hp
    exact Or.inr ⟨p, hp, rfl⟩
  | (k₁, w₁) :: xs, [], p, hp => by
    simp only [mergeAgg] at hp
    exact Or.inl ⟨p, hp, rfl⟩
  | (k₁, w₁) :: xs, (k₂, w₂) :: ys, p, hp => by
    unfold mergeAgg at hp
    dsimp only at hp
    cases h : (setCmp name k₁ k₂).1 <;> rw [h] at hp <;> dsimp only at hp
    · rcases List.mem_cons.mp hp with rfl | hmem
      · exact Or.inl ⟨(k₁, w₁), by simp, rfl⟩
      · rcases mergeAgg_keys_sub name xs ((k₂, w₂) :: ys) p hmem with ⟨q, hq, heq⟩ | ⟨q, hq, heq⟩
        · exact Or.inl ⟨q, by simp [hq], heq⟩
        · exact Or.inr ⟨q, hq, heq⟩
    · rcases List.mem_cons.mp hp with rfl | hmem
      · exact Or.inl ⟨(k₁, w₁), by simp, rfl⟩
      · rcases mergeAgg_keys_sub name xs ys p hmem with ⟨q, hq, heq⟩ | ⟨q, hq, heq⟩
        · exact Or.inl ⟨q, by simp [hq], heq⟩
        · exact Or.inr ⟨q, by simp [hq], heq⟩
    · rcases List.mem_cons.mp hp with rfl | hmem
      · exact Or.inr ⟨(k₂, w₂), by simp, rfl⟩
      · rcases mergeAgg_keys_sub name ((k₁, w₁) :: xs) ys p hmem with ⟨q, hq, heq⟩ | ⟨q, hq, heq⟩
        · exact Or.inl ⟨q, hq, heq⟩
        · exact Or.inr ⟨q, by simp [hq], heq⟩
termination_by xs ys => xs.length + ys.length

theorem mergeAgg_pos {V : Type*} (name : V → List Bool) :
    ∀ (xs ys : List (List V × ℕ)),
      (∀ p ∈ xs, 0 < p.2) → (∀ p ∈ ys, 0 < p.2) →
      ∀ p ∈ (mergeAgg name xs ys).1, 0 < p.2
  | [], ys, _, hys, p, hp => by simp [mergeAgg] at hp; exact hys p hp
  | (k₁, w₁) :: xs, [], hxs, _, p, hp => by simp only [mergeAgg] at hp; exact hxs p hp
  | (k₁, w₁) :: xs, (k₂, w₂) :: ys, hxs, hys, p, hp => by
    unfold mergeAgg at hp
    dsimp only at hp
    have hxs' : ∀ q ∈ xs, 0 < q.2 := fun q hq => hxs q (by simp [hq])
    have hys' : ∀ q ∈ ys, 0 < q.2 := fun q hq => hys q (by simp [hq])
    have hw1 : 0 < w₁ := hxs (k₁, w₁) (by simp)
    have hw2 : 0 < w₂ := hys (k₂, w₂) (by simp)
    cases h : (setCmp name k₁ k₂).1 <;> rw [h] at hp <;> dsimp only at hp
    · rcases List.mem_cons.mp hp with rfl | hmem
      · exact hw1
      · exact mergeAgg_pos name xs ((k₂, w₂) :: ys) hxs' hys p hmem
    · rcases List.mem_cons.mp hp with rfl | hmem
      · omega
      · exact mergeAgg_pos name xs ys hxs' hys' p hmem
    · rcases List.mem_cons.mp hp with rfl | hmem
      · exact hw2
      · exact mergeAgg_pos name ((k₁, w₁) :: xs) ys hxs hys' p hmem
termination_by xs ys => xs.length + ys.length

theorem mergeAgg_pairwise {V : Type*} {name : V → List Bool} (hname : Function.Injective name) :
    ∀ (xs ys : List (List V × ℕ)),
      xs.Pairwise (fun a b => setLt name a.1 b.1) →
      ys.Pairwise (fun a b => setLt name a.1 b.1) →
      (mergeAgg name xs ys).1.Pairwise (fun a b => setLt name a.1 b.1)
  | [], ys, _, hys => by simpa [mergeAgg] using hys
  | (k₁, w₁) :: xs, [], hxs, _ => by simpa [mergeAgg] using hxs
  | (k₁, w₁) :: xs, (k₂, w₂) :: ys, hxs, hys => by
    rw [List.pairwise_cons] at hxs hys
    unfold mergeAgg
    dsimp only
    cases h : (setCmp name k₁ k₂).1 with
    | lt =>
      rw [List.pairwise_cons]
      refine ⟨fun p hp => ?_, mergeAgg_pairwise hname xs ((k₂, w₂) :: ys) hxs.2
        (List.pairwise_cons.mpr hys)⟩
      rcases mergeAgg_keys_sub name xs ((k₂, w₂) :: ys) p hp with ⟨q, hq, heq⟩ | ⟨q, hq, heq⟩
      · rw [← heq]; exact hxs.1 q hq
      · rcases List.mem_cons.mp hq with rfl | hqy
        · rw [← heq]; exact h
        · rw [← heq]; exact setLt_trans h (hys.1 q hqy)
    | gt =>
      have hgt : setLt name k₂ k₁ := setCmp_gt_iff.mp h
      rw [List.pairwise_cons]
      refine ⟨fun p hp => ?_, mergeAgg_pairwise hname ((k₁, w₁) :: xs) ys
        (List.pairwise_cons.mpr hxs) hys.2⟩
      rcases mergeAgg_keys_sub name ((k₁, w₁) :: xs) ys p hp with ⟨q, hq, heq⟩ | ⟨q, hq, heq⟩
      · rcases List.mem_cons.mp hq with rfl | hqx
        · rw [← heq]; exact hgt
        · rw [← heq]; exact setLt_trans hgt (hxs.1 q hqx)
      · rw [← heq]; exact hys.1 q hq
    | eq =>
      have hk : k₁ = k₂ := (setCmp_eq_iff hname).mp h
      subst hk
      rw [List.pairwise_cons]
      refine ⟨fun p hp => ?_, mergeAgg_pairwise hname xs ys hxs.2 hys.2⟩
      rcases mergeAgg_keys_sub name xs ys p hp with ⟨q, hq, heq⟩ | ⟨q, hq, heq⟩
      · rw [← heq]; exact hxs.1 q hq
      · rw [← heq]; exact hys.1 q hq
termination_by xs ys => xs.length + ys.length

theorem mergeAgg_cost_le {V : Type*} {name : V → List Bool} {K M W : ℕ} :
    ∀ (xs ys : List (List V × ℕ)),
      (∀ p ∈ xs, p.1.length ≤ K ∧ (∀ u ∈ p.1, (name u).length ≤ M) ∧ p.2 ≤ W) →
      (∀ p ∈ ys, p.1.length ≤ K ∧ (∀ u ∈ p.1, (name u).length ≤ M) ∧ p.2 ≤ W) →
      (mergeAgg name xs ys).2 ≤
        (xs.length + ys.length) * ((K + 1) * (2 * M + 1) + addCost (natBits W) (natBits W))
  | [], ys, _, _ => by simp [mergeAgg]
  | (k₁, w₁) :: xs, [], _, _ => by simp [mergeAgg]
  | (k₁, w₁) :: xs, (k₂, w₂) :: ys, hxs, hys => by
    unfold mergeAgg
    dsimp only
    have h1 := hxs (k₁, w₁) (by simp)
    have h2 := hys (k₂, w₂) (by simp)
    have hxs' : ∀ p ∈ xs, p.1.length ≤ K ∧ (∀ u ∈ p.1, (name u).length ≤ M) ∧ p.2 ≤ W :=
      fun p hp => hxs p (by simp [hp])
    have hys' : ∀ p ∈ ys, p.1.length ≤ K ∧ (∀ u ∈ p.1, (name u).length ≤ M) ∧ p.2 ≤ W :=
      fun p hp => hys p (by simp [hp])
    have hcmp : (setCmp name k₁ k₂).2 ≤ (K + 1) * (2 * M + 1) :=
      (setCmp_cost_le h1.2.1 h2.2.1).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right h1.1 1))
    have hadd : addCost (natBits w₁) (natBits w₂) ≤ addCost (natBits W) (natBits W) :=
      addCost_mono (natBits_mono h1.2.2) (natBits_mono h2.2.2)
    set step := (K + 1) * (2 * M + 1) + addCost (natBits W) (natBits W)
    cases (setCmp name k₁ k₂).1 with
    | lt =>
      have ih := mergeAgg_cost_le xs ((k₂, w₂) :: ys) hxs' hys
      simp only [List.length_cons] at ih ⊢
      dsimp only [step] at *
      nlinarith
    | gt =>
      have ih := mergeAgg_cost_le ((k₁, w₁) :: xs) ys hxs hys'
      simp only [List.length_cons] at ih ⊢
      dsimp only [step] at *
      nlinarith
    | eq =>
      have ih := mergeAgg_cost_le xs ys hxs' hys'
      simp only [List.length_cons] at ih ⊢
      dsimp only [step] at *
      nlinarith
termination_by xs ys => xs.length + ys.length

theorem mergeSortAgg_sumWeightOf {V : Type*} [DecidableEq V] {name : V → List Bool}
    (hname : Function.Injective name) (k : List V) (xs : List (List V × ℕ)) :
    sumWeightOf k (mergeSortAgg name xs).1 = sumWeightOf k xs := by
  unfold mergeSortAgg
  split
  · rfl
  · rename_i h
    have hlt1 : (xs.take (xs.length / 2)).length < xs.length := by
      simp only [List.length_take]; omega
    have hlt2 : (xs.drop (xs.length / 2)).length < xs.length := by
      simp only [List.length_drop]; omega
    rw [mergeAgg_sumWeightOf hname, mergeSortAgg_sumWeightOf hname, mergeSortAgg_sumWeightOf hname,
      ← sumWeightOf_append, List.take_append_drop]
termination_by xs.length

theorem mergeSortAgg_totalWeight {V : Type*} (name : V → List Bool) (xs : List (List V × ℕ)) :
    totalWeight (mergeSortAgg name xs).1 = totalWeight xs := by
  unfold mergeSortAgg
  split
  · rfl
  · rename_i h
    have hlt1 : (xs.take (xs.length / 2)).length < xs.length := by
      simp only [List.length_take]; omega
    have hlt2 : (xs.drop (xs.length / 2)).length < xs.length := by
      simp only [List.length_drop]; omega
    rw [mergeAgg_totalWeight, mergeSortAgg_totalWeight, mergeSortAgg_totalWeight,
      ← totalWeight_append, List.take_append_drop]
termination_by xs.length

theorem mergeSortAgg_length_le {V : Type*} (name : V → List Bool) (xs : List (List V × ℕ)) :
    (mergeSortAgg name xs).1.length ≤ xs.length := by
  unfold mergeSortAgg
  split
  · exact le_rfl
  · rename_i h
    dsimp only
    have hlt1 : (xs.take (xs.length / 2)).length < xs.length := by
      simp only [List.length_take]; omega
    have hlt2 : (xs.drop (xs.length / 2)).length < xs.length := by
      simp only [List.length_drop]; omega
    have h1 := mergeSortAgg_length_le name (xs.take (xs.length / 2))
    have h2 := mergeSortAgg_length_le name (xs.drop (xs.length / 2))
    have h3 := mergeAgg_length_le name (mergeSortAgg name (xs.take (xs.length / 2))).1
      (mergeSortAgg name (xs.drop (xs.length / 2))).1
    simp only [List.length_take, List.length_drop] at h1 h2
    omega
termination_by xs.length

theorem mergeSortAgg_keys_sub {V : Type*} (name : V → List Bool) (xs : List (List V × ℕ))
    (p : List V × ℕ) (hp : p ∈ (mergeSortAgg name xs).1) :
    ∃ q ∈ xs, q.1 = p.1 := by
  unfold mergeSortAgg at hp
  split at hp
  · exact ⟨p, hp, rfl⟩
  · rename_i h
    have hlt1 : (xs.take (xs.length / 2)).length < xs.length := by
      simp only [List.length_take]; omega
    have hlt2 : (xs.drop (xs.length / 2)).length < xs.length := by
      simp only [List.length_drop]; omega
    rcases mergeAgg_keys_sub name _ _ p hp with ⟨q, hq, heq⟩ | ⟨q, hq, heq⟩
    · obtain ⟨r, hr, hrq⟩ := mergeSortAgg_keys_sub name (xs.take (xs.length / 2)) q hq
      exact ⟨r, List.mem_of_mem_take hr, hrq.trans heq⟩
    · obtain ⟨r, hr, hrq⟩ := mergeSortAgg_keys_sub name (xs.drop (xs.length / 2)) q hq
      exact ⟨r, List.mem_of_mem_drop hr, hrq.trans heq⟩
termination_by xs.length

theorem mergeSortAgg_pos {V : Type*} (name : V → List Bool) (xs : List (List V × ℕ))
    (hxs : ∀ p ∈ xs, 0 < p.2) : ∀ p ∈ (mergeSortAgg name xs).1, 0 < p.2 := by
  unfold mergeSortAgg
  split
  · exact hxs
  · rename_i h
    have hlt1 : (xs.take (xs.length / 2)).length < xs.length := by
      simp only [List.length_take]; omega
    have hlt2 : (xs.drop (xs.length / 2)).length < xs.length := by
      simp only [List.length_drop]; omega
    exact mergeAgg_pos name _ _
      (mergeSortAgg_pos name (xs.take (xs.length / 2)) fun p hp => hxs p (List.mem_of_mem_take hp))
      (mergeSortAgg_pos name (xs.drop (xs.length / 2)) fun p hp => hxs p (List.mem_of_mem_drop hp))
termination_by xs.length

theorem mergeSortAgg_pairwise {V : Type*} {name : V → List Bool}
    (hname : Function.Injective name) (xs : List (List V × ℕ)) :
    (mergeSortAgg name xs).1.Pairwise (fun a b => setLt name a.1 b.1) := by
  unfold mergeSortAgg
  split
  · rename_i h
    cases xs with
    | nil => exact List.Pairwise.nil
    | cons a as =>
      cases as with
      | nil => simp
      | cons _ _ => simp at h
  · rename_i h
    have hlt1 : (xs.take (xs.length / 2)).length < xs.length := by
      simp only [List.length_take]; omega
    have hlt2 : (xs.drop (xs.length / 2)).length < xs.length := by
      simp only [List.length_drop]; omega
    exact mergeAgg_pairwise hname _ _
      (mergeSortAgg_pairwise hname (xs.take (xs.length / 2)))
      (mergeSortAgg_pairwise hname (xs.drop (xs.length / 2)))
termination_by xs.length

private theorem mergeSortAgg_cost_pow {V : Type*} {name : V → List Bool} {K M W : ℕ} :
    ∀ (k : ℕ) (xs : List (List V × ℕ)),
      xs.length ≤ 2 ^ k →
      (∀ p ∈ xs, p.1.length ≤ K ∧ ∀ u ∈ p.1, (name u).length ≤ M) →
      totalWeight xs ≤ W →
      (mergeSortAgg name xs).2 ≤
        xs.length * k * ((K + 1) * (2 * M + 1) + addCost (natBits W) (natBits W))
  | 0, xs, hlen, _, _ => by
    unfold mergeSortAgg
    have h1 : xs.length ≤ 1 := by simpa using hlen
    simp [h1]
  | k + 1, xs, hlen, hxs, hW => by
    unfold mergeSortAgg
    split
    · simp
    · rename_i hgt
      set L := xs.take (xs.length / 2)
      set R := xs.drop (xs.length / 2)
      have hLlen : L.length ≤ 2 ^ k := by
        simp only [L, List.length_take]; rw [pow_succ] at hlen; omega
      have hRlen : R.length ≤ 2 ^ k := by
        simp only [R, List.length_drop]; rw [pow_succ] at hlen; omega
      have hLR : L.length + R.length = xs.length := by
        simp only [L, R, List.length_take, List.length_drop]; omega
      have hLxs : ∀ p ∈ L, p.1.length ≤ K ∧ ∀ u ∈ p.1, (name u).length ≤ M :=
        fun p hp => hxs p (List.mem_of_mem_take hp)
      have hRxs : ∀ p ∈ R, p.1.length ≤ K ∧ ∀ u ∈ p.1, (name u).length ≤ M :=
        fun p hp => hxs p (List.mem_of_mem_drop hp)
      have hWLR : totalWeight L + totalWeight R = totalWeight xs := by
        rw [← totalWeight_append, List.take_append_drop]
      have hWL : totalWeight L ≤ W := by omega
      have hWR : totalWeight R ≤ W := by omega
      have ihL := mergeSortAgg_cost_pow k L hLlen hLxs hWL
      have ihR := mergeSortAgg_cost_pow k R hRlen hRxs hWR
      have hL' : ∀ p ∈ (mergeSortAgg name L).1,
          p.1.length ≤ K ∧ (∀ u ∈ p.1, (name u).length ≤ M) ∧ p.2 ≤ W := by
        intro p hp
        obtain ⟨q, hq, heq⟩ := mergeSortAgg_keys_sub name L p hp
        have hq' := hLxs q hq
        refine ⟨heq ▸ hq'.1, heq ▸ hq'.2, ?_⟩
        exact (weight_le_totalWeight hp).trans (by rw [mergeSortAgg_totalWeight]; exact hWL)
      have hR' : ∀ p ∈ (mergeSortAgg name R).1,
          p.1.length ≤ K ∧ (∀ u ∈ p.1, (name u).length ≤ M) ∧ p.2 ≤ W := by
        intro p hp
        obtain ⟨q, hq, heq⟩ := mergeSortAgg_keys_sub name R p hp
        have hq' := hRxs q hq
        refine ⟨heq ▸ hq'.1, heq ▸ hq'.2, ?_⟩
        exact (weight_le_totalWeight hp).trans (by rw [mergeSortAgg_totalWeight]; exact hWR)
      have hm := mergeAgg_cost_le (mergeSortAgg name L).1 (mergeSortAgg name R).1 hL' hR'
      have hLm := mergeSortAgg_length_le name L
      have hRm := mergeSortAgg_length_le name R
      set step := (K + 1) * (2 * M + 1) + addCost (natBits W) (natBits W)
      have hm' : (mergeAgg name (mergeSortAgg name L).1 (mergeSortAgg name R).1).2 ≤
          xs.length * step :=
        hm.trans (Nat.mul_le_mul_right _ (by omega))
      calc (mergeSortAgg name L).2 + (mergeSortAgg name R).2 +
            (mergeAgg name (mergeSortAgg name L).1 (mergeSortAgg name R).1).2
          ≤ L.length * k * step + R.length * k * step + xs.length * step := by omega
        _ = (L.length + R.length) * k * step + xs.length * step := by ring
        _ = xs.length * (k + 1) * step := by rw [hLR]; ring

theorem mergeSortAgg_cost_le {V : Type*} {name : V → List Bool} {K M W : ℕ}
    (xs : List (List V × ℕ))
    (hxs : ∀ p ∈ xs, p.1.length ≤ K ∧ ∀ u ∈ p.1, (name u).length ≤ M)
    (hW : totalWeight xs ≤ W) :
    (mergeSortAgg name xs).2 ≤
      xs.length * natBits xs.length *
        ((K + 1) * (2 * M + 1) + addCost (natBits W) (natBits W)) := by
  have hpow : xs.length ≤ 2 ^ natBits xs.length :=
    le_of_lt (Nat.lt_pow_succ_log_self (by omega) xs.length)
  exact mergeSortAgg_cost_pow (natBits xs.length) xs hpow hxs hW

/-! ### Layer step, moment computation, correctness, and bit cost -/

/-- One full layer transition `L_j ↦ L_{j+1}` with exact bit cost. -/
@[expose] def layerStep {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (L : List (List V × ℕ)) :
    List (List V × ℕ) × ℕ :=
  let (ext, c₁) := extendLayer G L
  let (agg, c₂) := mergeSortAgg G.name ext
  (agg, c₁ + c₂)

/-- Sum all weights in a layer list, charging exact bit cost per addition. -/
@[expose] def sumLayerWeightsAux {V : Type*} :
    List (List V × ℕ) → ℕ → ℕ × ℕ
  | [], acc => (acc, 0)
  | (_, w) :: rest, acc =>
    let c₁ := addCost (natBits acc) (natBits w)
    let (s, c₂) := sumLayerWeightsAux rest (acc + w)
    (s, c₁ + c₂)

@[expose] def sumLayerWeights {V : Type*} (L : List (List V × ℕ)) : ℕ × ℕ :=
  sumLayerWeightsAux L 0

/-- Compute the first `n` factorial moments `A_0, ..., A_{n-1}` with exact bit cost. -/
@[expose] def computeMomentsAux {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) : ℕ → List (List V × ℕ) → List ℕ × ℕ
  | 0, _ => ([], 0)
  | 1, L =>
    let (s, c) := sumLayerWeights L
    ([s], c)
  | n + 2, L =>
    let (s, c₁) := sumLayerWeights L
    let (L', c₂) := layerStep G L
    let (rest, c₃) := computeMomentsAux G (n + 1) L'
    (s :: rest, c₁ + c₂ + c₃)

/-- Compute `[A_0, ..., A_{N-1}]` from the root with exact total bit cost. -/
@[expose] def computeMoments {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (N : ℕ) : List ℕ × ℕ :=
  computeMomentsAux G N [([G.root], 1)]

/-- Invariant maintained by `layerStep` at layer `j`. -/
@[expose] def LayerInv {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (j : ℕ) (L : List (List V × ℕ)) : Prop :=
  L.Pairwise (fun a b => setLt G.name a.1 b.1) ∧
  (∀ p ∈ L, p.1.Pairwise (nameLt G.name) ∧
    p.1.toFinset ∈ layer G.adj G.root j ∧
    p.2 = weight G.adj G.root j p.1.toFinset ∧
    0 < p.2) ∧
  (∀ s ∈ layer G.adj G.root j, ∃ p ∈ L, p.1.toFinset = s)

theorem weight_pos_of_mem_layer {V : Type*} [DecidableEq V] (adj : V → Finset V) (root : V) :
    ∀ {j : ℕ} {s : Finset V}, s ∈ layer adj root j → 0 < weight adj root j s
  | 0, s, hs => by
    simp only [layer, Finset.mem_singleton] at hs
    subst hs; simp [weight]
  | j + 1, t, ht => by
    rw [layer, Finset.mem_biUnion] at ht
    obtain ⟨s, hs, hmem⟩ := ht
    rw [Finset.mem_image] at hmem
    obtain ⟨v, hv, rfl⟩ := hmem
    have hpos : 0 < weight adj root j s := weight_pos_of_mem_layer adj root hs
    have hle : weight adj root j s ≤ weight adj root (j + 1) (insert v s) := by
      rw [weight]
      calc weight adj root j s
          = (if insert v s = insert v s then weight adj root j s else 0) := by simp
        _ ≤ ∑ u ∈ boundary adj s, if insert u s = insert v s then weight adj root j s else 0 :=
            Finset.single_le_sum
              (f := fun u => if insert u s = insert v s then weight adj root j s else 0)
              (fun _ _ => Nat.zero_le _) hv
        _ ≤ ∑ s' ∈ layer adj root j, ∑ u ∈ boundary adj s',
              if insert u s' = insert v s then weight adj root j s' else 0 := by
            have hle2 := Finset.single_le_sum
              (f := fun s' => ∑ u ∈ boundary adj s',
                if insert u s' = insert v s then weight adj root j s' else 0)
              (fun _ _ => Nat.zero_le _) hs
            exact hle2
    omega

theorem sumWeightOf_eq_of_pairwise {V : Type*} [DecidableEq V] {name : V → List Bool}
    (hname : Function.Injective name) :
    ∀ {L : List (List V × ℕ)} {k : List V} {w : ℕ},
      L.Pairwise (fun a b => setLt name a.1 b.1) → (k, w) ∈ L →
      sumWeightOf k L = w
  | [], _, _, _, h => by simp at h
  | (k', w') :: rest, k, w, hpair, hmem => by
    rw [List.pairwise_cons] at hpair
    simp only [sumWeightOf]
    rcases List.mem_cons.mp hmem with heq | hrest
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have hzero : ∀ {M : List (List V × ℕ)}, (∀ q ∈ M, setLt name k q.1) →
          sumWeightOf k M = 0 := by
        intro M hM
        induction M with
        | nil => rfl
        | cons q qs ih =>
          simp only [sumWeightOf]
          have hlt : setLt name k q.1 := hM q (by simp)
          have hne : q.1 ≠ k := fun h => setLt_irrefl hname k (h ▸ hlt)
          simp [hne, ih (fun r hr => hM r (by simp [hr]))]
      simp [hzero hpair.1]
    · have hlt : setLt name k' k := hpair.1 (k, w) hrest
      have hne : k' ≠ k := fun h => setLt_irrefl hname k (h ▸ hlt)
      simp [hne, sumWeightOf_eq_of_pairwise hname hpair.2 hrest]

theorem emitExtensions_sumWeightOf {V : Type*} [DecidableEq V] {name : V → List Bool}
    (hname : Function.Injective name) (l : List V) (hl : l.Pairwise (nameLt name))
    (w : ℕ) (k : List V) (hk : k.Pairwise (nameLt name)) :
    ∀ (bd : List V), bd.Nodup →
      sumWeightOf k (emitExtensions name l w bd).1 =
        ∑ u ∈ bd.toFinset, if insert u l.toFinset = k.toFinset then w else 0
  | [], _ => by simp [emitExtensions, sumWeightOf]
  | u :: us, hnd => by
    rw [List.nodup_cons] at hnd
    have hnot : u ∉ us.toFinset := by simp [hnd.1]
    simp only [emitExtensions, sumWeightOf, List.toFinset_cons, Finset.sum_insert hnot]
    rw [emitExtensions_sumWeightOf hname l hl w k hk us hnd.2]
    congr 1
    have hpair' : (insertVertDedup name u l).1.Pairwise (nameLt name) :=
      insertVertDedup_pairwise hname u hl
    have hiff : (insertVertDedup name u l).1 = k ↔ insert u l.toFinset = k.toFinset := by
      constructor
      · intro heq; rw [← heq, insertVertDedup_toFinset hname]
      · intro heq
        exact sorted_eq_of_toFinset_eq hname hpair' hk
          ((insertVertDedup_toFinset hname u l).trans heq)
    simp [hiff]

theorem emitExtensions_props {V : Type*} [DecidableEq V] {name : V → List Bool}
    (hname : Function.Injective name) (l : List V) (hl : l.Pairwise (nameLt name)) (w : ℕ) :
    ∀ (bd : List V) (p : List V × ℕ), p ∈ (emitExtensions name l w bd).1 →
      p.1.Pairwise (nameLt name) ∧ p.2 = w ∧ ∃ u ∈ bd, p.1.toFinset = insert u l.toFinset
  | [], _, hp => by simp [emitExtensions] at hp
  | u :: us, p, hp => by
    simp only [emitExtensions, List.mem_cons] at hp
    rcases hp with rfl | hrest
    · exact ⟨insertVertDedup_pairwise hname u hl, rfl,
        u, by simp, insertVertDedup_toFinset hname u l⟩
    · obtain ⟨h1, h2, v, hv, h3⟩ := emitExtensions_props hname l hl w us p hrest
      exact ⟨h1, h2, v, by simp [hv], h3⟩

theorem extendEntry_sumWeightOf {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (e : List V × ℕ) (he : e.1.Pairwise (nameLt G.name))
    (k : List V) (hk : k.Pairwise (nameLt G.name)) :
    sumWeightOf k (extendEntry G e).1 =
      ∑ u ∈ boundary G.adj e.1.toFinset, if insert u e.1.toFinset = k.toFinset then e.2 else 0 := by
  unfold extendEntry
  have hnd : (boundaryList G.neighbors G.name G.bits e.1).1.Nodup :=
    (boundaryList_pairwise G e.1).imp (fun h heq => by subst heq; exact nameLt_irrefl _ h)
  rw [emitExtensions_sumWeightOf G.unique e.1 he e.2 k hk _ hnd, boundaryList_toFinset]

theorem extendLayer_sumWeightOf {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (j : ℕ) (L : List (List V × ℕ))
    (hL : LayerInv G j L) (k : List V) (hk : k.Pairwise (nameLt G.name)) :
    sumWeightOf k (extendLayer G L).1 = weight G.adj G.root (j + 1) k.toFinset := by
  have haux : ∀ (M : List (List V × ℕ)),
      M.Pairwise (fun a b => setLt G.name a.1 b.1) →
      (∀ p ∈ M, p.1.Pairwise (nameLt G.name) ∧ p.2 = weight G.adj G.root j p.1.toFinset) →
      sumWeightOf k (extendLayer G M).1 =
        ∑ s ∈ (M.map fun p => p.1.toFinset).toFinset,
          ∑ u ∈ boundary G.adj s, if insert u s = k.toFinset then weight G.adj G.root j s else 0 := by
    intro M hpair hprops
    induction M with
    | nil => simp [extendLayer, sumWeightOf]
    | cons e es ih =>
      rw [List.pairwise_cons] at hpair
      have he := hprops e (by simp)
      have hes : ∀ p ∈ es, p.1.Pairwise (nameLt G.name) ∧ p.2 = weight G.adj G.root j p.1.toFinset :=
        fun p hp => hprops p (by simp [hp])
      have hnot : e.1.toFinset ∉ (es.map fun p => p.1.toFinset).toFinset := by
        simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
        intro p hp hfeq
        have hpeq : e.1 = p.1 :=
          sorted_eq_of_toFinset_eq G.unique he.1 (hes p hp).1 hfeq.symm
        exact setLt_irrefl G.unique e.1 (hpeq ▸ hpair.1 p hp)
      simp only [extendLayer, sumWeightOf_append, List.map_cons, List.toFinset_cons,
        Finset.sum_insert hnot]
      rw [extendEntry_sumWeightOf G e he.1 k hk, he.2, ih hpair.2 hes]
  rw [haux L hL.1 (fun p hp => ⟨(hL.2.1 p hp).1, (hL.2.1 p hp).2.2.1⟩)]
  have hsets : (L.map fun p => p.1.toFinset).toFinset = layer G.adj G.root j := by
    ext s
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact (hL.2.1 p hp).2.1
    · intro hs; exact hL.2.2 s hs
  rw [hsets, weight]

theorem extendLayer_props {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (j : ℕ) (L : List (List V × ℕ))
    (hL : LayerInv G j L) (p : List V × ℕ) (hp : p ∈ (extendLayer G L).1) :
    p.1.Pairwise (nameLt G.name) ∧
      p.1.toFinset ∈ layer G.adj G.root (j + 1) ∧
      0 < p.2 := by
  have haux : ∀ (M : List (List V × ℕ)),
      (∀ e ∈ M, e.1.Pairwise (nameLt G.name) ∧ e.1.toFinset ∈ layer G.adj G.root j ∧ 0 < e.2) →
      ∀ p ∈ (extendLayer G M).1,
        p.1.Pairwise (nameLt G.name) ∧ p.1.toFinset ∈ layer G.adj G.root (j + 1) ∧ 0 < p.2 := by
    intro M hM
    induction M with
    | nil => intro p hp; simp [extendLayer] at hp
    | cons e es ih =>
      intro p hp
      simp only [extendLayer, List.mem_append] at hp
      rcases hp with hp1 | hp2
      · have he := hM e (by simp)
        obtain ⟨hpair, hw, u, hu, hset⟩ :=
          emitExtensions_props G.unique e.1 he.1 e.2 _ p hp1
        have hu' : u ∈ boundary G.adj e.1.toFinset := by
          rw [← boundaryList_toFinset G e.1, List.mem_toFinset]; exact hu
        refine ⟨hpair, ?_, hw ▸ he.2.2⟩
        rw [hset, layer, Finset.mem_biUnion]
        exact ⟨e.1.toFinset, he.2.1, Finset.mem_image.mpr ⟨u, hu', rfl⟩⟩
      · exact ih (fun x hx => hM x (by simp [hx])) p hp2
  exact haux L (fun e he => ⟨(hL.2.1 e he).1, (hL.2.1 e he).2.1, (hL.2.1 e he).2.2.2⟩) p hp

theorem extendLayer_surj {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (j : ℕ) (L : List (List V × ℕ))
    (hL : LayerInv G j L) {t : Finset V} (ht : t ∈ layer G.adj G.root (j + 1)) :
    ∃ p ∈ (extendLayer G L).1, p.1.toFinset = t := by
  rw [layer, Finset.mem_biUnion] at ht
  obtain ⟨s, hs, ht'⟩ := ht
  rw [Finset.mem_image] at ht'
  obtain ⟨u, hu, rfl⟩ := ht'
  obtain ⟨e, he, hse⟩ := hL.2.2 s hs
  subst hse
  have hmem_ext : ∀ (M : List (List V × ℕ)), e ∈ M →
      ∀ q ∈ (extendEntry G e).1, q ∈ (extendLayer G M).1 := by
    intro M hM q hq
    induction M with
    | nil => simp at hM
    | cons x xs ih =>
      simp only [extendLayer, List.mem_append]
      rcases List.mem_cons.mp hM with rfl | hxs
      · exact Or.inl hq
      · exact Or.inr (ih hxs)
  have hu_bd : u ∈ (boundaryList G.neighbors G.name G.bits e.1).1 := by
    rw [← List.mem_toFinset, boundaryList_toFinset]; exact hu
  have hmem_emit : ∀ (bd : List V), u ∈ bd →
      ∃ q ∈ (emitExtensions G.name e.1 e.2 bd).1, q.1.toFinset = insert u e.1.toFinset := by
    intro bd hbd
    induction bd with
    | nil => simp at hbd
    | cons v vs ih =>
      simp only [emitExtensions, List.mem_cons]
      rcases List.mem_cons.mp hbd with rfl | hvs
      · exact ⟨((insertVertDedup G.name u e.1).1, e.2), Or.inl rfl,
          insertVertDedup_toFinset G.unique u e.1⟩
      · obtain ⟨q, hq, hqf⟩ := ih hvs
        exact ⟨q, Or.inr hq, hqf⟩
  obtain ⟨q, hq, hqf⟩ := hmem_emit _ hu_bd
  exact ⟨q, hmem_ext L he q hq, hqf⟩

theorem layerInv_zero {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) :
    LayerInv G 0 [([G.root], 1)] := by
  refine ⟨by simp, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    simp [layer, weight]
  · intro s hs
    simp only [layer, Finset.mem_singleton] at hs
    subst hs
    exact ⟨([G.root], 1), by simp, by simp⟩

theorem layerStep_preserves_inv {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) {j : ℕ} {L : List (List V × ℕ)}
    (hL : LayerInv G j L) :
    LayerInv G (j + 1) (layerStep G L).1 := by
  unfold layerStep
  set ext := (extendLayer G L).1
  set agg := (mergeSortAgg G.name ext).1
  have hpair : agg.Pairwise (fun a b => setLt G.name a.1 b.1) :=
    mergeSortAgg_pairwise G.unique ext
  refine ⟨hpair, ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, hqp⟩ := mergeSortAgg_keys_sub G.name ext p hp
    have hq_props := extendLayer_props G j L hL q hq
    have hp_pair : p.1.Pairwise (nameLt G.name) := hqp ▸ hq_props.1
    have hp_layer : p.1.toFinset ∈ layer G.adj G.root (j + 1) := hqp ▸ hq_props.2.1
    have hp_pos : 0 < p.2 :=
      mergeSortAgg_pos G.name ext (fun r hr => (extendLayer_props G j L hL r hr).2.2) p hp
    have hp_w : p.2 = weight G.adj G.root (j + 1) p.1.toFinset := by
      have h1 : sumWeightOf p.1 agg = p.2 := sumWeightOf_eq_of_pairwise G.unique hpair hp
      have h2 : sumWeightOf p.1 agg = sumWeightOf p.1 ext :=
        mergeSortAgg_sumWeightOf G.unique p.1 ext
      have h3 : sumWeightOf p.1 ext = weight G.adj G.root (j + 1) p.1.toFinset :=
        extendLayer_sumWeightOf G j L hL p.1 hp_pair
      omega
    exact ⟨hp_pair, hp_layer, hp_w, hp_pos⟩
  · intro t ht
    obtain ⟨q, hq, hqt⟩ := extendLayer_surj G j L hL ht
    have hq_props := extendLayer_props G j L hL q hq
    have hsw_pos : 0 < sumWeightOf q.1 agg := by
      rw [mergeSortAgg_sumWeightOf G.unique q.1 ext,
        extendLayer_sumWeightOf G j L hL q.1 hq_props.1, hqt]
      exact weight_pos_of_mem_layer G.adj G.root ht
    have hex : ∀ (M : List (List V × ℕ)), 0 < sumWeightOf q.1 M → ∃ p ∈ M, p.1 = q.1 := by
      intro M hpos
      induction M with
      | nil => simp [sumWeightOf] at hpos
      | cons a as ih =>
        simp only [sumWeightOf] at hpos
        by_cases ha : a.1 = q.1
        · exact ⟨a, by simp, ha⟩
        · simp [ha] at hpos
          obtain ⟨p, hp, hpeq⟩ := ih hpos
          exact ⟨p, by simp [hp], hpeq⟩
    obtain ⟨p, hp, hpeq⟩ := hex agg hsw_pos
    exact ⟨p, hp, hpeq ▸ hqt⟩

theorem layerInv_length {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) {j : ℕ} {L : List (List V × ℕ)}
    (hL : LayerInv G j L) :
    L.length = (layer G.adj G.root j).card := by
  have hnd : (L.map fun p => p.1.toFinset).Nodup := by
    rw [List.nodup_map_iff_inj_on]
    · intro a ha b hb hfeq
      have hab : a.1 = b.1 :=
        sorted_eq_of_toFinset_eq G.unique (hL.2.1 a ha).1 (hL.2.1 b hb).1 hfeq
      have hwb : a.2 = b.2 := by
        rw [(hL.2.1 a ha).2.2.1, (hL.2.1 b hb).2.2.1, hfeq]
      exact Prod.ext hab hwb
    · exact hL.1.imp (fun h heq => by subst heq; exact setLt_irrefl G.unique _ h)
  have hsets : (L.map fun p => p.1.toFinset).toFinset = layer G.adj G.root j := by
    ext s
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact (hL.2.1 p hp).2.1
    · intro hs; exact hL.2.2 s hs
  rw [← hsets, List.toFinset_card_of_nodup hnd, List.length_map]

theorem sumLayerWeightsAux_eq {V : Type*} (L : List (List V × ℕ)) (acc : ℕ) :
    (sumLayerWeightsAux L acc).1 = acc + totalWeight L := by
  induction L generalizing acc with
  | nil => simp [sumLayerWeightsAux, totalWeight]
  | cons p ps ih =>
    simp only [sumLayerWeightsAux, totalWeight, ih]
    omega

theorem sumLayerWeights_eq_historyCount {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) {j : ℕ} {L : List (List V × ℕ)}
    (hL : LayerInv G j L) :
    (sumLayerWeights L).1 = historyCount G.adj {G.root} j := by
  rw [sumLayerWeights, sumLayerWeightsAux_eq, zero_add]
  rw [← sum_weight G.adj G.root j]
  have haux : ∀ (M : List (List V × ℕ)),
      M.Pairwise (fun a b => setLt G.name a.1 b.1) →
      (∀ p ∈ M, p.1.Pairwise (nameLt G.name) ∧ p.2 = weight G.adj G.root j p.1.toFinset) →
      totalWeight M = ∑ s ∈ (M.map fun p => p.1.toFinset).toFinset, weight G.adj G.root j s := by
    intro M hpair hprops
    induction M with
    | nil => simp [totalWeight]
    | cons e es ih =>
      rw [List.pairwise_cons] at hpair
      have he := hprops e (by simp)
      have hes : ∀ p ∈ es, p.1.Pairwise (nameLt G.name) ∧ p.2 = weight G.adj G.root j p.1.toFinset :=
        fun p hp => hprops p (by simp [hp])
      have hnot : e.1.toFinset ∉ (es.map fun p => p.1.toFinset).toFinset := by
        simp only [List.mem_toFinset, List.mem_map, not_exists, not_and]
        intro p hp hfeq
        have hpeq : e.1 = p.1 :=
          sorted_eq_of_toFinset_eq G.unique he.1 (hes p hp).1 hfeq.symm
        exact setLt_irrefl G.unique e.1 (hpeq ▸ hpair.1 p hp)
      simp only [totalWeight, List.map_cons, List.toFinset_cons, Finset.sum_insert hnot]
      rw [he.2, ih hpair.2 hes]
  rw [haux L hL.1 (fun p hp => ⟨(hL.2.1 p hp).1, (hL.2.1 p hp).2.2.1⟩)]
  have hsets : (L.map fun p => p.1.toFinset).toFinset = layer G.adj G.root j := by
    ext s
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨p, hp, rfl⟩; exact (hL.2.1 p hp).2.1
    · intro hs; exact hL.2.2 s hs
  rw [hsets]

theorem computeMomentsAux_correct {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) :
    ∀ (n j : ℕ) (L : List (List V × ℕ)), LayerInv G j L →
      (computeMomentsAux G n L).1.length = n ∧
      ∀ k < n, (computeMomentsAux G n L).1.getD k 0 = historyCount G.adj {G.root} (j + k)
  | 0, _, _, _ => ⟨rfl, fun _ hk => by omega⟩
  | 1, j, L, hL => by
    refine ⟨rfl, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    simp [computeMomentsAux, sumLayerWeights_eq_historyCount G hL]
  | n + 2, j, L, hL => by
    have hL' : LayerInv G (j + 1) (layerStep G L).1 := layerStep_preserves_inv G hL
    obtain ⟨hlen, hget⟩ := computeMomentsAux_correct G (n + 1) (j + 1) (layerStep G L).1 hL'
    refine ⟨by simp [computeMomentsAux, hlen], fun k hk => ?_⟩
    cases k with
    | zero =>
      simp [computeMomentsAux, sumLayerWeights_eq_historyCount G hL]
    | succ k' =>
      simp only [computeMomentsAux, List.getD_cons_succ]
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hget k' (by omega)

/-- Exact correctness of `computeMoments`: outputs `historyCount G.adj {G.root} k` for all `k < N`. -/
theorem computeMoments_correct {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (N : ℕ) :
    (computeMoments G N).1.length = N ∧
    ∀ k < N, (computeMoments G N).1.getD k 0 = historyCount G.adj {G.root} k := by
  simpa [computeMoments] using computeMomentsAux_correct G N 0 [([G.root], 1)] (layerInv_zero G)

/-! ### Bit-cost upper bound for `computeMoments` -/

theorem historyCount_nat_bound {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (hd : 2 ≤ d) (j : ℕ) :
    historyCount G.adj {G.root} j ≤ (d * (j + 1)) ^ j := by
  have hb : (boundary G.adj {G.root}).card ≤ d := by
    calc (boundary G.adj {G.root}).card
        = (G.adj G.root \ {G.root}).card := by simp [boundary]
      _ ≤ (G.adj G.root).card := card_le_card sdiff_subset
      _ ≤ d := G.adj_deg G.root
  have h1 := GraphLaw.historyCount_le_prod G.adj G.adj_deg (fun _ _ h => G.adj_symm h) hd {G.root} d hb j
  refine h1.trans ?_
  calc ∏ h ∈ range j, (d + h * (d - 2))
      ≤ ∏ _h ∈ range j, (d * (j + 1)) := by
        refine Finset.prod_le_prod fun h hh => ?_
        rw [Finset.mem_range] at hh
        have : h * (d - 2) ≤ h * d := Nat.mul_le_mul_left h (Nat.sub_le d 2)
        nlinarith
    _ = (d * (j + 1)) ^ j := by simp

theorem layer_card_le_two_pow {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (hd : 3 ≤ d) (j : ℕ) :
    (layer G.adj G.root j).card ≤ 2 ^ (d + 2 * d * j) := by
  have hreal := G.layer_card_bound hd j
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd2_pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hd1_nonneg : (0 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hfrac_nonneg : (0 : ℝ) ≤ ((d : ℝ) - 1) / ((d : ℝ) - 2) := div_nonneg hd1_nonneg (le_of_lt hd2_pos)
  have hfrac : ((d : ℝ) - 1) / ((d : ℝ) - 2) ≤ 2 := by
    rw [div_le_iff₀ hd2_pos]
    linarith
  have hgrowth_nonneg : (0 : ℝ) ≤ growth d := by
    unfold growth
    exact div_nonneg (pow_nonneg hd1_nonneg _) (pow_nonneg (le_of_lt hd2_pos) _)
  have hgrowth : growth d ≤ (2 : ℝ) ^ (2 * d) := by
    unfold growth
    have hsplit : ((d : ℝ) - 1) ^ (d - 1) / ((d : ℝ) - 2) ^ (d - 2) =
        (((d : ℝ) - 1) / ((d : ℝ) - 2)) ^ (d - 2) * ((d : ℝ) - 1) := by
      rw [div_pow, div_mul_eq_mul_div, ← pow_succ, show d - 2 + 1 = d - 1 by omega]
    rw [hsplit]
    have h1 : (((d : ℝ) - 1) / ((d : ℝ) - 2)) ^ (d - 2) ≤ (2 : ℝ) ^ d := by
      calc (((d : ℝ) - 1) / ((d : ℝ) - 2)) ^ (d - 2)
          ≤ (2 : ℝ) ^ (d - 2) := pow_le_pow_left₀ hfrac_nonneg hfrac (d - 2)
        _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (d : ℝ) - 1 ≤ (2 : ℝ) ^ d := by
      have : (d : ℕ) ≤ 2 ^ d := le_of_lt Nat.lt_two_pow_self
      have hcast : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast this
      linarith
    calc (((d : ℝ) - 1) / ((d : ℝ) - 2)) ^ (d - 2) * ((d : ℝ) - 1)
        ≤ (2 : ℝ) ^ d * (2 : ℝ) ^ d :=
          mul_le_mul h1 h2 hd1_nonneg (by positivity)
      _ = (2 : ℝ) ^ (2 * d) := by rw [← pow_add, two_mul]
  have hbound : ((layer G.adj G.root j).card : ℝ) ≤ (2 : ℝ) ^ (d + 2 * d * j) := by
    calc ((layer G.adj G.root j).card : ℝ)
        ≤ (((d : ℝ) - 1) / (d - 2)) ^ d * growth d ^ j := hreal
      _ ≤ (2 : ℝ) ^ d * ((2 : ℝ) ^ (2 * d)) ^ j :=
          mul_le_mul (pow_le_pow_left₀ hfrac_nonneg hfrac d)
            (pow_le_pow_left₀ hgrowth_nonneg hgrowth j)
            (pow_nonneg hgrowth_nonneg j) (by positivity)
      _ = (2 : ℝ) ^ (d + 2 * d * j) := by rw [← pow_mul, ← pow_add]
  exact_mod_cast hbound

theorem emitExtensions_length {V : Type*} (name : V → List Bool) (l : List V) (w : ℕ)
    (bd : List V) : (emitExtensions name l w bd).1.length = bd.length := by
  induction bd with
  | nil => rfl
  | cons u us ih => simp [emitExtensions, ih]

theorem emitExtensions_cost_le {V : Type*} {name : V → List Bool} {M wBits : ℕ}
    {l : List V} (hl : ∀ v ∈ l, (name v).length ≤ M) {w : ℕ} (hw : natBits w ≤ wBits) :
    ∀ (bd : List V), (∀ u ∈ bd, (name u).length ≤ M) →
      (emitExtensions name l w bd).2 ≤
        bd.length * ((l.length + 1) * (3 * M + 2) + (wBits + 1))
  | [], _ => by simp [emitExtensions]
  | u :: us, hbd => by
    simp only [emitExtensions]
    have hu : (name u).length ≤ M := hbd u (by simp)
    have hc1 := insertVertDedup_cost_le hu hl
    have hc2 : copyCost (natBits w) ≤ wBits + 1 := by unfold copyCost; omega
    have ih := emitExtensions_cost_le hl hw us (fun x hx => hbd x (by simp [hx]))
    simp only [List.length_cons]
    nlinarith

theorem sumLayerWeightsAux_cost_le {V : Type*} {W : ℕ} :
    ∀ (L : List (List V × ℕ)) (acc : ℕ), acc + totalWeight L ≤ W →
      (sumLayerWeightsAux L acc).2 ≤ L.length * (natBits W + 1)
  | [], _, _ => by simp [sumLayerWeightsAux]
  | (k, w) :: rest, acc, hW => by
    simp only [sumLayerWeightsAux, totalWeight] at hW ⊢
    have h1 : addCost (natBits acc) (natBits w) ≤ natBits W + 1 := by
      unfold addCost
      have ha : natBits acc ≤ natBits W := natBits_mono (by omega)
      have hw : natBits w ≤ natBits W := natBits_mono (by omega)
      omega
    have ih := sumLayerWeightsAux_cost_le (W := W) rest (acc + w) (by omega)
    simp only [List.length_cons]
    calc addCost (natBits acc) (natBits w) + (sumLayerWeightsAux rest (acc + w)).2
        ≤ (natBits W + 1) + rest.length * (natBits W + 1) := Nat.add_le_add h1 ih
      _ = (rest.length + 1) * (natBits W + 1) := by ring

/-- Explicit per-layer polynomial overhead factor (depends only on `d, C, degree, N`). -/
@[expose] def layerOverhead (d C degree N : ℕ) : ℕ :=
  let M := C * (N + 2) ^ degree
  let wBits := (N + 1) * (d * (N + 2) + 1) + 1
  let extCost := (N + 1) * (M + d * ((N + 2) * (2 * M + 1) + (d * (N + 1) + 1) * (3 * M + 2))) +
    d * (N + 1) * ((N + 2) * (3 * M + 2) + (wBits + 1))
  let sortCost := d * (N + 1) * (2 * d + 3 * d * N + 2) *
    ((N + 3) * (2 * M + 1) + (wBits + 1))
  (wBits + 1) + extCost + sortCost

theorem layerStep_and_sum_cost_le {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (hd : 3 ≤ d) {j N : ℕ} (hj : j < N)
    {L : List (List V × ℕ)} (hL : LayerInv G j L) :
    (sumLayerWeights L).2 + (layerStep G L).2 ≤
      (layer G.adj G.root j).card * layerOverhead d C degree N := by
  set M := C * (N + 2) ^ degree
  set wBits := (N + 1) * (d * (N + 2) + 1) + 1
  have hM_mono : ∀ k ≤ j + 1, C * (k + 1) ^ degree ≤ M := fun k hk =>
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) degree)
  -- Vertex name and bits bounds for all vertices in layer j and their neighbors
  have htouch : ∀ p ∈ L, p.1.length = j + 1 ∧
      (∀ v ∈ p.1, (G.name v).length ≤ M ∧ G.bits v ≤ M ∧
        ∀ u ∈ G.neighbors v, (G.name u).length ≤ M) := by
    intro p hp
    have hpp := hL.2.1 p hp
    have hnd : p.1.Nodup := hpp.1.imp (fun h heq => by subst heq; exact nameLt_irrefl _ h)
    have hcard : p.1.toFinset.card = j + 1 :=
      LayerCode.mem_layer_card hpp.2.1
    have hlen : p.1.length = j + 1 := by
      rw [← List.toFinset_card_of_nodup hnd, hcard]
    refine ⟨hlen, fun v hv => ?_⟩
    have hv' : v ∈ p.1.toFinset := List.mem_toFinset.mpr hv
    have hbv := G.bound j p.1.toFinset hpp.2.1 v hv'
    have hMj : C * (j + 1) ^ degree ≤ M := hM_mono j (by omega)
    refine ⟨by omega, by omega, fun u hu => ?_⟩
    by_cases hus : u ∈ p.1.toFinset
    · have hbu := G.bound j p.1.toFinset hpp.2.1 u hus
      omega
    · have hubd : u ∈ boundary G.adj p.1.toFinset := by
        rw [mem_boundary]
        exact ⟨⟨v, hv', List.mem_toFinset.mpr hu⟩, hus⟩
      have hins : insert u p.1.toFinset ∈ layer G.adj G.root (j + 1) := by
        rw [layer, Finset.mem_biUnion]
        exact ⟨p.1.toFinset, hpp.2.1, Finset.mem_image.mpr ⟨u, hubd, rfl⟩⟩
      have hbu := G.bound (j + 1) (insert u p.1.toFinset) hins u (Finset.mem_insert_self u _)
      have hMj1 : C * (j + 1 + 1) ^ degree ≤ M := hM_mono (j + 1) le_rfl
      omega
  -- Weight bounds
  have hWj : totalWeight L ≤ (d * (N + 2)) ^ (N + 1) := by
    have h1 : totalWeight L = historyCount G.adj {G.root} j := by
      simpa [sumLayerWeights, sumLayerWeightsAux_eq] using sumLayerWeights_eq_historyCount G hL
    rw [h1]
    calc historyCount G.adj {G.root} j
        ≤ (d * (j + 1)) ^ j := historyCount_nat_bound G (by omega) j
      _ ≤ (d * (N + 2)) ^ j := Nat.pow_le_pow_left (Nat.mul_le_mul_left d (by omega)) j
      _ ≤ (d * (N + 2)) ^ (N + 1) := Nat.pow_le_pow_right (by nlinarith) (by omega)
  have hWj1 : totalWeight (extendLayer G L).1 ≤ (d * (N + 2)) ^ (N + 1) := by
    have hL' : LayerInv G (j + 1) (layerStep G L).1 := layerStep_preserves_inv G hL
    have h1 : totalWeight (extendLayer G L).1 = totalWeight (layerStep G L).1 := by
      unfold layerStep; exact (mergeSortAgg_totalWeight G.name _).symm
    have h2 : totalWeight (layerStep G L).1 = historyCount G.adj {G.root} (j + 1) := by
      simpa [sumLayerWeights, sumLayerWeightsAux_eq] using sumLayerWeights_eq_historyCount G hL'
    rw [h1, h2]
    calc historyCount G.adj {G.root} (j + 1)
        ≤ (d * (j + 2)) ^ (j + 1) := historyCount_nat_bound G (by omega) (j + 1)
      _ ≤ (d * (N + 2)) ^ (j + 1) := Nat.pow_le_pow_left (Nat.mul_le_mul_left d (by omega)) _
      _ ≤ (d * (N + 2)) ^ (N + 1) := Nat.pow_le_pow_right (by nlinarith) (by omega)
  have hwBits : natBits ((d * (N + 2)) ^ (N + 1)) ≤ wBits := by
    calc natBits ((d * (N + 2)) ^ (N + 1))
        ≤ (N + 1) * natBits (d * (N + 2)) + 1 := natBits_pow_le _ _
      _ ≤ (N + 1) * (d * (N + 2) + 1) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (natBits_le_self_add_one _)) 1
  -- 1. Cost of sumLayerWeights L
  have hsum_cost : (sumLayerWeights L).2 ≤ L.length * (wBits + 1) := by
    have h := sumLayerWeightsAux_cost_le (W := (d * (N + 2)) ^ (N + 1)) L 0 (by simpa using hWj)
    exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hwBits 1))
  -- 2. Cost and length of extendLayer G L
  set extPer := (N + 1) * (M + d * ((N + 2) * (2 * M + 1) + (d * (N + 1) + 1) * (3 * M + 2))) +
    d * (N + 1) * ((N + 2) * (3 * M + 2) + (wBits + 1))
  have hext_aux : ∀ (E : List (List V × ℕ)),
      (∀ p ∈ E, p.1.length = j + 1 ∧
        (∀ v ∈ p.1, (G.name v).length ≤ M ∧ G.bits v ≤ M ∧
          ∀ u ∈ G.neighbors v, (G.name u).length ≤ M) ∧
        p.2 ≤ (d * (N + 2)) ^ (N + 1)) →
      (extendLayer G E).1.length ≤ E.length * (d * (N + 1)) ∧
      (extendLayer G E).2 ≤ E.length * extPer := by
    intro E hE
    induction E with
    | nil => simp [extendLayer]
    | cons e es ih =>
      have he := hE e (by simp)
      obtain ⟨ihlen, ihcost⟩ := ih (fun p hp => hE p (by simp [hp]))
      have hbd_len : (boundaryList G.neighbors G.name G.bits e.1).1.length ≤ d * (j + 1) := by
        simpa [he.1] using boundaryList_length_le G e.1
      have hbd_cost : (boundaryList G.neighbors G.name G.bits e.1).2 ≤
          (N + 1) * (M + d * ((N + 2) * (2 * M + 1) + (d * (N + 1) + 1) * (3 * M + 2))) := by
        have hc := boundaryListAux_cost_le G.unique G.bits G.deg
          (M := M) (fun v hv => (he.2.1 v hv).1) e.1 []
          (fun v hv => ⟨(he.2.1 v hv).2.1, (he.2.1 v hv).2.2⟩) (by simp)
        simp only [List.length_nil, zero_add, he.1] at hc
        refine hc.trans ?_
        have h1 : j + 1 ≤ N + 1 := by omega
        have h2 : j + 1 + 1 ≤ N + 2 := by omega
        have h3 : d * (j + 1) + 1 ≤ d * (N + 1) + 1 := by nlinarith
        gcongr
      have hbd_names : ∀ u ∈ (boundaryList G.neighbors G.name G.bits e.1).1, (G.name u).length ≤ M := by
        intro u hu
        have hu' := (boundaryListAux_mem G.unique G.bits e.1 e.1 [] u).mp hu
        rcases hu' with hnil | ⟨⟨v, hv, huv⟩, _⟩
        · simp at hnil
        · exact (he.2.1 v hv).2.2 u huv
      have hemit_cost : (emitExtensions G.name e.1 e.2
          (boundaryList G.neighbors G.name G.bits e.1).1).2 ≤
          d * (N + 1) * ((N + 2) * (3 * M + 2) + (wBits + 1)) := by
        have hc := emitExtensions_cost_le (M := M) (wBits := wBits)
          (fun v hv => (he.2.1 v hv).1) ((natBits_mono he.2.2).trans hwBits)
          (boundaryList G.neighbors G.name G.bits e.1).1 hbd_names
        rw [he.1] at hc
        refine hc.trans ?_
        have h1 : (boundaryList G.neighbors G.name G.bits e.1).1.length ≤ d * (N + 1) :=
          hbd_len.trans (Nat.mul_le_mul_left d (by omega))
        have h2 : j + 1 + 1 ≤ N + 2 := by omega
        gcongr
      constructor
      · simp only [extendLayer, List.length_append, extendEntry, emitExtensions_length,
          List.length_cons]
        have hdj : (boundaryList G.neighbors G.name G.bits e.1).1.length ≤ d * (N + 1) :=
          hbd_len.trans (Nat.mul_le_mul_left d (by omega))
        calc (boundaryList G.neighbors G.name G.bits e.1).1.length + (extendLayer G es).1.length
            ≤ d * (N + 1) + es.length * (d * (N + 1)) := Nat.add_le_add hdj ihlen
          _ = (es.length + 1) * (d * (N + 1)) := by ring
      · simp only [extendLayer, extendEntry, List.length_cons]
        calc (boundaryList G.neighbors G.name G.bits e.1).2 +
              (emitExtensions G.name e.1 e.2 (boundaryList G.neighbors G.name G.bits e.1).1).2 +
              (extendLayer G es).2
            ≤ extPer + es.length * extPer :=
              Nat.add_le_add (Nat.add_le_add hbd_cost hemit_cost) ihcost
          _ = (es.length + 1) * extPer := by ring
  obtain ⟨hext_len, hext_cost⟩ := hext_aux L (fun p hp =>
    ⟨(htouch p hp).1, (htouch p hp).2, (weight_le_totalWeight hp).trans hWj⟩)
  -- 3. Cost of mergeSortAgg G.name (extendLayer G L).1
  have hLlen : L.length = (layer G.adj G.root j).card := layerInv_length G hL
  have hext_bits : natBits (extendLayer G L).1.length ≤ 2 * d + 3 * d * N + 2 := by
    have hcard : L.length ≤ 2 ^ (d + 2 * d * j) := by
      rw [hLlen]; exact layer_card_le_two_pow G hd j
    have hdj : d * (N + 1) ≤ 2 ^ (d * (N + 1)) := le_of_lt Nat.lt_two_pow_self
    have hpow : (extendLayer G L).1.length ≤ 2 ^ (2 * d + 3 * d * N) := by
      calc (extendLayer G L).1.length
          ≤ L.length * (d * (N + 1)) := hext_len
        _ ≤ 2 ^ (d + 2 * d * j) * 2 ^ (d * (N + 1)) := Nat.mul_le_mul hcard hdj
        _ = 2 ^ (d + 2 * d * j + d * (N + 1)) := by rw [← pow_add]
        _ ≤ 2 ^ (2 * d + 3 * d * N) := by
            apply Nat.pow_le_pow_right (by omega)
            nlinarith
    exact (natBits_le_of_le_pow hpow).trans (by omega)
  have hext_keys : ∀ p ∈ (extendLayer G L).1,
      p.1.length ≤ N + 2 ∧ ∀ u ∈ p.1, (G.name u).length ≤ M := by
    intro p hp
    have hpp := extendLayer_props G j L hL p hp
    have hnd : p.1.Nodup := hpp.1.imp (fun h heq => by subst heq; exact nameLt_irrefl _ h)
    have hcard : p.1.toFinset.card = j + 2 :=
      LayerCode.mem_layer_card hpp.2.1
    have hlen : p.1.length = j + 2 := by
      rw [← List.toFinset_card_of_nodup hnd, hcard]
    refine ⟨by omega, fun u hu => ?_⟩
    have hu' : u ∈ p.1.toFinset := List.mem_toFinset.mpr hu
    have hbu := G.bound (j + 1) p.1.toFinset hpp.2.1 u hu'
    have hMj1 : C * (j + 1 + 1) ^ degree ≤ M := hM_mono (j + 1) le_rfl
    omega
  have hsort_cost : (mergeSortAgg G.name (extendLayer G L).1).2 ≤
      L.length * (d * (N + 1) * (2 * d + 3 * d * N + 2) *
        ((N + 3) * (2 * M + 1) + (wBits + 1))) := by
    have hs := mergeSortAgg_cost_le (K := N + 2) (M := M) (W := (d * (N + 2)) ^ (N + 1))
      (extendLayer G L).1 hext_keys hWj1
    have hadd_le : addCost (natBits ((d * (N + 2)) ^ (N + 1)))
        (natBits ((d * (N + 2)) ^ (N + 1))) ≤ wBits + 1 := by
      unfold addCost; omega
    calc (mergeSortAgg G.name (extendLayer G L).1).2
        ≤ (extendLayer G L).1.length * natBits (extendLayer G L).1.length *
            ((N + 2 + 1) * (2 * M + 1) +
              addCost (natBits ((d * (N + 2)) ^ (N + 1)))
                (natBits ((d * (N + 2)) ^ (N + 1)))) := hs
      _ ≤ (L.length * (d * (N + 1))) * (2 * d + 3 * d * N + 2) *
            ((N + 3) * (2 * M + 1) + (wBits + 1)) := by
          gcongr
      _ = L.length * (d * (N + 1) * (2 * d + 3 * d * N + 2) *
            ((N + 3) * (2 * M + 1) + (wBits + 1))) := by ring
  -- Combine all three costs
  rw [← hLlen]
  unfold layerStep layerOverhead
  dsimp only
  calc (sumLayerWeights L).2 + ((extendLayer G L).2 + (mergeSortAgg G.name (extendLayer G L).1).2)
      ≤ L.length * (wBits + 1) + (L.length * extPer +
          L.length * (d * (N + 1) * (2 * d + 3 * d * N + 2) *
            ((N + 3) * (2 * M + 1) + (wBits + 1)))) := by
        exact Nat.add_le_add hsum_cost (Nat.add_le_add hext_cost hsort_cost)
    _ = L.length * ((wBits + 1) + extPer +
          d * (N + 1) * (2 * d + 3 * d * N + 2) *
            ((N + 3) * (2 * M + 1) + (wBits + 1))) := by ring

theorem computeMomentsAux_cost_le {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (hd : 3 ≤ d) (N : ℕ) :
    ∀ (n j : ℕ) (L : List (List V × ℕ)), j + n ≤ N → LayerInv G j L →
      (computeMomentsAux G n L).2 ≤
        (∑ k ∈ range n, (layer G.adj G.root (j + k)).card) * layerOverhead d C degree N
  | 0, _, _, _, _ => by simp [computeMomentsAux]
  | 1, j, L, hjn, hL => by
    simp only [computeMomentsAux, range_one, sum_singleton, add_zero]
    have h := layerStep_and_sum_cost_le G hd (N := N) (by omega) hL
    omega
  | n + 2, j, L, hjn, hL => by
    simp only [computeMomentsAux]
    have h1 := layerStep_and_sum_cost_le G hd (N := N) (by omega) hL
    have hL' := layerStep_preserves_inv G hL
    have ih := computeMomentsAux_cost_le G hd N (n + 1) (j + 1) (layerStep G L).1 (by omega) hL'
    have hsum : ∑ k ∈ range (n + 2), (layer G.adj G.root (j + k)).card =
        (layer G.adj G.root j).card + ∑ k ∈ range (n + 1), (layer G.adj G.root (j + 1 + k)).card := by
      rw [Finset.sum_range_succ']
      simp only [add_zero, add_comm, add_left_comm]
    rw [hsum, Nat.add_mul]
    omega

/-- Total bit cost of `computeMoments G N` bounded by `(∑_{j < N} |layer j|) * layerOverhead`. -/
theorem computeMoments_cost_le {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (hd : 3 ≤ d) (N : ℕ) :
    (computeMoments G N).2 ≤
      (∑ j ∈ range N, (layer G.adj G.root j).card) * layerOverhead d C degree N := by
  simpa [computeMoments] using
    computeMomentsAux_cost_le G hd N N 0 [([G.root], 1)] (by omega) (layerInv_zero G)

/-! ## Section 3: Rational approximation and `stopN` search with exact bit cost -/

private theorem qAdd_cost_of_le {a b : QPair} {A B : ℕ} (ha : a.bits ≤ A) (hb : b.bits ≤ B) :
    (qAdd a b).2 ≤ 4 * (A + B + 2) ^ 2 :=
  (qAdd_cost_le a b).trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2))

private theorem qSub_cost_of_le {a b : QPair} {A B : ℕ} (ha : a.bits ≤ A) (hb : b.bits ≤ B) :
    (qSub a b).2 ≤ 4 * (A + B + 2) ^ 2 :=
  (qSub_cost_le a b).trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2))

private theorem qMul_cost_of_le {a b : QPair} {A B : ℕ} (ha : a.bits ≤ A) (hb : b.bits ≤ B) :
    (qMul a b).2 ≤ 2 * (A + B + 2) ^ 2 :=
  (qMul_cost_le a b).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))

private theorem qDivPos_cost_of_le {a b : QPair} {A B : ℕ} (ha : a.bits ≤ A) (hb : b.bits ≤ B) :
    (qDivPos a b).2 ≤ 2 * (A + B + 2) ^ 2 :=
  (qDivPos_cost_le a b).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))

private theorem qLe_cost_of_le {a b : QPair} {A B : ℕ} (ha : a.bits ≤ A) (hb : b.bits ≤ B) :
    (qLe a b).2 ≤ 3 * (A + B + 2) ^ 2 :=
  (qLe_cost_le a b).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 2))

/-- Compute `k!` with exact schoolbook multiplication bit cost. -/
@[expose] def evalFact : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 =>
    let (f, c) := evalFact k
    (f * (k + 1), c + mulCost (natBits f) (natBits (k + 1)))

theorem evalFact_val (k : ℕ) : (evalFact k).1 = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => simp [evalFact, ih, Nat.factorial_succ, mul_comm]

theorem factorial_le_pow (k : ℕ) : k.factorial ≤ (k + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    calc (k + 1) * k.factorial
        ≤ (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ ≤ (k + 2) * (k + 2) ^ k :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) k)

theorem natBits_factorial_le (k : ℕ) : natBits k.factorial ≤ k * (k + 2) + 1 := by
  calc natBits k.factorial
      ≤ natBits ((k + 1) ^ k) := natBits_mono (factorial_le_pow k)
    _ ≤ k * natBits (k + 1) + 1 := natBits_pow_le (k + 1) k
    _ ≤ k * (k + 2) + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left k (natBits_le_self_add_one (k + 1))) 1

theorem evalFact_cost_le (k : ℕ) : (evalFact k).2 ≤ k * (k * (k + 2) + 2) * (k + 3) := by
  induction k with
  | zero => simp [evalFact]
  | succ k ih =>
    simp only [evalFact]
    have hfb : natBits (evalFact k).1 ≤ k * (k + 2) + 1 := by
      rw [evalFact_val]; exact natBits_factorial_le k
    have hkb : natBits (k + 1) ≤ k + 2 := natBits_le_self_add_one (k + 1)
    have hmul : mulCost (natBits (evalFact k).1) (natBits (k + 1)) ≤
        ((k + 1) * (k + 3) + 2) * (k + 4) := by
      unfold mulCost
      refine Nat.mul_le_mul ?_ (by omega)
      have : k * (k + 2) ≤ (k + 1) * (k + 3) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hih : k * (k * (k + 2) + 2) * (k + 3) ≤ k * ((k + 1) * (k + 3) + 2) * (k + 4) := by
      have : k * (k + 2) + 2 ≤ (k + 1) * (k + 3) + 2 := by
        have := Nat.mul_le_mul (show k ≤ k + 1 by omega) (show k + 2 ≤ k + 3 by omega)
        omega
      exact Nat.mul_le_mul (Nat.mul_le_mul_left k this) (by omega)
    calc (evalFact k).2 + mulCost (natBits (evalFact k).1) (natBits (k + 1))
        ≤ k * ((k + 1) * (k + 3) + 2) * (k + 4) + ((k + 1) * (k + 3) + 2) * (k + 4) :=
          Nat.add_le_add (ih.trans hih) hmul
      _ = (k + 1) * ((k + 1) * (k + 1 + 2) + 2) * (k + 1 + 3) := by ring

/-- Exact unreduced `cQ d N = ((d - 2) * (N + 1)) / ((d - 1) * N)` with bit cost. -/
@[expose] def evalCQ (d N : ℕ) : QPair × ℕ :=
  (⟨((d - 2) * (N + 1) : ℕ), (d - 1) * N⟩,
   mulCost (natBits (d - 2)) (natBits (N + 1)) + mulCost (natBits (d - 1)) (natBits N))

theorem evalCQ_valid {d N : ℕ} (hd : 3 ≤ d) (hN : 1 ≤ N) : (evalCQ d N).1.Valid := by
  simp only [evalCQ, QPair.Valid]
  exact Nat.mul_pos (by omega) hN

theorem evalCQ_toRat {d N : ℕ} (hd : 3 ≤ d) (hN : 1 ≤ N) :
    (evalCQ d N).1.toRat = cQ d N := by
  have hd3 : (3 : ℚ) ≤ d := by exact_mod_cast hd
  have hd1 : ((d : ℚ) - 1) ≠ 0 := by linarith
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [evalCQ, QPair.toRat, cQ, qQ]
  rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
    Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  norm_num
  field_simp

theorem evalCQ_bits {d N : ℕ} : (evalCQ d N).1.bits ≤ d + N + 4 := by
  simp only [evalCQ, QPair.bits, intBits_ofNat]
  have h1 : natBits ((d - 2) * (N + 1)) ≤ natBits (d - 2) + natBits (N + 1) := natBits_mul_le _ _
  have h2 : natBits ((d - 1) * N) ≤ natBits (d - 1) + natBits N := natBits_mul_le _ _
  have h3 := natBits_le_self_add_one (d - 2)
  have h4 := natBits_le_self_add_one (d - 1)
  have h5 := natBits_le_self_add_one (N + 1)
  have h6 := natBits_le_self_add_one N
  omega

theorem evalCQ_cost_le (d N : ℕ) : (evalCQ d N).2 ≤ 2 * (d + N + 3) ^ 2 := by
  simp only [evalCQ, mulCost]
  have h3 := natBits_le_self_add_one (d - 2)
  have h4 := natBits_le_self_add_one (d - 1)
  have h5 := natBits_le_self_add_one (N + 1)
  have h6 := natBits_le_self_add_one N
  have h1 : (natBits (d - 2) + 1) * (natBits (N + 1) + 1) ≤ (d + N + 3) * (d + N + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (natBits (d - 1) + 1) * (natBits N + 1) ≤ (d + N + 3) * (d + N + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  rw [sq]; omega

/-- Exact unreduced `BhatQ d (cQ d N) = ((N + 1) / (d - 1)) ^ 3` with bit cost. -/
@[expose] def evalBhatQ (d N : ℕ) : QPair × ℕ :=
  qPow ⟨N + 1, d - 1⟩ 3

theorem evalBhatQ_valid {d N : ℕ} (hd : 3 ≤ d) : (evalBhatQ d N).1.Valid :=
  qPow_valid (by simp [QPair.Valid]; omega) 3

theorem evalBhatQ_toRat {d N : ℕ} (hd : 3 ≤ d) (hN : 1 ≤ N) :
    (evalBhatQ d N).1.toRat = BhatQ d (cQ d N) := by
  rw [evalBhatQ, qPow_toRat]
  unfold BhatQ cQ qQ QPair.toRat
  have hd3 : (3 : ℚ) ≤ d := by exact_mod_cast hd
  have hd1 : ((d : ℚ) - 1) ≠ 0 := by linarith
  have hd2 : ((d : ℚ) - 2) ≠ 0 := by linarith
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℚ) + 1 ≠ 0 := by positivity
  rw [Nat.cast_sub (by omega)]
  push_cast
  congr 1
  field_simp
  ring

theorem evalBhatQ_bits (d N : ℕ) : (evalBhatQ d N).1.bits ≤ 3 * (d + N + 3) + 3 := by
  have hb : (⟨(N + 1 : ℤ), d - 1⟩ : QPair).bits ≤ d + N + 3 := by
    simp only [QPair.bits]
    have h1 : intBits ((N + 1 : ℕ) : ℤ) = natBits (N + 1) + 1 := rfl
    have h2 := natBits_le_self_add_one (N + 1)
    have h3 := natBits_le_self_add_one (d - 1)
    have hcast : ((N : ℤ) + 1) = ((N + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, h1]; omega
  calc (evalBhatQ d N).1.bits
      ≤ 3 * (⟨(N + 1 : ℤ), d - 1⟩ : QPair).bits + 3 := qPow_bits _ 3
    _ ≤ 3 * (d + N + 3) + 3 := by omega

theorem evalBhatQ_cost_le (d N : ℕ) : (evalBhatQ d N).2 ≤ 6 * (4 * (d + N + 3) + 5) ^ 2 := by
  have hb : (⟨(N + 1 : ℤ), d - 1⟩ : QPair).bits ≤ d + N + 3 := by
    simp only [QPair.bits]
    have h1 : intBits ((N + 1 : ℕ) : ℤ) = natBits (N + 1) + 1 := rfl
    have h2 := natBits_le_self_add_one (N + 1)
    have h3 := natBits_le_self_add_one (d - 1)
    have hcast : ((N : ℤ) + 1) = ((N + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, h1]; omega
  calc (evalBhatQ d N).2
      ≤ 2 * 3 * ((3 + 1) * (⟨(N + 1 : ℤ), d - 1⟩ : QPair).bits + 5) ^ 2 := qPow_cost_le _ 3
    _ ≤ 6 * (4 * (d + N + 3) + 5) ^ 2 :=
        Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) 2)

/-- Exact unreduced `errorRadiusQ d N` with bit cost. -/
@[expose] def evalErrorRadiusQ (d N : ℕ) : QPair × ℕ :=
  let (c, c₁) := evalCQ d N
  let (bhat, c₂) := evalBhatQ d N
  let (cN, c₃) := qPow c N
  let (c2N, c₄) := qMul cN cN
  let (c2, c₅) := qMul c c
  let (oneSubC, c₆) := qSub (qOfNat 1) c
  let (oneSubC2, c₇) := qSub (qOfNat 1) c2
  let (num1, c₈) := qMul bhat cN
  let (den1a, c₉) := qMul oneSubC oneSubC2
  let (den1, c₁₀) := qMul den1a (qOfNat (N + 1))
  let (term1, c₁₁) := qDivPos num1 den1
  let (num2, c₁₂) := qMul bhat c2N
  let (term2, c₁₃) := qDivPos num2 oneSubC
  let (res, c₁₄) := qAdd term1 term2
  (res, c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + c₇ + c₈ + c₉ + c₁₀ + c₁₁ + c₁₂ + c₁₃ + c₁₄)

private theorem qPair_num_pos_of_rat_pos {x : QPair} (hv : x.Valid) (h : 0 < x.toRat) :
    0 < x.num := by
  simp only [QPair.toRat] at h
  have hd : (0 : ℚ) < (x.den : ℚ) := Nat.cast_pos.mpr hv
  have hnum : (0 : ℚ) < (x.num : ℚ) := (div_pos_iff_of_pos_right hd).mp h
  exact_mod_cast hnum

theorem evalErrorRadiusQ_valid_and_toRat {d N : ℕ} (hd : 3 ≤ d) (hN : 2 * (d - 2) ≤ N) :
    (evalErrorRadiusQ d N).1.Valid ∧ (evalErrorRadiusQ d N).1.toRat = errorRadiusQ d N := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨hc_pos, hc_lt⟩ := cQ_bounds hd hN
  have hc_lt1 : cQ d N < 1 := by exact_mod_cast hc_lt.2
  have hc_posQ : 0 < cQ d N := by
    have hq_pos : (0 : ℝ) < q d := by
      unfold q
      have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
      exact div_pos (by linarith) (by linarith)
    exact_mod_cast hq_pos.trans hc_pos
  have hc_val := evalCQ_valid hd hN1
  have hc_rat := evalCQ_toRat hd hN1
  have hb_val := evalBhatQ_valid (N := N) hd
  have hb_rat := evalBhatQ_toRat hd hN1
  set c := (evalCQ d N).1
  set bhat := (evalBhatQ d N).1
  set cN := (qPow c N).1
  set c2N := (qMul cN cN).1
  set c2 := (qMul c c).1
  set oneSubC := (qSub (qOfNat 1) c).1
  set oneSubC2 := (qSub (qOfNat 1) c2).1
  set num1 := (qMul bhat cN).1
  set den1a := (qMul oneSubC oneSubC2).1
  set den1 := (qMul den1a (qOfNat (N + 1))).1
  set term1 := (qDivPos num1 den1).1
  set num2 := (qMul bhat c2N).1
  set term2 := (qDivPos num2 oneSubC).1
  have hcN_val : cN.Valid := qPow_valid hc_val N
  have hc2N_val : c2N.Valid := qMul_valid hcN_val hcN_val
  have hc2_val : c2.Valid := qMul_valid hc_val hc_val
  have h1c_val : oneSubC.Valid := qSub_valid (qOfNat_valid 1) hc_val
  have h1c2_val : oneSubC2.Valid := qSub_valid (qOfNat_valid 1) hc2_val
  have h1c_rat : oneSubC.toRat = 1 - cQ d N := by
    rw [qSub_toRat (qOfNat_valid 1) hc_val, qOfNat_toRat, hc_rat]; norm_num
  have h1c2_rat : oneSubC2.toRat = 1 - (cQ d N) ^ 2 := by
    rw [qSub_toRat (qOfNat_valid 1) hc2_val, qOfNat_toRat, qMul_toRat, hc_rat]; ring
  have h1c_num : 0 < oneSubC.num :=
    qPair_num_pos_of_rat_pos h1c_val (by rw [h1c_rat]; linarith)
  have h1c2_pos : 0 < 1 - (cQ d N) ^ 2 := by nlinarith
  have hden1a_val : den1a.Valid := qMul_valid h1c_val h1c2_val
  have hden1_val : den1.Valid := qMul_valid hden1a_val (qOfNat_valid (N + 1))
  have hden1_rat : den1.toRat = (1 - cQ d N) * (1 - (cQ d N) ^ 2) * ((N : ℚ) + 1) := by
    rw [qMul_toRat, qMul_toRat, qOfNat_toRat, h1c_rat, h1c2_rat]; push_cast; ring
  have hden1_num : 0 < den1.num := by
    refine qPair_num_pos_of_rat_pos hden1_val ?_
    rw [hden1_rat]
    have h1 : 0 < 1 - cQ d N := by linarith
    have h2 : (0 : ℚ) < (N : ℚ) + 1 := by positivity
    positivity
  have hnum1_val : num1.Valid := qMul_valid hb_val hcN_val
  have hnum2_val : num2.Valid := qMul_valid hb_val hc2N_val
  have ht1_val : term1.Valid := qDivPos_valid hnum1_val hden1_num
  have ht2_val : term2.Valid := qDivPos_valid hnum2_val h1c_num
  refine ⟨qAdd_valid ht1_val ht2_val, ?_⟩
  unfold evalErrorRadiusQ errorRadiusQ radiusQ
  dsimp only
  rw [qAdd_toRat ht1_val ht2_val, qDivPos_toRat hden1_val hden1_num,
    qDivPos_toRat h1c_val h1c_num, hden1_rat, h1c_rat, qMul_toRat, qMul_toRat, qMul_toRat,
    qPow_toRat, hb_rat, hc_rat, ← pow_add, ← two_mul]

theorem evalErrorRadiusQ_bits_and_cost (d N : ℕ) :
    (evalErrorRadiusQ d N).1.bits ≤ 20 * (N + 2) * (d + N + 4) ∧
    (evalErrorRadiusQ d N).2 ≤ 20000 * (N + 2) ^ 3 * (d + N + 4) ^ 2 := by
  set B := d + N + 4
  set X := (N + 2) * B
  have hB : 4 ≤ B := by omega
  have hBX : B ≤ X := Nat.le_mul_of_pos_left B (by omega)
  have hX : 8 ≤ X := by
    have : 2 * 4 ≤ (N + 2) * B := Nat.mul_le_mul (by omega) hB
    omega
  have hNB : N * B ≤ X := Nat.mul_le_mul_right B (by omega)
  have hN1B : (N + 1) * B ≤ X := Nat.mul_le_mul_right B (by omega)
  set c := (evalCQ d N).1
  set bhat := (evalBhatQ d N).1
  set cN := (qPow c N).1
  set c2N := (qMul cN cN).1
  set c2 := (qMul c c).1
  set oneSubC := (qSub (qOfNat 1) c).1
  set oneSubC2 := (qSub (qOfNat 1) c2).1
  set num1 := (qMul bhat cN).1
  set den1a := (qMul oneSubC oneSubC2).1
  set den1 := (qMul den1a (qOfNat (N + 1))).1
  set term1 := (qDivPos num1 den1).1
  set num2 := (qMul bhat c2N).1
  set term2 := (qDivPos num2 oneSubC).1
  have hc_b : c.bits ≤ X := evalCQ_bits.trans hBX
  have hb_b : bhat.bits ≤ 4 * X := by
    have h1 := evalBhatQ_bits d N
    have h2 : 3 * (d + N + 3) + 3 ≤ 4 * B := by omega
    linarith
  have hcN_b : cN.bits ≤ 2 * X := by
    have h1 := qPow_bits c N
    have h2 : N * c.bits ≤ N * B := Nat.mul_le_mul_left N evalCQ_bits
    linarith
  have hc2N_b : c2N.bits ≤ 4 * X := (qMul_bits cN cN).trans (by omega)
  have hc2_b : c2.bits ≤ 2 * X := (qMul_bits c c).trans (by omega)
  have h1_b : (qOfNat 1).bits ≤ X := by
    rw [qOfNat_bits]; simp [natBits]; omega
  have hN1_b : (qOfNat (N + 1)).bits ≤ X := by
    rw [qOfNat_bits]; have := natBits_le_self_add_one (N + 1); omega
  have h1c_b : oneSubC.bits ≤ 3 * X := (qSub_bits _ _).trans (by omega)
  have h1c2_b : oneSubC2.bits ≤ 4 * X := (qSub_bits _ _).trans (by omega)
  have hnum1_b : num1.bits ≤ 6 * X := (qMul_bits _ _).trans (by omega)
  have hden1a_b : den1a.bits ≤ 7 * X := (qMul_bits _ _).trans (by omega)
  have hden1_b : den1.bits ≤ 8 * X := (qMul_bits _ _).trans (by omega)
  have ht1_b : term1.bits ≤ 15 * X := (qDivPos_bits _ _).trans (by omega)
  have hnum2_b : num2.bits ≤ 8 * X := (qMul_bits _ _).trans (by omega)
  have ht2_b : term2.bits ≤ 12 * X := (qDivPos_bits _ _).trans (by omega)
  have hres_b_tight : (qAdd term1 term2).1.bits ≤ 20 * X := by
    have hcN_t : cN.bits ≤ N * B + 3 :=
      (qPow_bits c N).trans (Nat.add_le_add_right (Nat.mul_le_mul_left N evalCQ_bits) 3)
    have hc2N_t : c2N.bits ≤ 2 * (N * B) + 6 := (qMul_bits cN cN).trans (by omega)
    have h1_t : (qOfNat 1).bits ≤ 3 := by simp [qOfNat_bits, natBits]
    have hcb : c.bits ≤ B := evalCQ_bits
    have h1c_t : oneSubC.bits ≤ B + 5 := (qSub_bits _ _).trans (by omega)
    have hc2_t : c2.bits ≤ 2 * B := (qMul_bits c c).trans (by omega)
    have h1c2_t : oneSubC2.bits ≤ 2 * B + 5 := (qSub_bits _ _).trans (by omega)
    have hden1a_t : den1a.bits ≤ 3 * B + 10 := (qMul_bits _ _).trans (by omega)
    have hN1_t : (qOfNat (N + 1)).bits ≤ B := by
      rw [qOfNat_bits]; have := natBits_le_self_add_one (N + 1); omega
    have hden1_t : den1.bits ≤ 4 * B + 10 := (qMul_bits _ _).trans (by omega)
    have hb_t : bhat.bits ≤ 3 * B := by have := evalBhatQ_bits d N; omega
    have hnum1_t : num1.bits ≤ N * B + 3 * B + 3 := (qMul_bits _ _).trans (by omega)
    have ht1_t : term1.bits ≤ N * B + 7 * B + 14 := (qDivPos_bits _ _).trans (by omega)
    have hnum2_t : num2.bits ≤ 2 * (N * B) + 3 * B + 6 := (qMul_bits _ _).trans (by omega)
    have ht2_t : term2.bits ≤ 2 * (N * B) + 4 * B + 12 := (qDivPos_bits _ _).trans (by omega)
    have hadd_t := qAdd_bits term1 term2
    omega
  constructor
  · unfold evalErrorRadiusQ; dsimp only
    simpa [X, B, mul_assoc] using hres_b_tight
  · unfold evalErrorRadiusQ; dsimp only
    have hc1 : (evalCQ d N).2 ≤ 2 * X ^ 2 :=
      (evalCQ_cost_le d N).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))
    have hc2 : (evalBhatQ d N).2 ≤ 6 * (5 * X) ^ 2 :=
      (evalBhatQ_cost_le d N).trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) 2))
    have hc3 : (qPow c N).2 ≤ 2 * (N + 2) * (2 * X) ^ 2 := by
      have hp := qPow_cost_le c N
      have harg : (N + 1) * c.bits + 5 ≤ 2 * X := by
        have : (N + 1) * c.bits ≤ (N + 1) * B := Nat.mul_le_mul_left _ evalCQ_bits
        omega
      exact hp.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left harg 2))
    have hle28 : ∀ (k a : ℕ), k ≤ 4 → a ≤ 28 * X → k * a ^ 2 ≤ 4 * (28 * X) ^ 2 :=
      fun k a hk ha => Nat.mul_le_mul hk (Nat.pow_le_pow_left ha 2)
    have hc4 : (qMul cN cN).2 ≤ 4 * (28 * X) ^ 2 :=
      (qMul_cost_of_le hcN_b hcN_b).trans (hle28 2 _ (by omega) (by omega))
    have hc5 : (qMul c c).2 ≤ 4 * (28 * X) ^ 2 :=
      (qMul_cost_of_le hc_b hc_b).trans (hle28 2 _ (by omega) (by omega))
    have hc6 : (qSub (qOfNat 1) c).2 ≤ 4 * (28 * X) ^ 2 :=
      (qSub_cost_of_le h1_b hc_b).trans (hle28 4 _ (by omega) (by omega))
    have hc7 : (qSub (qOfNat 1) c2).2 ≤ 4 * (28 * X) ^ 2 :=
      (qSub_cost_of_le h1_b hc2_b).trans (hle28 4 _ (by omega) (by omega))
    have hc8 : (qMul bhat cN).2 ≤ 4 * (28 * X) ^ 2 :=
      (qMul_cost_of_le hb_b hcN_b).trans (hle28 2 _ (by omega) (by omega))
    have hc9 : (qMul oneSubC oneSubC2).2 ≤ 4 * (28 * X) ^ 2 :=
      (qMul_cost_of_le h1c_b h1c2_b).trans (hle28 2 _ (by omega) (by omega))
    have hc10 : (qMul den1a (qOfNat (N + 1))).2 ≤ 4 * (28 * X) ^ 2 :=
      (qMul_cost_of_le hden1a_b hN1_b).trans (hle28 2 _ (by omega) (by omega))
    have hc11 : (qDivPos num1 den1).2 ≤ 4 * (28 * X) ^ 2 :=
      (qDivPos_cost_of_le hnum1_b hden1_b).trans (hle28 2 _ (by omega) (by omega))
    have hc12 : (qMul bhat c2N).2 ≤ 4 * (28 * X) ^ 2 :=
      (qMul_cost_of_le hb_b hc2N_b).trans (hle28 2 _ (by omega) (by omega))
    have hc13 : (qDivPos num2 oneSubC).2 ≤ 4 * (28 * X) ^ 2 :=
      (qDivPos_cost_of_le hnum2_b h1c_b).trans (hle28 2 _ (by omega) (by omega))
    have hc14 : (qAdd term1 term2).2 ≤ 4 * (28 * X) ^ 2 :=
      (qAdd_cost_of_le ht1_b ht2_b).trans (hle28 4 _ (by omega) (by omega))
    have hsq5 : 6 * (5 * X) ^ 2 = 150 * X ^ 2 := by ring
    have hsq2 : 2 * (N + 2) * (2 * X) ^ 2 = 8 * (N + 2) * X ^ 2 := by ring
    have hsq28 : 4 * (28 * X) ^ 2 = 3136 * X ^ 2 := by ring
    rw [hsq5] at hc2
    rw [hsq2] at hc3
    rw [hsq28] at hc4 hc5 hc6 hc7 hc8 hc9 hc10 hc11 hc12 hc13 hc14
    have hsum : (evalCQ d N).2 + (evalBhatQ d N).2 + (qPow c N).2 +
        (qMul cN cN).2 + (qMul c c).2 + (qSub (qOfNat 1) c).2 +
        (qSub (qOfNat 1) c2).2 + (qMul bhat cN).2 + (qMul oneSubC oneSubC2).2 +
        (qMul den1a (qOfNat (N + 1))).2 + (qDivPos num1 den1).2 +
        (qMul bhat c2N).2 + (qDivPos num2 oneSubC).2 + (qAdd term1 term2).2 ≤
        8 * (N + 2) * X ^ 2 + 34648 * X ^ 2 := by omega
    have hX2 : X ^ 2 = (N + 2) ^ 2 * B ^ 2 := mul_pow (N + 2) B 2
    have hN2 : 2 * X ^ 2 ≤ (N + 2) * X ^ 2 := Nat.mul_le_mul_right _ (by omega)
    calc (evalCQ d N).2 + (evalBhatQ d N).2 + (qPow c N).2 +
          (qMul cN cN).2 + (qMul c c).2 + (qSub (qOfNat 1) c).2 +
          (qSub (qOfNat 1) c2).2 + (qMul bhat cN).2 + (qMul oneSubC oneSubC2).2 +
          (qMul den1a (qOfNat (N + 1))).2 + (qDivPos num1 den1).2 +
          (qMul bhat c2N).2 + (qDivPos num2 oneSubC).2 + (qAdd term1 term2).2
        ≤ 8 * (N + 2) * X ^ 2 + 17324 * (2 * X ^ 2) := by omega
      _ ≤ 8 * (N + 2) * X ^ 2 + 17324 * ((N + 2) * X ^ 2) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 17324 hN2) _
      _ ≤ 20000 * ((N + 2) * X ^ 2) := by
          have : 8 * (N + 2) * X ^ 2 = 8 * ((N + 2) * X ^ 2) := by ring
          omega
      _ = 20000 * (N + 2) ^ 3 * B ^ 2 := by rw [hX2]; ring

/-- Check whether `2 * errorRadiusQ d N ≤ (1 / 2) ^ b` using exact `QPair` arithmetic with bit cost. -/
@[expose] def checkStop (d N b : ℕ) : Bool × ℕ :=
  let (r, c₁) := evalErrorRadiusQ d N
  let (twoR, c₂) := qMul (qOfNat 2) r
  let (eps, c₃) := qPow ⟨1, 2⟩ b
  let (ok, c₄) := qLe twoR eps
  (ok, c₁ + c₂ + c₃ + c₄)

theorem checkStop_iff {d N b : ℕ} (hd : 3 ≤ d) (hN : 2 * (d - 2) ≤ N) :
    (checkStop d N b).1 = true ↔ 2 * errorRadiusQ d N ≤ (1 / 2 : ℚ) ^ b := by
  obtain ⟨hr_val, hr_rat⟩ := evalErrorRadiusQ_valid_and_toRat hd hN
  have h2r_val : (qMul (qOfNat 2) (evalErrorRadiusQ d N).1).1.Valid :=
    qMul_valid (qOfNat_valid 2) hr_val
  have heps_val : (qPow ⟨1, 2⟩ b).1.Valid := qPow_valid (by simp [QPair.Valid]) b
  unfold checkStop; dsimp only
  rw [qLe_iff h2r_val heps_val, qMul_toRat, qOfNat_toRat, hr_rat, qPow_toRat]
  simp [QPair.toRat]

theorem checkStop_cost_le (d N b : ℕ) :
    (checkStop d N b).2 ≤
      25000 * (N + 2) ^ 3 * (d + N + 4) ^ 2 + 200 * (b + 1) ^ 3 := by
  obtain ⟨hr_b, hr_c⟩ := evalErrorRadiusQ_bits_and_cost d N
  set X := (N + 2) * (d + N + 4)
  have hX : 8 ≤ X := by
    have : 2 * 4 ≤ (N + 2) * (d + N + 4) := Nat.mul_le_mul (by omega) (by omega)
    omega
  set r := (evalErrorRadiusQ d N).1
  set twoR := (qMul (qOfNat 2) r).1
  set eps := (qPow ⟨1, 2⟩ b).1
  have hr_bX : r.bits ≤ 20 * X := by
    rw [show 20 * X = 20 * (N + 2) * (d + N + 4) by dsimp [X]; ring]; exact hr_b
  have hlog2 : Nat.log 2 2 = 1 := by decide
  have h2_b : (qOfNat 2).bits ≤ 3 := by simp [qOfNat_bits, natBits, hlog2]
  have hhalf_b : (⟨1, 2⟩ : QPair).bits ≤ 3 := by simp [QPair.bits, intBits, natBits, hlog2]
  have h2r_b : twoR.bits ≤ 20 * X + 3 := (qMul_bits _ _).trans (by omega)
  have heps_b : eps.bits ≤ 3 * b + 3 := (qPow_bits _ b).trans (by
    have : b * (⟨1, 2⟩ : QPair).bits ≤ b * 3 := Nat.mul_le_mul_left b hhalf_b
    omega)
  have hc2 : (qMul (qOfNat 2) r).2 ≤ 2 * (21 * X) ^ 2 :=
    (qMul_cost_of_le h2_b hr_bX).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))
  have hc3 : (qPow ⟨1, 2⟩ b).2 ≤ 2 * (b + 1) * (8 * (b + 1)) ^ 2 := by
    have hp := qPow_cost_le ⟨1, 2⟩ b
    have harg : (b + 1) * (⟨1, 2⟩ : QPair).bits + 5 ≤ 8 * (b + 1) := by
      have : (b + 1) * (⟨1, 2⟩ : QPair).bits ≤ (b + 1) * 3 := Nat.mul_le_mul_left _ hhalf_b
      omega
    exact hp.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left harg 2))
  have hc4 : (qLe twoR eps).2 ≤ 3 * (21 * X + 3 * (b + 1)) ^ 2 :=
    (qLe_cost_of_le h2r_b heps_b).trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by omega) 2))
  have hsq_ab : (21 * X + 3 * (b + 1)) ^ 2 ≤ 2 * (21 * X) ^ 2 + 2 * (3 * (b + 1)) ^ 2 := by
    have : 2 * (21 * X) * (3 * (b + 1)) ≤ (21 * X) ^ 2 + (3 * (b + 1)) ^ 2 := by
      have := sq_nonneg ((21 * X : ℤ) - (3 * (b + 1) : ℤ))
      zify; linarith
    have hexp : (21 * X + 3 * (b + 1)) ^ 2 =
        (21 * X) ^ 2 + 2 * (21 * X) * (3 * (b + 1)) + (3 * (b + 1)) ^ 2 := by ring
    omega
  have hc4' : (qLe twoR eps).2 ≤ 2646 * X ^ 2 + 54 * (b + 1) ^ 2 := by
    have h1 := hc4.trans (Nat.mul_le_mul_left 3 hsq_ab)
    have h2 : 3 * (2 * (21 * X) ^ 2 + 2 * (3 * (b + 1)) ^ 2) =
        2646 * X ^ 2 + 54 * (b + 1) ^ 2 := by ring
    omega
  have hc2' : (qMul (qOfNat 2) r).2 ≤ 882 * X ^ 2 := by
    have : 2 * (21 * X) ^ 2 = 882 * X ^ 2 := by ring
    omega
  have hc3' : (qPow ⟨1, 2⟩ b).2 ≤ 128 * (b + 1) ^ 3 := by
    have : 2 * (b + 1) * (8 * (b + 1)) ^ 2 = 128 * (b + 1) ^ 3 := by ring
    omega
  have hb23 : (b + 1) ^ 2 ≤ (b + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
  have hX2 : X ^ 2 = (N + 2) ^ 2 * (d + N + 4) ^ 2 := mul_pow (N + 2) (d + N + 4) 2
  have hX2_le : 2 * X ^ 2 ≤ (N + 2) ^ 3 * (d + N + 4) ^ 2 := by
    have h1 : 2 * (N + 2) ^ 2 ≤ (N + 2) ^ 3 := by
      calc 2 * (N + 2) ^ 2 ≤ (N + 2) * (N + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = (N + 2) ^ 3 := by ring
    rw [hX2, ← mul_assoc]
    exact Nat.mul_le_mul_right _ h1
  unfold checkStop; dsimp only
  calc (evalErrorRadiusQ d N).2 + (qMul (qOfNat 2) r).2 + (qPow ⟨1, 2⟩ b).2 + (qLe twoR eps).2
      ≤ 20000 * (N + 2) ^ 3 * (d + N + 4) ^ 2 + 882 * X ^ 2 + 128 * (b + 1) ^ 3 +
          (2646 * X ^ 2 + 54 * (b + 1) ^ 2) := by omega
    _ ≤ 20000 * (N + 2) ^ 3 * (d + N + 4) ^ 2 + 1764 * (2 * X ^ 2) +
          128 * (b + 1) ^ 3 + 54 * (b + 1) ^ 3 := by omega
    _ ≤ 20000 * (N + 2) ^ 3 * (d + N + 4) ^ 2 + 1764 * ((N + 2) ^ 3 * (d + N + 4) ^ 2) +
          182 * (b + 1) ^ 3 := by
        have := Nat.mul_le_mul_left 1764 hX2_le
        omega
    _ ≤ 25000 * (N + 2) ^ 3 * (d + N + 4) ^ 2 + 200 * (b + 1) ^ 3 := by
        have : 20000 * (N + 2) ^ 3 * (d + N + 4) ^ 2 + 1764 * ((N + 2) ^ 3 * (d + N + 4) ^ 2) =
            21764 * ((N + 2) ^ 3 * (d + N + 4) ^ 2) := by ring
        have : 25000 * (N + 2) ^ 3 * (d + N + 4) ^ 2 =
            25000 * ((N + 2) ^ 3 * (d + N + 4) ^ 2) := by ring
        omega

/-- Linear search for `stopN d b hd` starting from `n` with exact accumulated bit cost. -/
@[expose] def findStopNAux (d b : ℕ) (hd : 3 ≤ d) (n : ℕ)
    (hge : 2 * (d - 2) ≤ n) (hle : n ≤ stopN d b hd) : ℕ × ℕ :=
  let c := (checkStop d n b).2
  if hok : (checkStop d n b).1 = true then
    (n, c)
  else
    have hne : n ≠ stopN d b hd := by
      intro heq
      subst heq
      have htrue : (checkStop d (stopN d b hd) b).1 = true :=
        (checkStop_iff hd hge).mpr (stopN_diam_le hd b)
      exact hok htrue
    let (res, c') := findStopNAux d b hd (n + 1) (by omega) (by omega)
    (res, c + c')
termination_by stopN d b hd - n

/-- Deterministic search for `stopN d b hd` with exact total bit cost. -/
@[expose] def findStopN (d b : ℕ) (hd : 3 ≤ d) : ℕ × ℕ :=
  findStopNAux d b hd (2 * (d - 2)) le_rfl (stopN_ge hd b)

theorem findStopNAux_eq {d b : ℕ} (hd : 3 ≤ d) (n : ℕ)
    (hge : 2 * (d - 2) ≤ n) (hle : n ≤ stopN d b hd) :
    (findStopNAux d b hd n hge hle).1 = stopN d b hd := by
  unfold findStopNAux
  dsimp only
  split
  · rename_i hok
    have hdiam : 2 * errorRadiusQ d n ≤ (1 / 2 : ℚ) ^ b := (checkStop_iff hd hge).mp hok
    have hmin : stopN d b hd ≤ n := Nat.find_min' (stopN_exists hd b) ⟨hge, hdiam⟩
    omega
  · rename_i hok
    have hne : n ≠ stopN d b hd := by
      intro heq; subst heq
      exact hok ((checkStop_iff hd hge).mpr (stopN_diam_le hd b))
    exact findStopNAux_eq hd (n + 1) (by omega) (by omega)
termination_by stopN d b hd - n

theorem findStopN_eq {d b : ℕ} (hd : 3 ≤ d) : (findStopN d b hd).1 = stopN d b hd :=
  findStopNAux_eq hd (2 * (d - 2)) le_rfl (stopN_ge hd b)

theorem findStopNAux_cost_le {d b : ℕ} (hd : 3 ≤ d) (n : ℕ)
    (hge : 2 * (d - 2) ≤ n) (hle : n ≤ stopN d b hd) :
    (findStopNAux d b hd n hge hle).2 ≤
      (stopN d b hd - n + 1) *
        (25000 * (stopN d b hd + 2) ^ 3 * (d + stopN d b hd + 4) ^ 2 +
          200 * (b + 1) ^ 3) := by
  unfold findStopNAux
  dsimp only
  set S := stopN d b hd
  set per := 25000 * (S + 2) ^ 3 * (d + S + 4) ^ 2 + 200 * (b + 1) ^ 3
  have hc : (checkStop d n b).2 ≤ per := by
    refine (checkStop_cost_le d n b).trans ?_
    have h1 : (n + 2) ^ 3 ≤ (S + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : (d + n + 4) ^ 2 ≤ (d + S + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : (n + 2) ^ 3 * (d + n + 4) ^ 2 ≤ (S + 2) ^ 3 * (d + S + 4) ^ 2 :=
      Nat.mul_le_mul h1 h2
    have h4 : 25000 * (n + 2) ^ 3 * (d + n + 4) ^ 2 ≤ 25000 * (S + 2) ^ 3 * (d + S + 4) ^ 2 := by
      rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left 25000 h3
    omega
  split
  · calc (checkStop d n b).2 ≤ 1 * per := by omega
      _ ≤ (S - n + 1) * per := Nat.mul_le_mul_right per (by omega)
  · rename_i hok
    have hne : n ≠ stopN d b hd := by
      intro heq; subst heq
      exact hok ((checkStop_iff hd hge).mpr (stopN_diam_le hd b))
    have hlt : n + 1 ≤ stopN d b hd := by omega
    have ih := findStopNAux_cost_le hd (n + 1) (by omega) hlt
    have hdiff : S - (n + 1) + 1 + 1 = S - n + 1 := by omega
    calc (checkStop d n b).2 + (findStopNAux d b hd (n + 1) (by omega) hlt).2
        ≤ per + (S - (n + 1) + 1) * per := Nat.add_le_add hc ih
      _ = (S - (n + 1) + 1 + 1) * per := by ring
      _ = (S - n + 1) * per := by rw [hdiff]
termination_by stopN d b hd - n

theorem findStopN_cost_le {d b : ℕ} (hd : 3 ≤ d) :
    (findStopN d b hd).2 ≤
      (stopN d b hd + 1) *
        (25000 * (stopN d b hd + 2) ^ 3 * (d + stopN d b hd + 4) ^ 2 +
          200 * (b + 1) ^ 3) := by
  refine (findStopNAux_cost_le hd (2 * (d - 2)) le_rfl (stopN_ge hd b)).trans ?_
  exact Nat.mul_le_mul_right _ (by omega)

/-! ### Exact `QPair` evaluation of `integralQ`, `rateCoeffQ`, `rateGQ`, `centerQ` with bit cost -/

/-- Exact unreduced evaluation of `integralQ c N j` with bit cost. -/
@[expose] def evalIntegralQ (c : QPair) (N j : ℕ) : QPair × ℕ :=
  let (c2, c₁) := qMul c c
  let (oneSubC2, c₂) := qSub (qOfNat 1) c2
  let term := fun k =>
    let (c2k, t₁) := qPow c2 k
    let (num, t₂) := qMul (qOfNat (k + 1)) c2k
    let (res, t₃) := qDivPos num (qOfNat (j + k + 1))
    (res, t₁ + t₂ + t₃)
  let (s, c₃) := qSum term N
  let (res, c₄) := qMul oneSubC2 s
  (res, c₁ + c₂ + c₃ + c₄)

theorem evalIntegralQ_valid_and_toRat {c : QPair} (hc : c.Valid) (N j : ℕ) :
    (evalIntegralQ c N j).1.Valid ∧ (evalIntegralQ c N j).1.toRat = integralQ c.toRat N j := by
  set c2 := (qMul c c).1
  have hc2 : c2.Valid := qMul_valid hc hc
  have h1c2 : (qSub (qOfNat 1) c2).1.Valid := qSub_valid (qOfNat_valid 1) hc2
  set term : ℕ → QPair × ℕ := fun k =>
    let (c2k, t₁) := qPow c2 k
    let (num, t₂) := qMul (qOfNat (k + 1)) c2k
    let (res, t₃) := qDivPos num (qOfNat (j + k + 1))
    (res, t₁ + t₂ + t₃)
  have hterm_val : ∀ k < N, (term k).1.Valid := fun k _ =>
    qDivPos_valid (qMul_valid (qOfNat_valid (k + 1)) (qPow_valid hc2 k))
      (by simp [qOfNat]; positivity)
  have hs_val := qSum_valid (f := term) (m := N) hterm_val
  refine ⟨qMul_valid h1c2 hs_val, ?_⟩
  unfold evalIntegralQ integralQ
  dsimp only
  rw [qMul_toRat, qSub_toRat (qOfNat_valid 1) hc2, qOfNat_toRat, qMul_toRat,
    qSum_toRat (f := term) hterm_val]
  congr 1
  · push_cast; ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [term]
    rw [qDivPos_toRat (qOfNat_valid _) (by simp [qOfNat]; positivity), qMul_toRat, qOfNat_toRat,
      qOfNat_toRat, qPow_toRat, qMul_toRat]
    push_cast
    rw [← sq, ← pow_mul, mul_comm 2 k]

theorem evalIntegralQ_bits_and_cost {c : QPair} {B : ℕ} (hc : c.bits ≤ B) (hB : 4 ≤ B)
    (N j : ℕ) (hj : j ≤ N) :
    (evalIntegralQ c N j).1.bits ≤ 9 * (N + 1) ^ 2 * (B + N + 4) ∧
    (evalIntegralQ c N j).2 ≤ 1000 * (N + 1) ^ 5 * (B + N + 4) ^ 2 := by
  set c2 := (qMul c c).1
  set oneSubC2 := (qSub (qOfNat 1) c2).1
  set M := B + N + 4
  set X := (N + 1) * M
  have hM : 8 ≤ M := by omega
  have hMX : M ≤ X := Nat.le_mul_of_pos_left M (by omega)
  have hX : 8 ≤ X := hM.trans hMX
  have hc2_b : c2.bits ≤ 2 * B := (qMul_bits c c).trans (by omega)
  have h1c2_b : oneSubC2.bits ≤ 2 * B + 5 := by
    have h1 : (qOfNat 1).bits ≤ 3 := by simp [qOfNat_bits, natBits]
    exact (qSub_bits _ _).trans (by omega)
  set term : ℕ → QPair × ℕ := fun k =>
    let (c2k, t₁) := qPow c2 k
    let (num, t₂) := qMul (qOfNat (k + 1)) c2k
    let (res, t₃) := qDivPos num (qOfNat (j + k + 1))
    (res, t₁ + t₂ + t₃)
  have hterm_b : ∀ k < N, (term k).1.bits ≤ 6 * X := by
    intro k hk
    dsimp only [term]
    have h1 : (qPow c2 k).1.bits ≤ 2 * X + 3 := by
      have hp := qPow_bits c2 k
      have : k * c2.bits ≤ (N + 1) * (2 * M) := Nat.mul_le_mul (by omega) (by omega)
      have hmul : (N + 1) * (2 * M) = 2 * X := by ring
      linarith
    have h2 : (qOfNat (k + 1)).bits ≤ M := by
      rw [qOfNat_bits]; have := natBits_le_self_add_one (k + 1); omega
    have h3 : (qOfNat (j + k + 1)).bits ≤ 2 * M := by
      rw [qOfNat_bits]; have := natBits_le_self_add_one (j + k + 1); omega
    have h4 := qMul_bits (qOfNat (k + 1)) (qPow c2 k).1
    have h5 := qDivPos_bits (qMul (qOfNat (k + 1)) (qPow c2 k).1).1 (qOfNat (j + k + 1))
    linarith
  have hterm_c : ∀ k < N, (term k).2 ≤ 200 * (N + 1) * X ^ 2 := by
    intro k hk
    dsimp only [term]
    have h1 : (qPow c2 k).1.bits ≤ 3 * X := by
      have hp := qPow_bits c2 k
      have : k * c2.bits ≤ (N + 1) * (2 * M) := Nat.mul_le_mul (by omega) (by omega)
      have hmul : (N + 1) * (2 * M) = 2 * X := by ring
      linarith
    have h2 : (qOfNat (k + 1)).bits ≤ X := by
      rw [qOfNat_bits]; have := natBits_le_self_add_one (k + 1); omega
    have h3 : (qOfNat (j + k + 1)).bits ≤ 2 * X := by
      rw [qOfNat_bits]; have := natBits_le_self_add_one (j + k + 1); omega
    have ht1 : (qPow c2 k).2 ≤ 2 * (N + 1) * (3 * X) ^ 2 := by
      have hp := qPow_cost_le c2 k
      have harg : (k + 1) * c2.bits + 5 ≤ 3 * X := by
        have : (k + 1) * c2.bits ≤ (N + 1) * (2 * M) := Nat.mul_le_mul (by omega) (by omega)
        have hmul : (N + 1) * (2 * M) = 2 * X := by ring
        omega
      exact hp.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left harg 2))
    have ht2 : (qMul (qOfNat (k + 1)) (qPow c2 k).1).2 ≤ 2 * (5 * X) ^ 2 :=
      (qMul_cost_of_le h2 h1).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))
    have hnum_b : (qMul (qOfNat (k + 1)) (qPow c2 k).1).1.bits ≤ 4 * X :=
      (qMul_bits _ _).trans (by omega)
    have ht3 : (qDivPos (qMul (qOfNat (k + 1)) (qPow c2 k).1).1 (qOfNat (j + k + 1))).2 ≤
        2 * (7 * X) ^ 2 :=
      (qDivPos_cost_of_le hnum_b h3).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))
    have hsq3 : 2 * (N + 1) * (3 * X) ^ 2 = 18 * (N + 1) * X ^ 2 := by ring
    have hsq5 : 2 * (5 * X) ^ 2 = 50 * X ^ 2 := by ring
    have hsq7 : 2 * (7 * X) ^ 2 = 98 * X ^ 2 := by ring
    have hX2_le : X ^ 2 ≤ (N + 1) * X ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    rw [hsq3] at ht1; rw [hsq5] at ht2; rw [hsq7] at ht3
    calc (qPow c2 k).2 + (qMul (qOfNat (k + 1)) (qPow c2 k).1).2 +
          (qDivPos (qMul (qOfNat (k + 1)) (qPow c2 k).1).1 (qOfNat (j + k + 1))).2
        ≤ 18 * ((N + 1) * X ^ 2) + 148 * X ^ 2 := by
          have : 18 * (N + 1) * X ^ 2 = 18 * ((N + 1) * X ^ 2) := by ring
          omega
      _ ≤ 18 * ((N + 1) * X ^ 2) + 148 * ((N + 1) * X ^ 2) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 148 hX2_le) _
      _ ≤ 200 * (N + 1) * X ^ 2 := by
          have : 200 * (N + 1) * X ^ 2 = 200 * ((N + 1) * X ^ 2) := by ring
          omega
  have hs_b : (qSum term N).1.bits ≤ 7 * (N + 1) * X := by
    have h := qSum_bits hterm_b
    have h1 : N * (6 * X + 2) ≤ (N + 1) * (6 * X + 2) := Nat.mul_le_mul_right _ (by omega)
    have h2 : (N + 1) * (6 * X + 2) + 3 ≤ (N + 1) * (7 * X) := by
      have h3 : (N + 1) * (6 * X + 2) + 3 ≤ (N + 1) * (6 * X + 2 + 3) := by
        have : 3 ≤ (N + 1) * 3 := Nat.le_mul_of_pos_left 3 (by omega)
        calc (N + 1) * (6 * X + 2) + 3
            ≤ (N + 1) * (6 * X + 2) + (N + 1) * 3 := by omega
          _ = (N + 1) * (6 * X + 2 + 3) := by ring
      exact h3.trans (Nat.mul_le_mul_left _ (by omega))
    calc (qSum term N).1.bits ≤ (N + 1) * (7 * X) := h.trans (by omega)
      _ = 7 * (N + 1) * X := by ring
  have hNX : X ≤ (N + 1) * X := Nat.le_mul_of_pos_left X (by omega)
  constructor
  · unfold evalIntegralQ; dsimp only
    have hmul := qMul_bits oneSubC2 (qSum term N).1
    have h1c2_X : oneSubC2.bits ≤ 2 * ((N + 1) * X) := by omega
    have hmul' : (qSum term N).1.bits ≤ 7 * ((N + 1) * X) := by
      rw [← mul_assoc]; exact hs_b
    calc (qMul oneSubC2 (qSum term N).1).1.bits
        ≤ 2 * ((N + 1) * X) + 7 * ((N + 1) * X) := by omega
      _ = 9 * (N + 1) ^ 2 * M := by dsimp [X]; ring
  · unfold evalIntegralQ; dsimp only
    have hc_X : c.bits ≤ X := hc.trans (by omega)
    have hc1 : (qMul c c).2 ≤ 2 * (3 * X) ^ 2 :=
      (qMul_cost_of_le hc_X hc_X).trans
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))
    have hc2 : (qSub (qOfNat 1) c2).2 ≤ 4 * (3 * X) ^ 2 := by
      have h1 : (qOfNat 1).bits ≤ 3 := by simp [qOfNat_bits, natBits]
      have hc2_X : c2.bits ≤ 2 * X := hc2_b.trans (by omega)
      exact (qSub_cost_of_le h1 hc2_X).trans
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2))
    have hc4 : (qMul oneSubC2 (qSum term N).1).2 ≤ 2 * (10 * (N + 1) * X) ^ 2 := by
      have h1c2_X : oneSubC2.bits ≤ 2 * ((N + 1) * X) := by omega
      have hs_b' : (qSum term N).1.bits ≤ 7 * ((N + 1) * X) := by rw [← mul_assoc]; exact hs_b
      have h10 : 10 * ((N + 1) * X) = 10 * (N + 1) * X := by ring
      rw [← h10]
      exact (qMul_cost_of_le h1c2_X hs_b').trans
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))
    have hsc := qSum_cost_le hterm_b hterm_c
    have harg_s : (N + 1) * (6 * X + 2) + 5 ≤ 7 * (N + 1) * X := by
      have h1 : (N + 1) * (6 * X + 2) + 5 ≤ (N + 1) * (6 * X + 2 + 5) := by
        have : 5 ≤ (N + 1) * 5 := Nat.le_mul_of_pos_left 5 (by omega)
        calc (N + 1) * (6 * X + 2) + 5
            ≤ (N + 1) * (6 * X + 2) + (N + 1) * 5 := by omega
          _ = (N + 1) * (6 * X + 2 + 5) := by ring
      have h2 : (N + 1) * (6 * X + 2 + 5) ≤ (N + 1) * (7 * X) :=
        Nat.mul_le_mul_left _ (by omega)
      calc (N + 1) * (6 * X + 2) + 5 ≤ (N + 1) * (7 * X) := h1.trans h2
        _ = 7 * (N + 1) * X := by ring
    have hsq_s : ((N + 1) * (6 * X + 2) + 5) ^ 2 ≤ (7 * (N + 1) * X) ^ 2 :=
      Nat.pow_le_pow_left harg_s 2
    have hhs : (qSum term N).2 ≤
        200 * (N + 1) ^ 2 * X ^ 2 + 196 * (N + 1) ^ 3 * X ^ 2 := by
      have h1 : (qSum term N).2 ≤
          (N + 1) * (200 * (N + 1) * X ^ 2) + 4 * (N + 1) * (7 * (N + 1) * X) ^ 2 := by
        calc (qSum term N).2
            ≤ N * (200 * (N + 1) * X ^ 2) + 4 * N * (7 * (N + 1) * X) ^ 2 :=
              hsc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsq_s) _)
          _ ≤ (N + 1) * (200 * (N + 1) * X ^ 2) + 4 * (N + 1) * (7 * (N + 1) * X) ^ 2 := by
              exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
                (Nat.mul_le_mul_right _ (by omega))
      have h2 : (N + 1) * (200 * (N + 1) * X ^ 2) + 4 * (N + 1) * (7 * (N + 1) * X) ^ 2 =
          200 * (N + 1) ^ 2 * X ^ 2 + 196 * (N + 1) ^ 3 * X ^ 2 := by ring
      omega
    have hsq1 : 2 * (3 * X) ^ 2 = 18 * X ^ 2 := by ring
    have hsq2 : 4 * (3 * X) ^ 2 = 36 * X ^ 2 := by ring
    have hsq4 : 2 * (10 * (N + 1) * X) ^ 2 = 200 * (N + 1) ^ 2 * X ^ 2 := by ring
    rw [hsq1] at hc1; rw [hsq2] at hc2; rw [hsq4] at hc4
    have hp1 : X ^ 2 ≤ (N + 1) ^ 3 * X ^ 2 :=
      Nat.le_mul_of_pos_left _ (Nat.one_le_pow 3 (N + 1) (by omega))
    have hp2 : (N + 1) ^ 2 * X ^ 2 ≤ (N + 1) ^ 3 * X ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
    have hX2 : (N + 1) ^ 3 * X ^ 2 = (N + 1) ^ 5 * M ^ 2 := by dsimp [X]; ring
    set T := (N + 1) ^ 3 * X ^ 2
    have h200 : 200 * (N + 1) ^ 2 * X ^ 2 ≤ 200 * T := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 200 hp2
    have h196 : 196 * (N + 1) ^ 3 * X ^ 2 = 196 * T := by dsimp [T]; ring
    have h54 : 54 * X ^ 2 ≤ 54 * T := Nat.mul_le_mul_left 54 hp1
    calc (qMul c c).2 + (qSub (qOfNat 1) c2).2 + (qSum term N).2 +
          (qMul oneSubC2 (qSum term N).1).2
        ≤ 54 * T + (200 * T + 196 * T) + 200 * T := by omega
      _ ≤ 1000 * T := by omega
      _ = 1000 * (N + 1) ^ 5 * M ^ 2 := by rw [hX2]; ring

/-- Exact unreduced evaluation of `rateCoeffQ c n i / i! * A i` for `i ≤ n` with bit cost. -/
@[expose] def evalRateGTerm (c : QPair) (A : ℕ → ℕ) (n i : ℕ) : QPair × ℕ :=
  match n, i with
  | 0, 0 => (qOfNat (A 0), 0)
  | 0, _ + 1 => (qOfNat 0, 0)
  | _ + 1, 0 => (qOfNat 0, 0)
  | m + 1, k + 1 =>
    let (c2, c₁) := qMul c c
    let (c2Sub1, c₂) := qSub c2 (qOfNat 1)
    let (p1, c₃) := qPow c2Sub1 (k + 1)
    let (p2, c₄) := qPow c2 (m - k)
    let (fm, c₅) := evalFact m
    let (fk, c₆) := evalFact k
    let (fmk, c₇) := evalFact (m - k)
    let (fk1, c₈) := evalFact (k + 1)
    let denNat1 := fk * fmk
    let c₉ := mulCost (natBits fk) (natBits fmk)
    let denNat := denNat1 * fk1
    let c₁₀ := mulCost (natBits denNat1) (natBits fk1)
    let (p12, c₁₁) := qMul p1 p2
    let (num1, c₁₂) := qMul p12 (qOfNat fm)
    let (num2, c₁₃) := qMul num1 (qOfNat (A (k + 1)))
    let (res, c₁₄) := qDivPos num2 (qOfNat denNat)
    (res, c₁ + c₂ + c₃ + c₄ + c₅ + c₆ + c₇ + c₈ + c₉ + c₁₀ + c₁₁ + c₁₂ + c₁₃ + c₁₄)

theorem evalRateGTerm_valid_and_toRat {c : QPair} (hc : c.Valid) (A : ℕ → ℕ)
    {n i : ℕ} (hin : i ≤ n) :
    (evalRateGTerm c A n i).1.Valid ∧
    (evalRateGTerm c A n i).1.toRat =
      rateCoeffQ c.toRat n i / (i.factorial : ℚ) * (A i : ℚ) := by
  cases n with
  | zero =>
    cases i with
    | zero =>
      simp [evalRateGTerm, qOfNat_valid, qOfNat_toRat, rateCoeffQ]
    | succ k => omega
  | succ m =>
    cases i with
    | zero =>
      simp [evalRateGTerm, qOfNat_valid, qOfNat_toRat, rateCoeffQ]
    | succ k =>
      have hkm : k ≤ m := by omega
      have hc2_val := qMul_valid hc hc
      have hsub_val := qSub_valid hc2_val (qOfNat_valid 1)
      have hp1_val := qPow_valid hsub_val (k + 1)
      have hp2_val := qPow_valid hc2_val (m - k)
      have hp12_val := qMul_valid hp1_val hp2_val
      have hnum1_val := qMul_valid hp12_val (qOfNat_valid (evalFact m).1)
      have hnum2_val := qMul_valid hnum1_val (qOfNat_valid (A (k + 1)))
      have hden_pos : 0 < (evalFact k).1 * (evalFact (m - k)).1 * (evalFact (k + 1)).1 := by
        rw [evalFact_val, evalFact_val, evalFact_val]
        exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (m - k)))
          (Nat.factorial_pos (k + 1))
      have hden_num : (0 : ℤ) < (((evalFact k).1 * (evalFact (m - k)).1 * (evalFact (k + 1)).1 : ℕ) : ℤ) :=
        Int.natCast_pos.mpr hden_pos
      refine ⟨qDivPos_valid hnum2_val hden_num, ?_⟩
      unfold evalRateGTerm rateCoeffQ
      dsimp only
      rw [qDivPos_toRat (qOfNat_valid _) hden_num, qMul_toRat, qMul_toRat, qMul_toRat,
        qPow_toRat, qPow_toRat, qSub_toRat hc2_val (qOfNat_valid 1), qMul_toRat,
        qOfNat_toRat, qOfNat_toRat, qOfNat_toRat, qOfNat_toRat,
        evalFact_val, evalFact_val, evalFact_val, evalFact_val]
      have hchoose : (m.choose k : ℚ) * ((k.factorial : ℚ) * ((m - k).factorial : ℚ)) =
          (m.factorial : ℚ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial hkm
        have hq : ((m.choose k * k.factorial * (m - k).factorial : ℕ) : ℚ) = (m.factorial : ℚ) :=
          congrArg Nat.cast hnat
        push_cast at hq
        linarith
      have hfk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfmk : ((m - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
      have hfk1 : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
      have hch_eq : (m.choose k : ℚ) = (m.factorial : ℚ) / ((k.factorial : ℚ) * ((m - k).factorial : ℚ)) := by
        rw [eq_div_iff (mul_ne_zero hfk hfmk)]; exact hchoose
      rw [hch_eq]
      push_cast
      rw [← sq]
      field_simp

theorem evalRateGTerm_bits_and_cost {c : QPair} {B W : ℕ} (hc : c.bits ≤ B) (hB : 4 ≤ B)
    {A : ℕ → ℕ} {n i N : ℕ} (hn : n < N) (hi : i ≤ n) (hA : ∀ k < N, natBits (A k) ≤ W) :
    (evalRateGTerm c A n i).1.bits ≤ 20 * (N + 1) ^ 2 * (B + W + 4) ∧
    (evalRateGTerm c A n i).2 ≤ 5000 * (N + 1) ^ 4 * (B + W + 4) ^ 2 := by
  set M := B + W + 4
  set X := (N + 1) ^ 2 * M
  have hM : 8 ≤ M := by omega
  have hN12 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow 2 (N + 1) (by omega)
  have hMX : M ≤ X := Nat.le_mul_of_pos_left M hN12
  have hX : 8 ≤ X := hM.trans hMX
  have hNMX : (N + 1) * M ≤ X := by
    have : N + 1 ≤ (N + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self (N + 1)
    exact Nat.mul_le_mul_right M this
  have hN2X : N * (N + 2) ≤ 2 * X := by
    have h1 : N * (N + 2) ≤ (N + 1) ^ 2 := by
      have : N * (N + 2) + 1 = (N + 1) ^ 2 := by ring
      omega
    have h2 : (N + 1) ^ 2 ≤ X := Nat.le_mul_of_pos_right _ (by omega)
    omega
  cases n with
  | zero =>
    cases i with
    | zero =>
      simp only [evalRateGTerm, qOfNat_bits]
      have hA0 := hA 0 hn
      have hXeq : 20 * (N + 1) ^ 2 * (B + W + 4) = 20 * X := by dsimp [X, M]; ring
      rw [hXeq]
      have h1 : natBits (A 0) + 1 ≤ M := by omega
      exact ⟨h1.trans (hMX.trans (by omega)), Nat.zero_le _⟩
    | succ k => omega
  | succ m =>
    cases i with
    | zero =>
      simp only [evalRateGTerm, qOfNat_bits, natBits, Nat.log_zero_right]
      have hXeq : 20 * (N + 1) ^ 2 * (B + W + 4) = 20 * X := by dsimp [X, M]; ring
      rw [hXeq]
      exact ⟨by omega, Nat.zero_le _⟩
    | succ k =>
      unfold evalRateGTerm; dsimp only
      set c2 := (qMul c c).1
      set c2Sub1 := (qSub c2 (qOfNat 1)).1
      set p1 := (qPow c2Sub1 (k + 1)).1
      set p2 := (qPow c2 (m - k)).1
      set fm := (evalFact m).1
      set fk := (evalFact k).1
      set fmk := (evalFact (m - k)).1
      set fk1 := (evalFact (k + 1)).1
      set denNat := fk * fmk * fk1
      set p12 := (qMul p1 p2).1
      set num1 := (qMul p12 (qOfNat fm)).1
      set num2 := (qMul num1 (qOfNat (A (k + 1)))).1
      have hc_X : c.bits ≤ X := hc.trans (by omega)
      have h1_b : (qOfNat 1).bits ≤ 3 := by simp [qOfNat_bits, natBits]
      have hc2_b : c2.bits ≤ 2 * M := (qMul_bits c c).trans (by omega)
      have hsub_b : c2Sub1.bits ≤ 3 * M := (qSub_bits _ _).trans (by omega)
      have hp1_b : p1.bits ≤ 4 * X := by
        have hp := qPow_bits c2Sub1 (k + 1)
        have h1 : (k + 1) * c2Sub1.bits ≤ (N + 1) * (3 * M) := Nat.mul_le_mul (by omega) hsub_b
        have hmul : (N + 1) * (3 * M) = 3 * ((N + 1) * M) := by ring
        linarith
      have hp2_b : p2.bits ≤ 3 * X := by
        have hp := qPow_bits c2 (m - k)
        have h1 : (m - k) * c2.bits ≤ (N + 1) * (2 * M) := Nat.mul_le_mul (by omega) hc2_b
        have hmul : (N + 1) * (2 * M) = 2 * ((N + 1) * M) := by ring
        linarith
      have hfact_bits : ∀ r ≤ N, natBits (evalFact r).1 ≤ 2 * X := by
        intro r hr
        rw [evalFact_val]
        have h1 := natBits_factorial_le r
        have h2 : r * (r + 2) ≤ N * (N + 2) := Nat.mul_le_mul hr (by omega)
        have h3 : N * (N + 2) ≤ (N + 1) ^ 2 := by
          have : N * (N + 2) + 1 = (N + 1) ^ 2 := by ring
          omega
        have h4 : (N + 1) ^ 2 ≤ X := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hfm_b := hfact_bits m (by omega)
      have hfk_b := hfact_bits k (by omega)
      have hfmk_b := hfact_bits (m - k) (by omega)
      have hfk1_b := hfact_bits (k + 1) (by omega)
      have hden1_b : natBits (fk * fmk) ≤ 4 * X := (natBits_mul_le fk fmk).trans (by linarith)
      have hden_b : natBits denNat ≤ 6 * X := (natBits_mul_le (fk * fmk) fk1).trans (by linarith)
      have hAk_b : (qOfNat (A (k + 1))).bits ≤ X := by
        rw [qOfNat_bits]; have := hA (k + 1) (by omega); omega
      have hfm_qb : (qOfNat fm).bits ≤ 3 * X := by rw [qOfNat_bits]; linarith
      have hden_qb : (qOfNat denNat).bits ≤ 7 * X := by rw [qOfNat_bits]; linarith
      have hp12_b : p12.bits ≤ 7 * X := (qMul_bits p1 p2).trans (by omega)
      have hnum1_b : num1.bits ≤ 10 * X := (qMul_bits p12 (qOfNat fm)).trans (by omega)
      have hnum2_b : num2.bits ≤ 11 * X := (qMul_bits num1 (qOfNat (A (k + 1)))).trans (by omega)
      have hres_b : (qDivPos num2 (qOfNat denNat)).1.bits ≤ 20 * X :=
        (qDivPos_bits num2 (qOfNat denNat)).trans (by omega)
      constructor
      · simpa [X, M, mul_assoc] using hres_b
      · have hle20 : ∀ (k a : ℕ), k ≤ 4 → a ≤ 20 * X → k * a ^ 2 ≤ 4 * (20 * X) ^ 2 :=
          fun k a hk ha => Nat.mul_le_mul hk (Nat.pow_le_pow_left ha 2)
        have hc1 : (qMul c c).2 ≤ 4 * (20 * X) ^ 2 :=
          (qMul_cost_of_le hc_X hc_X).trans (hle20 2 _ (by omega) (by omega))
        have hc2_X : c2.bits ≤ 2 * X := hc2_b.trans (by omega)
        have hc2 : (qSub c2 (qOfNat 1)).2 ≤ 4 * (20 * X) ^ 2 :=
          (qSub_cost_of_le hc2_X h1_b).trans (hle20 4 _ (by omega) (by omega))
        have hc3 : (qPow c2Sub1 (k + 1)).2 ≤ 2 * (N + 1) * (7 * (N + 1) * M) ^ 2 := by
          have hp := qPow_cost_le c2Sub1 (k + 1)
          have harg : (k + 1 + 1) * c2Sub1.bits + 5 ≤ 7 * (N + 1) * M := by
            have h1 : (k + 1 + 1) * c2Sub1.bits ≤ (2 * (N + 1)) * (3 * M) :=
              Nat.mul_le_mul (by omega) hsub_b
            have h2 : (2 * (N + 1)) * (3 * M) = 6 * ((N + 1) * M) := by ring
            have h3 : 7 * (N + 1) * M = 7 * ((N + 1) * M) := by ring
            have h4 : 5 ≤ (N + 1) * M := by
              have : 8 ≤ (N + 1) * M := hM.trans (Nat.le_mul_of_pos_left M (by omega))
              omega
            omega
          exact hp.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left harg 2))
        have hc4 : (qPow c2 (m - k)).2 ≤ 2 * (N + 1) * (7 * (N + 1) * M) ^ 2 := by
          have hp := qPow_cost_le c2 (m - k)
          have harg : (m - k + 1) * c2.bits + 5 ≤ 7 * (N + 1) * M := by
            have h1 : (m - k + 1) * c2.bits ≤ (2 * (N + 1)) * (2 * M) :=
              Nat.mul_le_mul (by omega) hc2_b
            have h2 : (2 * (N + 1)) * (2 * M) = 4 * ((N + 1) * M) := by ring
            have h3 : 7 * (N + 1) * M = 7 * ((N + 1) * M) := by ring
            have h4 : 5 ≤ (N + 1) * M := by
              have : 8 ≤ (N + 1) * M := hM.trans (Nat.le_mul_of_pos_left M (by omega))
              omega
            omega
          exact hp.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left harg 2))
        have hpow7 : 2 * (N + 1) * (7 * (N + 1) * M) ^ 2 ≤ 98 * X ^ 2 := by
          have h1 : 2 * (N + 1) * (7 * (N + 1) * M) ^ 2 = 98 * ((N + 1) ^ 3 * M ^ 2) := by ring
          have h2 : (N + 1) ^ 3 ≤ (N + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
          have h3 : X ^ 2 = (N + 1) ^ 4 * M ^ 2 := by dsimp [X]; ring
          rw [h1, h3]
          exact Nat.mul_le_mul_left 98 (Nat.mul_le_mul_right _ h2)
        have hc3' := hc3.trans hpow7
        have hc4' := hc4.trans hpow7
        have hfact_c : ∀ r ≤ N, (evalFact r).2 ≤ X ^ 2 := by
          intro r hr
          have hf := evalFact_cost_le r
          have h1 : r * (r * (r + 2) + 2) * (r + 3) ≤
              (N + 1) * ((N + 1) * (3 * (N + 1)) + 2 * (N + 1)) * (4 * (N + 1)) := by
            have ha : r * (r + 2) ≤ (N + 1) * (3 * (N + 1)) := Nat.mul_le_mul (by omega) (by omega)
            have hb : 2 ≤ 2 * (N + 1) := by omega
            exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
          have h2 : (N + 1) * ((N + 1) * (3 * (N + 1)) + 2 * (N + 1)) * (4 * (N + 1)) ≤
              20 * (N + 1) ^ 4 := by
            have : (N + 1) * ((N + 1) * (3 * (N + 1)) + 2 * (N + 1)) * (4 * (N + 1)) =
                12 * (N + 1) ^ 4 + 8 * (N + 1) ^ 3 := by ring
            have h34 : (N + 1) ^ 3 ≤ (N + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have h3 : 20 * (N + 1) ^ 4 ≤ (N + 1) ^ 4 * M ^ 2 := by
            have hM2 : 20 ≤ M ^ 2 := by
              have : 8 ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hM 2
              omega
            rw [mul_comm 20]
            exact Nat.mul_le_mul_left _ hM2
          have hX2 : X ^ 2 = (N + 1) ^ 4 * M ^ 2 := by dsimp [X]; ring
          rw [hX2]
          exact hf.trans (h1.trans (h2.trans h3))
        have hc5 := hfact_c m (by omega)
        have hc6 := hfact_c k (by omega)
        have hc7 := hfact_c (m - k) (by omega)
        have hc8 := hfact_c (k + 1) (by omega)
        have hc9 : mulCost (natBits fk) (natBits fmk) ≤ (3 * X) ^ 2 := by
          unfold mulCost; rw [sq]; exact Nat.mul_le_mul (by linarith) (by linarith)
        have hc10 : mulCost (natBits (fk * fmk)) (natBits fk1) ≤ (5 * X) ^ 2 := by
          unfold mulCost; rw [sq]; exact Nat.mul_le_mul (by linarith) (by linarith)
        have hc11 : (qMul p1 p2).2 ≤ 2 * (8 * X) ^ 2 :=
          (qMul_cost_of_le hp1_b hp2_b).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))
        have hc12 : (qMul p12 (qOfNat fm)).2 ≤ 2 * (11 * X) ^ 2 :=
          (qMul_cost_of_le hp12_b hfm_qb).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))
        have hc13 : (qMul num1 (qOfNat (A (k + 1)))).2 ≤ 2 * (12 * X) ^ 2 :=
          (qMul_cost_of_le hnum1_b hAk_b).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))
        have hc14 : (qDivPos num2 (qOfNat denNat)).2 ≤ 2 * (19 * X) ^ 2 :=
          (qDivPos_cost_of_le hnum2_b hden_qb).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))
        have hsq20 : 4 * (20 * X) ^ 2 = 1600 * X ^ 2 := by ring
        have hsq3 : (3 * X) ^ 2 = 9 * X ^ 2 := by ring
        have hsq5 : (5 * X) ^ 2 = 25 * X ^ 2 := by ring
        have hsq8 : 2 * (8 * X) ^ 2 = 128 * X ^ 2 := by ring
        have hsq11 : 2 * (11 * X) ^ 2 = 242 * X ^ 2 := by ring
        have hsq12 : 2 * (12 * X) ^ 2 = 288 * X ^ 2 := by ring
        have hsq19 : 2 * (19 * X) ^ 2 = 722 * X ^ 2 := by ring
        rw [hsq20] at hc1 hc2; rw [hsq3] at hc9; rw [hsq5] at hc10
        rw [hsq8] at hc11; rw [hsq11] at hc12; rw [hsq12] at hc13; rw [hsq19] at hc14
        have hX2 : X ^ 2 = (N + 1) ^ 4 * M ^ 2 := by dsimp [X]; ring
        calc (qMul c c).2 + (qSub c2 (qOfNat 1)).2 + (qPow c2Sub1 (k + 1)).2 +
              (qPow c2 (m - k)).2 + (evalFact m).2 + (evalFact k).2 +
              (evalFact (m - k)).2 + (evalFact (k + 1)).2 +
              mulCost (natBits fk) (natBits fmk) + mulCost (natBits (fk * fmk)) (natBits fk1) +
              (qMul p1 p2).2 + (qMul p12 (qOfNat fm)).2 +
              (qMul num1 (qOfNat (A (k + 1)))).2 + (qDivPos num2 (qOfNat denNat)).2
            ≤ 5000 * X ^ 2 := by omega
          _ = 5000 * (N + 1) ^ 4 * M ^ 2 := by rw [hX2]; ring

/-- Exact unreduced evaluation of `rateGQ c A n` with bit cost. -/
@[expose] def evalRateGQ (c : QPair) (A : ℕ → ℕ) (n : ℕ) : QPair × ℕ :=
  qSum (fun i => evalRateGTerm c A n i) (n + 1)

theorem evalRateGQ_valid_and_toRat {c : QPair} (hc : c.Valid) (A : ℕ → ℕ) (n : ℕ) :
    (evalRateGQ c A n).1.Valid ∧
    (evalRateGQ c A n).1.toRat = rateGQ c.toRat (fun i => (A i : ℚ)) n := by
  have hval : ∀ i < n + 1, (evalRateGTerm c A n i).1.Valid :=
    fun i hi => (evalRateGTerm_valid_and_toRat hc A (by omega)).1
  refine ⟨qSum_valid hval, ?_⟩
  unfold evalRateGQ rateGQ
  rw [qSum_toRat hval]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  exact (evalRateGTerm_valid_and_toRat hc A (by omega)).2

theorem evalRateGQ_bits_and_cost {c : QPair} {B W : ℕ} (hc : c.bits ≤ B) (hB : 4 ≤ B)
    {A : ℕ → ℕ} {n N : ℕ} (hn : n < N) (hA : ∀ k < N, natBits (A k) ≤ W) :
    (evalRateGQ c A n).1.bits ≤ 25 * (N + 1) ^ 3 * (B + W + 4) ∧
    (evalRateGQ c A n).2 ≤ 8000 * (N + 1) ^ 7 * (B + W + 4) ^ 2 := by
  set M := B + W + 4
  set X := (N + 1) ^ 2 * M
  have hM : 8 ≤ M := by omega
  have hN12 : 1 ≤ (N + 1) ^ 2 := Nat.one_le_pow 2 (N + 1) (by omega)
  have hX : 8 ≤ X := hM.trans (Nat.le_mul_of_pos_left M hN12)
  have htb : ∀ i < n + 1, (evalRateGTerm c A n i).1.bits ≤ 20 * X := fun i hi => by
    have h := (evalRateGTerm_bits_and_cost hc hB hn (i := i) (by omega) hA).1
    rw [show 20 * X = 20 * (N + 1) ^ 2 * (B + W + 4) by dsimp [X, M]; ring]
    exact h
  have htc : ∀ i < n + 1, (evalRateGTerm c A n i).2 ≤ 5000 * X ^ 2 := fun i hi => by
    have h := (evalRateGTerm_bits_and_cost hc hB hn (i := i) (by omega) hA).2
    have hX2 : X ^ 2 = (N + 1) ^ 4 * M ^ 2 := by dsimp [X]; ring
    rw [hX2, ← mul_assoc]; exact h
  have hsb := qSum_bits htb
  have hsc := qSum_cost_le htb htc
  have harg : (n + 1 + 1) * (20 * X + 2) + 5 ≤ 25 * (N + 1) * X := by
    have h1 : (n + 1 + 1) * (20 * X + 2) ≤ (N + 1) * (20 * X + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (N + 1) * (20 * X + 2) + 5 ≤ (N + 1) * (20 * X + 2 + 5) := by
      have : 5 ≤ (N + 1) * 5 := Nat.le_mul_of_pos_left 5 (by omega)
      calc (N + 1) * (20 * X + 2) + 5
          ≤ (N + 1) * (20 * X + 2) + (N + 1) * 5 := by omega
        _ = (N + 1) * (20 * X + 2 + 5) := by ring
    have h3 : (N + 1) * (20 * X + 2 + 5) ≤ (N + 1) * (25 * X) :=
      Nat.mul_le_mul_left _ (by omega)
    calc (n + 1 + 1) * (20 * X + 2) + 5 ≤ (N + 1) * (25 * X) := (by omega : _ ≤ _).trans (h2.trans h3)
      _ = 25 * (N + 1) * X := by ring
  constructor
  · unfold evalRateGQ
    have h1 : (n + 1) * (20 * X + 2) + 3 ≤ (n + 1 + 1) * (20 * X + 2) + 5 := by
      have : (n + 1) * (20 * X + 2) ≤ (n + 1 + 1) * (20 * X + 2) := Nat.mul_le_mul_right _ (by omega)
      omega
    calc (qSum (fun i => evalRateGTerm c A n i) (n + 1)).1.bits
        ≤ 25 * (N + 1) * X := hsb.trans (h1.trans harg)
      _ = 25 * (N + 1) ^ 3 * M := by dsimp [X]; ring
  · unfold evalRateGQ
    have hsq : ((n + 1 + 1) * (20 * X + 2) + 5) ^ 2 ≤ (25 * (N + 1) * X) ^ 2 :=
      Nat.pow_le_pow_left harg 2
    have h1 : (qSum (fun i => evalRateGTerm c A n i) (n + 1)).2 ≤
        (N + 1) * (5000 * X ^ 2) + 4 * (N + 1) * (25 * (N + 1) * X) ^ 2 := by
      calc (qSum (fun i => evalRateGTerm c A n i) (n + 1)).2
          ≤ (n + 1) * (5000 * X ^ 2) + 4 * (n + 1) * (25 * (N + 1) * X) ^ 2 :=
            hsc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsq) _)
        _ ≤ (N + 1) * (5000 * X ^ 2) + 4 * (N + 1) * (25 * (N + 1) * X) ^ 2 :=
            Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
              (Nat.mul_le_mul_right _ (by omega))
    have h2 : (N + 1) * (5000 * X ^ 2) + 4 * (N + 1) * (25 * (N + 1) * X) ^ 2 =
        5000 * ((N + 1) ^ 5 * M ^ 2) + 2500 * ((N + 1) ^ 7 * M ^ 2) := by dsimp [X]; ring
    have hN57 : (N + 1) ^ 5 * M ^ 2 ≤ (N + 1) ^ 7 * M ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
    have h8000 : 8000 * (N + 1) ^ 7 * M ^ 2 = 8000 * ((N + 1) ^ 7 * M ^ 2) := by ring
    linarith

/-- Exact unreduced evaluation of `centerQ d N A` with bit cost. -/
@[expose] def evalCenterQ (d N : ℕ) (A : ℕ → ℕ) : QPair × ℕ :=
  let (c, c₁) := evalCQ d N
  let term := fun n =>
    let (g, t₁) := evalRateGQ c A n
    let (iq, t₂) := evalIntegralQ c N n
    let (p, t₃) := qMul g iq
    (p, t₁ + t₂ + t₃)
  let (res, c₂) := qSum term N
  (res, c₁ + c₂)

theorem evalCenterQ_valid_and_toRat {d N : ℕ} (hd : 3 ≤ d) (hN : 1 ≤ N) (A : ℕ → ℕ) :
    (evalCenterQ d N A).1.Valid ∧
    (evalCenterQ d N A).1.toRat = centerQ d N (fun i => (A i : ℚ)) := by
  have hc_val := evalCQ_valid hd hN
  have hc_rat := evalCQ_toRat hd hN
  set c := (evalCQ d N).1
  set term : ℕ → QPair × ℕ := fun n =>
    let (g, t₁) := evalRateGQ c A n
    let (iq, t₂) := evalIntegralQ c N n
    let (p, t₃) := qMul g iq
    (p, t₁ + t₂ + t₃)
  have hterm_val : ∀ n < N, (term n).1.Valid := fun n _ =>
    qMul_valid (evalRateGQ_valid_and_toRat hc_val A n).1 (evalIntegralQ_valid_and_toRat hc_val N n).1
  refine ⟨qSum_valid (f := term) hterm_val, ?_⟩
  unfold evalCenterQ centerQ approxQ
  dsimp only
  rw [qSum_toRat (f := term) hterm_val]
  refine Finset.sum_congr rfl fun n _ => ?_
  dsimp only [term]
  rw [qMul_toRat, (evalRateGQ_valid_and_toRat hc_val A n).2,
    (evalIntegralQ_valid_and_toRat hc_val N n).2, hc_rat]

theorem evalCenterQ_cost_le {d N W : ℕ} {A : ℕ → ℕ}
    (hA : ∀ k < N, natBits (A k) ≤ W) :
    (evalCenterQ d N A).2 ≤
      30000 * (N + 1) ^ 9 * (d + N + W + 8) ^ 2 := by
  set c := (evalCQ d N).1
  set B := d + N + 4
  have hc_b : c.bits ≤ B := evalCQ_bits
  have hB : 4 ≤ B := by omega
  set M := d + N + W + 8
  set X := (N + 1) ^ 3 * M
  have hM : 8 ≤ M := by omega
  have hN13 : 1 ≤ (N + 1) ^ 3 := Nat.one_le_pow 3 (N + 1) (by omega)
  have hX : 8 ≤ X := hM.trans (Nat.le_mul_of_pos_left M hN13)
  have hBM : B + W + 4 ≤ M := by omega
  have hBNM : B + N + 4 ≤ (N + 1) * M := by
    have : B + N + 4 ≤ M + (N + 1) := by omega
    have h1 : M + (N + 1) ≤ (N + 1) * M + (N + 1) := by
      have := Nat.le_mul_of_pos_left M (show 0 < N + 1 by omega); omega
    -- Actually B + N + 4 = d + 2*N + 8 ≤ (N + 1) * (d + N + W + 8) directly:
    have h2 : d + N + 8 ≤ M := by omega
    have h3 : N ≤ N * M := Nat.le_mul_of_pos_right N (by omega)
    have h4 : (N + 1) * M = N * M + M := by ring
    omega
  set term : ℕ → QPair × ℕ := fun n =>
    let (g, t₁) := evalRateGQ c A n
    let (iq, t₂) := evalIntegralQ c N n
    let (p, t₃) := qMul g iq
    (p, t₁ + t₂ + t₃)
  have htb : ∀ n < N, (term n).1.bits ≤ 34 * X := by
    intro n hn
    dsimp only [term]
    have hg := (evalRateGQ_bits_and_cost hc_b hB hn hA).1
    have hi := (evalIntegralQ_bits_and_cost hc_b hB N n (by omega)).1
    have hmul := qMul_bits (evalRateGQ c A n).1 (evalIntegralQ c N n).1
    have h1 : 9 * (N + 1) ^ 2 * (B + N + 4) ≤ 9 * X := by
      calc 9 * (N + 1) ^ 2 * (B + N + 4)
          ≤ 9 * (N + 1) ^ 2 * ((N + 1) * M) := Nat.mul_le_mul_left _ hBNM
        _ = 9 * X := by dsimp [X]; ring
    have h2 : 25 * (N + 1) ^ 3 * (B + W + 4) ≤ 25 * X := by
      rw [mul_assoc, show 25 * X = 25 * ((N + 1) ^ 3 * M) by rfl]
      exact Nat.mul_le_mul_left 25 (Nat.mul_le_mul_left _ hBM)
    omega
  have htc : ∀ n < N, (term n).2 ≤ 12000 * (N + 1) * X ^ 2 := by
    intro n hn
    dsimp only [term]
    obtain ⟨hgb, hgc⟩ := evalRateGQ_bits_and_cost hc_b hB hn hA
    obtain ⟨hib, hic⟩ := evalIntegralQ_bits_and_cost hc_b hB N n (by omega)
    have hX2 : X ^ 2 = (N + 1) ^ 6 * M ^ 2 := by dsimp [X]; ring
    have hgc' : (evalRateGQ c A n).2 ≤ 8000 * (N + 1) * X ^ 2 := by
      have h1 : (B + W + 4) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hBM 2
      have h2 : 8000 * (N + 1) ^ 7 * M ^ 2 = 8000 * (N + 1) * X ^ 2 := by rw [hX2]; ring
      rw [← h2]
      exact hgc.trans (Nat.mul_le_mul_left _ h1)
    have hic' : (evalIntegralQ c N n).2 ≤ 1000 * (N + 1) * X ^ 2 := by
      have h1 : (B + N + 4) ^ 2 ≤ ((N + 1) * M) ^ 2 := Nat.pow_le_pow_left hBNM 2
      calc (evalIntegralQ c N n).2
          ≤ 1000 * (N + 1) ^ 5 * ((N + 1) * M) ^ 2 := hic.trans (Nat.mul_le_mul_left _ h1)
        _ = 1000 * (N + 1) * X ^ 2 := by rw [hX2]; ring
    have hgb' : (evalRateGQ c A n).1.bits ≤ 25 * X := by
      have h2 : 25 * (N + 1) ^ 3 * (B + W + 4) ≤ 25 * X := by
        rw [mul_assoc, show 25 * X = 25 * ((N + 1) ^ 3 * M) by rfl]
        exact Nat.mul_le_mul_left 25 (Nat.mul_le_mul_left _ hBM)
      exact hgb.trans h2
    have hib' : (evalIntegralQ c N n).1.bits ≤ 9 * X := by
      have h1 : 9 * (N + 1) ^ 2 * (B + N + 4) ≤ 9 * X := by
        calc 9 * (N + 1) ^ 2 * (B + N + 4)
            ≤ 9 * (N + 1) ^ 2 * ((N + 1) * M) := Nat.mul_le_mul_left _ hBNM
          _ = 9 * X := by dsimp [X]; ring
      exact hib.trans h1
    have hmul : (qMul (evalRateGQ c A n).1 (evalIntegralQ c N n).1).2 ≤ 2 * (35 * X) ^ 2 :=
      (qMul_cost_of_le hgb' hib').trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) 2))
    have hsq : 2 * (35 * X) ^ 2 = 2450 * X ^ 2 := by ring
    rw [hsq] at hmul
    have hX2_le : X ^ 2 ≤ (N + 1) * X ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    have hmul' : 2450 * X ^ 2 ≤ 2450 * ((N + 1) * X ^ 2) := Nat.mul_le_mul_left 2450 hX2_le
    linarith
  have hsc := qSum_cost_le htb htc
  have hc1 : (evalCQ d N).2 ≤ 2 * X ^ 2 := by
    have h1 : d + N + 3 ≤ M := by omega
    have h2 : M ≤ X := Nat.le_mul_of_pos_left M hN13
    exact (evalCQ_cost_le d N).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (h1.trans h2) 2))
  have harg : (N + 1) * (34 * X + 2) + 5 ≤ 36 * (N + 1) * X := by
    have h1 : (N + 1) * (34 * X + 2) + 5 ≤ (N + 1) * (34 * X + 2 + 5) := by
      have : 5 ≤ (N + 1) * 5 := Nat.le_mul_of_pos_left 5 (by omega)
      calc (N + 1) * (34 * X + 2) + 5
          ≤ (N + 1) * (34 * X + 2) + (N + 1) * 5 := by omega
        _ = (N + 1) * (34 * X + 2 + 5) := by ring
    have h2 : (N + 1) * (34 * X + 2 + 5) ≤ (N + 1) * (36 * X) :=
      Nat.mul_le_mul_left _ (by omega)
    calc (N + 1) * (34 * X + 2) + 5 ≤ (N + 1) * (36 * X) := h1.trans h2
      _ = 36 * (N + 1) * X := by ring
  have hsq : ((N + 1) * (34 * X + 2) + 5) ^ 2 ≤ (36 * (N + 1) * X) ^ 2 :=
    Nat.pow_le_pow_left harg 2
  have hX2_le : X ^ 2 ≤ (N + 1) ^ 3 * X ^ 2 :=
    Nat.le_mul_of_pos_left _ (Nat.one_le_pow 3 (N + 1) (by omega))
  have hN23 : (N + 1) ^ 2 * X ^ 2 ≤ (N + 1) ^ 3 * X ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hX2_eq : (N + 1) ^ 3 * X ^ 2 = (N + 1) ^ 9 * M ^ 2 := by dsimp [X]; ring
  set T := (N + 1) ^ 3 * X ^ 2
  unfold evalCenterQ; dsimp only
  calc (evalCQ d N).2 + (qSum term N).2
      ≤ 2 * X ^ 2 + (N * (12000 * (N + 1) * X ^ 2) + 4 * N * (36 * (N + 1) * X) ^ 2) :=
        Nat.add_le_add hc1 (hsc.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsq) _))
    _ ≤ 2 * X ^ 2 + ((N + 1) * (12000 * (N + 1) * X ^ 2) +
          4 * (N + 1) * (36 * (N + 1) * X) ^ 2) := by
        exact Nat.add_le_add le_rfl (Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
          (Nat.mul_le_mul_right _ (by omega)))
    _ = 2 * X ^ 2 + 12000 * ((N + 1) ^ 2 * X ^ 2) + 5184 * T := by dsimp [T]; ring
    _ ≤ 2 * T + 12000 * T + 5184 * T := by
        have h1 := Nat.mul_le_mul_left 2 hX2_le
        have h2 := Nat.mul_le_mul_left 12000 hN23
        omega
    _ ≤ 30000 * T := by omega
    _ = 30000 * (N + 1) ^ 9 * M ^ 2 := by rw [hX2_eq]; ring

/-! ## Section 4: Final integration and Theorem 5 (accuracy + uniform bit complexity) -/

/-- Output of the deterministic general-graph RSA algorithm at precision `b`. -/
structure GeneralResult where
  order : ℕ
  center : QPair
  radius : QPair
  totalCost : ℕ

/-- Deterministic algorithm for Theorem 5:
    1. Search for `N = stopN d b hd` (`findStopN`).
    2. Compute factorial moments `A_0, ..., A_{N-1}` via history aggregation (`computeMoments`).
    3. Evaluate the rational center `centerQ d N A` and error radius `errorRadiusQ d N`
       using unreduced `QPair` arithmetic (`evalCenterQ`, `evalErrorRadiusQ`).
    Returns the rational interval `(center, radius)` and the exact accumulated bit cost. -/
@[expose] def generalAlgorithm {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (hd : 3 ≤ d) (b : ℕ) : GeneralResult :=
  let (N, c₁) := findStopN d b hd
  let (As, c₂) := computeMoments G N
  let A : ℕ → ℕ := fun i => As.getD i 0
  let (ctr, c₃) := evalCenterQ d N A
  let (rad, c₄) := evalErrorRadiusQ d N
  ⟨N, ctr, rad, c₁ + c₂ + c₃ + c₄⟩

private theorem centerQ_congr {d N : ℕ} {A₁ A₂ : ℕ → ℚ}
    (h : ∀ i < N, A₁ i = A₂ i) : centerQ d N A₁ = centerQ d N A₂ := by
  unfold centerQ approxQ
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  congr 1
  unfold rateGQ
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [h i (by omega)]

theorem generalAlgorithm_valid_and_values {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (hd : 3 ≤ d) (b : ℕ) :
    let res := generalAlgorithm G hd b
    res.order = stopN d b hd ∧
    res.center.Valid ∧
    res.center.toRat = centerQ d (stopN d b hd) (fun i => (historyCount G.adj {G.root} i : ℚ)) ∧
    res.radius.Valid ∧
    res.radius.toRat = errorRadiusQ d (stopN d b hd) := by
  unfold generalAlgorithm
  dsimp only
  have hN_eq : (findStopN d b hd).1 = stopN d b hd := findStopN_eq hd
  have hN_ge : 2 * (d - 2) ≤ stopN d b hd := stopN_ge hd b
  have hN_pos : 1 ≤ stopN d b hd := by omega
  rw [hN_eq]
  have hmom := (computeMoments_correct G (stopN d b hd)).2
  obtain ⟨hc_val, hc_rat⟩ :=
    evalCenterQ_valid_and_toRat hd hN_pos (fun i => (computeMoments G (stopN d b hd)).1.getD i 0)
  obtain ⟨hr_val, hr_rat⟩ := evalErrorRadiusQ_valid_and_toRat hd hN_ge
  refine ⟨rfl, hc_val, ?_, hr_val, hr_rat⟩
  rw [hc_rat]
  exact centerQ_congr fun i hi => by rw [hmom i hi]

/-- Accuracy of `generalAlgorithm` for the limiting root acceptance probability `L`
    via `GraphLaw.exists_graph_law` and `RationalApprox.stopN_accuracy`. -/
theorem generalAlgorithm_accuracy_limit {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (hd : 3 ≤ d) :
    ∃ L : ℝ,
      Filter.Tendsto (fun n => (rootProb G.adj G.root (region G.adj G.root n) : ℝ))
        Filter.atTop (nhds L) ∧
      ∀ b : ℕ,
        let res := generalAlgorithm G hd b
        |L - (res.center.toRat : ℝ)| ≤ (res.radius.toRat : ℝ) ∧
        2 * (res.radius.toRat : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ)) := by
  obtain ⟨L, w, hL, hall, hrho, _⟩ :=
    GraphLaw.exists_graph_law G.adj G.adj_deg (fun _ _ h => G.adj_symm h) (by omega) G.root
  refine ⟨L, hL, fun b => ?_⟩
  obtain ⟨_, _, hctr, _, hrad⟩ := generalAlgorithm_valid_and_values G hd b
  dsimp only at hctr hrad ⊢
  rw [hctr, hrad, ← hrho]
  exact stopN_accuracy hall hd b (fun i => (historyCount G.adj {G.root} i : ℚ))
    (fun i _ => by push_cast; rfl)

/-- Accuracy of `generalAlgorithm` for the infinite uniform-clock acceptance probability
    via `GraphLaw.graph_law_clock` and `RationalApprox.stopN_accuracy`. -/
theorem generalAlgorithm_accuracy_clock {V Ω : Type*} [DecidableEq V] [MeasurableSpace Ω]
    {d C degree : ℕ} (G : LocalGraphOracle V d C degree) (hd : 3 ≤ d)
    (T : V → Ω → ℝ) (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (law : ∀ l : List V, l.Nodup →
      μ {ω | l.Pairwise (fun a b => T a ω < T b ω)} =
        (↑(Nat.factorial l.length) : ENNReal)⁻¹)
    (hm : ∀ v, Measurable (T v)) (b : ℕ) :
    let res := generalAlgorithm G hd b
    |μ.real {ω | accepts G.adj T ω G.root} - (res.center.toRat : ℝ)| ≤ (res.radius.toRat : ℝ) ∧
    2 * (res.radius.toRat : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ)) := by
  obtain ⟨w, hall, hrho, _⟩ :=
    GraphLaw.graph_law_clock G.adj T μ law hm G.adj_deg (fun _ _ h => G.adj_symm h) (by omega) G.root
  obtain ⟨_, _, hctr, _, hrad⟩ := generalAlgorithm_valid_and_values G hd b
  dsimp only at hctr hrad ⊢
  rw [hctr, hrad, ← hrho]
  exact stopN_accuracy hall hd b (fun i => (historyCount G.adj {G.root} i : ℚ))
    (fun i _ => by push_cast; rfl)

/-! ### Uniform bit-complexity bound (Theorem 5) -/

private theorem one_lt_growth {d : ℕ} (hd : 3 ≤ d) : (1 : ℝ) < growth d := by
  unfold growth
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℝ) < ((d : ℝ) - 2) ^ (d - 2) := pow_pos (by linarith) (d - 2)
  rw [one_lt_div hpos]
  have h1 : ((d : ℝ) - 2) ^ (d - 2) ≤ ((d : ℝ) - 1) ^ (d - 2) :=
    pow_le_pow_left₀ (by linarith) (by linarith) (d - 2)
  have h2 : ((d : ℝ) - 1) ^ (d - 2) < ((d : ℝ) - 1) ^ (d - 1) := by
    have heq : d - 1 = (d - 2) + 1 := by omega
    rw [heq, pow_succ]
    have hp : (0 : ℝ) < ((d : ℝ) - 1) ^ (d - 2) := pow_pos (by linarith) (d - 2)
    nlinarith
  exact h1.trans_lt h2

private theorem one_lt_inv_q {d : ℕ} (hd : 3 ≤ d) : (1 : ℝ) < 1 / q d := by
  unfold q
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hq_pos : (0 : ℝ) < ((d : ℝ) - 2) / ((d : ℝ) - 1) := div_pos (by linarith) (by linarith)
  have hq_lt1 : ((d : ℝ) - 2) / ((d : ℝ) - 1) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  exact (one_lt_div hq_pos).mpr hq_lt1

private theorem layerOverhead_nat_bound (d C degree N : ℕ) :
    layerOverhead d C degree N ≤
      1000 * (C + 1) * (d + 1) ^ 3 * 2 ^ degree * (N + 1) ^ (degree + 5) := by
  set P := N + 1
  set C1 := C + 1
  set D1 := d + 1
  set Mr := C1 * 2 ^ degree * P ^ degree
  have hP : 1 ≤ P := by omega
  have hC1 : 1 ≤ C1 := by omega
  have hD1 : 1 ≤ D1 := by omega
  have hMr : 1 ≤ Mr :=
    Nat.mul_pos (Nat.mul_pos hC1 (Nat.pow_pos (by omega))) (Nat.pow_pos hP)
  have hM : C * (N + 2) ^ degree ≤ Mr := by
    have hpow : (N + 2) ^ degree ≤ (2 * P) ^ degree := Nat.pow_le_pow_left (by omega) degree
    rw [mul_pow] at hpow
    calc C * (N + 2) ^ degree ≤ C1 * (2 ^ degree * P ^ degree) := Nat.mul_le_mul (by omega) hpow
      _ = Mr := by dsimp [Mr]; ring
  have hwB : (N + 1) * (d * (N + 2) + 1) + 1 ≤ 4 * D1 * P ^ 2 := by
    have h1 : d * (N + 2) + 1 ≤ 3 * D1 * P := by
      have ha : d * (N + 2) ≤ D1 * (2 * P) := Nat.mul_le_mul (by omega) (by omega)
      have hb : 1 ≤ D1 * P := Nat.mul_pos hD1 hP
      have hc : D1 * (2 * P) = 2 * (D1 * P) := by ring
      have hd : 3 * D1 * P = 3 * (D1 * P) := by ring
      omega
    have h2 : P * (d * (N + 2) + 1) ≤ 3 * (D1 * P ^ 2) := by
      calc P * (d * (N + 2) + 1) ≤ P * (3 * D1 * P) := Nat.mul_le_mul_left P h1
        _ = 3 * (D1 * P ^ 2) := by ring
    have h3 : 1 ≤ D1 * P ^ 2 := Nat.mul_pos hD1 (Nat.pow_pos hP)
    have h4 : 4 * D1 * P ^ 2 = 4 * (D1 * P ^ 2) := by ring
    change P * (d * (N + 2) + 1) + 1 ≤ 4 * D1 * P ^ 2
    omega
  set M_nat := C * (N + 2) ^ degree
  set w_nat := (N + 1) * (d * (N + 2) + 1) + 1
  have h2M1 : 2 * M_nat + 1 ≤ 3 * Mr := by omega
  have h3M2 : 3 * M_nat + 2 ≤ 5 * Mr := by omega
  have hw1 : w_nat + 1 ≤ 5 * (D1 * P ^ 2) := by
    have h1 : 1 ≤ D1 * P ^ 2 := Nat.mul_pos hD1 (Nat.pow_pos hP)
    have h2 : 4 * D1 * P ^ 2 = 4 * (D1 * P ^ 2) := by ring
    omega
  have h2d3d : 2 * d + 3 * d * N + 2 ≤ 5 * (D1 * P) := by
    have h1 : d * N ≤ D1 * P := Nat.mul_le_mul (by omega) (by omega)
    have h2 : D1 ≤ D1 * P := Nat.le_mul_of_pos_right D1 hP
    have h4 : 3 * d * N = 3 * (d * N) := by ring
    have h5 : 2 * d + 2 = 2 * D1 := by dsimp [D1]; ring
    omega
  set T := Mr * D1 ^ 3 * P ^ 5
  have hD13 : D1 ≤ D1 ^ 3 := by
    calc D1 = D1 ^ 1 := (pow_one D1).symm
      _ ≤ D1 ^ 3 := Nat.pow_le_pow_right hD1 (by omega)
  have hD23 : D1 ^ 2 ≤ D1 ^ 3 := Nat.pow_le_pow_right hD1 (by omega)
  have hP15 : P ≤ P ^ 5 := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 5 := Nat.pow_le_pow_right hP (by omega)
  have hP25 : P ^ 2 ≤ P ^ 5 := Nat.pow_le_pow_right hP (by omega)
  have hP35 : P ^ 3 ≤ P ^ 5 := Nat.pow_le_pow_right hP (by omega)
  have hP45 : P ^ 4 ≤ P ^ 5 := Nat.pow_le_pow_right hP (by omega)
  have hT_eq : T = (C + 1) * (d + 1) ^ 3 * 2 ^ degree * (N + 1) ^ (degree + 5) := by
    dsimp [T, Mr, C1, D1, P]; rw [pow_add]; ring
  have h1 : w_nat + 1 ≤ 5 * T := by
    have hle : D1 * P ^ 2 ≤ T := by
      calc D1 * P ^ 2 ≤ D1 ^ 3 * P ^ 5 := Nat.mul_le_mul hD13 hP25
        _ ≤ Mr * (D1 ^ 3 * P ^ 5) := Nat.le_mul_of_pos_left _ hMr
        _ = T := by dsimp [T]; ring
    exact hw1.trans (Nat.mul_le_mul_left 5 hle)
  have h2 : P * (M_nat + d * ((N + 2) * (2 * M_nat + 1) + (d * P + 1) * (3 * M_nat + 2))) ≤ 50 * T := by
    have ha : (N + 2) * (2 * M_nat + 1) ≤ 6 * (Mr * P) := by
      calc (N + 2) * (2 * M_nat + 1) ≤ (2 * P) * (3 * Mr) := Nat.mul_le_mul (by omega) h2M1
        _ = 6 * (Mr * P) := by ring
    have hb : (d * P + 1) * (3 * M_nat + 2) ≤ 10 * (Mr * D1 * P) := by
      have hdp : d * P + 1 ≤ 2 * (D1 * P) := by
        have h1 : d * P ≤ D1 * P := Nat.mul_le_mul_right P (by omega)
        have h2 : 1 ≤ D1 * P := Nat.mul_pos hD1 hP
        omega
      calc (d * P + 1) * (3 * M_nat + 2) ≤ (2 * (D1 * P)) * (5 * Mr) := Nat.mul_le_mul hdp h3M2
        _ = 10 * (Mr * D1 * P) := by ring
    have hMrP : Mr * P ≤ Mr * D1 * P :=
      Nat.mul_le_mul_right P (Nat.le_mul_of_pos_right Mr hD1)
    have hc : d * ((N + 2) * (2 * M_nat + 1) + (d * P + 1) * (3 * M_nat + 2)) ≤
        16 * (Mr * D1 ^ 2 * P) := by
      have hsum : (N + 2) * (2 * M_nat + 1) + (d * P + 1) * (3 * M_nat + 2) ≤
          16 * (Mr * D1 * P) := by omega
      calc d * ((N + 2) * (2 * M_nat + 1) + (d * P + 1) * (3 * M_nat + 2))
          ≤ D1 * (16 * (Mr * D1 * P)) := Nat.mul_le_mul (by omega) hsum
        _ = 16 * (Mr * D1 ^ 2 * P) := by ring
    have hM_le : M_nat ≤ Mr * D1 ^ 2 * P := by
      have : Mr ≤ Mr * (D1 ^ 2 * P) := Nat.le_mul_of_pos_right Mr (Nat.mul_pos (Nat.pow_pos hD1) hP)
      have heq : Mr * (D1 ^ 2 * P) = Mr * D1 ^ 2 * P := by ring
      omega
    have he : P * (M_nat + d * ((N + 2) * (2 * M_nat + 1) + (d * P + 1) * (3 * M_nat + 2))) ≤
        17 * (Mr * D1 ^ 2 * P ^ 2) := by
      calc P * (M_nat + d * ((N + 2) * (2 * M_nat + 1) + (d * P + 1) * (3 * M_nat + 2)))
          ≤ P * (17 * (Mr * D1 ^ 2 * P)) := Nat.mul_le_mul_left P (by omega)
        _ = 17 * (Mr * D1 ^ 2 * P ^ 2) := by ring
    have hf : Mr * D1 ^ 2 * P ^ 2 ≤ T := by
      calc Mr * D1 ^ 2 * P ^ 2 = Mr * (D1 ^ 2 * P ^ 2) := by ring
        _ ≤ Mr * (D1 ^ 3 * P ^ 5) := Nat.mul_le_mul_left Mr (Nat.mul_le_mul hD23 hP25)
        _ = T := by dsimp [T]; ring
    exact he.trans ((Nat.mul_le_mul_left 17 hf).trans (by omega))
  have h3 : d * P * ((N + 2) * (3 * M_nat + 2) + (w_nat + 1)) ≤ 50 * T := by
    have ha : (N + 2) * (3 * M_nat + 2) ≤ 10 * (Mr * P) := by
      calc (N + 2) * (3 * M_nat + 2) ≤ (2 * P) * (5 * Mr) := Nat.mul_le_mul (by omega) h3M2
        _ = 10 * (Mr * P) := by ring
    have h10 : Mr * P ≤ Mr * D1 * P ^ 2 := by
      have : P ≤ D1 * P ^ 2 := by
        calc P ≤ P ^ 2 := by rw [sq]; exact Nat.le_mul_self P
          _ ≤ D1 * P ^ 2 := Nat.le_mul_of_pos_left _ hD1
      calc Mr * P ≤ Mr * (D1 * P ^ 2) := Nat.mul_le_mul_left Mr this
        _ = Mr * D1 * P ^ 2 := by ring
    have h5 : D1 * P ^ 2 ≤ Mr * D1 * P ^ 2 := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hMr
    have hb : (N + 2) * (3 * M_nat + 2) + (w_nat + 1) ≤ 15 * (Mr * D1 * P ^ 2) := by omega
    have hc : d * P * ((N + 2) * (3 * M_nat + 2) + (w_nat + 1)) ≤ 15 * (Mr * D1 ^ 2 * P ^ 3) := by
      calc d * P * ((N + 2) * (3 * M_nat + 2) + (w_nat + 1))
          ≤ (D1 * P) * (15 * (Mr * D1 * P ^ 2)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right P (by omega)) hb
        _ = 15 * (Mr * D1 ^ 2 * P ^ 3) := by ring
    have hd_le : Mr * D1 ^ 2 * P ^ 3 ≤ T := by
      calc Mr * D1 ^ 2 * P ^ 3 = Mr * (D1 ^ 2 * P ^ 3) := by ring
        _ ≤ Mr * (D1 ^ 3 * P ^ 5) := Nat.mul_le_mul_left Mr (Nat.mul_le_mul hD23 hP35)
        _ = T := by dsimp [T]; ring
    exact hc.trans ((Nat.mul_le_mul_left 15 hd_le).trans (by omega))
  have h4 : d * P * (2 * d + 3 * d * N + 2) * ((N + 3) * (2 * M_nat + 1) + (w_nat + 1)) ≤
      100 * T := by
    have ha : (N + 3) * (2 * M_nat + 1) ≤ 9 * (Mr * P) := by
      calc (N + 3) * (2 * M_nat + 1) ≤ (3 * P) * (3 * Mr) := Nat.mul_le_mul (by omega) h2M1
        _ = 9 * (Mr * P) := by ring
    have h9 : Mr * P ≤ Mr * D1 * P ^ 2 := by
      have : P ≤ D1 * P ^ 2 := by
        calc P ≤ P ^ 2 := by rw [sq]; exact Nat.le_mul_self P
          _ ≤ D1 * P ^ 2 := Nat.le_mul_of_pos_left _ hD1
      calc Mr * P ≤ Mr * (D1 * P ^ 2) := Nat.mul_le_mul_left Mr this
        _ = Mr * D1 * P ^ 2 := by ring
    have h5 : D1 * P ^ 2 ≤ Mr * D1 * P ^ 2 := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hMr
    have hb : (N + 3) * (2 * M_nat + 1) + (w_nat + 1) ≤ 14 * (Mr * D1 * P ^ 2) := by omega
    have hc : d * P * (2 * d + 3 * d * N + 2) ≤ 5 * (D1 ^ 2 * P ^ 2) := by
      calc d * P * (2 * d + 3 * d * N + 2)
          ≤ (D1 * P) * (5 * (D1 * P)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right P (by omega)) h2d3d
        _ = 5 * (D1 ^ 2 * P ^ 2) := by ring
    have hd_le : d * P * (2 * d + 3 * d * N + 2) * ((N + 3) * (2 * M_nat + 1) + (w_nat + 1)) ≤
        70 * (Mr * D1 ^ 3 * P ^ 4) := by
      calc d * P * (2 * d + 3 * d * N + 2) * ((N + 3) * (2 * M_nat + 1) + (w_nat + 1))
          ≤ (5 * (D1 ^ 2 * P ^ 2)) * (14 * (Mr * D1 * P ^ 2)) := Nat.mul_le_mul hc hb
        _ = 70 * (Mr * D1 ^ 3 * P ^ 4) := by ring
    have hf : Mr * D1 ^ 3 * P ^ 4 ≤ T := by
      dsimp [T]; exact Nat.mul_le_mul_left (Mr * D1 ^ 3) hP45
    exact hd_le.trans ((Nat.mul_le_mul_left 70 hf).trans (by omega))
  unfold layerOverhead
  dsimp only
  change (w_nat + 1) +
      (P * (M_nat + d * ((N + 2) * (2 * M_nat + 1) + (d * P + 1) * (3 * M_nat + 2))) +
        d * P * ((N + 2) * (3 * M_nat + 2) + (w_nat + 1))) +
      d * P * (2 * d + 3 * d * N + 2) * ((N + 3) * (2 * M_nat + 1) + (w_nat + 1)) ≤ _
  have htot : (w_nat + 1) +
      (P * (M_nat + d * ((N + 2) * (2 * M_nat + 1) + (d * P + 1) * (3 * M_nat + 2))) +
        d * P * ((N + 2) * (3 * M_nat + 2) + (w_nat + 1))) +
      d * P * (2 * d + 3 * d * N + 2) * ((N + 3) * (2 * M_nat + 1) + (w_nat + 1)) ≤ 1000 * T := by
    omega
  calc _ ≤ 1000 * T := htot
    _ = 1000 * (C + 1) * (d + 1) ^ 3 * 2 ^ degree * (N + 1) ^ (degree + 5) := by
        rw [hT_eq]; ring

private theorem layerOverhead_poly_bound (d C degree N : ℕ) :
    (layerOverhead d C degree N : ℝ) ≤
      ((1000 * (C + 1) * (d + 1) ^ 3 * 2 ^ degree : ℕ) : ℝ) * ((N : ℝ) + 1) ^ (degree + 5) := by
  have h := layerOverhead_nat_bound d C degree N
  have hcast : (layerOverhead d C degree N : ℝ) ≤
      ((1000 * (C + 1) * (d + 1) ^ 3 * 2 ^ degree * (N + 1) ^ (degree + 5) : ℕ) : ℝ) := by
    exact_mod_cast h
  simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using hcast

private theorem evalCenterQ_cost_real_bound {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (hd : 3 ≤ d) (N b : ℕ) :
    let S : ℝ := ((N : ℝ) + 1) + ((b : ℝ) + 1)
    ((evalCenterQ d N (fun i => (computeMoments G N).1.getD i 0)).2 : ℝ) ≤
      1100000 * ((d : ℝ) + 10) ^ 2 * S ^ (degree + 14) := by
  intro S
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hS_ge1 : 1 ≤ S := by dsimp [S]; linarith
  have hN1_le_S : (N : ℝ) + 1 ≤ S := by dsimp [S]; linarith
  set W := (N + 1) * (d * (N + 2) + 1) + 1
  have hA_bits : ∀ k < N, natBits ((computeMoments G N).1.getD k 0) ≤ W := by
    intro k hk
    rw [(computeMoments_correct G N).2 k hk]
    have h1 : historyCount G.adj {G.root} k ≤ (d * (N + 2)) ^ (N + 1) := by
      calc historyCount G.adj {G.root} k
          ≤ (d * (k + 1)) ^ k := historyCount_nat_bound G (by omega) k
        _ ≤ (d * (N + 2)) ^ k := Nat.pow_le_pow_left (Nat.mul_le_mul_left d (by omega)) k
        _ ≤ (d * (N + 2)) ^ (N + 1) := Nat.pow_le_pow_right (by nlinarith) (by omega)
    calc natBits (historyCount G.adj {G.root} k)
        ≤ natBits ((d * (N + 2)) ^ (N + 1)) := natBits_mono h1
      _ ≤ (N + 1) * natBits (d * (N + 2)) + 1 := natBits_pow_le _ _
      _ ≤ W := Nat.add_le_add_right (Nat.mul_le_mul_left _ (natBits_le_self_add_one _)) 1
  have hc3 := evalCenterQ_cost_le (d := d) hA_bits
  have hcast : ((evalCenterQ d N (fun i => (computeMoments G N).1.getD i 0)).2 : ℝ) ≤
      30000 * ((N : ℝ) + 1) ^ 9 * ((d : ℝ) + (N : ℝ) + (W : ℝ) + 8) ^ 2 := by
    exact_mod_cast hc3
  have hW_real : (W : ℝ) ≤ 4 * ((d : ℝ) + 1) * S ^ 2 := by
    have hnat : W ≤ 4 * (d + 1) * (N + 1) ^ 2 := by
      dsimp [W]
      have h1 : d * (N + 2) + 1 ≤ 3 * (d + 1) * (N + 1) := by
        have ha : d * (N + 2) ≤ (d + 1) * (2 * (N + 1)) := Nat.mul_le_mul (by omega) (by omega)
        have hb : 1 ≤ (d + 1) * (N + 1) := Nat.mul_pos (by omega) (by omega)
        have hc : (d + 1) * (2 * (N + 1)) = 2 * ((d + 1) * (N + 1)) := by ring
        have hd' : 3 * (d + 1) * (N + 1) = 3 * ((d + 1) * (N + 1)) := by ring
        omega
      have h2 : (N + 1) * (d * (N + 2) + 1) ≤ 3 * ((d + 1) * (N + 1) ^ 2) := by
        calc (N + 1) * (d * (N + 2) + 1) ≤ (N + 1) * (3 * (d + 1) * (N + 1)) :=
              Nat.mul_le_mul_left _ h1
          _ = 3 * ((d + 1) * (N + 1) ^ 2) := by ring
      have h3 : 1 ≤ (d + 1) * (N + 1) ^ 2 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have h4 : 4 * (d + 1) * (N + 1) ^ 2 = 4 * ((d + 1) * (N + 1) ^ 2) := by ring
      omega
    have hW1 : (W : ℝ) ≤ 4 * ((d : ℝ) + 1) * ((N : ℝ) + 1) ^ 2 := by exact_mod_cast hnat
    have hN2S : ((N : ℝ) + 1) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by positivity) hN1_le_S 2
    exact hW1.trans (mul_le_mul_of_nonneg_left hN2S (by positivity))
  have hS12 : S ≤ S ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_left (by linarith) hS_ge1
  have h1S2 : 1 ≤ S ^ 2 := one_le_pow₀ hS_ge1
  have harg : (d : ℝ) + (N : ℝ) + (W : ℝ) + 8 ≤ 6 * ((d : ℝ) + 10) * S ^ 2 := by
    have h1 : (d : ℝ) + 8 ≤ ((d : ℝ) + 10) * S ^ 2 := by
      calc (d : ℝ) + 8 ≤ ((d : ℝ) + 10) * 1 := by linarith
        _ ≤ ((d : ℝ) + 10) * S ^ 2 := mul_le_mul_of_nonneg_left h1S2 (by linarith)
    have h2 : (N : ℝ) ≤ ((d : ℝ) + 10) * S ^ 2 := by
      calc (N : ℝ) ≤ 1 * S := by linarith
        _ ≤ ((d : ℝ) + 10) * S ^ 2 := mul_le_mul (by linarith) hS12 (by linarith) (by linarith)
    have h3 : 4 * ((d : ℝ) + 1) * S ^ 2 ≤ 4 * ((d : ℝ) + 10) * S ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hsq : ((d : ℝ) + (N : ℝ) + (W : ℝ) + 8) ^ 2 ≤ 36 * ((d : ℝ) + 10) ^ 2 * S ^ 4 := by
    calc ((d : ℝ) + (N : ℝ) + (W : ℝ) + 8) ^ 2
        ≤ (6 * ((d : ℝ) + 10) * S ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) harg 2
      _ = 36 * ((d : ℝ) + 10) ^ 2 * S ^ 4 := by ring
  have hN9 : ((N : ℝ) + 1) ^ 9 ≤ S ^ 9 := pow_le_pow_left₀ (by positivity) hN1_le_S 9
  have hS13 : S ^ 13 ≤ S ^ (degree + 14) := pow_le_pow_right₀ hS_ge1 (by omega)
  calc ((evalCenterQ d N (fun i => (computeMoments G N).1.getD i 0)).2 : ℝ)
      ≤ 30000 * ((N : ℝ) + 1) ^ 9 * ((d : ℝ) + (N : ℝ) + (W : ℝ) + 8) ^ 2 := hcast
    _ ≤ 30000 * (S ^ 9 * (36 * ((d : ℝ) + 10) ^ 2 * S ^ 4)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hN9 hsq (by positivity) (by positivity)) (by norm_num)
    _ = 1080000 * ((d : ℝ) + 10) ^ 2 * S ^ 13 := by ring
    _ ≤ 1100000 * ((d : ℝ) + 10) ^ 2 * S ^ (degree + 14) := by
        have h1 := mul_le_mul_of_nonneg_left hS13 (by positivity : (0 : ℝ) ≤ 1080000 * ((d : ℝ) + 10) ^ 2)
        have h2 : 0 ≤ ((d : ℝ) + 10) ^ 2 * S ^ (degree + 14) := by positivity
        linarith

private theorem findStopN_cost_real_bound {d degree : ℕ} (hd : 3 ≤ d) (b : ℕ) :
    let N := stopN d b hd
    let S : ℝ := ((N : ℝ) + 1) + ((b : ℝ) + 1)
    ((findStopN d b hd).2 : ℝ) ≤ 250000 * ((d : ℝ) + 10) ^ 2 * S ^ (degree + 14) := by
  intro N S
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hS_ge1 : 1 ≤ S := by dsimp [S]; linarith
  have hN1_le_S : (N : ℝ) + 1 ≤ S := by dsimp [S]; linarith
  have hb1_le_S : (b : ℝ) + 1 ≤ S := by dsimp [S]; linarith
  have hd10_ge1 : (1 : ℝ) ≤ ((d : ℝ) + 10) ^ 2 := by nlinarith
  have hc1 := findStopN_cost_le (b := b) hd
  have hcast : ((findStopN d b hd).2 : ℝ) ≤
      ((N : ℝ) + 1) * (25000 * ((N : ℝ) + 2) ^ 3 * ((d : ℝ) + (N : ℝ) + 4) ^ 2 +
        200 * ((b : ℝ) + 1) ^ 3) := by
    exact_mod_cast hc1
  have hN2 : (N : ℝ) + 2 ≤ 2 * S := by linarith
  have hdN4 : (d : ℝ) + (N : ℝ) + 4 ≤ ((d : ℝ) + 10) * S := by
    have h4 : ((d : ℝ) + 10) * ((N : ℝ) + 1) ≤ ((d : ℝ) + 10) * S :=
      mul_le_mul_of_nonneg_left hN1_le_S (by linarith)
    nlinarith
  have h1 : ((N : ℝ) + 2) ^ 3 ≤ 8 * S ^ 3 := by
    calc ((N : ℝ) + 2) ^ 3 ≤ (2 * S) ^ 3 := pow_le_pow_left₀ (by positivity) hN2 3
      _ = 8 * S ^ 3 := by ring
  have h2 : ((d : ℝ) + (N : ℝ) + 4) ^ 2 ≤ ((d : ℝ) + 10) ^ 2 * S ^ 2 := by
    calc ((d : ℝ) + (N : ℝ) + 4) ^ 2 ≤ (((d : ℝ) + 10) * S) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdN4 2
      _ = ((d : ℝ) + 10) ^ 2 * S ^ 2 := by ring
  have h3 : ((b : ℝ) + 1) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by positivity) hb1_le_S 3
  have hS6 : S ^ 6 ≤ S ^ (degree + 14) := pow_le_pow_right₀ hS_ge1 (by omega)
  have hterm1 : 25000 * ((N : ℝ) + 2) ^ 3 * ((d : ℝ) + (N : ℝ) + 4) ^ 2 ≤
      200000 * ((d : ℝ) + 10) ^ 2 * S ^ 5 := by
    have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
    calc 25000 * ((N : ℝ) + 2) ^ 3 * ((d : ℝ) + (N : ℝ) + 4) ^ 2
        = 25000 * (((N : ℝ) + 2) ^ 3 * ((d : ℝ) + (N : ℝ) + 4) ^ 2) := by ring
      _ ≤ 25000 * ((8 * S ^ 3) * (((d : ℝ) + 10) ^ 2 * S ^ 2)) :=
          mul_le_mul_of_nonneg_left hm (by norm_num)
      _ = 200000 * ((d : ℝ) + 10) ^ 2 * S ^ 5 := by ring
  have hterm2 : 200 * ((b : ℝ) + 1) ^ 3 ≤ 200 * ((d : ℝ) + 10) ^ 2 * S ^ 5 := by
    have hS35 : S ^ 3 ≤ S ^ 5 := pow_le_pow_right₀ hS_ge1 (by omega)
    calc 200 * ((b : ℝ) + 1) ^ 3 ≤ 200 * (1 * S ^ 3) := by linarith
      _ ≤ 200 * (((d : ℝ) + 10) ^ 2 * S ^ 5) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hd10_ge1 hS35 (by positivity) (by positivity)) (by norm_num)
      _ = 200 * ((d : ℝ) + 10) ^ 2 * S ^ 5 := by ring
  have hprod : ((N : ℝ) + 1) * (25000 * ((N : ℝ) + 2) ^ 3 * ((d : ℝ) + (N : ℝ) + 4) ^ 2 +
      200 * ((b : ℝ) + 1) ^ 3) ≤ 200200 * ((d : ℝ) + 10) ^ 2 * S ^ 6 := by
    have hsum : 25000 * ((N : ℝ) + 2) ^ 3 * ((d : ℝ) + (N : ℝ) + 4) ^ 2 +
        200 * ((b : ℝ) + 1) ^ 3 ≤ 200200 * ((d : ℝ) + 10) ^ 2 * S ^ 5 := by linarith
    calc ((N : ℝ) + 1) * (25000 * ((N : ℝ) + 2) ^ 3 * ((d : ℝ) + (N : ℝ) + 4) ^ 2 +
          200 * ((b : ℝ) + 1) ^ 3)
        ≤ S * (200200 * ((d : ℝ) + 10) ^ 2 * S ^ 5) :=
          mul_le_mul hN1_le_S hsum (by positivity) (by positivity)
      _ = 200200 * ((d : ℝ) + 10) ^ 2 * S ^ 6 := by ring
  have hfinal : 200200 * ((d : ℝ) + 10) ^ 2 * S ^ 6 ≤
      200200 * ((d : ℝ) + 10) ^ 2 * S ^ (degree + 14) := by
    have := mul_le_mul_of_nonneg_left hS6 (by positivity : (0 : ℝ) ≤ 200200 * ((d : ℝ) + 10) ^ 2)
    linarith
  have hnn : 0 ≤ ((d : ℝ) + 10) ^ 2 * S ^ (degree + 14) := by positivity
  linarith

private theorem computeMoments_cost_real_bound {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (hd : 3 ≤ d) (N b : ℕ) :
    let K_oh : ℝ := ((1000 * (C + 1) * (d + 1) ^ 3 * 2 ^ degree : ℕ) : ℝ)
    let S : ℝ := ((N : ℝ) + 1) + ((b : ℝ) + 1)
    ((computeMoments G N).2 : ℝ) ≤ growth d ^ N * ((2 : ℝ) ^ d * K_oh) * S ^ (degree + 14) := by
  intro K_oh S
  have hα_gt1 : (1 : ℝ) < growth d := one_lt_growth hd
  have hα_pos : (0 : ℝ) < growth d := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hS_ge1 : 1 ≤ S := by dsimp [S]; linarith
  have hN1_le_S : (N : ℝ) + 1 ≤ S := by dsimp [S]; linarith
  have hN_le_S : (N : ℝ) ≤ S := by linarith
  have hc2 := computeMoments_cost_le G hd N
  have hcast : ((computeMoments G N).2 : ℝ) ≤
      (∑ j ∈ range N, ((layer G.adj G.root j).card : ℝ)) * (layerOverhead d C degree N : ℝ) := by
    exact_mod_cast hc2
  have hsum_card : (∑ j ∈ range N, ((layer G.adj G.root j).card : ℝ)) ≤
      (N : ℝ) * ((2 : ℝ) ^ d * growth d ^ N) := by
    calc (∑ j ∈ range N, ((layer G.adj G.root j).card : ℝ))
        ≤ ∑ _j ∈ range N, ((2 : ℝ) ^ d * growth d ^ N) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_range] at hj
          have hlb := G.layer_card_bound hd j
          have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
          have hfrac : ((d : ℝ) - 1) / ((d : ℝ) - 2) ≤ 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          have hfrac_p : (((d : ℝ) - 1) / ((d : ℝ) - 2)) ^ d ≤ (2 : ℝ) ^ d :=
            pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hfrac d
          have hαj : growth d ^ j ≤ growth d ^ N :=
            pow_le_pow_right₀ (le_of_lt hα_gt1) (le_of_lt hj)
          exact hlb.trans (mul_le_mul hfrac_p hαj (by positivity) (by positivity))
      _ = (N : ℝ) * ((2 : ℝ) ^ d * growth d ^ N) := by simp
  have hoh := layerOverhead_poly_bound d C degree N
  have hP_le_S : ((N : ℝ) + 1) ^ (degree + 5) ≤ S ^ (degree + 5) :=
    pow_le_pow_left₀ (by linarith) hN1_le_S (degree + 5)
  have hS_pow : S * S ^ (degree + 5) ≤ S ^ (degree + 14) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hS_ge1 (by omega)
  have hK_oh_nn : 0 ≤ K_oh := Nat.cast_nonneg _
  have hcoeff_nn : 0 ≤ growth d ^ N * ((2 : ℝ) ^ d * K_oh) :=
    mul_nonneg (pow_nonneg (le_of_lt hα_pos) N) (mul_nonneg (pow_nonneg (by norm_num) d) hK_oh_nn)
  have hP0 : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ (degree + 5) := pow_nonneg (by linarith) _
  have hS0 : (0 : ℝ) ≤ S := by linarith
  calc ((computeMoments G N).2 : ℝ)
      ≤ ((N : ℝ) * ((2 : ℝ) ^ d * growth d ^ N)) * (K_oh * ((N : ℝ) + 1) ^ (degree + 5)) :=
        hcast.trans (mul_le_mul hsum_card hoh (Nat.cast_nonneg _)
          (mul_nonneg hN0 (mul_nonneg (pow_nonneg (by norm_num) d) (pow_nonneg (le_of_lt hα_pos) N))))
    _ = growth d ^ N * ((2 : ℝ) ^ d * K_oh) * ((N : ℝ) * ((N : ℝ) + 1) ^ (degree + 5)) := by ring
    _ ≤ growth d ^ N * ((2 : ℝ) ^ d * K_oh) * (S * S ^ (degree + 5)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hN_le_S hP_le_S hP0 hS0) hcoeff_nn
    _ ≤ growth d ^ N * ((2 : ℝ) ^ d * K_oh) * S ^ (degree + 14) :=
        mul_le_mul_of_nonneg_left hS_pow hcoeff_nn

private theorem evalErrorRadiusQ_cost_real_bound (d degree N b : ℕ) :
    let S : ℝ := ((N : ℝ) + 1) + ((b : ℝ) + 1)
    ((evalErrorRadiusQ d N).2 : ℝ) ≤ 200000 * ((d : ℝ) + 10) ^ 2 * S ^ (degree + 14) := by
  intro S
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hS_ge1 : 1 ≤ S := by dsimp [S]; linarith
  have hN1_le_S : (N : ℝ) + 1 ≤ S := by dsimp [S]; linarith
  have hc4 := (evalErrorRadiusQ_bits_and_cost d N).2
  have hcast : ((evalErrorRadiusQ d N).2 : ℝ) ≤
      20000 * ((N : ℝ) + 2) ^ 3 * ((d : ℝ) + (N : ℝ) + 4) ^ 2 := by
    exact_mod_cast hc4
  have hN2 : ((N : ℝ) + 2) ^ 3 ≤ 8 * S ^ 3 := by
    calc ((N : ℝ) + 2) ^ 3 ≤ (2 * S) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = 8 * S ^ 3 := by ring
  have hdN4_lin : (d : ℝ) + (N : ℝ) + 4 ≤ ((d : ℝ) + 10) * S := by
    have h4 : ((d : ℝ) + 10) * ((N : ℝ) + 1) ≤ ((d : ℝ) + 10) * S :=
      mul_le_mul_of_nonneg_left hN1_le_S (by linarith)
    nlinarith
  have hdN4 : ((d : ℝ) + (N : ℝ) + 4) ^ 2 ≤ ((d : ℝ) + 10) ^ 2 * S ^ 2 := by
    calc ((d : ℝ) + (N : ℝ) + 4) ^ 2 ≤ (((d : ℝ) + 10) * S) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdN4_lin 2
      _ = ((d : ℝ) + 10) ^ 2 * S ^ 2 := by ring
  have hS5 : S ^ 5 ≤ S ^ (degree + 14) := pow_le_pow_right₀ hS_ge1 (by omega)
  calc ((evalErrorRadiusQ d N).2 : ℝ)
      ≤ 20000 * ((N : ℝ) + 2) ^ 3 * ((d : ℝ) + (N : ℝ) + 4) ^ 2 := hcast
    _ ≤ 20000 * (8 * S ^ 3 * (((d : ℝ) + 10) ^ 2 * S ^ 2)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hN2 hdN4 (by positivity) (by positivity)) (by norm_num)
    _ = 160000 * ((d : ℝ) + 10) ^ 2 * S ^ 5 := by ring
    _ ≤ 200000 * ((d : ℝ) + 10) ^ 2 * S ^ (degree + 14) := by
        have := mul_le_mul_of_nonneg_left hS5 (by positivity : (0 : ℝ) ≤ 160000 * ((d : ℝ) + 10) ^ 2)
        have : 0 ≤ ((d : ℝ) + 10) ^ 2 * S ^ (degree + 14) := by positivity
        linarith

private theorem generalAlgorithm_totalCost_le_N {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (G : LocalGraphOracle V d C degree) (hd : 3 ≤ d) (b : ℕ) :
    let N := stopN d b hd
    let K_oh : ℝ := ((1000 * (C + 1) * (d + 1) ^ 3 * 2 ^ degree : ℕ) : ℝ)
    let K_alg : ℝ := (2 : ℝ) ^ d * K_oh + 250000 * ((d : ℝ) + 10) ^ 2 + 1500000 * ((d : ℝ) + 10) ^ 2
    let S : ℝ := ((N : ℝ) + 1) + ((b : ℝ) + 1)
    ((generalAlgorithm G hd b).totalCost : ℝ) ≤ growth d ^ N * K_alg * S ^ (degree + 14) := by
  intro N K_oh K_alg S
  have hα_gt1 : (1 : ℝ) < growth d := one_lt_growth hd
  have hαN_ge1 : (1 : ℝ) ≤ growth d ^ N := one_le_pow₀ (le_of_lt hα_gt1)
  have hN_eq : (findStopN d b hd).1 = N := findStopN_eq hd
  have hc1 := findStopN_cost_real_bound (degree := degree) hd b
  have hc2 := computeMoments_cost_real_bound G hd N b
  have hc3 := evalCenterQ_cost_real_bound G hd N b
  have hc4 := evalErrorRadiusQ_cost_real_bound d degree N b
  have hS_nn : 0 ≤ S := add_nonneg (add_nonneg (Nat.cast_nonneg N) zero_le_one)
    (add_nonneg (Nat.cast_nonneg b) zero_le_one)
  have hd10_nn : (0 : ℝ) ≤ ((d : ℝ) + 10) ^ 2 := sq_nonneg _
  have hpoly_nn : (0 : ℝ) ≤ ((d : ℝ) + 10) ^ 2 * S ^ (degree + 14) :=
    mul_nonneg hd10_nn (pow_nonneg hS_nn _)
  have hmul_α : (250000 * ((d : ℝ) + 10) ^ 2 + 1500000 * ((d : ℝ) + 10) ^ 2) * S ^ (degree + 14) ≤
      growth d ^ N * (250000 * ((d : ℝ) + 10) ^ 2 + 1500000 * ((d : ℝ) + 10) ^ 2) * S ^ (degree + 14) := by
    have h1 := le_mul_of_one_le_left
      (show (0 : ℝ) ≤ (250000 * ((d : ℝ) + 10) ^ 2 + 1500000 * ((d : ℝ) + 10) ^ 2) * S ^ (degree + 14) by
        nlinarith) hαN_ge1
    linarith
  unfold generalAlgorithm
  dsimp only
  rw [hN_eq]
  push_cast
  dsimp only [K_alg]
  linarith

/-- Theorem 5 (uniform deterministic bit complexity):
    For fixed `d ≥ 3` and family-uniform local-access parameters `(C, degree)`,
    there exist constants `K > 0` and `degPoly : ℕ` depending ONLY on `d, C, degree`
    (independent of the graph `G` in the family and of `b`) such that for every graph `G`
    with `LocalGraphOracle V d C degree` and every precision `b ≥ 1`, with `ε = 2^(-b)`
    and `L = log(1/ε)`, the exact bit cost of `generalAlgorithm G hd b` satisfies
    `totalCost ≤ (1/ε)^(log α / log R) * K * (L + 1)^degPoly`. -/
theorem theorem5_bit_complexity {d C degree : ℕ} (hd : 3 ≤ d) :
    ∃ (K : ℝ) (degPoly : ℕ), 0 < K ∧
      ∀ (V : Type*) [DecidableEq V] (G : LocalGraphOracle V d C degree)
        (b : ℕ), 1 ≤ b →
          let eps : ℝ := (2 : ℝ) ^ (-(b : ℤ))
          let L : ℝ := Real.log (1 / eps)
          ((generalAlgorithm G hd b).totalCost : ℝ) ≤
            (1 / eps) ^ (Real.log (growth d) / Real.log (1 / q d)) *
              K * (L + 1) ^ degPoly := by
  obtain ⟨C₀, hstop_asymp⟩ := RationalApprox.stopN_le_asymp hd
  have hα_gt1 : (1 : ℝ) < growth d := one_lt_growth hd
  have hα_pos : (0 : ℝ) < growth d := by linarith
  have hlogα_pos : (0 : ℝ) < Real.log (growth d) := Real.log_pos hα_gt1
  have hR_gt1 : (1 : ℝ) < 1 / q d := one_lt_inv_q hd
  have hlogR_pos : (0 : ℝ) < Real.log (1 / q d) := Real.log_pos hR_gt1
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let p : ℝ := Real.log (growth d) / Real.log (1 / q d)
  have hp_pos : 0 < p := div_pos hlogα_pos hlogR_pos
  let m : ℕ := Nat.ceil (2 * p)
  let K_oh : ℝ := ((1000 * (C + 1) * (d + 1) ^ 3 * 2 ^ degree : ℕ) : ℝ)
  let K_alg : ℝ := (2 : ℝ) ^ d * K_oh + 250000 * ((d : ℝ) + 10) ^ 2 + 1500000 * ((d : ℝ) + 10) ^ 2
  have hK_alg_pos : 0 < K_alg := by
    have h1 : 0 ≤ (2 : ℝ) ^ d * K_oh := mul_nonneg (pow_nonneg (by norm_num) d) (Nat.cast_nonneg _)
    have h2 : (0 : ℝ) < ((d : ℝ) + 10) ^ 2 := pow_pos (by linarith [Nat.cast_nonneg (α := ℝ) d]) 2
    dsimp [K_alg]; linarith
  let K_L : ℝ := 3 / Real.log (1 / q d) + 1 / Real.log 2 + |C₀| + 4
  have hK_L_pos : 0 < K_L := by
    have h1 : 0 < 3 / Real.log (1 / q d) := div_pos (by norm_num) hlogR_pos
    have h2 : 0 < 1 / Real.log 2 := div_pos one_pos hlog2_pos
    have h3 : 0 ≤ |C₀| := abs_nonneg C₀
    dsimp [K_L]; linarith
  let degExp : ℕ := degree + 14
  let K : ℝ := Real.exp (C₀ * Real.log (growth d)) * K_alg * K_L ^ degExp
  have hK_pos : 0 < K :=
    mul_pos (mul_pos (Real.exp_pos _) hK_alg_pos) (pow_pos hK_L_pos degExp)
  refine ⟨K, m + degExp, hK_pos, fun V _ G b hb => ?_⟩
  dsimp only
  let eps : ℝ := (2 : ℝ) ^ (-(b : ℤ))
  let L : ℝ := Real.log (1 / eps)
  let N : ℕ := stopN d b hd
  let S : ℝ := ((N : ℝ) + 1) + ((b : ℝ) + 1)
  have h1_div_eps : 1 / eps = (2 : ℝ) ^ b := by
    dsimp [eps]; rw [zpow_neg, zpow_natCast, one_div, inv_inv]
  have he_nn : 0 ≤ 1 / eps := by rw [h1_div_eps]; exact pow_nonneg (by norm_num) b
  have hL_eq : L = (b : ℝ) * Real.log 2 := by dsimp [L]; rw [h1_div_eps, Real.log_pow]
  have hL_pos : 0 < L := by
    rw [hL_eq]; exact mul_pos (by exact_mod_cast (show 0 < b by omega)) hlog2_pos
  have hb_eq : (b : ℝ) = (1 / Real.log 2) * L := by rw [hL_eq]; field_simp
  have hlogL_le : Real.log L ≤ L := by have := Real.log_le_sub_one_of_pos hL_pos; linarith
  have hN_asymp : (N : ℝ) ≤ (L + 2 * Real.log L) / Real.log (1 / q d) + C₀ := hstop_asymp b hb
  have hNb_le : S ≤ K_L * (L + 1) := by
    have h1 : (L + 2 * Real.log L) / Real.log (1 / q d) ≤ 3 * L / Real.log (1 / q d) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hlogR_pos)
    have h2 : (N : ℝ) ≤ 3 / Real.log (1 / q d) * L + |C₀| := by
      have : C₀ ≤ |C₀| := le_abs_self C₀
      have hmul : 3 * L / Real.log (1 / q d) = 3 / Real.log (1 / q d) * L := by ring
      linarith
    have h3 : S ≤ (3 / Real.log (1 / q d) + 1 / Real.log 2) * L + (|C₀| + 2) := by
      dsimp [S]; rw [hb_eq]; linarith
    have hpos1 : 0 ≤ 3 / Real.log (1 / q d) + 1 / Real.log 2 :=
      add_nonneg (div_nonneg (by norm_num) (le_of_lt hlogR_pos))
        (div_nonneg zero_le_one (le_of_lt hlog2_pos))
    have hpos2 : 0 ≤ |C₀| := abs_nonneg C₀
    have hL0 : 0 ≤ L := le_of_lt hL_pos
    have h4 : (3 / Real.log (1 / q d) + 1 / Real.log 2) * L + (|C₀| + 2) ≤ K_L * (L + 1) := by
      dsimp [K_L]; nlinarith
    exact h3.trans h4
  have htotal_N : ((generalAlgorithm G hd b).totalCost : ℝ) ≤ growth d ^ N * K_alg * S ^ degExp :=
    generalAlgorithm_totalCost_le_N G hd b
  have hαN_bound : growth d ^ N ≤
      Real.exp (C₀ * Real.log (growth d)) * (1 / eps) ^ p * (L + 1) ^ m := by
    have h1 : growth d ^ N = Real.exp ((N : ℝ) * Real.log (growth d)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hα_pos, mul_comm]
    have h2 : (N : ℝ) * Real.log (growth d) ≤
        C₀ * Real.log (growth d) + L * p + Real.log L * (2 * p) := by
      have hm := mul_le_mul_of_nonneg_right hN_asymp (le_of_lt hlogα_pos)
      have heq : ((L + 2 * Real.log L) / Real.log (1 / q d) + C₀) * Real.log (growth d) =
          C₀ * Real.log (growth d) + L * p + Real.log L * (2 * p) := by dsimp [p]; ring
      linarith
    have h3 : Real.exp (L * p) = (1 / eps) ^ p :=
      (Real.rpow_def_of_pos (by rw [h1_div_eps]; exact pow_pos (by norm_num) b) p).symm
    have h4 : Real.exp (Real.log L * (2 * p)) = L ^ (2 * p) :=
      (Real.rpow_def_of_pos hL_pos (2 * p)).symm
    have h5 : L ^ (2 * p) ≤ (L + 1) ^ m := by
      calc L ^ (2 * p)
          ≤ (L + 1) ^ (2 * p) := Real.rpow_le_rpow (le_of_lt hL_pos) (by linarith) (by linarith)
        _ ≤ (L + 1) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil (2 * p))
        _ = (L + 1) ^ m := Real.rpow_natCast (L + 1) m
    rw [h1]
    calc Real.exp ((N : ℝ) * Real.log (growth d))
        ≤ Real.exp (C₀ * Real.log (growth d) + L * p + Real.log L * (2 * p)) :=
          Real.exp_le_exp.mpr h2
      _ = Real.exp (C₀ * Real.log (growth d)) * Real.exp (L * p) * Real.exp (Real.log L * (2 * p)) := by
          rw [Real.exp_add, Real.exp_add]
      _ = Real.exp (C₀ * Real.log (growth d)) * (1 / eps) ^ p * L ^ (2 * p) := by rw [h3, h4]
      _ ≤ Real.exp (C₀ * Real.log (growth d)) * (1 / eps) ^ p * (L + 1) ^ m :=
          mul_le_mul_of_nonneg_left h5 (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg he_nn p))
  have hS_nn : 0 ≤ S := add_nonneg (add_nonneg (Nat.cast_nonneg N) zero_le_one)
    (add_nonneg (Nat.cast_nonneg b) zero_le_one)
  have hS_bound : S ^ degExp ≤ K_L ^ degExp * (L + 1) ^ degExp := by
    calc S ^ degExp ≤ (K_L * (L + 1)) ^ degExp := pow_le_pow_left₀ hS_nn hNb_le degExp
      _ = K_L ^ degExp * (L + 1) ^ degExp := mul_pow K_L (L + 1) degExp
  have h1_nn : 0 ≤ Real.exp (C₀ * Real.log (growth d)) * (1 / eps) ^ p * (L + 1) ^ m * K_alg :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg he_nn p))
      (pow_nonneg (add_nonneg (le_of_lt hL_pos) zero_le_one) m)) (le_of_lt hK_alg_pos)
  have hrearr : ∀ (a b c d e f : ℝ), (a * b * c) * d * (e * f) = b * (a * d * e) * (c * f) := by
    intro a b c d e f; ring
  calc ((generalAlgorithm G hd b).totalCost : ℝ)
      ≤ growth d ^ N * K_alg * S ^ degExp := htotal_N
    _ ≤ (Real.exp (C₀ * Real.log (growth d)) * (1 / eps) ^ p * (L + 1) ^ m) *
          K_alg * (K_L ^ degExp * (L + 1) ^ degExp) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hαN_bound (le_of_lt hK_alg_pos))
          hS_bound (pow_nonneg hS_nn degExp) h1_nn
    _ = (1 / eps) ^ p * K * (L + 1) ^ (m + degExp) := by
        rw [pow_add (L + 1) m degExp]
        exact hrearr (Real.exp (C₀ * Real.log (growth d))) ((1 / eps) ^ p) ((L + 1) ^ m)
          K_alg (K_L ^ degExp) ((L + 1) ^ degExp)

/-- Combined Theorem 5 for general graphs of maximum degree `≤ d` (`3 ≤ d`) with
    family-uniform polynomial local access `(C, degree)`:
    the same deterministic algorithm `generalAlgorithm` achieves width `≤ 2^(-b)`,
    contains the limiting root acceptance probability `L` (and the infinite uniform-clock
    probability), and runs in bit time `(1/ε)^(log α / log R) * K * (L + 1)^degPoly`
    uniformly across the entire graph family. -/
theorem theorem5_general_graph {d C degree : ℕ} (hd : 3 ≤ d) :
    ∃ (K : ℝ) (degPoly : ℕ), 0 < K ∧
      ∀ (V : Type*) [DecidableEq V] (G : LocalGraphOracle V d C degree),
        (∃ L : ℝ,
          Filter.Tendsto (fun n => (rootProb G.adj G.root (region G.adj G.root n) : ℝ))
            Filter.atTop (nhds L) ∧
          ∀ b : ℕ, 1 ≤ b →
            let res := generalAlgorithm G hd b
            let eps : ℝ := (2 : ℝ) ^ (-(b : ℤ))
            let logInvEps : ℝ := Real.log (1 / eps)
            |L - (res.center.toRat : ℝ)| ≤ (res.radius.toRat : ℝ) ∧
            2 * (res.radius.toRat : ℝ) ≤ eps ∧
            (res.totalCost : ℝ) ≤
              (1 / eps) ^ (Real.log (growth d) / Real.log (1 / q d)) *
                K * (logInvEps + 1) ^ degPoly) := by
  obtain ⟨K, degPoly, hK, hcost⟩ := theorem5_bit_complexity (C := C) (degree := degree) hd
  refine ⟨K, degPoly, hK, fun V _ G => ?_⟩
  obtain ⟨L, hL, hacc⟩ := generalAlgorithm_accuracy_limit G hd
  refine ⟨L, hL, fun b hb => ?_⟩
  obtain ⟨h1, h2⟩ := hacc b
  exact ⟨h1, h2, hcost V G b hb⟩

end RsaMoments.GeneralAlgorithm
