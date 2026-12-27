module
public import RsaMoments.PlaneAggregate
public import RsaMoments.PlaneBits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace RsaMoments.PlaneEndpoints

open RsaMoments.PlaneCost RsaMoments.PlaneDP RsaMoments.PlaneAggregate RsaMoments.PlaneBits

/-! ### Unreduced signed rational endpoint representation

Values returned by the executable procedure contain no `ℚ` values, no GCD/reduction,
no cost counters, and no proof witnesses. Rational interpretations (`toInt`, `toRat`,
`toRatPair`) are used purely for specification and proofs. -/

/-- Canonical sign-magnitude representation of an integer.
    `neg = true` denotes `-mag` (strictly negative when canonical);
    `neg = false` denotes `+mag` (`0` is fixed to `{ neg := false, mag := 0 }`). -/
structure SignedNat where
  neg : Bool
  mag : ℕ
  deriving DecidableEq, Repr

/-- Canonical zero convention: `0` is always represented with `neg = false`. -/
@[expose] def SignedNat.Canonical (x : SignedNat) : Prop :=
  x.mag = 0 → x.neg = false

/-- Specification-only integer interpretation of `SignedNat`. -/
@[expose] def SignedNat.toInt (x : SignedNat) : ℤ :=
  if x.neg then -(x.mag : ℤ) else (x.mag : ℤ)

/-- Bit-size of a `SignedNat`: binary magnitude length plus 1 sign bit. -/
@[expose] def SignedNat.bitSize (x : SignedNat) : ℕ :=
  bitLen x.mag + 1

/-- Unreduced signed rational number `num / den` with natural denominator `den`.
    Does not carry positivity proofs or `ℚ` values at runtime. -/
structure UnreducedRat where
  num : SignedNat
  den : ℕ
  deriving DecidableEq, Repr

/-- Specification-only rational interpretation of `UnreducedRat`. -/
@[expose] def UnreducedRat.toRat (q : UnreducedRat) : ℚ :=
  (q.num.toInt : ℚ) / (q.den : ℚ)

/-- Bit-size of an `UnreducedRat`: signed numerator, denominator, and 1 delimiter bit. -/
@[expose] def UnreducedRat.bitSize (q : UnreducedRat) : ℕ :=
  q.num.bitSize + bitLen q.den + 1

/-- Pair of unreduced signed rational endpoints `(lo, hi)`.
    The common denominator is written explicitly in both endpoints. -/
structure RatEndpoints where
  lo : UnreducedRat
  hi : UnreducedRat
  deriving DecidableEq, Repr

/-- Specification-only rational interval interpretation of `RatEndpoints`. -/
@[expose] def RatEndpoints.toRatPair (ep : RatEndpoints) : ℚ × ℚ :=
  (ep.lo.toRat, ep.hi.toRat)

/-- Bit-size of `RatEndpoints`: both signed endpoints (denominator written twice) plus 1 delimiter. -/
@[expose] def RatEndpoints.bitSize (ep : RatEndpoints) : ℕ :=
  ep.lo.bitSize + ep.hi.bitSize + 1

/-- Total input bit-length of four natural inputs `(a, u, c, v)`. -/
@[expose] def inputBitLen (a u c v : ℕ) : ℕ :=
  bitLen a + bitLen u + bitLen c + bitLen v

/-! ### Primitive operation costs and executable endpoint construction -/

/-- Bit-operation cost of subtracting two natural numbers (linear in operand bit-lengths). -/
@[expose] def subBitCost (a b : ℕ) : ℕ :=
  bitLen a + bitLen b + 1

/-- Bit-operation cost of writing out both unreduced endpoints (signs, denominators, delimiters). -/
@[expose] def writeEndpointsCost (ep : RatEndpoints) : ℕ :=
  ep.bitSize

/-- Value-only signed difference `x - y` via comparison and absolute difference.
    Avoids truncating subtraction errors and fixes `0` to `{ neg := false, mag := 0 }`. -/
@[expose] def mkSignedDiff (x y : ℕ) : SignedNat :=
  if x < y then
    { neg := true, mag := y - x }
  else
    { neg := false, mag := x - y }

/-- Costed signed difference `x - y`: charges comparison, exact subtraction, and sign bit. -/
@[expose] def mkSignedDiffCost (x y : ℕ) : SignedNat × ℕ :=
  let c_cmp := cmpBitCost x y
  if x < y then
    let d := y - x
    ({ neg := true, mag := d }, c_cmp + subBitCost y x + 1)
  else
    let d := x - y
    ({ neg := false, mag := d }, c_cmp + subBitCost x y + 1)

/-- Value-only unreduced signed endpoint constructor for `a / u ± c / v`.
    Computes each of `a * v`, `c * u`, and `u * v` once, without GCD or `ℚ` operations. -/
@[expose] def mkUnreducedEndpoints (a u c v : ℕ) : RatEndpoints :=
  let av := a * v
  let cu := c * u
  let den := u * v
  let loNum := mkSignedDiff av cu
  let hiNum : SignedNat := { neg := false, mag := av + cu }
  { lo := { num := loNum, den := den }
    hi := { num := hiNum, den := den } }

/-- Costed unreduced signed endpoint constructor for `a / u ± c / v`.
    Computes `a * v`, `c * u`, `u * v` once each via schoolbook multiplication,
    then charges comparison, subtraction/addition, sign bits, delimiters, and writing
    both endpoints (including two copies of the common denominator). -/
@[expose] def mkUnreducedEndpointsCost (a u c v : ℕ) : RatEndpoints × ℕ :=
  let av := a * v
  let c_av := mulBitCost a v
  let cu := c * u
  let c_cu := mulBitCost c u
  let den := u * v
  let c_den := mulBitCost u v
  let (loNum, c_lo) := mkSignedDiffCost av cu
  let hiNum : SignedNat := { neg := false, mag := av + cu }
  let c_hi := addBitCost av cu + 1
  let ep : RatEndpoints :=
    { lo := { num := loNum, den := den }
      hi := { num := hiNum, den := den } }
  let c_write := writeEndpointsCost ep
  (ep, c_av + c_cu + c_den + c_lo + c_hi + c_write)

/-! ### Value equivalence between costed and value-only procedures -/

theorem mkSignedDiffCost_fst (x y : ℕ) :
    (mkSignedDiffCost x y).1 = mkSignedDiff x y := by
  unfold mkSignedDiffCost mkSignedDiff
  split_ifs <;> rfl

theorem mkUnreducedEndpointsCost_fst (a u c v : ℕ) :
    (mkUnreducedEndpointsCost a u c v).1 = mkUnreducedEndpoints a u c v := by
  unfold mkUnreducedEndpointsCost mkUnreducedEndpoints
  simp only [mkSignedDiffCost_fst]

/-! ### Canonical zero, sign cases (negative / zero / positive), and integer interpretation -/

theorem mkSignedDiff_canonical (x y : ℕ) : (mkSignedDiff x y).Canonical := by
  unfold mkSignedDiff SignedNat.Canonical
  split_ifs with h
  · intro hmag
    dsimp only at hmag
    omega
  · intro _; rfl

theorem mkSignedDiff_toInt (x y : ℕ) :
    (mkSignedDiff x y).toInt = (x : ℤ) - (y : ℤ) := by
  unfold mkSignedDiff
  split_ifs with h
  · simp only [SignedNat.toInt, ↓reduceIte]
    omega
  · simp only [SignedNat.toInt, Bool.false_eq_true, ↓reduceIte]
    omega

theorem mkSignedDiff_neg_iff (x y : ℕ) :
    (mkSignedDiff x y).neg = true ↔ x < y := by
  unfold mkSignedDiff
  split_ifs with h <;> simp [h]

theorem mkSignedDiff_zero (x : ℕ) :
    mkSignedDiff x x = { neg := false, mag := 0 } := by
  unfold mkSignedDiff
  simp

theorem mkSignedDiff_pos {x y : ℕ} (h : y < x) :
    (mkSignedDiff x y).neg = false ∧ 0 < (mkSignedDiff x y).mag := by
  have hnot : ¬(x < y) := by omega
  simp [mkSignedDiff, hnot]
  omega

theorem mkUnreducedEndpoints_canonical (a u c v : ℕ) :
    (mkUnreducedEndpoints a u c v).lo.num.Canonical ∧
    (mkUnreducedEndpoints a u c v).hi.num.Canonical := by
  refine ⟨mkSignedDiff_canonical (a * v) (c * u), ?_⟩
  intro _
  rfl

theorem mkUnreducedEndpoints_lo_neg {a u c v : ℕ} (h : a * v < c * u) :
    (mkUnreducedEndpoints a u c v).lo.num.neg = true ∧
    (mkUnreducedEndpoints a u c v).lo.num.mag = c * u - a * v ∧
    (mkUnreducedEndpoints a u c v).lo.num.toInt < 0 := by
  have hneg : (mkSignedDiff (a * v) (c * u)).neg = true :=
    (mkSignedDiff_neg_iff _ _).mpr h
  have hmag : (mkSignedDiff (a * v) (c * u)).mag = c * u - a * v := by
    simp [mkSignedDiff, h]
  have hint : (mkSignedDiff (a * v) (c * u)).toInt < 0 := by
    rw [mkSignedDiff_toInt]; omega
  exact ⟨hneg, hmag, hint⟩

theorem mkUnreducedEndpoints_lo_zero {a u c v : ℕ} (h : a * v = c * u) :
    (mkUnreducedEndpoints a u c v).lo.num = { neg := false, mag := 0 } ∧
    (mkUnreducedEndpoints a u c v).lo.num.toInt = 0 := by
  unfold mkUnreducedEndpoints
  dsimp only
  rw [h, mkSignedDiff_zero]
  exact ⟨rfl, rfl⟩

theorem mkUnreducedEndpoints_lo_pos {a u c v : ℕ} (h : c * u < a * v) :
    (mkUnreducedEndpoints a u c v).lo.num.neg = false ∧
    (mkUnreducedEndpoints a u c v).lo.num.mag = a * v - c * u ∧
    0 < (mkUnreducedEndpoints a u c v).lo.num.toInt := by
  have hnot : ¬(a * v < c * u) := by omega
  have hneg : (mkSignedDiff (a * v) (c * u)).neg = false := by
    simp [mkSignedDiff, hnot]
  have hmag : (mkSignedDiff (a * v) (c * u)).mag = a * v - c * u := by
    simp [mkSignedDiff, hnot]
  have hint : 0 < (mkSignedDiff (a * v) (c * u)).toInt := by
    rw [mkSignedDiff_toInt]; omega
  exact ⟨hneg, hmag, hint⟩

/-! ### Positive denominator and exact `ℚ` interpretation -/

theorem mkUnreducedEndpoints_den_eq (a u c v : ℕ) :
    (mkUnreducedEndpoints a u c v).lo.den = u * v ∧
    (mkUnreducedEndpoints a u c v).hi.den = u * v :=
  ⟨rfl, rfl⟩

theorem mkUnreducedEndpoints_den_pos {a u c v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    0 < (mkUnreducedEndpoints a u c v).lo.den ∧
    0 < (mkUnreducedEndpoints a u c v).hi.den :=
  ⟨Nat.mul_pos hu hv, Nat.mul_pos hu hv⟩

theorem mkUnreducedEndpoints_lo_toRat {a u c v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (mkUnreducedEndpoints a u c v).lo.toRat = (a : ℚ) / (u : ℚ) - (c : ℚ) / (v : ℚ) := by
  unfold mkUnreducedEndpoints UnreducedRat.toRat
  dsimp only
  rw [mkSignedDiff_toInt]
  have hu' : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  have hv' : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  push_cast
  field_simp

theorem mkUnreducedEndpoints_hi_toRat {a u c v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (mkUnreducedEndpoints a u c v).hi.toRat = (a : ℚ) / (u : ℚ) + (c : ℚ) / (v : ℚ) := by
  unfold mkUnreducedEndpoints UnreducedRat.toRat SignedNat.toInt
  dsimp only
  have hu' : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hu.ne'
  have hv' : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  push_cast
  field_simp

theorem mkUnreducedEndpoints_toRatPair {a u c v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (mkUnreducedEndpoints a u c v).toRatPair =
      ((a : ℚ) / (u : ℚ) - (c : ℚ) / (v : ℚ), (a : ℚ) / (u : ℚ) + (c : ℚ) / (v : ℚ)) :=
  Prod.ext (mkUnreducedEndpoints_lo_toRat hu hv) (mkUnreducedEndpoints_hi_toRat hu hv)

theorem mkUnreducedEndpointsCost_toRatPair {a u c v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (mkUnreducedEndpointsCost a u c v).1.toRatPair =
      ((a : ℚ) / (u : ℚ) - (c : ℚ) / (v : ℚ), (a : ℚ) / (u : ℚ) + (c : ℚ) / (v : ℚ)) := by
  rw [mkUnreducedEndpointsCost_fst]
  exact mkUnreducedEndpoints_toRatPair hu hv

/-! ### Polynomial bit-cost upper bound in total input bit-length `S` -/

private theorem bitLen_add_le (x y : ℕ) :
    bitLen (x + y) ≤ max (bitLen x) (bitLen y) + 2 := by
  have hle : x + y ≤ 2 * max x y := by omega
  have h1 := bitLen_mono hle
  have h2 := bitLen_mul_le 2 (max x y)
  have h2_val : bitLen 2 = 2 := by decide
  have hmax : bitLen (max x y) ≤ max (bitLen x) (bitLen y) := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h]; exact le_max_left _ _
  omega

private theorem bitLen_mkSignedDiff_le (x y : ℕ) :
    bitLen (mkSignedDiff x y).mag ≤ max (bitLen x) (bitLen y) := by
  unfold mkSignedDiff
  split_ifs with h
  · dsimp only
    exact (bitLen_mono (Nat.sub_le y x)).trans (le_max_right _ _)
  · dsimp only
    exact (bitLen_mono (Nat.sub_le x y)).trans (le_max_left _ _)

theorem mkUnreducedEndpoints_bitSize_le (a u c v : ℕ) :
    (mkUnreducedEndpoints a u c v).bitSize ≤ 4 * inputBitLen a u c v + 7 := by
  set S := inputBitLen a u c v
  have hav : bitLen (a * v) ≤ S :=
    (bitLen_mul_le a v).trans (by dsimp only [S, inputBitLen]; omega)
  have hcu : bitLen (c * u) ≤ S :=
    (bitLen_mul_le c u).trans (by dsimp only [S, inputBitLen]; omega)
  have hden : bitLen (u * v) ≤ S :=
    (bitLen_mul_le u v).trans (by dsimp only [S, inputBitLen]; omega)
  have hlo : bitLen (mkSignedDiff (a * v) (c * u)).mag ≤ S :=
    (bitLen_mkSignedDiff_le (a * v) (c * u)).trans (max_le hav hcu)
  have hhi : bitLen (a * v + c * u) ≤ S + 2 :=
    (bitLen_add_le (a * v) (c * u)).trans (by have := max_le hav hcu; omega)
  unfold RatEndpoints.bitSize UnreducedRat.bitSize SignedNat.bitSize mkUnreducedEndpoints
  dsimp only
  omega

theorem mkUnreducedEndpointsCost_le_poly (a u c v : ℕ) :
    let S := inputBitLen a u c v
    (mkUnreducedEndpointsCost a u c v).2 ≤ S ^ 2 + 10 * S + 15 := by
  dsimp only
  set S := inputBitLen a u c v
  have hmul : bitLen a * bitLen v + bitLen c * bitLen u + bitLen u * bitLen v ≤ S ^ 2 := by
    have hS : S = bitLen a + bitLen u + bitLen c + bitLen v := rfl
    nlinarith
  have hav : bitLen (a * v) ≤ S :=
    (bitLen_mul_le a v).trans (by dsimp only [S, inputBitLen]; omega)
  have hcu : bitLen (c * u) ≤ S :=
    (bitLen_mul_le c u).trans (by dsimp only [S, inputBitLen]; omega)
  have hdiff : (mkSignedDiffCost (a * v) (c * u)).2 ≤ 4 * S + 3 := by
    unfold mkSignedDiffCost cmpBitCost subBitCost
    split_ifs <;> dsimp only <;> omega
  have hhi : addBitCost (a * v) (c * u) + 1 ≤ 2 * S + 2 := by
    unfold addBitCost
    omega
  have hwrite : writeEndpointsCost (mkUnreducedEndpoints a u c v) ≤ 4 * S + 7 :=
    mkUnreducedEndpoints_bitSize_le a u c v
  unfold mkUnreducedEndpointsCost mulBitCost
  dsimp only
  have hwrite_eq : writeEndpointsCost
      { lo := { num := (mkSignedDiffCost (a * v) (c * u)).1, den := u * v }
        hi := { num := { neg := false, mag := a * v + c * u }, den := u * v } } =
      writeEndpointsCost (mkUnreducedEndpoints a u c v) := by
    rw [mkSignedDiffCost_fst]
    rfl
  rw [hwrite_eq]
  omega

/-- General polynomial upper bound `≤ 15 * (S + 1) ^ 2` in total input bit-length `S`. -/
theorem mkUnreducedEndpointsCost_le (a u c v : ℕ) :
    let S := inputBitLen a u c v
    (mkUnreducedEndpointsCost a u c v).2 ≤ 15 * (S + 1) ^ 2 := by
  dsimp only
  have h := mkUnreducedEndpointsCost_le_poly a u c v
  dsimp only at h
  nlinarith

/-! ### Four-input bounds for Theorem 6 (reusable downstream without re-running DP) -/

/-- Four-input polynomial bound in `M` from bit-length bounds on `(a, u, c, v)`. -/
theorem mkUnreducedEndpointsCost_le_of_bitLen {a u c v M : ℕ} (hM : 1 ≤ M)
    (ha : bitLen a ≤ 5 * M ^ 2) (hu : bitLen u ≤ 2 * M ^ 2)
    (hc : bitLen c ≤ 5 * M ^ 2) (hv : bitLen v ≤ 2 * M ^ 2) :
    (mkUnreducedEndpointsCost a u c v).2 ≤ 400 * M ^ 4 := by
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hM4 : M ^ 2 ≤ M ^ 4 := by nlinarith
  have hS : inputBitLen a u c v ≤ 14 * M ^ 2 := by
    unfold inputBitLen; omega
  have hpoly := mkUnreducedEndpointsCost_le_poly a u c v
  dsimp only at hpoly
  have hsq : inputBitLen a u c v ^ 2 ≤ (14 * M ^ 2) ^ 2 :=
    Nat.pow_le_pow_left hS 2
  have heq : (14 * M ^ 2) ^ 2 = 196 * M ^ 4 := by ring
  omega

/-- Four-input polynomial bound in `M` for Theorem 6 endpoint arguments
    `(count, M!, D * (D - 1)^n, (n + 2)!)`, without invoking `PlaneBits.scanCountCost`. -/
theorem mkUnreducedEndpointsCost_plane_inputs_le {count n D : ℕ} (hD4 : D ≤ 4)
    (hcount : count ≤ 2 ^ (1 + 2 * (n + 1) * (n + 2)) * (1 + 2 * (n + 1) * (n + 2)).factorial) :
    let r := n + 1
    let M := 1 + 2 * r * (r + 1)
    (mkUnreducedEndpointsCost count M.factorial (D * (D - 1) ^ n) (n + 2).factorial).2 ≤
      400 * M ^ 4 := by
  dsimp only
  set r := n + 1
  set M := 1 + 2 * r * (r + 1)
  have hM_ge : 5 ≤ M := by dsimp only [M, r]; nlinarith
  have hM_pos : 1 ≤ M := by omega
  have hn2_le_M : n + 2 ≤ M := by dsimp only [M, r]; nlinarith
  have hb_count : bitLen count ≤ 5 * M ^ 2 := by
    have h1 := (bitLen_mono hcount).trans (bitLen_two_pow_mul_factorial_sq M)
    have hM2 : M ≤ M ^ 2 := by nlinarith
    have hsq : M * M = M ^ 2 := by ring
    omega
  have hb_mfac : bitLen M.factorial ≤ 2 * M ^ 2 := by
    have h1 := bitLen_factorial_le M
    have h2 : M * bitLen M ≤ M * (M + 1) := Nat.mul_le_mul_left M (bitLen_le_succ M)
    have h3 : M * (M + 1) = M ^ 2 + M := by ring
    have h4 : M + 1 ≤ M ^ 2 := by nlinarith only [hM_ge]
    omega
  have hb_n2fac : bitLen (n + 2).factorial ≤ 2 * M ^ 2 :=
    (bitLen_mono (Nat.factorial_le hn2_le_M)).trans hb_mfac
  have hb_err : bitLen (D * (D - 1) ^ n) ≤ 5 * M ^ 2 := by
    have h1 := bitLen_mul_le D ((D - 1) ^ n)
    have hbD : bitLen D ≤ 5 := (bitLen_le_succ D).trans (by omega)
    have hbD1 : bitLen (D - 1) ≤ 4 := (bitLen_le_succ (D - 1)).trans (by omega)
    have hp : bitLen ((D - 1) ^ n) ≤ 4 * M + 1 := by
      have h2 := bitLen_pow_le (D - 1) n
      have h3 : n * bitLen (D - 1) ≤ M * 4 := Nat.mul_le_mul (by omega) hbD1
      omega
    have h4 : 4 * M + 6 ≤ 5 * M ^ 2 := by nlinarith only [hM_ge]
    omega
  exact mkUnreducedEndpointsCost_le_of_bitLen hM_pos hb_count hb_mfac hb_err hb_n2fac

theorem mkUnreducedEndpoints_plane_inputs_den_pos (count n D : ℕ) :
    let r := n + 1
    let M := 1 + 2 * r * (r + 1)
    0 < (mkUnreducedEndpoints count M.factorial (D * (D - 1) ^ n) (n + 2).factorial).lo.den ∧
    0 < (mkUnreducedEndpoints count M.factorial (D * (D - 1) ^ n) (n + 2).factorial).hi.den :=
  mkUnreducedEndpoints_den_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem mkUnreducedEndpoints_plane_inputs_toRatPair (count n D : ℕ) :
    let r := n + 1
    let M := 1 + 2 * r * (r + 1)
    (mkUnreducedEndpoints count M.factorial (D * (D - 1) ^ n) (n + 2).factorial).toRatPair =
      ((count : ℚ) / (M.factorial : ℚ) - ((D * (D - 1) ^ n : ℕ) : ℚ) / ((n + 2).factorial : ℚ),
       (count : ℚ) / (M.factorial : ℚ) + ((D * (D - 1) ^ n : ℕ) : ℚ) / ((n + 2).factorial : ℚ)) :=
  mkUnreducedEndpoints_toRatPair (Nat.factorial_pos _) (Nat.factorial_pos _)

/-! ### Specialization to `PlaneBits.planeIntervalCost` arguments -/

/-- Unreduced signed endpoints computed from the four integer outputs of `PlaneBits.planeIntervalCost`.
    Does not depend on `PlaneBits.ratEndpointsCost`. -/
@[expose] def planeEndpointsFromBits (N : Vertex → Finset Vertex) (D b : ℕ) :
    RatEndpoints × ℕ :=
  let n := searchRadius D b
  let r := n + 1
  let M := 1 + 2 * r * (r + 1)
  let count := (scanCountCost N r).1
  let mFac := (factCost M).1
  let errNum := D * (powCost (D - 1) n).1
  let n2Fac := (factCost (n + 2)).1
  mkUnreducedEndpointsCost count mFac errNum n2Fac

theorem planeEndpointsFromBits_den_pos (N : Vertex → Finset Vertex) (D b : ℕ) :
    0 < (planeEndpointsFromBits N D b).1.lo.den ∧
    0 < (planeEndpointsFromBits N D b).1.hi.den := by
  unfold planeEndpointsFromBits
  dsimp only
  rw [mkUnreducedEndpointsCost_fst, factCost_fst, factCost_fst]
  exact mkUnreducedEndpoints_den_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem planeEndpointsFromBits_canonical (N : Vertex → Finset Vertex) (D b : ℕ) :
    (planeEndpointsFromBits N D b).1.lo.num.Canonical ∧
    (planeEndpointsFromBits N D b).1.hi.num.Canonical := by
  unfold planeEndpointsFromBits
  dsimp only
  rw [mkUnreducedEndpointsCost_fst]
  exact mkUnreducedEndpoints_canonical _ _ _ _

/-- The `ℚ` interpretation of the new unreduced endpoints matches the interval
    returned by `PlaneBits.planeIntervalCost` (for all `N, D, b`, covering negative,
    zero, and positive lower endpoints). -/
theorem planeEndpointsFromBits_toRatPair (N : Vertex → Finset Vertex) (D b : ℕ) :
    (planeEndpointsFromBits N D b).1.toRatPair = (planeIntervalCost N D b).1 := by
  unfold planeEndpointsFromBits planeIntervalCost
  dsimp only [searchRadius]
  rw [mkUnreducedEndpointsCost_fst]
  have hm : 0 < (factCost (1 + 2 * ((searchRadiusCost D b).1 + 1) *
      ((searchRadiusCost D b).1 + 1 + 1))).1 := by
    rw [factCost_fst]; exact Nat.factorial_pos _
  have hn2 : 0 < (factCost ((searchRadiusCost D b).1 + 2)).1 := by
    rw [factCost_fst]; exact Nat.factorial_pos _
  exact mkUnreducedEndpoints_toRatPair hm hn2

/-- Polynomial-in-`M` local bit-cost upper bound for `planeEndpointsFromBits`. -/
theorem planeEndpointsFromBits_cost_le {N : Vertex → Finset Vertex}
    (lat : N = square ∨ N = honeycomb) {D : ℕ} (hD4 : D ≤ 4) (b : ℕ) :
    let n := searchRadius D b
    let r := n + 1
    let M := 1 + 2 * r * (r + 1)
    (planeEndpointsFromBits N D b).2 ≤ 400 * M ^ 4 := by
  dsimp only
  set n := searchRadius D b
  set r := n + 1
  set M := 1 + 2 * r * (r + 1)
  have hcount : (scanCountCost N r).1 ≤ 2 ^ M * M.factorial := by
    rw [scanCountCost_fst, scanCount_eq lat agg_spec r]
    exact scan_weight (by rw [List.reverse_reverse, List.append_nil]) _
  unfold planeEndpointsFromBits
  dsimp only
  rw [factCost_fst, powCost_fst, factCost_fst]
  exact mkUnreducedEndpointsCost_plane_inputs_le hD4 hcount

end RsaMoments.PlaneEndpoints
