module
public import RsaMoments.PlaneEndpoints
public import RsaMoments.PlaneBits
import all RsaMoments.PlaneBits
import all RsaMoments.PlaneAggregate
import Mathlib.Tactic.Ring

public section
namespace RsaMoments.PlaneFullBits
open PlaneDP PlaneBits PlaneAggregate

inductive Grid where
  | squareGrid
  | honeyGrid

@[expose] def neighbors : Grid → Vertex → Finset Vertex
  | .squareGrid => square
  | .honeyGrid => honeycomb

@[expose] def adjacent (g : Grid) (p q : Vertex) : Bool :=
  let dx := p.1 - q.1
  let dy := p.2 - q.2
  ((dx == 1 || dx == -1) && dy == 0) ||
    (dx == 0 && match g with
      | .squareGrid => dy == 1 || dy == -1
      | .honeyGrid => dy == (if (q.1 + q.2) % 2 = 0 then 1 else -1))

theorem adjacent_spec (g : Grid) (p q : Vertex) :
    adjacent g p q = true ↔ p ∈ neighbors g q := by
  cases g <;> simp [neighbors, adjacent, square, honeycomb, Prod.ext_iff] <;>
    omega

/-- Unary prefix, with saturation for out-of-range ranks. -/
@[expose] def rankBits (m k : ℕ) : List Bool :=
  List.replicate (min k m) false ++
    if k < m then true :: List.replicate (m - (k+1)) false else []

theorem rankBits_eq (m k : ℕ) : rankBits m k = oneHot m k := by
  unfold rankBits oneHot
  split_ifs with h
  · rw [min_eq_left h.le]
    apply List.ext_getElem
    · simp; omega
    · intro i hi hj
      rw [List.getElem_map, List.getElem_range]
      by_cases e : i < k
      · rw [List.getElem_append_left (by simpa using e)]
        simp [ne_of_lt e]
      · rw [List.getElem_append_right (by simp; omega)]
        by_cases a : i = k
        · subst i; simp
        · simp [a, List.getElem_cons, show i - k ≠ 0 by omega]
  · rw [min_eq_right (by omega), List.append_nil]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.length_replicate] at hi
      simp [show i ≠ k by omega]

/-- Scan a binary counter on each cons, including the terminating test.
    The initial comparison and two subtractions use the joint input width. -/
@[expose] def rankWrite (m k : ℕ) : List Bool × ℕ :=
  (rankBits m k, 3 * (bitLen m + bitLen k + 3) + (m+1) * (2 * bitLen m + 5))

theorem rankWrite_bound (m k : ℕ) (h : k ≤ m) :
    (rankWrite m k).2 ≤ 2*m^2 + 15*m + 22 := by
  unfold rankWrite
  dsimp
  have a := bitLen_le_succ m
  have b := bitLen_le_succ k
  nlinarith [Nat.mul_le_mul_left (m+1) a]

theorem candidates_per_row (g : Grid) (m : ℕ) (d f : List Vertex)
    (x : Vertex) (row : List Bool × ℕ) :
    (expandRowCost (neighbors g) origin m d f x row).1.length ≤ 2*(d.length+1) := by
  rw [expandRowCost_fst]
  exact expandRow_length_le _ _ _ _ _ _ _


theorem candidates_per_layer (g : Grid) (m : ℕ) (d f : List Vertex)
    (x : Vertex) (rows : List (List Bool × ℕ)) :
    (stepCandidatesCost (neighbors g) origin m d f x rows).1.length ≤
      rows.length * (2*(d.length+1)) := by
  rw [stepCandidatesCost_fst]
  exact stepCandidates_length_le _ _ _ _ _ _ _

/-- Width includes sign and delimiter. The diagonal index is at most 2r,
    the quotient and inner index at most r. Include the odd branch's k+1. -/
theorem scan_registers (r i j : ℕ) (hi : i ≤ 2*r) (hj : j ≤ r)
    (e : ℕ) (he : e ≤ 1) :
    let k := i / 2
    let x := (k : ℤ) + e - r
    let w := 2*r+5
    i+2 ≤ w ∧ k+e+2 ≤ w ∧ x.natAbs+2 ≤ w ∧
      (x+j).natAbs+2 ≤ w ∧ ((k : ℤ)-j).natAbs+2 ≤ w := by
  dsimp
  omega

/-- Additional fixed-width scans. Outer loop reads quotient and parity,
    branches, forms the two bases and updates the counter. Inner loop
    tests and decrements j, reads bases, adds/subtracts and copies both
    coordinates. One final counter test per loop. -/
@[expose] def scanExtra (r : ℕ) : ℕ → ℕ
  | 0 => 2*r+5
  | i+1 =>
    let w := 2*r+5
    let n := if i%2 = 0 then r+1 else r
    scanExtra r i + 12*w + n*(10*w) + w

theorem scanExtra_le (r i : ℕ) :
    scanExtra r i ≤ 2*r+5 + i*((23+10*r)*(2*r+5)) := by
  induction i with
  | zero => simp [scanExtra]
  | succ i ih =>
    rw [scanExtra]
    split_ifs <;> nlinarith

@[expose] def fullScan (r : ℕ) : List Vertex × ℕ :=
  let a := buildScanCost r
  (a.1, a.2 + scanExtra r (2*r+1) + 4*(2*r+5))

theorem fullScan_spec (r : ℕ) :
    (fullScan r).1 = PlaneCost.scan r ∧
    (fullScan r).2 ≤ (1+2*r*(r+1))*(2*(r+1)+4)+4*r+3 +
      (2*r+5+(2*r+1)*((23+10*r)*(2*r+5))) + 4*(2*r+5) := by
  refine ⟨buildScanCost_fst r, Nat.add_le_add (Nat.add_le_add
    ((buildScanCost_cost_le r).trans ?_) (scanExtra_le r _)) le_rfl⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _
    (Nat.add_le_add (Nat.mul_le_mul_left _ (bitLen_le_succ r)) le_rfl)) le_rfl) le_rfl


/-- Two sequential passes for take/drop, including binary index updates,
    a pass for rank decoding with increments and one outer loop test. -/
@[expose] def readKey (m : ℕ) : ℕ → List Bool → List BEntry × ℕ
  | 0, _ => ([], 1)
  | n+1, bs =>
    let a := readKey m n (bs.drop (m+2))
    (decodeEntry (bs.take (m+2)) :: a.1,
      a.2 + 3*(m+3)*(2*bitLen (m+2)+6) + 2*bitLen (n+1)+4)

theorem readKey_spec (m n : ℕ) (bs : List Bool) (h : n ≤ m) :
    (readKey m n bs).1 = decodeKey m n bs ∧
    (readKey m n bs).2 ≤ 1+n*(3*(m+3)*(2*(m+3)+6)+2*(m+1)+4) := by
  induction n generalizing bs with
  | zero => simp [readKey, decodeKey]
  | succ n ih =>
    obtain ⟨a,b⟩ := ih (bs.drop (m+2)) (by omega)
    simp only [readKey, decodeKey, a, true_and]
    have c := bitLen_le_succ (n+1)
    have d := Nat.mul_le_mul_left (3*(m+3))
      (show 2*bitLen (m+2)+6 ≤ 2*(m+3)+6 by have := bitLen_le_succ (m+2); omega)
    rw [Nat.succ_mul n]
    omega

theorem weight_width (m w : ℕ) (h : w ≤ 2^m*m.factorial) :
    bitLen w ≤ m*m+2*m+2 :=
  (bitLen_mono h).trans (bitLen_two_pow_mul_factorial_sq m)

open MeasureTheory ProbabilityTheory PlaneEndpoints

@[expose] def degreeBound : Grid → ℕ
  | .squareGrid => 4
  | .honeyGrid => 3

theorem endpoint_accuracy (g : Grid) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Vertex → Ω → ℝ}
    (hm : ∀ v, Measurable (T v)) (hi : iIndepFun T μ)
    (hd : ∀ v, μ.map (T v) = volume.restrict (Set.Icc (0 : ℝ) 1)) (b : ℕ) :
    let iv := (planeEndpointsFromBits (neighbors g) (degreeBound g) b).1.toRatPair
    μ.real {w | accepts (neighbors g) T w origin} ∈ Set.Icc (iv.1 : ℝ) (iv.2 : ℝ) ∧
      (iv.2 : ℝ) - (iv.1 : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ)) := by
  rw [planeEndpointsFromBits_toRatPair]
  cases g
  · exact (theorem6_square hm hi hd).1 b
  · exact (theorem6_honeycomb hm hi hd).1 b


open PlaneCost Frontier

/- A tick pays for a bounded number of scans of one padded record.
   Counter arithmetic is erased. Recursion returns the actual tick count,
   including empty calls and failed guards. -/
/-- Signed subtraction twice, sum and parity, comparisons and Boolean
    operations. Each of the 16 passes can read two fields and write one. -/
@[expose] def neighborPasses (m : ℕ) := 16 * (3*(2*m+5))

/-- Padded binary indices. Three passes per entry for take, drop and
    decoding. The two extra fields hold the flags. -/
@[expose] def decodePasses (m : ℕ) := 3*(m+3)*(2*(m+3)+6)+2*(m+1)+4

/-- Comparison and subtraction, two zero runs, flag writes and copying
    the left operand of append. Only the prefix is copied. -/
@[expose] def encodePasses (m : ℕ) :=
  3*(2*(m+1)+3)+(m+1)*(2*(m+1)+5)+2*(m+3)

/-- A terminated key and a delimited weight. Four passes cover length,
    splitting, prefix restoration and copying a row. -/
@[expose] def rowPasses (m : ℕ) :=
  4*(m*(m+2)+1+(m*m+2*m+2)+1)

/-- Enumerating positions, computing length, updating a rank and testing
    branches. Two flags per position, with a binary index per move. -/
@[expose] def controlPasses (m : ℕ) := 12*(m+2)*(3*(m+3)+4)

/-- Fixed instruction price. Reserve all slots even for an empty call
    or a rejected move. Child calls pay separately. A unit in a bitwise
    arithmetic charge pays for its original bit operation as well. -/
@[expose] def tickPrice (m : ℕ) :=
  1 + neighborPasses m + decodePasses m + encodePasses m +
    rowPasses m + controlPasses m

@[expose] def adjacentBit (g : Grid) (p q : Vertex) := adjacent g p q

theorem adjacentBit_eq (g : Grid) (p q : Vertex) :
    adjacentBit g p q = decide (p ∈ neighbors g q) := by
  rw [Bool.eq_iff_iff]
  simp [adjacentBit, adjacent_spec]

@[expose] def liveBoolTicks (g : Grid) (f : List Vertex) (x : Vertex) :
    Bool × ℕ :=
  match f with
  | [] => (false, 1)
  | y :: ys =>
      let (b, c) := liveBoolTicks g ys x
      (adjacentBit g y x || b, c + memNeighborCost y x)

@[expose] def xHitBoolTicks (g : Grid) (x : Vertex) (gap : ℕ) :
    List Vertex → List BEntry → Bool × ℕ
  | y :: ys, e :: es =>
      let (b, c) := xHitBoolTicks g x gap ys es
      ((e.yes && adjacentBit g x y && decide (e.rank < gap)) || b,
       c + memNeighborCost x y + cmpBitCost e.rank gap + 3)
  | _, _ => (false, 1)

@[expose] def updateOldTicks (g : Grid) (x : Vertex) (m : Move) :
    List Vertex → List BEntry → List BEntry × ℕ
  | y :: ys, e :: es =>
      let (us, c) := updateOldTicks g x m ys es
      let e' : BEntry :=
        ⟨shiftNat m.1 e.rank, e.yes,
          e.hit || (m.2 && adjacentBit g y x && decide (m.1 ≤ e.rank))⟩
      (e' :: us, c + memNeighborCost y x + cmpBitCost m.1 e.rank + addBitCost e.rank 1 + 4)
  | _, _ => ([], 1)

@[expose] def updateListTicks (g : Grid) (d : List Vertex) (x : Vertex)
    (m : Move) (es : List BEntry) : List BEntry × ℕ :=
  let (xh, c1) := xHitBoolTicks g x m.1 d es
  let (us, c2) := updateOldTicks g x m d es
  (⟨m.1, m.2, xh⟩ :: us, c1 + c2 + bitLen m.1 + 3)

@[expose] def goodBoolTicks (g : Grid) (root : Vertex) (f : List Vertex)
    (z : Vertex) (e : BEntry) : Bool × ℕ :=
  let (lv, c) := liveBoolTicks g f z
  ((!decide (z = root) || e.yes) && (!e.yes || !e.hit) && (lv || e.yes || e.hit),
   c + vertexEqCost z root + 4)

@[expose] def guardStepListTicks (g : Grid) (root x : Vertex)
    (f : List Vertex) : List Vertex → List BEntry → Bool × ℕ
  | y :: ys, e :: es =>
      let (lv, c1) := liveBoolTicks g (x :: f) y
      let (gd, c2) := goodBoolTicks g root f y e
      let (rest, c3) := guardStepListTicks g root x f ys es
      ((if decide (y = x) || lv then gd else true) && rest,
       c1 + c2 + c3 + vertexEqCost y x + 3)
  | _, _ => (true, 1)

@[expose] def trimListTicks (g : Grid) (f : List Vertex) :
    List Vertex → List BEntry → List BEntry × ℕ
  | y :: ys, e :: es =>
      let (lv, c1) := liveBoolTicks g f y
      let (rest, c2) := trimListTicks g f ys es
      ((if lv then e else BEntry.zero) :: rest, c1 + c2 + bitLen e.rank + 3)
  | _, _ => ([], 1)

@[expose] def decodeKeyTicks (M : ℕ) : ℕ → List Bool → List BEntry × ℕ
  | 0, _ => ([], 1)
  | n + 1, bs =>
      let (rest, c) := decodeKeyTicks M n (bs.drop (M + 2))
      (decodeEntry (bs.take (M + 2)) :: rest, c + M + 3)

@[expose] def encodeKeyTicks (M : ℕ) : List BEntry → List Bool × ℕ
  | [] => ([], 1)
  | e :: es =>
      let (rest, c) := encodeKeyTicks M es
      ((e.yes :: e.hit :: rankBits M e.rank) ++ rest, c + M + 3)

@[expose] def expandMovesTicks (g : Grid) (root : Vertex) (M : ℕ)
    (d f : List Vertex) (x : Vertex) (es : List BEntry) (w : ℕ) :
    List Move → List (List Bool × ℕ) × ℕ
  | [] => ([], 1)
  | m :: ms =>
      let (u, c1) := updateListTicks g d x m es
      let (ok, c2) := guardStepListTicks g root x f (x :: d) u
      let (rest, c_rest) := expandMovesTicks g root M d f x es w ms
      if ok then
        let (tr, c3) := trimListTicks g f (x :: d) u
        let (k', c4) := encodeKeyTicks M tr
        ((k', w) :: rest, c1 + c2 + c3 + c4 + bitLen w + c_rest + 2)
      else
        (rest, c1 + c2 + c_rest + 2)

@[expose] def expandRowTicks (g : Grid) (root : Vertex) (M : ℕ)
    (d f : List Vertex) (x : Vertex) (row : List Bool × ℕ) : List (List Bool × ℕ) × ℕ :=
  let (es, c_dec) := decodeKeyTicks M d.length row.1
  let (cands, c_mv) := expandMovesTicks g root M d f x es row.2 (allMoves d.length)
  (cands, c_dec + c_mv + 2 * (d.length + 1) * (bitLen (d.length + 1) + 2) + 1)

@[expose] def stepCandidatesTicks (g : Grid) (root : Vertex) (M : ℕ)
    (d f : List Vertex) (x : Vertex) : List (List Bool × ℕ) → List (List Bool × ℕ) × ℕ
  | [] => ([], 1)
  | r :: rs =>
      let (c1, cost1) := expandRowTicks g root M d f x r
      let (c2, cost2) := stepCandidatesTicks g root M d f x rs
      let (res, cost_app) := appendRowsCost c1 c2
      (res, cost1 + cost2 + cost_app + 1)

@[expose] def stepTableTicks (g : Grid) (root : Vertex) (M : ℕ)
    (d f : List Vertex) (x : Vertex) (tbl : List (List Bool × ℕ)) : List (List Bool × ℕ) × ℕ :=
  let (cands, c1) := stepCandidatesTicks g root M d f x tbl
  let (tbl', c2) := aggCost cands
  (tbl', c1 + c2 + 1)

@[expose] def runDPTicks (g : Grid) (root : Vertex) (M : ℕ) :
    List Vertex → List Vertex → List (List Bool × ℕ) → List (List Bool × ℕ) × ℕ
  | _, [], tbl => (tbl, 1)
  | d, x :: f, tbl =>
      let (tbl', c1) := stepTableTicks g root M d f x tbl
      let (res, c2) := runDPTicks g root M (x :: d) f tbl'
      (res, c1 + c2 + 1)


theorem liveBoolTicks_eq (g : Grid) (f : List Vertex) (x : Vertex) :
    liveBoolTicks g f x = liveBoolCost (neighbors g) f x := by
  induction f <;> simp only [liveBoolTicks, liveBoolCost, adjacentBit_eq, *]

theorem xHitBoolTicks_eq (g : Grid) (x : Vertex) (gap : ℕ) (d : List Vertex) (es : List BEntry) :
    xHitBoolTicks g x gap d es = xHitBoolCost (neighbors g) x gap d es := by
  induction d generalizing es <;> cases es <;> simp only [xHitBoolTicks, xHitBoolCost, adjacentBit_eq, *]

theorem updateOldTicks_eq (g : Grid) (x : Vertex) (m : Move) (d : List Vertex) (es : List BEntry) :
    updateOldTicks g x m d es = updateOldCost (neighbors g) x m d es := by
  induction d generalizing es <;> cases es <;> simp only [updateOldTicks, updateOldCost, adjacentBit_eq, *]

theorem updateListTicks_eq (g : Grid) (d : List Vertex) (x : Vertex) (m : Move) (es : List BEntry) :
    updateListTicks g d x m es = updateListCost (neighbors g) d x m es := by
  simp only [updateListTicks, updateListCost, xHitBoolTicks_eq, updateOldTicks_eq]

theorem goodBoolTicks_eq (g : Grid) (root : Vertex) (f : List Vertex) (z : Vertex) (e : BEntry) :
    goodBoolTicks g root f z e = goodBoolCost (neighbors g) root f z e := by
  simp only [goodBoolTicks, goodBoolCost, liveBoolTicks_eq]

theorem guardStepListTicks_eq (g : Grid) (root : Vertex) (x : Vertex) (f : List Vertex) (d : List Vertex) (es : List BEntry) :
    guardStepListTicks g root x f d es = guardStepListCost (neighbors g) root x f d es := by
  induction d generalizing es <;> cases es <;> simp only [guardStepListTicks, guardStepListCost, liveBoolTicks_eq, goodBoolTicks_eq, *]

theorem trimListTicks_eq (g : Grid) (f : List Vertex) (d : List Vertex) (es : List BEntry) :
    trimListTicks g f d es = trimListCost (neighbors g) f d es := by
  induction d generalizing es <;> cases es <;> simp only [trimListTicks, trimListCost, liveBoolTicks_eq, *]

theorem decodeKeyTicks_eq (M : ℕ) (n : ℕ) (bs : List Bool) :
    decodeKeyTicks M n bs = decodeKeyCost M n bs := by
  induction n generalizing bs <;> simp only [decodeKeyTicks, decodeKeyCost, *]

theorem encodeKeyTicks_eq (M : ℕ) (es : List BEntry) :
    encodeKeyTicks M es = encodeKeyCost M es := by
  induction es <;> simp only [encodeKeyTicks, encodeKeyCost, rankBits_eq, encodeEntry, *]

theorem expandMovesTicks_eq (g : Grid) (root : Vertex) (M : ℕ) (d : List Vertex) (f : List Vertex) (x : Vertex) (es : List BEntry) (w : ℕ) (ms : List Move) :
    expandMovesTicks g root M d f x es w ms = expandMovesCost (neighbors g) root M d f x es w ms := by
  induction ms <;> simp only [expandMovesTicks, expandMovesCost, updateListTicks_eq, guardStepListTicks_eq, trimListTicks_eq, encodeKeyTicks_eq, *]

theorem expandRowTicks_eq (g : Grid) (root : Vertex) (M : ℕ) (d : List Vertex) (f : List Vertex) (x : Vertex) (row : List Bool × ℕ) :
    expandRowTicks g root M d f x row = expandRowCost (neighbors g) root M d f x row := by
  simp only [expandRowTicks, expandRowCost, decodeKeyTicks_eq, expandMovesTicks_eq]

theorem stepCandidatesTicks_eq (g : Grid) (root : Vertex) (M : ℕ) (d : List Vertex) (f : List Vertex) (x : Vertex) (rows : List (List Bool × ℕ)) :
    stepCandidatesTicks g root M d f x rows = stepCandidatesCost (neighbors g) root M d f x rows := by
  induction rows <;> simp only [stepCandidatesTicks, stepCandidatesCost, expandRowTicks_eq, *]

theorem stepTableTicks_eq (g : Grid) (root : Vertex) (M : ℕ) (d : List Vertex) (f : List Vertex) (x : Vertex) (tbl : List (List Bool × ℕ)) :
    stepTableTicks g root M d f x tbl = stepTableCost (neighbors g) root M d f x tbl := by
  simp only [stepTableTicks, stepTableCost, stepCandidatesTicks_eq]

theorem runDPTicks_eq (g : Grid) (root : Vertex) (M : ℕ) (d : List Vertex) (f : List Vertex) (tbl : List (List Bool × ℕ)) :
    runDPTicks g root M d f tbl = runDPCost (neighbors g) root M d f tbl := by
  induction f generalizing d tbl <;> simp only [runDPTicks, runDPCost, stepTableTicks_eq, *]

@[expose] def countTicks (g : Grid) (r : ℕ) : ℕ × ℕ :=
  let M := 1 + 2 * r * (r + 1)
  let (ord, c_scan) := buildScanCost r
  let (tbl, c_dp) := runDPTicks g origin M [] ord initTable
  match tbl with
  | [] => (0, c_scan + c_dp + 1)
  | (_, w) :: _ => (w, c_scan + c_dp + bitLen w + 1)

theorem countTicks_eq (g : Grid) (r : ℕ) :
    countTicks g r = scanCountCost (neighbors g) r := by
  simp only [countTicks, scanCountCost, runDPTicks_eq]
  split <;> simp_all only

theorem lattice (g : Grid) : neighbors g = square ∨ neighbors g = honeycomb := by
  cases g <;> simp [neighbors]

theorem degree_limits (g : Grid) : 2 ≤ degreeBound g ∧ degreeBound g ≤ 4 := by
  cases g <;> decide

/-- The scan surcharge is separate from the vertex writes in countTicks.
    Six setup calls cover input, r, M, D-1, n+2 and initial table.
    The two endpoint pairs are written directly without rational reduction. -/
@[expose] def solve (g : Grid) (b : ℕ) : RatEndpoints × ℕ :=
  let D := degreeBound g
  let a := searchRadiusCost D b
  let n := a.1
  let r := n+1
  let M := 1+2*r*(r+1)
  let c := countTicks g r
  let u := factCost M
  let p := powCost (D-1) n
  let v := factCost (n+2)
  let out := mkUnreducedEndpointsCost c.1 u.1 (D*p.1) v.1
  (out.1, (a.2+c.2+u.2+p.2+mulBitCost D p.1+v.2+6)*tickPrice M +
    scanExtra r (2*r+1) + 4*(2*r+5) + out.2)

theorem solve_value (g : Grid) (b : ℕ) :
    (solve g b).1 = (planeEndpointsFromBits (neighbors g) (degreeBound g) b).1 := by
  simp only [solve, planeEndpointsFromBits, searchRadius, countTicks_eq]

theorem solve_interval (g : Grid) (b : ℕ) :
    (solve g b).1.toRatPair = (planeIntervalCost (neighbors g) (degreeBound g) b).1 := by
  rw [solve_value, planeEndpointsFromBits_toRatPair]

theorem solve_cost (g : Grid) (b : ℕ) :
    let D := degreeBound g
    let r := searchRadius D b + 1
    let M := 1+2*r*(r+1)
    (solve g b).2 ≤ ((planeIntervalCost (neighbors g) D b).2+6)*tickPrice M +
      scanExtra r (2*r+1) + 4*(2*r+5) + 400*M^4 := by
  have h := planeEndpointsFromBits_cost_le (lattice g) (degree_limits g).2 b
  simp only [solve, countTicks_eq, planeIntervalCost, planeEndpointsFromBits, searchRadius] at *
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.le_add_right _ _) le_rfl)) le_rfl) le_rfl) h

theorem extra_le (r m : ℕ) (hr : r ≤ m) (hm : 1 ≤ m) :
    scanExtra r (2*r+1) + 4*(2*r+5) + 400*m^4 ≤ 2000*m^4 := by
  have a := scanExtra_le r (2*r+1)
  have h : (2*r+1)*((23+10*r)*(2*r+5)) ≤ (3*m)*((33*m)*(7*m)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have e : (3*m)*((33*m)*(7*m)) = 693*m^3 := by ring
  have b := Nat.pow_le_pow_right hm (show 3 ≤ 4 by decide)
  have c : m ≤ m^4 := by simpa using Nat.pow_le_pow_right hm (show 1 ≤ 4 by decide)
  omega


theorem solve_budget (g : Grid) (b : ℕ) :
    let r := searchRadius (degreeBound g) b + 1
    let M := 1+2*r*(r+1)
    (solve g b).2 ≤ (4*M)^(r+18) := by
  dsimp only
  set r := searchRadius (degreeBound g) b + 1
  set M := 1+2*r*(r+1)
  let B := (4*M)^(r+10)
  have hm : 1 ≤ M := by omega
  have hr : r ≤ M := by unfold M; nlinarith
  have hb : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have ht := planeIntervalCost_budget (lattice g) (degree_limits g).1 (degree_limits g).2 b
  change (planeIntervalCost (neighbors g) (degreeBound g) b).2 ≤ B at ht
  have hp : tickPrice M ≤ 2500*M^2 := by
    unfold tickPrice neighborPasses decodePasses encodePasses rowPasses controlPasses
    nlinarith only [hm, Nat.mul_le_mul_left M hm]
  have hx : M^4 ≤ B := (Nat.pow_le_pow_left (show M ≤ 4*M by omega) 4).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  have h1 : (planeIntervalCost (neighbors g) (degreeBound g) b).2+6 ≤ 7*B := by omega
  have h2 : 17500*M^2+2000 ≤ (4*M)^8 := by
    rw [Nat.mul_pow]
    have h := Nat.pow_le_pow_right hm (show 2 ≤ 8 by decide)
    have h' := Nat.one_le_pow 2 M hm
    omega
  refine (solve_cost g b).trans ?_
  rw [Nat.add_assoc, Nat.add_assoc, ← Nat.add_assoc (scanExtra _ _)]
  calc
    _ ≤ 7*B*(2500*M^2)+2000*B := Nat.add_le_add (Nat.mul_le_mul h1 hp)
      ((extra_le r M hr hm).trans (Nat.mul_le_mul_left _ hx))
    _ = B*(17500*M^2+2000) := by ring
    _ ≤ B*(4*M)^8 := Nat.mul_le_mul_left _ h2
    _ = _ := by unfold B; rw [← pow_add]

theorem solve_asymptotic (g : Grid) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℕ, ∀ b ≥ B,
      ((solve g b).2 : ℝ) ≤ (1 / (2 : ℝ) ^ (-(b : ℤ))) ^ (2 + η) := by
  let D := degreeBound g
  obtain ⟨hD,hD4⟩ := degree_limits g
  obtain ⟨δ, hδ_pos, hbud⟩ := budget_exponent hD hD4 18 hη
  obtain ⟨B, hB⟩ := exists_nat_gt (1 / δ)
  refine ⟨B, fun b hb => ?_⟩
  have he : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  have hsmall : (2 : ℝ) ^ (-(b : ℤ)) < δ := by
    have h2b_ge : (b : ℝ) < (2 : ℝ) ^ b := by
      exact_mod_cast Nat.lt_two_pow_self (n := b)
    have h1 : 1 / δ < (2 : ℝ) ^ b := lt_of_lt_of_le hB (le_trans (by exact_mod_cast hb) h2b_ge.le)
    rw [zpow_neg, zpow_natCast, inv_lt_comm₀ (by positivity) hδ_pos]
    rwa [one_div] at h1
  obtain ⟨hok, hmin⟩ := searchRadius_twiceError D b
  exact hbud ((2 : ℝ) ^ (-(b : ℤ))) he hsmall (searchRadius D b) hok hmin
    (solve g b).2 (solve_budget g b)

theorem theorem6_full (g : Grid) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Vertex → Ω → ℝ}
    (hm : ∀ v, Measurable (T v)) (hi : iIndepFun T μ)
    (hd : ∀ v, μ.map (T v) = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    (∀ b : ℕ, let iv := (solve g b).1.toRatPair
      μ.real {w | accepts (neighbors g) T w origin} ∈ Set.Icc (iv.1 : ℝ) (iv.2 : ℝ) ∧
      (iv.2 : ℝ) - (iv.1 : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ))) ∧
    (∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ b ≥ B,
      ((solve g b).2 : ℝ) ≤ (1 / (2 : ℝ) ^ (-(b : ℤ))) ^ (2 + η)) := by
  refine ⟨fun b => ?_, fun _ h => solve_asymptotic g h⟩
  rw [solve_value]
  exact endpoint_accuracy g hm hi hd b


/-- Count visits at nonempty nodes of the same split tree as aggAuxCost.
    Empty branches do not recurse. -/
@[expose] def visits : ℕ → List (List Bool × ℕ) → ℕ
  | _, [] => 0
  | 0, rows => rows.length
  | w+1, rows =>
    let a := splitByBitCost rows
    rows.length + visits w a.1 + visits w a.2.1

theorem visits_eq (w : ℕ) (rows : List (List Bool × ℕ))
    (h : ∀ a ∈ rows, a.1.length = w) :
    visits w rows = rows.length*(w+1) := by
  induction w generalizing rows with
  | zero => cases rows <;> simp [visits]
  | succ w ih =>
    obtain ⟨e,hz,ho⟩ := splitByBitCost_lengths h
    cases rows with
    | nil => simp [visits]
    | cons a rows =>
      rw [visits, ih _ hz, ih _ ho]
      nlinarith [congrArg (fun z => z*(w+1)) e]
      simp

theorem layer_visits (g : Grid) {r : ℕ} {d f : List Vertex} {x : Vertex}
    {tbl : List (List Bool × ℕ)}
    (cut : d.reverse ++ x :: f = scan r)
    (inv : TableInv (neighbors g) origin (1+2*r*(r+1)) d (x :: f) tbl) :
    let M := 1+2*r*(r+1)
    let rows := (stepCandidatesTicks g origin M d f x tbl).1
    visits ((x::d).length*(M+2)) rows ≤
      (4*M)^(r+2) * (2*M) * (M*(M+2)+1) := by
  dsimp only
  rw [stepCandidatesTicks_eq, stepCandidatesCost_fst,
    visits_eq _ _ (stepCandidates_key_length _ _ _ _ _ _ _)]
  have h := congrArg List.length cut
  rw [List.length_append, List.length_reverse, List.length_cons, scan_length] at h
  exact Nat.mul_le_mul (scan_stepCandidates_length (lattice g) cut inv)
    (Nat.add_le_add (Nat.mul_le_mul_right _ (by simp only [List.length_cons]; omega)) le_rfl)

theorem theorem6_full_square {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Vertex → Ω → ℝ}
    (hm : ∀ v, Measurable (T v)) (hi : iIndepFun T μ)
    (hd : ∀ v, μ.map (T v) = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    (∀ b : ℕ, let iv := (solve .squareGrid b).1.toRatPair
      μ.real {w | accepts square T w origin} ∈ Set.Icc (iv.1 : ℝ) (iv.2 : ℝ) ∧
      (iv.2 : ℝ) - (iv.1 : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ))) ∧
    (∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ b ≥ B,
      ((solve .squareGrid b).2 : ℝ) ≤ (1 / (2 : ℝ) ^ (-(b : ℤ))) ^ (2 + η)) :=
  theorem6_full .squareGrid hm hi hd

theorem theorem6_full_honeycomb {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Vertex → Ω → ℝ}
    (hm : ∀ v, Measurable (T v)) (hi : iIndepFun T μ)
    (hd : ∀ v, μ.map (T v) = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    (∀ b : ℕ, let iv := (solve .honeyGrid b).1.toRatPair
      μ.real {w | accepts honeycomb T w origin} ∈ Set.Icc (iv.1 : ℝ) (iv.2 : ℝ) ∧
      (iv.2 : ℝ) - (iv.1 : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ))) ∧
    (∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ b ≥ B,
      ((solve .honeyGrid b).2 : ℝ) ≤ (1 / (2 : ℝ) ^ (-(b : ℤ))) ^ (2 + η)) :=
  theorem6_full .honeyGrid hm hi hd


theorem adjacent_width {r m : ℕ} {p q : Vertex} (hp : inside r p)
    (hq : inside r q) (hr : r ≤ m) :
    intBitLen (p.1-q.1) ≤ 2*m+5 ∧ intBitLen (p.2-q.2) ≤ 2*m+5 ∧
    intBitLen (q.1+q.2) ≤ 2*m+5 := by
  obtain ⟨a,b⟩ := inside_natAbs_le hp
  obtain ⟨c,d⟩ := inside_natAbs_le hq
  unfold intBitLen
  have := bitLen_le_succ (p.1-q.1).natAbs
  have := bitLen_le_succ (p.2-q.2).natAbs
  have := bitLen_le_succ (q.1+q.2).natAbs
  omega

theorem adjacent_price (m : ℕ) (p q : Vertex) :
    neighborPasses m ≤ memNeighborCost p q * tickPrice m := by
  have h : 1 ≤ memNeighborCost p q := by unfold memNeighborCost; omega
  exact le_trans (show neighborPasses m ≤ tickPrice m by unfold tickPrice; omega)
    (Nat.le_mul_of_pos_left _ h)

theorem readKey_paid (m n : ℕ) (bs : List Bool) (h : n ≤ m) :
    (readKey m n bs).1 = (decodeKeyTicks m n bs).1 ∧
    (readKey m n bs).2 ≤ (decodeKeyTicks m n bs).2 * tickPrice m := by
  have he : (decodeKeyTicks m n bs).2 = 1+n*(m+3) := by
    induction n generalizing bs with
    | zero => simp [decodeKeyTicks]
    | succ n ih =>
      simp only [decodeKeyTicks, ih _ (by omega), Nat.succ_mul n, Nat.add_assoc]
  obtain ⟨a,b⟩ := readKey_spec m n bs h
  refine ⟨by rw [decodeKeyTicks_eq, decodeKeyCost_fst, a], ?_⟩
  rw [he, Nat.add_mul, one_mul]
  exact b.trans (Nat.add_le_add (by unfold tickPrice; omega)
    (Nat.mul_le_mul (by nlinarith) (show decodePasses m ≤ tickPrice m by unfold tickPrice; omega)))

theorem rank_paid (m k : ℕ) (h : k ≤ m) :
    (rankWrite m k).2 + 2*(m+3) ≤ encodePasses m := by
  unfold rankWrite encodePasses
  dsimp
  have a := bitLen_le_succ m
  have b := bitLen_le_succ k
  nlinarith [Nat.mul_le_mul_left (m+1) a]

theorem row_paid (m i w : ℕ) (hi : i ≤ m) (hw : w ≤ 2^m*m.factorial) :
    4*(i*(m+2)+1+bitLen w+1) ≤ rowPasses m := by
  have := weight_width m w hw
  have := Nat.mul_le_mul_right (m+2) hi
  unfold rowPasses
  omega

theorem rank_control (m i gap : ℕ) (hi : i < m) (hg : gap ≤ m) :
    shiftNat gap i ≤ m ∧
    cmpBitCost gap i + addBitCost i 1 + bitLen (shiftNat gap i) + 4 ≤ controlPasses m := by
  have h : shiftNat gap i ≤ m := by unfold shiftNat; split <;> omega
  refine ⟨h, ?_⟩
  unfold cmpBitCost addBitCost controlPasses
  nlinarith [bitLen_le_succ gap, bitLen_le_succ i, bitLen_le_succ 1,
    bitLen_le_succ (shiftNat gap i)]


theorem solve_den_pos (g : Grid) (b : ℕ) :
    0 < (solve g b).1.lo.den ∧ 0 < (solve g b).1.hi.den := by
  rw [solve_value]
  exact planeEndpointsFromBits_den_pos _ _ _

theorem trim_ranks (g : Grid) (f d : List Vertex) (es : List BEntry)
    (m : ℕ) (h : ∀ e ∈ es, e.rank ≤ m) :
    ∀ e ∈ (trimListTicks g f d es).1, e.rank ≤ m := by
  rw [trimListTicks_eq, trimListCost_fst]
  induction d generalizing es with
  | nil => cases es <;> simp [trimList]
  | cons y ys ih =>
    cases es with
    | nil => simp [trimList]
    | cons a es =>
      intro e he
      simp only [trimList, List.mem_cons] at he
      rcases he with rfl | he
      · split
        · exact h a (by simp)
        · exact Nat.zero_le _
      · exact ih es (fun z hz => h z (by simp [hz])) e he

theorem encode_paid (m : ℕ) (es : List BEntry) (h : ∀ e ∈ es, e.rank ≤ m) :
    (es.map (fun e => (rankWrite m e.rank).2 + 2*(m+3))).sum ≤
      (encodeKeyTicks m es).2 * tickPrice m := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, encodeKeyTicks, Nat.add_mul]
    rw [Nat.add_assoc _ (m*tickPrice m), ← Nat.add_mul m 3, Nat.add_comm _ ((m+3)*tickPrice m)]
    exact Nat.add_le_add ((rank_paid m e.rank (h e (by simp))).trans
      ((show encodePasses m ≤ tickPrice m by unfold tickPrice; omega).trans
        (Nat.le_mul_of_pos_left _ (by omega)))) (ih (fun z hz => h z (by simp [hz])))

theorem transition_paid (g : Grid) {r : ℕ} {d f : List Vertex} {x : Vertex}
    {tbl : List (List Bool × ℕ)} {row : List Bool × ℕ} {a : Move}
    (cut : d.reverse ++ x :: f = scan r)
    (inv : TableInv (neighbors g) origin (1+2*r*(r+1)) d (x :: f) tbl)
    (hr : row ∈ tbl) (ha : a ∈ allMoves d.length) :
    let M := 1+2*r*(r+1)
    let es := (decodeKeyTicks M d.length row.1).1
    let u := (updateListTicks g d x a es).1
    let tr := (trimListTicks g f (x::d) u).1
    4*(row.1.length+1+bitLen row.2+1) ≤ rowPasses M ∧
    (readKey M d.length row.1).2 ≤ (decodeKeyTicks M d.length row.1).2*tickPrice M ∧
    (tr.map (fun e => (rankWrite M e.rank).2 + 2*(M+3))).sum ≤
      (encodeKeyTicks M tr).2*tickPrice M := by
  intro M es u tr
  have h := congrArg List.length cut
  rw [List.length_append, List.length_reverse, List.length_cons, scan_length] at h
  have hd : d.length < M := by unfold M; omega
  refine ⟨?_, (readKey_paid M _ _ hd.le).2, encode_paid M tr ?_⟩
  · rw [inv.2.1 row hr]
    exact row_paid M _ _ hd.le (scan_table_weight_le cut inv row hr)
  · apply trim_ranks
    unfold u es
    rw [updateListTicks_eq, updateListCost_fst, decodeKeyTicks_eq, decodeKeyCost_fst]
    have hg := mem_allMoves.mp ha
    have he : ∀ e ∈ decodeKey M d.length row.1, e.rank < M := (inv.2.2.1 row hr).1
    intro e he'
    have ht := updateList_rank_le (M := M-1) (N := neighbors g) (d := d) (x := x)
      (m := a) (es := decodeKey M d.length row.1) (by omega)
      (fun z hz => by have := he z hz; omega) e he'
    omega


/-- One padded control pass for generating both labels at all gaps.
    The range, the move pairs and the length scan are sequential. -/
theorem moves_paid (m i : ℕ) (h : i ≤ m) :
    i*(2*bitLen i+3) + (i+1)*(3*bitLen (i+1)+4) +
      (allMoves i).length*(2*bitLen (i+1)+5) ≤ controlPasses m := by
  rw [allMoves_length]
  have a := bitLen_le_succ i
  have b := bitLen_le_succ (i+1)
  have c := Nat.mul_le_mul h (show 2*bitLen i+3 ≤ 2*(m+1)+3 by omega)
  have d := Nat.mul_le_mul (show i+1 ≤ m+1 by omega)
    (show 3*bitLen (i+1)+4 ≤ 3*(m+2)+4 by omega)
  have e := Nat.mul_le_mul (show 2*(i+1) ≤ 2*(m+1) by omega)
    (show 2*bitLen (i+1)+5 ≤ 2*(m+2)+5 by omega)
  unfold controlPasses
  nlinarith only [c,d,e]

/-- In particular rejection still pays for the guard branch and loop. -/
theorem branches_paid (g : Grid) (root : Vertex) (m : ℕ) (d f : List Vertex)
    (x : Vertex) (es : List BEntry) (w : ℕ) (ms : List Move) :
    (2*ms.length+1)*controlPasses m ≤
      (expandMovesTicks g root m d f x es w ms).2*tickPrice m := by
  apply Nat.mul_le_mul _ (show controlPasses m ≤ tickPrice m by unfold tickPrice; omega)
  induction ms with
  | nil => simp [expandMovesTicks]
  | cons a ms ih =>
    simp only [expandMovesTicks, List.length_cons]
    split <;> dsimp <;> omega

end RsaMoments.PlaneFullBits
