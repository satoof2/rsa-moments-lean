module
public import RsaMoments.PlaneAggregate
public import RsaMoments.PlaneDP
public import RsaMoments.PlaneCost
public import RsaMoments.FiniteClocks
import all RsaMoments.PlaneCost
import all RsaMoments.PlaneDP
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace RsaMoments.PlaneBits

open Finset MeasureTheory ProbabilityTheory
open RsaMoments.Frontier RsaMoments.PlaneCost RsaMoments.PlaneDP RsaMoments.PlaneAggregate

/-! ### Executable diamond scan construction with bit-cost tracking -/

/-- Prepend the vertices on diagonal `s = i - r` in increasing `x` order onto `acc`,
    charging signed-coordinate write cost per vertex. -/
@[expose] def buildDiagLoop (r : ℕ) (x0 y0 : ℤ) : ℕ → List Vertex × ℕ → List Vertex × ℕ
  | 0, acc => acc
  | j + 1, acc =>
      let p : Vertex := (x0 + (j : ℤ), y0 - (j : ℤ))
      let c := intBitLen p.1 + intBitLen p.2 + 2
      buildDiagLoop r x0 y0 j (p :: acc.1, acc.2 + c)

/-- Build all diagonals `0, ..., i` of the diamond of radius `r` in lexicographic `(x+y, x)` order. -/
@[expose] def buildScanLoop (r : ℕ) : ℕ → List Vertex × ℕ → List Vertex × ℕ
  | 0, acc => acc
  | i + 1, acc =>
      let k : ℕ := i / 2
      let acc' :=
        if i % 2 = 0 then
          buildDiagLoop r ((k : ℤ) - (r : ℤ)) (k : ℤ) (r + 1) acc
        else
          buildDiagLoop r ((k : ℤ) + 1 - (r : ℤ)) (k : ℤ) r acc
      buildScanLoop r i (acc'.1, acc'.2 + 2)

/-- Executable diamond scan constructor with simultaneous bit-cost tracking. -/
@[expose] def buildScanCost (r : ℕ) : List Vertex × ℕ :=
  buildScanLoop r (2 * r + 1) ([], 1)

private theorem buildDiagLoop_fst (r : ℕ) (x0 y0 : ℤ) (n : ℕ) (acc : List Vertex × ℕ) :
    (buildDiagLoop r x0 y0 n acc).1 =
      (List.range n).map (fun (j : ℕ) => (x0 + (j : ℤ), y0 - (j : ℤ))) ++ acc.1 := by
  induction n generalizing acc with
  | zero => simp [buildDiagLoop]
  | succ n ih =>
    simp only [buildDiagLoop, ih, List.range_succ, List.map_append, List.map_singleton,
      List.append_assoc, List.singleton_append]

private theorem buildDiagLoop_cost_le (r : ℕ) (x0 y0 : ℤ) (n : ℕ) (acc : List Vertex × ℕ)
    (hbound : ∀ j < n, (x0 + (j : ℤ)).natAbs ≤ r ∧ (y0 - (j : ℤ)).natAbs ≤ r) :
    (buildDiagLoop r x0 y0 n acc).2 ≤ acc.2 + n * (2 * bitLen r + 4) := by
  induction n generalizing acc with
  | zero => simp [buildDiagLoop]
  | succ n ih =>
    simp only [buildDiagLoop]
    have hlast := hbound n (Nat.lt_succ_self n)
    have hprev : ∀ j < n, (x0 + (j : ℤ)).natAbs ≤ r ∧ (y0 - (j : ℤ)).natAbs ≤ r :=
      fun j hj => hbound j (Nat.lt_succ_of_lt hj)
    have h1 := ih ((x0 + (n : ℤ), y0 - (n : ℤ)) :: acc.1,
      acc.2 + (intBitLen (x0 + (n : ℤ)) + intBitLen (y0 - (n : ℤ)) + 2)) hprev
    have hc : intBitLen (x0 + (n : ℤ)) + intBitLen (y0 - (n : ℤ)) + 2 ≤ 2 * bitLen r + 4 := by
      unfold intBitLen
      have ha := bitLen_mono hlast.1
      have hb := bitLen_mono hlast.2
      omega
    rw [Nat.succ_mul]
    omega

private def diagList (r i : ℕ) : List Vertex :=
  let k : ℕ := i / 2
  if i % 2 = 0 then
    (List.range (r + 1)).map (fun (j : ℕ) => ((k : ℤ) - (r : ℤ) + (j : ℤ), (k : ℤ) - (j : ℤ)))
  else
    (List.range r).map (fun (j : ℕ) => ((k : ℤ) + 1 - (r : ℤ) + (j : ℤ), (k : ℤ) - (j : ℤ)))

private theorem buildScanLoop_fst (r : ℕ) (m : ℕ) (acc : List Vertex × ℕ) :
    (buildScanLoop r m acc).1 = (List.range m).flatMap (diagList r) ++ acc.1 := by
  induction m generalizing acc with
  | zero => simp [buildScanLoop]
  | succ m ih =>
    simp only [buildScanLoop, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.append_assoc]
    split_ifs with h
    · rw [ih, buildDiagLoop_fst]
      simp [diagList, h]
    · rw [ih, buildDiagLoop_fst]
      simp [diagList, h]

private theorem mem_diagList_iff {r i : ℕ} (hi : i ≤ 2 * r) {p : Vertex} :
    p ∈ diagList r i ↔ inside r p ∧ p.1 + p.2 = (i : ℤ) - (r : ℤ) := by
  unfold diagList inside
  split_ifs with hev
  · simp only [List.mem_map, List.mem_range, Prod.ext_iff]
    constructor
    · rintro ⟨j, hj, hx, hy⟩
      omega
    · rintro ⟨⟨h1, h2, h3, h4⟩, hsum⟩
      refine ⟨((p.1 - p.2 + (r : ℤ)) / 2).toNat, ?_, ?_, ?_⟩ <;> omega
  · simp only [List.mem_map, List.mem_range, Prod.ext_iff]
    constructor
    · rintro ⟨j, hj, hx, hy⟩
      omega
    · rintro ⟨⟨h1, h2, h3, h4⟩, hsum⟩
      refine ⟨((p.1 - p.2 + (r : ℤ) - 1) / 2).toNat, ?_, ?_, ?_⟩ <;> omega

private theorem diagList_pairwise_prior (r i : ℕ) : (diagList r i).Pairwise prior := by
  unfold diagList
  split_ifs <;>
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun {a b} hab => by
      unfold prior before; omega

private theorem diagList_nodup (r i : ℕ) : (diagList r i).Nodup := by
  unfold diagList
  split_ifs <;>
  · refine List.nodup_range.map ?_
    intro a b h
    simp only [Prod.mk.injEq] at h
    omega

theorem buildScanCost_fst (r : ℕ) : (buildScanCost r).1 = PlaneCost.scan r := by
  have hfst : (buildScanCost r).1 = (List.range (2 * r + 1)).flatMap (diagList r) := by
    simp [buildScanCost, buildScanLoop_fst]
  have hmem : ∀ p, p ∈ (buildScanCost r).1 ↔ p ∈ PlaneCost.scan r := by
    intro p
    rw [hfst, List.mem_flatMap, PlaneCost.scan, Finset.mem_sort, mem_diamond]
    constructor
    · rintro ⟨i, hi, hp⟩
      rw [List.mem_range] at hi
      exact ((mem_diagList_iff (by omega)).mp hp).1
    · intro hp
      refine ⟨(p.1 + p.2 + (r : ℤ)).toNat, List.mem_range.mpr (by unfold inside at hp; omega), ?_⟩
      exact (mem_diagList_iff (by unfold inside at hp; omega)).mpr
        ⟨hp, by unfold inside at hp; omega⟩
  have hnd : (buildScanCost r).1.Nodup := by
    rw [hfst, List.nodup_flatMap]
    refine ⟨fun i _ => diagList_nodup r i, ?_⟩
    exact List.nodup_range.pairwise_of_forall_ne fun a ha b hb hne => by
      intro p hpa hpb
      rw [List.mem_range] at ha hb
      have sa := ((mem_diagList_iff (by omega)).mp hpa).2
      have sb := ((mem_diagList_iff (by omega)).mp hpb).2
      omega
  have hpw : (buildScanCost r).1.Pairwise prior := by
    rw [hfst, List.pairwise_flatMap]
    refine ⟨fun i _ => diagList_pairwise_prior r i, ?_⟩
    exact List.pairwise_lt_range.imp_of_mem fun {a b} ha hb hab => by
      intro p hpa q hqb
      rw [List.mem_range] at ha hb
      have sa := ((mem_diagList_iff (by omega)).mp hpa).2
      have sb := ((mem_diagList_iff (by omega)).mp hqb).2
      unfold prior before; omega
  have hperm : (buildScanCost r).1.Perm (PlaneCost.scan r) :=
    (List.perm_ext_iff_of_nodup hnd (sort_nodup ..)).mpr hmem
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => Std.Antisymm.antisymm _ _ h1 h2)
    hpw (pairwise_sort ..)

private theorem buildScanLoop_cost_le (r : ℕ) :
    ∀ (m : ℕ), m ≤ 2 * r + 1 → ∀ (acc : List Vertex × ℕ),
      (buildScanLoop r m acc).2 ≤
        acc.2 + ((List.range m).flatMap (diagList r)).length * (2 * bitLen r + 4) + 2 * m := by
  intro m
  induction m with
  | zero => intro _ acc; simp [buildScanLoop]
  | succ m ih =>
    intro hm acc
    simp only [buildScanLoop, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.length_append]
    split_ifs with hev
    · have hd := buildDiagLoop_cost_le r ((m / 2 : ℕ) - (r : ℤ)) (m / 2 : ℕ) (r + 1) acc
        (fun j hj => by omega)
      have hlen : (diagList r m).length = r + 1 := by simp [diagList, hev]
      have hih := ih (by omega)
        ((buildDiagLoop r ((m / 2 : ℕ) - (r : ℤ)) (m / 2 : ℕ) (r + 1) acc).1,
         (buildDiagLoop r ((m / 2 : ℕ) - (r : ℤ)) (m / 2 : ℕ) (r + 1) acc).2 + 2)
      rw [hlen, Nat.add_mul]
      omega
    · have hd := buildDiagLoop_cost_le r ((m / 2 : ℕ) + 1 - (r : ℤ)) (m / 2 : ℕ) r acc
        (fun j hj => by omega)
      have hlen : (diagList r m).length = r := by simp [diagList, hev]
      have hih := ih (by omega)
        ((buildDiagLoop r ((m / 2 : ℕ) + 1 - (r : ℤ)) (m / 2 : ℕ) r acc).1,
         (buildDiagLoop r ((m / 2 : ℕ) + 1 - (r : ℤ)) (m / 2 : ℕ) r acc).2 + 2)
      rw [hlen, Nat.add_mul]
      omega

theorem buildScanCost_cost_le (r : ℕ) :
    let M := 1 + 2 * r * (r + 1)
    (buildScanCost r).2 ≤ M * (2 * bitLen r + 4) + 4 * r + 3 := by
  have h1 := buildScanLoop_cost_le r (2 * r + 1) le_rfl ([], 1)
  have hlen : ((List.range (2 * r + 1)).flatMap (diagList r)).length = 1 + 2 * r * (r + 1) := by
    have heq : (buildScanCost r).1 = (List.range (2 * r + 1)).flatMap (diagList r) := by
      simp [buildScanCost, buildScanLoop_fst]
    rw [← heq, buildScanCost_fst, scan_length]
  rw [hlen] at h1
  dsimp only [buildScanCost] at h1 ⊢
  omega

/-! ### Bit-costed DP execution matching `PlaneDP` -/

/-- Bit cost of comparing two vertices. -/
@[expose] def vertexEqCost (p q : Vertex) : ℕ :=
  intBitLen p.1 + intBitLen q.1 + intBitLen p.2 + intBitLen q.2 + 2

/-- Bit cost of testing `p ∈ N q` on square/honeycomb (at most 4 neighbor comparisons). -/
@[expose] def memNeighborCost (p q : Vertex) : ℕ :=
  4 * (intBitLen p.1 + intBitLen q.1 + intBitLen p.2 + intBitLen q.2 + 4)

@[expose] def liveBoolCost (N : Vertex → Finset Vertex) (f : List Vertex) (x : Vertex) :
    Bool × ℕ :=
  match f with
  | [] => (false, 1)
  | y :: ys =>
      let (b, c) := liveBoolCost N ys x
      (decide (y ∈ N x) || b, c + memNeighborCost y x)

@[expose] def xHitBoolCost (N : Vertex → Finset Vertex) (x : Vertex) (gap : ℕ) :
    List Vertex → List BEntry → Bool × ℕ
  | y :: ys, e :: es =>
      let (b, c) := xHitBoolCost N x gap ys es
      ((e.yes && decide (x ∈ N y) && decide (e.rank < gap)) || b,
       c + memNeighborCost x y + cmpBitCost e.rank gap + 3)
  | _, _ => (false, 1)

@[expose] def updateOldCost (N : Vertex → Finset Vertex) (x : Vertex) (m : Move) :
    List Vertex → List BEntry → List BEntry × ℕ
  | y :: ys, e :: es =>
      let (us, c) := updateOldCost N x m ys es
      let e' : BEntry :=
        ⟨shiftNat m.1 e.rank, e.yes,
          e.hit || (m.2 && decide (y ∈ N x) && decide (m.1 ≤ e.rank))⟩
      (e' :: us, c + memNeighborCost y x + cmpBitCost m.1 e.rank + addBitCost e.rank 1 + 4)
  | _, _ => ([], 1)

@[expose] def updateListCost (N : Vertex → Finset Vertex) (d : List Vertex) (x : Vertex)
    (m : Move) (es : List BEntry) : List BEntry × ℕ :=
  let (xh, c1) := xHitBoolCost N x m.1 d es
  let (us, c2) := updateOldCost N x m d es
  (⟨m.1, m.2, xh⟩ :: us, c1 + c2 + bitLen m.1 + 3)

@[expose] def goodBoolCost (N : Vertex → Finset Vertex) (root : Vertex) (f : List Vertex)
    (z : Vertex) (e : BEntry) : Bool × ℕ :=
  let (lv, c) := liveBoolCost N f z
  ((!decide (z = root) || e.yes) && (!e.yes || !e.hit) && (lv || e.yes || e.hit),
   c + vertexEqCost z root + 4)

@[expose] def guardStepListCost (N : Vertex → Finset Vertex) (root x : Vertex)
    (f : List Vertex) : List Vertex → List BEntry → Bool × ℕ
  | y :: ys, e :: es =>
      let (lv, c1) := liveBoolCost N (x :: f) y
      let (gd, c2) := goodBoolCost N root f y e
      let (rest, c3) := guardStepListCost N root x f ys es
      ((if decide (y = x) || lv then gd else true) && rest,
       c1 + c2 + c3 + vertexEqCost y x + 3)
  | _, _ => (true, 1)

@[expose] def trimListCost (N : Vertex → Finset Vertex) (f : List Vertex) :
    List Vertex → List BEntry → List BEntry × ℕ
  | y :: ys, e :: es =>
      let (lv, c1) := liveBoolCost N f y
      let (rest, c2) := trimListCost N f ys es
      ((if lv then e else BEntry.zero) :: rest, c1 + c2 + bitLen e.rank + 3)
  | _, _ => ([], 1)

@[expose] def decodeKeyCost (M : ℕ) : ℕ → List Bool → List BEntry × ℕ
  | 0, _ => ([], 1)
  | n + 1, bs =>
      let (rest, c) := decodeKeyCost M n (bs.drop (M + 2))
      (decodeEntry (bs.take (M + 2)) :: rest, c + M + 3)

@[expose] def encodeKeyCost (M : ℕ) : List BEntry → List Bool × ℕ
  | [] => ([], 1)
  | e :: es =>
      let (rest, c) := encodeKeyCost M es
      (encodeEntry M e ++ rest, c + M + 3)

@[expose] def expandMovesCost (N : Vertex → Finset Vertex) (root : Vertex) (M : ℕ)
    (d f : List Vertex) (x : Vertex) (es : List BEntry) (w : ℕ) :
    List Move → List (List Bool × ℕ) × ℕ
  | [] => ([], 1)
  | m :: ms =>
      let (u, c1) := updateListCost N d x m es
      let (ok, c2) := guardStepListCost N root x f (x :: d) u
      let (rest, c_rest) := expandMovesCost N root M d f x es w ms
      if ok then
        let (tr, c3) := trimListCost N f (x :: d) u
        let (k', c4) := encodeKeyCost M tr
        ((k', w) :: rest, c1 + c2 + c3 + c4 + bitLen w + c_rest + 2)
      else
        (rest, c1 + c2 + c_rest + 2)

@[expose] def expandRowCost (N : Vertex → Finset Vertex) (root : Vertex) (M : ℕ)
    (d f : List Vertex) (x : Vertex) (row : List Bool × ℕ) : List (List Bool × ℕ) × ℕ :=
  let (es, c_dec) := decodeKeyCost M d.length row.1
  let (cands, c_mv) := expandMovesCost N root M d f x es row.2 (allMoves d.length)
  (cands, c_dec + c_mv + 2 * (d.length + 1) * (bitLen (d.length + 1) + 2) + 1)

@[expose] def stepCandidatesCost (N : Vertex → Finset Vertex) (root : Vertex) (M : ℕ)
    (d f : List Vertex) (x : Vertex) : List (List Bool × ℕ) → List (List Bool × ℕ) × ℕ
  | [] => ([], 1)
  | r :: rs =>
      let (c1, cost1) := expandRowCost N root M d f x r
      let (c2, cost2) := stepCandidatesCost N root M d f x rs
      let (res, cost_app) := appendRowsCost c1 c2
      (res, cost1 + cost2 + cost_app + 1)

@[expose] def stepTableCost (N : Vertex → Finset Vertex) (root : Vertex) (M : ℕ)
    (d f : List Vertex) (x : Vertex) (tbl : List (List Bool × ℕ)) : List (List Bool × ℕ) × ℕ :=
  let (cands, c1) := stepCandidatesCost N root M d f x tbl
  let (tbl', c2) := aggCost cands
  (tbl', c1 + c2 + 1)

@[expose] def runDPCost (N : Vertex → Finset Vertex) (root : Vertex) (M : ℕ) :
    List Vertex → List Vertex → List (List Bool × ℕ) → List (List Bool × ℕ) × ℕ
  | _, [], tbl => (tbl, 1)
  | d, x :: f, tbl =>
      let (tbl', c1) := stepTableCost N root M d f x tbl
      let (res, c2) := runDPCost N root M (x :: d) f tbl'
      (res, c1 + c2 + 1)

@[expose] def scanCountCost (N : Vertex → Finset Vertex) (r : ℕ) : ℕ × ℕ :=
  let M := 1 + 2 * r * (r + 1)
  let (ord, c_scan) := buildScanCost r
  let (tbl, c_dp) := runDPCost N origin M [] ord initTable
  match tbl with
  | [] => (0, c_scan + c_dp + 1)
  | (_, w) :: _ => (w, c_scan + c_dp + bitLen w + 1)

/-! ### Exact equivalence between costed DP and `PlaneDP` -/

private theorem liveBoolCost_fst (N : Vertex → Finset Vertex) (f : List Vertex) (x : Vertex) :
    (liveBoolCost N f x).1 = liveBool N f x := by
  induction f with
  | nil => rfl
  | cons y ys ih => simp [liveBoolCost, liveBool, ih]

private theorem xHitBoolCost_fst (N : Vertex → Finset Vertex) (x : Vertex) (gap : ℕ)
    (d : List Vertex) (es : List BEntry) :
    (xHitBoolCost N x gap d es).1 = xHitBool N x gap d es := by
  induction d generalizing es with
  | nil => cases es <;> rfl
  | cons y ys ih =>
    cases es with
    | nil => rfl
    | cons e es => simp [xHitBoolCost, xHitBool, ih]

private theorem updateOldCost_fst (N : Vertex → Finset Vertex) (x : Vertex) (m : Move)
    (d : List Vertex) (es : List BEntry) :
    (updateOldCost N x m d es).1 = updateOld N x m d es := by
  induction d generalizing es with
  | nil => cases es <;> rfl
  | cons y ys ih =>
    cases es with
    | nil => rfl
    | cons e es => simp [updateOldCost, updateOld, ih]

private theorem updateListCost_fst (N : Vertex → Finset Vertex) (d : List Vertex) (x : Vertex)
    (m : Move) (es : List BEntry) :
    (updateListCost N d x m es).1 = updateList N d x m es := by
  simp [updateListCost, updateList, xHitBoolCost_fst, updateOldCost_fst]

private theorem goodBoolCost_fst (N : Vertex → Finset Vertex) (root : Vertex) (f : List Vertex)
    (z : Vertex) (e : BEntry) :
    (goodBoolCost N root f z e).1 = goodBool N root f z e := by
  simp [goodBoolCost, goodBool, liveBoolCost_fst]

private theorem guardStepListCost_fst (N : Vertex → Finset Vertex) (root x : Vertex)
    (f xs : List Vertex) (us : List BEntry) :
    (guardStepListCost N root x f xs us).1 = guardStepList N root x f xs us := by
  induction xs generalizing us with
  | nil => cases us <;> rfl
  | cons y ys ih =>
    cases us with
    | nil => rfl
    | cons u us => simp [guardStepListCost, guardStepList, liveBoolCost_fst, goodBoolCost_fst, ih]

private theorem trimListCost_fst (N : Vertex → Finset Vertex) (f xs : List Vertex)
    (us : List BEntry) :
    (trimListCost N f xs us).1 = trimList N f xs us := by
  induction xs generalizing us with
  | nil => cases us <;> rfl
  | cons y ys ih =>
    cases us with
    | nil => rfl
    | cons u us => simp [trimListCost, trimList, liveBoolCost_fst, ih]

private theorem decodeKeyCost_fst (M n : ℕ) (bs : List Bool) :
    (decodeKeyCost M n bs).1 = decodeKey M n bs := by
  induction n generalizing bs with
  | zero => rfl
  | succ n ih => simp [decodeKeyCost, decodeKey, ih]

private theorem encodeKeyCost_fst (M : ℕ) (es : List BEntry) :
    (encodeKeyCost M es).1 = encodeKey M es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [encodeKeyCost, encodeKey, ih]

private theorem expandMovesCost_fst (N : Vertex → Finset Vertex) (root : Vertex) (M : ℕ)
    (d f : List Vertex) (x : Vertex) (es : List BEntry) (w : ℕ) (ms : List Move) :
    (expandMovesCost N root M d f x es w ms).1 =
      ms.filterMap (fun m =>
        let u := updateList N d x m es
        if guardStepList N root x f (x :: d) u then
          some (encodeKey M (trimList N f (x :: d) u), w)
        else
          none) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [expandMovesCost, List.filterMap_cons, updateListCost_fst, guardStepListCost_fst,
      trimListCost_fst, encodeKeyCost_fst, ih]
    split_ifs <;> rfl

private theorem expandRowCost_fst (N : Vertex → Finset Vertex) (root : Vertex) (M : ℕ)
    (d f : List Vertex) (x : Vertex) (row : List Bool × ℕ) :
    (expandRowCost N root M d f x row).1 = expandRow N root M d f x row := by
  simp [expandRowCost, expandRow, decodeKeyCost_fst, expandMovesCost_fst]

private theorem stepCandidatesCost_fst (N : Vertex → Finset Vertex) (root : Vertex) (M : ℕ)
    (d f : List Vertex) (x : Vertex) (tbl : List (List Bool × ℕ)) :
    (stepCandidatesCost N root M d f x tbl).1 = stepCandidates N root M d f x tbl := by
  induction tbl with
  | nil => rfl
  | cons r rs ih =>
    simp [stepCandidatesCost, stepCandidates, expandRowCost_fst, ih, appendRowsCost_append]
where
  appendRowsCost_append (xs ys : List (List Bool × ℕ)) :
      (appendRowsCost xs ys).1 = xs ++ ys := by
    induction xs with
    | nil => rfl
    | cons a l ih => cases a; simp [appendRowsCost, ih]

private theorem stepTableCost_fst (N : Vertex → Finset Vertex) (root : Vertex) (M : ℕ)
    (d f : List Vertex) (x : Vertex) (tbl : List (List Bool × ℕ)) :
    (stepTableCost N root M d f x tbl).1 = stepTable N root M agg d f x tbl := by
  simp [stepTableCost, stepTable, stepCandidatesCost_fst, agg]

private theorem runDPCost_fst (N : Vertex → Finset Vertex) (root : Vertex) (M : ℕ)
    (d f : List Vertex) (tbl : List (List Bool × ℕ)) :
    (runDPCost N root M d f tbl).1 = runDP N root M agg d f tbl := by
  induction f generalizing d tbl with
  | nil => rfl
  | cons x f ih =>
    simp [runDPCost, runDP, stepTableCost_fst, ih]

theorem scanCountCost_fst (N : Vertex → Finset Vertex) (r : ℕ) :
    (scanCountCost N r).1 = scanCount N agg r := by
  simp only [scanCountCost, scanCount, dpCount, dpTable, buildScanCost_fst, runDPCost_fst]
  cases runDP N origin (1 + 2 * r * (r + 1)) agg [] (PlaneCost.scan r) initTable <;> rfl

/-! ### Polynomial-per-state bit-cost bounds for DP execution -/

private theorem inside_natAbs_le {r : ℕ} {p : Vertex} (hp : inside r p) :
    p.1.natAbs ≤ r ∧ p.2.natAbs ≤ r := by
  unfold inside at hp
  omega

private theorem vertexEqCost_le {r : ℕ} {p q : Vertex}
    (hp : inside r p) (hq : inside r q) :
    vertexEqCost p q ≤ 4 * bitLen r + 10 := by
  have h1 := inside_natAbs_le hp
  have h2 := inside_natAbs_le hq
  unfold vertexEqCost intBitLen
  have := bitLen_mono h1.1
  have := bitLen_mono h1.2
  have := bitLen_mono h2.1
  have := bitLen_mono h2.2
  omega

private theorem memNeighborCost_le {r : ℕ} {p q : Vertex}
    (hp : inside r p) (hq : inside r q) :
    memNeighborCost p q ≤ 16 * bitLen r + 48 := by
  have h1 := inside_natAbs_le hp
  have h2 := inside_natAbs_le hq
  unfold memNeighborCost intBitLen
  have := bitLen_mono h1.1
  have := bitLen_mono h1.2
  have := bitLen_mono h2.1
  have := bitLen_mono h2.2
  omega

private theorem liveBoolCost_le {N : Vertex → Finset Vertex} {r : ℕ} {f : List Vertex} {x : Vertex}
    (hf : ∀ y ∈ f, inside r y) (hx : inside r x) :
    (liveBoolCost N f x).2 ≤ f.length * (16 * bitLen r + 48) + 1 := by
  induction f with
  | nil => simp [liveBoolCost]
  | cons y ys ih =>
    have hy := memNeighborCost_le (hf y (by simp)) hx
    have hih := ih (fun z hz => hf z (by simp [hz]))
    simp only [liveBoolCost, List.length_cons]
    rw [Nat.succ_mul]
    omega

private theorem xHitBoolCost_le {N : Vertex → Finset Vertex} {r M : ℕ}
    {x : Vertex} {gap : ℕ} {d : List Vertex} {es : List BEntry}
    (hx : inside r x) (hd : ∀ y ∈ d, inside r y) (hgap : gap ≤ M)
    (hes : ∀ e ∈ es, e.rank ≤ M) :
    (xHitBoolCost N x gap d es).2 ≤ d.length * (16 * bitLen r + 2 * bitLen M + 52) + 1 := by
  induction d generalizing es with
  | nil => cases es <;> simp [xHitBoolCost]
  | cons y ys ih =>
    cases es with
    | nil => simp [xHitBoolCost]
    | cons e es =>
      have hy := memNeighborCost_le hx (hd y (by simp))
      have hcmp : cmpBitCost e.rank gap ≤ 2 * bitLen M + 1 := by
        unfold cmpBitCost
        have := bitLen_mono (hes e (by simp))
        have := bitLen_mono hgap
        omega
      have hih := ih (es := es) (fun z hz => hd z (by simp [hz])) (fun e' he' => hes e' (by simp [he']))
      simp only [xHitBoolCost, List.length_cons]
      rw [Nat.succ_mul]
      omega

private theorem updateOldCost_le {N : Vertex → Finset Vertex} {r M : ℕ}
    {x : Vertex} {m : Move} {d : List Vertex} {es : List BEntry}
    (hx : inside r x) (hd : ∀ y ∈ d, inside r y) (hm : m.1 ≤ M)
    (hes : ∀ e ∈ es, e.rank ≤ M) :
    (updateOldCost N x m d es).2 ≤ d.length * (16 * bitLen r + 3 * bitLen M + 56) + 1 := by
  induction d generalizing es with
  | nil => cases es <;> simp [updateOldCost]
  | cons y ys ih =>
    cases es with
    | nil => simp [updateOldCost]
    | cons e es =>
      have hy := memNeighborCost_le (hd y (by simp)) hx
      have hcmp : cmpBitCost m.1 e.rank ≤ 2 * bitLen M + 1 := by
        unfold cmpBitCost
        have := bitLen_mono hm
        have := bitLen_mono (hes e (by simp))
        omega
      have hadd : addBitCost e.rank 1 ≤ bitLen M + 2 := by
        unfold addBitCost
        have := bitLen_mono (hes e (by simp))
        have : bitLen 1 = 1 := by decide
        omega
      have hih := ih (es := es) (fun z hz => hd z (by simp [hz])) (fun e' he' => hes e' (by simp [he']))
      simp only [updateOldCost, List.length_cons]
      rw [Nat.succ_mul]
      omega

private theorem updateListCost_le {N : Vertex → Finset Vertex} {r M : ℕ}
    {x : Vertex} {m : Move} {d : List Vertex} {es : List BEntry}
    (hx : inside r x) (hd : ∀ y ∈ d, inside r y) (hm : m.1 ≤ M)
    (hes : ∀ e ∈ es, e.rank ≤ M) :
    (updateListCost N d x m es).2 ≤
      d.length * (32 * bitLen r + 5 * bitLen M + 108) + bitLen M + 5 := by
  have h1 := xHitBoolCost_le (N := N) hx hd hm hes
  have h2 := updateOldCost_le (N := N) hx hd hm hes
  have h3 := bitLen_mono hm
  simp only [updateListCost]
  nlinarith

private theorem guardStepListCost_le {N : Vertex → Finset Vertex} {r : ℕ}
    {x : Vertex} {f xs : List Vertex} {us : List BEntry}
    (hx : inside r x) (hf : ∀ y ∈ f, inside r y) (hxs : ∀ y ∈ xs, inside r y) :
    (guardStepListCost N origin x f xs us).2 ≤
      xs.length * ((2 * f.length + 1) * (16 * bitLen r + 48) + 8 * bitLen r + 29) + 1 := by
  have horig : inside r origin := by simp [inside, origin]
  induction xs generalizing us with
  | nil => cases us <;> simp [guardStepListCost]
  | cons y ys ih =>
    cases us with
    | nil => simp [guardStepListCost]
    | cons u us =>
      have hy : inside r y := hxs y (by simp)
      have hxf : ∀ z ∈ x :: f, inside r z := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hx
        · exact hf z hz'
      have h1 := liveBoolCost_le (N := N) hxf hy
      have h2 := liveBoolCost_le (N := N) hf hy
      have h3 := vertexEqCost_le hy horig
      have h4 := vertexEqCost_le hy hx
      have hih := ih (us := us) (fun z hz => hxs z (by simp [hz]))
      simp only [guardStepListCost, goodBoolCost, List.length_cons] at h1 ⊢
      rw [Nat.succ_mul]
      nlinarith

private theorem trimListCost_le {N : Vertex → Finset Vertex} {r M : ℕ}
    {f xs : List Vertex} {us : List BEntry}
    (hf : ∀ y ∈ f, inside r y) (hxs : ∀ y ∈ xs, inside r y)
    (hus : ∀ e ∈ us, e.rank ≤ M + 1) :
    (trimListCost N f xs us).2 ≤
      xs.length * (f.length * (16 * bitLen r + 48) + bitLen (M + 1) + 4) + 1 := by
  induction xs generalizing us with
  | nil => cases us <;> simp [trimListCost]
  | cons y ys ih =>
    cases us with
    | nil => simp [trimListCost]
    | cons u us =>
      have h1 := liveBoolCost_le (N := N) hf (hxs y (by simp))
      have h2 := bitLen_mono (hus u (by simp))
      have hih := ih (us := us) (fun z hz => hxs z (by simp [hz])) (fun e he => hus e (by simp [he]))
      simp only [trimListCost, List.length_cons]
      rw [Nat.succ_mul]
      omega

private theorem decodeKeyCost_le (M n : ℕ) (bs : List Bool) :
    (decodeKeyCost M n bs).2 ≤ n * (M + 3) + 1 := by
  induction n generalizing bs with
  | zero => simp [decodeKeyCost]
  | succ n ih =>
    simp only [decodeKeyCost]
    have := ih (bs.drop (M + 2))
    rw [Nat.succ_mul]
    omega

private theorem encodeKeyCost_le (M : ℕ) (es : List BEntry) :
    (encodeKeyCost M es).2 ≤ es.length * (M + 3) + 1 := by
  induction es with
  | nil => simp [encodeKeyCost]
  | cons e es ih =>
    simp only [encodeKeyCost, List.length_cons]
    rw [Nat.succ_mul]
    omega

private theorem updateList_rank_le {N : Vertex → Finset Vertex} {M : ℕ}
    {d : List Vertex} {x : Vertex} {m : Move} {es : List BEntry}
    (hm : m.1 ≤ M) (hes : ∀ e ∈ es, e.rank ≤ M) :
    ∀ e ∈ updateList N d x m es, e.rank ≤ M + 1 := by
  intro e he
  simp only [updateList, List.mem_cons] at he
  rcases he with rfl | he'
  · dsimp only; omega
  · induction d generalizing es with
    | nil => cases es <;> simp [updateOld] at he'
    | cons y ys ih =>
      cases es with
      | nil => simp [updateOld] at he'
      | cons e0 es0 =>
        simp only [updateOld, List.mem_cons] at he'
        rcases he' with rfl | he''
        · dsimp only [shiftNat]
          have := hes e0 (by simp)
          split_ifs <;> omega
        · exact ih (fun e' h => hes e' (by simp [h])) he''

private theorem expandRowCost_le {N : Vertex → Finset Vertex} {r : ℕ}
    {d f : List Vertex} {x : Vertex} {row : List Bool × ℕ}
    (cut : d.reverse ++ x :: f = PlaneCost.scan r)
    (hrow_rank : ∀ e ∈ decodeKey (1 + 2 * r * (r + 1)) d.length row.1, e.rank < 1 + 2 * r * (r + 1))
    (hrow_w : row.2 ≤ 2 ^ (1 + 2 * r * (r + 1)) * (1 + 2 * r * (r + 1)).factorial) :
    let M := 1 + 2 * r * (r + 1)
    (expandRowCost N origin M d f x row).2 ≤ 1500 * M ^ 4 := by
  dsimp only
  set M := 1 + 2 * r * (r + 1)
  have hM_pos : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hM3 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have hM4 : M ^ 3 ≤ M ^ 4 := by nlinarith
  have hr_le_M : r ≤ M := by dsimp only [M]; nlinarith
  have hcut_len := congrArg List.length cut
  rw [List.length_append, List.length_reverse, List.length_cons, scan_length] at hcut_len
  have hd_le : d.length + 1 ≤ M := by omega
  have hf_le : f.length ≤ M := by omega
  have hmem_scan : ∀ v ∈ d.reverse ++ x :: f, inside r v := by
    intro v hv
    rw [cut, PlaneCost.scan, Finset.mem_sort, mem_diamond] at hv
    exact hv
  have hx_in : inside r x := hmem_scan x (by simp)
  have hd_in : ∀ y ∈ d, inside r y := fun y hy =>
    hmem_scan y (List.mem_append_left _ (List.mem_reverse.mpr hy))
  have hf_in : ∀ y ∈ f, inside r y := fun y hy =>
    hmem_scan y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
  have hxd_in : ∀ y ∈ x :: d, inside r y := fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx_in
    · exact hd_in y hy'
  have hbr : bitLen r ≤ M + 1 := (bitLen_le_succ r).trans (by omega)
  have hbM : bitLen M ≤ M + 1 := bitLen_le_succ M
  have hbM1 : bitLen (M + 1) ≤ M + 2 := bitLen_le_succ (M + 1)
  have hbw : bitLen row.2 ≤ M * M + 2 * M + 2 :=
    (bitLen_mono hrow_w).trans (bitLen_two_pow_mul_factorial_sq M)
  have hmove_bound : ∀ ms : List Move, (∀ m ∈ ms, m.1 ≤ d.length) →
      (expandMovesCost N origin M d f x (decodeKey M d.length row.1) row.2 ms).2 ≤
        ms.length * (700 * M ^ 3) + 1 := by
    intro ms hms
    induction ms with
    | nil => simp [expandMovesCost]
    | cons m ms ih =>
      have hm_le : m.1 ≤ M := (hms m (by simp)).trans (by omega)
      have hes_le : ∀ e ∈ decodeKey M d.length row.1, e.rank ≤ M :=
        fun e he => (hrow_rank e he).le
      have hc1 := updateListCost_le (N := N) hx_in hd_in hm_le hes_le
      have hc2 := guardStepListCost_le (N := N)
        (us := (updateListCost N d x m (decodeKey M d.length row.1)).1) hx_in hf_in hxd_in
      have hu_rank : ∀ e ∈ (updateListCost N d x m (decodeKey M d.length row.1)).1,
          e.rank ≤ M + 1 := by
        rw [updateListCost_fst]
        exact updateList_rank_le hm_le hes_le
      have hc3 := trimListCost_le (N := N) hf_in hxd_in hu_rank
      have htr_len : (trimListCost N f (x :: d)
          (updateListCost N d x m (decodeKey M d.length row.1)).1).1.length = (x :: d).length := by
        rw [trimListCost_fst, updateListCost_fst]
        exact trimList_length N f (updateList_length N d x m (decodeKey_length M d.length row.1))
      have hc4 := encodeKeyCost_le M
        (trimListCost N f (x :: d) (updateListCost N d x m (decodeKey M d.length row.1)).1).1
      rw [htr_len] at hc4
      have hih := ih (fun m' hm' => hms m' (by simp [hm']))
      have h1_le : (updateListCost N d x m (decodeKey M d.length row.1)).2 ≤ 200 * M ^ 3 := by
        have hmul : d.length * (32 * bitLen r + 5 * bitLen M + 108) ≤ M * (37 * M + 145) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hpoly : M * (37 * M + 145) + bitLen M + 5 ≤ 200 * M ^ 3 := by
          nlinarith only [hM_pos, hM2, hM3, hbM]
        omega
      have h2_le : (guardStepListCost N origin x f (x :: d)
          (updateListCost N d x m (decodeKey M d.length row.1)).1).2 ≤ 300 * M ^ 3 := by
        have hinner : (2 * f.length + 1) * (16 * bitLen r + 48) ≤ (2 * M + 1) * (16 * M + 64) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hinner2 : (2 * f.length + 1) * (16 * bitLen r + 48) + 8 * bitLen r + 29 ≤
            290 * M ^ 2 := by nlinarith only [hinner, hbr, hM_pos, hM2]
        have houter : (x :: d).length *
            ((2 * f.length + 1) * (16 * bitLen r + 48) + 8 * bitLen r + 29) ≤ M * (290 * M ^ 2) :=
          Nat.mul_le_mul (by simpa using hd_le) hinner2
        have hpoly : M * (290 * M ^ 2) + 1 ≤ 300 * M ^ 3 := by
          have : M * (290 * M ^ 2) = 290 * M ^ 3 := by ring
          nlinarith only [this, hM_pos, hM2, hM3]
        omega
      have h3_le : (trimListCost N f (x :: d)
          (updateListCost N d x m (decodeKey M d.length row.1)).1).2 ≤ 100 * M ^ 3 := by
        have hinner : f.length * (16 * bitLen r + 48) ≤ M * (16 * M + 64) :=
          Nat.mul_le_mul hf_le (by omega)
        have hinner2 : f.length * (16 * bitLen r + 48) + bitLen (M + 1) + 4 ≤ 90 * M ^ 2 := by
          nlinarith only [hinner, hbM1, hM_pos, hM2]
        have houter : (x :: d).length * (f.length * (16 * bitLen r + 48) + bitLen (M + 1) + 4) ≤
            M * (90 * M ^ 2) :=
          Nat.mul_le_mul (by simpa using hd_le) hinner2
        have hpoly : M * (90 * M ^ 2) + 1 ≤ 100 * M ^ 3 := by
          have : M * (90 * M ^ 2) = 90 * M ^ 3 := by ring
          nlinarith only [this, hM_pos, hM2, hM3]
        omega
      have h4_le : (encodeKeyCost M (trimListCost N f (x :: d)
          (updateListCost N d x m (decodeKey M d.length row.1)).1).1).2 ≤ 10 * M ^ 3 := by
        have hmul : (x :: d).length * (M + 3) ≤ M * (M + 3) :=
          Nat.mul_le_mul_right _ (by simpa using hd_le)
        have hpoly : M * (M + 3) + 1 ≤ 10 * M ^ 3 := by nlinarith only [hM_pos, hM2, hM3]
        omega
      have hbw_le : bitLen row.2 ≤ 10 * M ^ 3 := by nlinarith only [hbw, hM_pos, hM2, hM3]
      simp only [expandMovesCost, List.length_cons]
      rw [Nat.succ_mul]
      split_ifs <;> omega
  have hdec := decodeKeyCost_le M d.length row.1
  have hmv := hmove_bound (allMoves d.length) (fun m hm => mem_allMoves.mp hm)
  rw [allMoves_length] at hmv
  have hmv_le : (expandMovesCost N origin M d f x (decodeKey M d.length row.1) row.2
      (allMoves d.length)).2 ≤ 1400 * M ^ 4 + 1 := by
    have hmul : 2 * (d.length + 1) * (700 * M ^ 3) ≤ (2 * M) * (700 * M ^ 3) :=
      Nat.mul_le_mul_right _ (by omega)
    have heq : (2 * M) * (700 * M ^ 3) = 1400 * M ^ 4 := by ring
    omega
  have hdec_le : (decodeKeyCost M d.length row.1).2 ≤ 10 * M ^ 4 := by
    have : d.length * (M + 3) ≤ M * (M + 3) := Nat.mul_le_mul_right _ (by omega)
    have hpoly : M * (M + 3) + 1 ≤ 10 * M ^ 4 := by nlinarith only [hM_pos, hM2, hM3, hM4]
    omega
  have hall_le : 2 * (d.length + 1) * (bitLen (d.length + 1) + 2) ≤ 20 * M ^ 4 := by
    have h1 : bitLen (d.length + 1) ≤ M + 1 := (bitLen_mono hd_le).trans hbM
    have h2 : 2 * (d.length + 1) * (bitLen (d.length + 1) + 2) ≤ (2 * M) * (M + 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hpoly : (2 * M) * (M + 3) ≤ 20 * M ^ 4 := by nlinarith only [hM_pos, hM2, hM3, hM4]
    omega
  simp only [expandRowCost, decodeKeyCost_fst]
  have hfin : 10 * M ^ 4 + (1400 * M ^ 4 + 1) + 20 * M ^ 4 + 1 ≤ 1500 * M ^ 4 := by
    nlinarith only [hM_pos, hM2, hM3, hM4]
  omega

private theorem appendRowsCost_le_simple {w W : ℕ} {xs ys : List (List Bool × ℕ)}
    (hlen : ∀ r ∈ xs, r.1.length = w) (hw : ∀ r ∈ xs, r.2 ≤ W) :
    (appendRowsCost xs ys).2 ≤ xs.length * (w + bitLen W + 2) + 1 := by
  induction xs with
  | nil => simp [appendRowsCost]
  | cons r rs ih =>
    cases r with
    | mk k v =>
      have hk : k.length = w := hlen (k, v) (by simp)
      have hbv : bitLen v ≤ bitLen W := bitLen_mono (hw (k, v) (by simp))
      have hih := ih (fun r' hr' => hlen r' (by simp [hr'])) (fun r' hr' => hw r' (by simp [hr']))
      simp only [appendRowsCost, List.length_cons, hk]
      rw [Nat.succ_mul]
      omega

private theorem stepCandidatesCost_le {N : Vertex → Finset Vertex} {r : ℕ}
    {d f : List Vertex} {x : Vertex} {tbl : List (List Bool × ℕ)}
    (cut : d.reverse ++ x :: f = PlaneCost.scan r)
    (inv : TableInv N origin (1 + 2 * r * (r + 1)) d (x :: f) tbl) :
    let M := 1 + 2 * r * (r + 1)
    (stepCandidatesCost N origin M d f x tbl).2 ≤ tbl.length * (1600 * M ^ 4) + 1 := by
  dsimp only
  set M := 1 + 2 * r * (r + 1)
  have hM_pos : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hM3 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have hM4 : M ^ 3 ≤ M ^ 4 := by nlinarith
  have hcut_len := congrArg List.length cut
  rw [List.length_append, List.length_reverse, List.length_cons, scan_length] at hcut_len
  have hd_le : d.length + 1 ≤ M := by omega
  have hW_tbl : ∀ row ∈ tbl, row.2 ≤ 2 ^ M * M.factorial := scan_table_weight_le cut inv
  have hrank_tbl : ∀ row ∈ tbl, ∀ e ∈ decodeKey M d.length row.1, e.rank < M :=
    fun row hrow => (inv.2.2.1 row hrow).1
  suffices ∀ (rows : List (List Bool × ℕ)),
      (∀ row ∈ rows, ∀ e ∈ decodeKey M d.length row.1, e.rank < M) →
      (∀ row ∈ rows, row.2 ≤ 2 ^ M * M.factorial) →
      (stepCandidatesCost N origin M d f x rows).2 ≤ rows.length * (1600 * M ^ 4) + 1 by
    exact this tbl hrank_tbl hW_tbl
  intro rows
  induction rows with
  | nil => intro _ _; simp [stepCandidatesCost]
  | cons row rs ih =>
    intro hrank hw
    have hc1 := expandRowCost_le (N := N) cut (hrank row (by simp)) (hw row (by simp))
    have hih := ih (fun r' h => hrank r' (by simp [h])) (fun r' h => hw r' (by simp [h]))
    have hlen_c1 : ∀ c ∈ (expandRowCost N origin M d f x row).1,
        c.1.length = (x :: d).length * (M + 2) := by
      intro c hc
      rw [expandRowCost_fst] at hc
      have hc' : c ∈ stepCandidates N origin M d f x [row] := by
        simpa [stepCandidates] using hc
      exact stepCandidates_key_length N origin M d f x [row] c hc'
    have hw_c1 : ∀ c ∈ (expandRowCost N origin M d f x row).1, c.2 ≤ 2 ^ M * M.factorial := by
      intro c hc
      rw [expandRowCost_fst] at hc
      have hc' : c ∈ stepCandidates N origin M d f x [row] := by
        simpa [stepCandidates] using hc
      exact stepCandidates_weight_le N origin M d f x [row]
        (fun r' hr' => by rw [List.mem_singleton.mp hr']; exact hw row (by simp))
        c hc'
    have happ := appendRowsCost_le_simple
      (ys := (stepCandidatesCost N origin M d f x rs).1) hlen_c1 hw_c1
    have hcard_c1 : (expandRowCost N origin M d f x row).1.length ≤ 2 * M := by
      rw [expandRowCost_fst]
      exact (expandRow_length_le N origin M d f x row).trans (by omega)
    have hbw : bitLen (2 ^ M * M.factorial) ≤ 5 * M ^ 2 := by
      have := bitLen_two_pow_mul_factorial_sq M
      nlinarith
    have hkey_le : (x :: d).length * (M + 2) ≤ 3 * M ^ 2 := by
      have : (x :: d).length * (M + 2) ≤ M * (M + 2) :=
        Nat.mul_le_mul_right _ (by simpa using hd_le)
      nlinarith
    have happ_le : (appendRowsCost (expandRowCost N origin M d f x row).1
        (stepCandidatesCost N origin M d f x rs).1).2 ≤ 30 * M ^ 4 := by
      have hmul : (expandRowCost N origin M d f x row).1.length *
          ((x :: d).length * (M + 2) + bitLen (2 ^ M * M.factorial) + 2) ≤
          (2 * M) * (10 * M ^ 2) :=
        Nat.mul_le_mul hcard_c1 (by nlinarith)
      have heq : (2 * M) * (10 * M ^ 2) = 20 * M ^ 3 := by ring
      nlinarith
    simp only [stepCandidatesCost, List.length_cons]
    rw [Nat.succ_mul]
    change (expandRowCost N origin M d f x row).2 ≤ 1500 * M ^ 4 at hc1
    have hsum_step : 1500 * M ^ 4 + 30 * M ^ 4 + 1 ≤ 1600 * M ^ 4 := by
      nlinarith only [hM_pos, hM2, hM3, hM4]
    omega

private theorem stepTableCost_le {N : Vertex → Finset Vertex}
    (lat : N = square ∨ N = honeycomb) {r : ℕ}
    {d f : List Vertex} {x : Vertex} {tbl : List (List Bool × ℕ)}
    (cut : d.reverse ++ x :: f = PlaneCost.scan r)
    (inv : TableInv N origin (1 + 2 * r * (r + 1)) d (x :: f) tbl) :
    let M := 1 + 2 * r * (r + 1)
    (stepTableCost N origin M d f x tbl).2 ≤ (4 * M) ^ (r + 2) * (2500 * M ^ 5) := by
  dsimp only
  set M := 1 + 2 * r * (r + 1)
  set S := (4 * M) ^ (r + 2)
  have hM_pos : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hM3 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have hM4 : M ^ 3 ≤ M ^ 4 := by nlinarith
  have hM5 : M ^ 4 ≤ M ^ 5 := by nlinarith
  have hS_pos : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
  have hcut_len := congrArg List.length cut
  rw [List.length_append, List.length_reverse, List.length_cons, scan_length] at hcut_len
  have hd_le : (x :: d).length ≤ M := by simp only [List.length_cons]; omega
  have hnd_cut : (d.reverse ++ x :: f).Nodup := by rw [cut]; exact sort_nodup ..
  have hcut' : (x :: d).reverse ++ f = PlaneCost.scan r := by
    simpa [List.reverse_cons, List.append_assoc] using cut
  have hnd_xd : (x :: d).Nodup :=
    List.nodup_reverse.mp (List.nodup_append.mp (by rw [hcut']; exact sort_nodup ..)).1
  have inv' : TableInv N origin M (x :: d) f (stepTable N origin M agg d f x tbl) :=
    tableInv_step (symmetric lat) agg_spec hnd_xd hd_le inv
  have hcands_cost := stepCandidatesCost_le cut inv
  have htbl_len : tbl.length ≤ S := scan_table_length lat cut inv
  have hc1_le : (stepCandidatesCost N origin M d f x tbl).2 ≤ S * (1600 * M ^ 4) + 1 :=
    hcands_cost.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ htbl_len) 1)
  set cands := (stepCandidatesCost N origin M d f x tbl).1
  have hcands_eq : cands = stepCandidates N origin M d f x tbl :=
    stepCandidatesCost_fst N origin M d f x tbl
  have hcands_len : cands.length ≤ S * (2 * M) := by
    rw [hcands_eq]; exact scan_stepCandidates_length lat cut inv
  have hcands_klen : ∀ c ∈ cands, c.1.length = (x :: d).length * (M + 2) := by
    rw [hcands_eq]; exact stepCandidates_key_length N origin M d f x tbl
  have hcands_sum : ∀ k, ((cands.filter (fun c => c.1 == k)).map Prod.snd).sum ≤
      2 ^ M * M.factorial := by
    intro k
    by_cases hk : k ∈ cands.map Prod.fst
    · have hk' : k ∈ (agg cands).map Prod.fst :=
        ((agg_spec ((x :: d).length * (M + 2)) cands hcands_klen).2.1 k).mpr hk
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hk'
      have hv := (agg_spec ((x :: d).length * (M + 2)) cands hcands_klen).2.2 row.1 row.2 hrow
      rw [← hv]
      have hrow' : row ∈ stepTable N origin M agg d f x tbl := by
        simpa [stepTable, hcands_eq] using hrow
      exact scan_table_weight_le hcut' inv' row hrow'
    · have hfilt : cands.filter (fun c => c.1 == k) = [] := by
        rw [List.filter_eq_nil_iff]
        intro c hc heq
        exact hk (List.mem_map.mpr ⟨c, hc, beq_iff_eq.mp heq⟩)
      rw [hfilt]; simp
  have hagg_c := aggCost_cost_le hcands_klen hcands_sum
  have hw_le : (x :: d).length * (M + 2) ≤ 3 * M ^ 2 := by
    have : (x :: d).length * (M + 2) ≤ M * (M + 2) := Nat.mul_le_mul_right _ hd_le
    nlinarith
  have hbw : bitLen (2 ^ M * M.factorial) ≤ 5 * M ^ 2 := by
    have := bitLen_two_pow_mul_factorial_sq M
    nlinarith
  have hfac1 : (x :: d).length * (M + 2) + 1 ≤ 4 * M ^ 2 := by nlinarith
  have hfac2 : 3 * ((x :: d).length * (M + 2)) + 3 * bitLen (2 ^ M * M.factorial) + 16 ≤
      40 * M ^ 2 := by nlinarith
  have hagg_le : (aggCost cands).2 ≤ S * (320 * M ^ 5) + 1 := by
    have hmul1 : cands.length * ((x :: d).length * (M + 2) + 1) ≤ (S * (2 * M)) * (4 * M ^ 2) :=
      Nat.mul_le_mul hcands_len hfac1
    have hmul2 : cands.length * ((x :: d).length * (M + 2) + 1) *
        (3 * ((x :: d).length * (M + 2)) + 3 * bitLen (2 ^ M * M.factorial) + 16) ≤
        ((S * (2 * M)) * (4 * M ^ 2)) * (40 * M ^ 2) :=
      Nat.mul_le_mul hmul1 hfac2
    have heq : ((S * (2 * M)) * (4 * M ^ 2)) * (40 * M ^ 2) = S * (320 * M ^ 5) := by ring
    omega
  have hc1_le5 : S * (1600 * M ^ 4) ≤ S * (1600 * M ^ 5) :=
    Nat.mul_le_mul_left S (by nlinarith)
  simp only [stepTableCost]
  dsimp only [cands] at hagg_le
  have hsum5 : S * (1600 * M ^ 5) + S * (320 * M ^ 5) + S * (580 * M ^ 5) = S * (2500 * M ^ 5) := by
    ring
  have : 3 ≤ S * (580 * M ^ 5) := by
    calc 3 ≤ 1 * (580 * 1) := by decide
      _ ≤ S * (580 * M ^ 5) := Nat.mul_le_mul hS_pos (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ hM_pos))
  omega

private theorem runDPCost_le {N : Vertex → Finset Vertex}
    (lat : N = square ∨ N = honeycomb) {r : ℕ} :
    ∀ (f d : List Vertex) (tbl : List (List Bool × ℕ)),
      d.reverse ++ f = PlaneCost.scan r →
      TableInv N origin (1 + 2 * r * (r + 1)) d f tbl →
      let M := 1 + 2 * r * (r + 1)
      (runDPCost N origin M d f tbl).2 ≤
        f.length * ((4 * M) ^ (r + 2) * (2500 * M ^ 5) + 1) + 1 := by
  intro f
  induction f with
  | nil => intro d tbl _ _; simp [runDPCost]
  | cons x f ih =>
    intro d tbl cut inv
    set M := 1 + 2 * r * (r + 1)
    have hstep := stepTableCost_le lat cut inv
    have hcut' : (x :: d).reverse ++ f = PlaneCost.scan r := by
      simpa [List.reverse_cons, List.append_assoc] using cut
    have hcut_len := congrArg List.length hcut'
    rw [List.length_append, List.length_reverse, scan_length] at hcut_len
    have hd_le : (x :: d).length ≤ M := by omega
    have hnd_xd : (x :: d).Nodup :=
      List.nodup_reverse.mp (List.nodup_append.mp (by rw [hcut']; exact sort_nodup ..)).1
    have inv' : TableInv N origin M (x :: d) f (stepTableCost N origin M d f x tbl).1 := by
      rw [stepTableCost_fst]
      exact tableInv_step (symmetric lat) agg_spec hnd_xd hd_le inv
    have hih := ih (x :: d) (stepTableCost N origin M d f x tbl).1 hcut' inv'
    dsimp only at hstep hih ⊢
    simp only [runDPCost, List.length_cons]
    rw [Nat.succ_mul]
    dsimp only [M] at hstep hih ⊢
    omega

theorem scanCountCost_cost_le {N : Vertex → Finset Vertex}
    (lat : N = square ∨ N = honeycomb) (r : ℕ) :
    let M := 1 + 2 * r * (r + 1)
    (scanCountCost N r).2 ≤ (4 * M) ^ (r + 2) * (3000 * M ^ 6) := by
  dsimp only
  set M := 1 + 2 * r * (r + 1)
  set S := (4 * M) ^ (r + 2)
  have hM_pos : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hM3 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have hM4 : M ^ 3 ≤ M ^ 4 := by nlinarith
  have hM5 : M ^ 4 ≤ M ^ 5 := by nlinarith
  have hM6 : M ^ 5 ≤ M ^ 6 := by nlinarith
  have hS_pos : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
  have hscan_c := buildScanCost_cost_le r
  change (buildScanCost r).2 ≤ M * (2 * bitLen r + 4) + 4 * r + 3 at hscan_c
  have hr_le_M : r ≤ M := by dsimp only [M]; nlinarith
  have hbr : bitLen r ≤ M + 1 := (bitLen_le_succ r).trans (by omega)
  have hscan_le : (buildScanCost r).2 ≤ 20 * M ^ 2 := by
    have h1 : M * (2 * bitLen r + 4) ≤ M * (2 * M + 6) := Nat.mul_le_mul_left M (by omega)
    have h2 : M * (2 * M + 6) = 2 * M ^ 2 + 6 * M := by ring
    omega
  have hdp := runDPCost_le lat (buildScanCost r).1 [] initTable
    (by simp [buildScanCost_fst]) (tableInv_init N origin M (buildScanCost r).1)
  dsimp only at hdp
  have hord_len : (buildScanCost r).1.length = M := by
    rw [buildScanCost_fst, scan_length]
  rw [hord_len] at hdp
  have hdp_le : (runDPCost N origin M [] (buildScanCost r).1 initTable).2 ≤
      S * (2500 * M ^ 6) + M + 1 := by
    have : M * (S * (2500 * M ^ 5) + 1) = S * (2500 * M ^ 6) + M := by ring
    dsimp only [M, S] at hdp this ⊢
    omega
  have hw_out : ∀ k w, (k, w) ∈ (runDPCost N origin M [] (buildScanCost r).1 initTable).1 →
      bitLen w ≤ 5 * M ^ 2 := by
    intro k w hmem
    rw [runDPCost_fst, buildScanCost_fst] at hmem
    have inv_end : TableInv N origin M (PlaneCost.scan r).reverse []
        (runDP N origin M agg [] (PlaneCost.scan r) initTable) :=
      tableInv_dpTable (symmetric lat) agg_spec (sort_nodup ..) (scan_length r).le
    have hle : w ≤ 2 ^ M * M.factorial :=
      scan_table_weight_le (by rw [List.reverse_reverse, List.append_nil]) inv_end (k, w) hmem
    have := (bitLen_mono hle).trans (bitLen_two_pow_mul_factorial_sq M)
    nlinarith
  have hSM6 : M ^ 2 ≤ S * M ^ 6 := by
    calc M ^ 2 = 1 * M ^ 2 := (Nat.one_mul _).symm
      _ ≤ S * M ^ 6 := Nat.mul_le_mul hS_pos (by omega)
  have hS3000 : S * (2500 * M ^ 6) + S * (500 * M ^ 6) = S * (3000 * M ^ 6) := by ring
  simp only [scanCountCost]
  cases htbl : (runDPCost N origin M [] (buildScanCost r).1 initTable).1 with
  | nil =>
    dsimp only
    change (buildScanCost r).2 + (runDPCost N origin M [] (buildScanCost r).1 initTable).2 + 1 ≤
      S * (3000 * M ^ 6)
    have : 20 * M ^ 2 + M + 2 ≤ S * (500 * M ^ 6) := by nlinarith
    omega
  | cons row rest =>
    cases row with
    | mk k w =>
      dsimp only
      change (buildScanCost r).2 + (runDPCost N origin M [] (buildScanCost r).1 initTable).2 +
        bitLen w + 1 ≤ S * (3000 * M ^ 6)
      have hbw : bitLen w ≤ 5 * M ^ 2 := hw_out k w (by rw [htbl]; simp)
      have : 20 * M ^ 2 + M + 2 + 5 * M ^ 2 ≤ S * (500 * M ^ 6) := by nlinarith
      omega

/-! ### Factorial, power, and rational interval output with bit-cost tracking -/

/-- Compute `n!` with simultaneous schoolbook multiplication bit-cost tracking. -/
@[expose] def factCost : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 =>
      let (f, c) := factCost n
      ((n + 1) * f, c + mulBitCost (n + 1) f)

theorem factCost_fst (n : ℕ) : (factCost n).1 = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => simp [factCost, ih, Nat.factorial_succ]

theorem factCost_cost_le (n : ℕ) :
    (factCost n).2 ≤ n * (bitLen n * (n * bitLen n + 1) + 1) + 1 := by
  induction n with
  | zero => simp [factCost]
  | succ n ih =>
    simp only [factCost, factCost_fst]
    have h1 : mulBitCost (n + 1) n.factorial ≤ bitLen (n + 1) * ((n + 1) * bitLen (n + 1) + 1) + 1 := by
      unfold mulBitCost
      have hfac := bitLen_factorial_le n
      have hbl : bitLen n ≤ bitLen (n + 1) := bitLen_mono (Nat.le_succ n)
      have hprod : n * bitLen n ≤ (n + 1) * bitLen (n + 1) :=
        Nat.mul_le_mul (Nat.le_succ n) hbl
      have : bitLen (n + 1) * bitLen n.factorial ≤ bitLen (n + 1) * ((n + 1) * bitLen (n + 1) + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    have hih' : n * (bitLen n * (n * bitLen n + 1) + 1) ≤
        n * (bitLen (n + 1) * ((n + 1) * bitLen (n + 1) + 1) + 1) := by
      have hbl : bitLen n ≤ bitLen (n + 1) := bitLen_mono (Nat.le_succ n)
      have hprod : n * bitLen n ≤ (n + 1) * bitLen (n + 1) :=
        Nat.mul_le_mul (Nat.le_succ n) hbl
      have hmul : bitLen n * (n * bitLen n + 1) ≤ bitLen (n + 1) * ((n + 1) * bitLen (n + 1) + 1) :=
        Nat.mul_le_mul hbl (by omega)
      exact Nat.mul_le_mul_left n (by omega)
    rw [Nat.succ_mul]
    omega

/-- Compute `a ^ n` with simultaneous schoolbook multiplication bit-cost tracking. -/
@[expose] def powCost (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | n + 1 =>
      let (p, c) := powCost a n
      (a * p, c + mulBitCost a p)

theorem powCost_fst (a n : ℕ) : (powCost a n).1 = a ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [powCost, ih, pow_succ, mul_comm]

theorem powCost_cost_le (a n : ℕ) :
    (powCost a n).2 ≤ n * (bitLen a * (n * bitLen a + 1) + 1) + 1 := by
  induction n with
  | zero => simp [powCost]
  | succ n ih =>
    simp only [powCost, powCost_fst]
    have hp : bitLen (a ^ n) ≤ (n + 1) * bitLen a + 1 :=
      (bitLen_pow_le a n).trans (by
        have : n * bitLen a ≤ (n + 1) * bitLen a := Nat.mul_le_mul_right _ (Nat.le_succ n)
        omega)
    have hmul : mulBitCost a (a ^ n) ≤ bitLen a * ((n + 1) * bitLen a + 1) + 1 := by
      unfold mulBitCost
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hp) 1
    have hih' : n * (bitLen a * (n * bitLen a + 1) + 1) ≤
        n * (bitLen a * ((n + 1) * bitLen a + 1) + 1) := by
      have : n * bitLen a ≤ (n + 1) * bitLen a := Nat.mul_le_mul_right _ (Nat.le_succ n)
      exact Nat.mul_le_mul_left n (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 1)
    rw [Nat.succ_mul]
    omega

/-- Bit cost of forming and normalizing `a / b ± c / d` as exact reduced rationals
    (cross-multiplication, addition/subtraction, and quadratic Euclidean GCD reduction). -/
@[expose] def ratEndpointsCost (a b c d : ℕ) : ℕ :=
  let n1 := a * d
  let n2 := c * b
  let den := b * d
  2 * (mulBitCost a d + mulBitCost c b + mulBitCost b d +
       addBitCost n1 n2 + (bitLen (n1 + n2) + bitLen den + 1) ^ 2 + 1)

/-- Complete deterministic Theorem 6 algorithm: given lattice `N`, degree bound `D`,
    and precision parameter `b` (`ε = 2^(-b)`), computes an exact rational enclosure
    `(lo, hi) : ℚ × ℚ` together with its total bit-operation cost. -/
@[expose] def planeIntervalCost (N : Vertex → Finset Vertex) (D b : ℕ) : (ℚ × ℚ) × ℕ :=
  let (n, c_rad) := searchRadiusCost D b
  let r := n + 1
  let M := 1 + 2 * r * (r + 1)
  let (count, c_dp) := scanCountCost N r
  let (mFac, c_mfac) := factCost M
  let (pD, c_pow) := powCost (D - 1) n
  let errNum := D * pD
  let c_en := mulBitCost D pD
  let (n2Fac, c_n2fac) := factCost (n + 2)
  let c_rat := ratEndpointsCost count mFac errNum n2Fac
  let centerQ : ℚ := (count : ℚ) / (mFac : ℚ)
  let errQ : ℚ := (errNum : ℚ) / (n2Fac : ℚ)
  ((centerQ - errQ, centerQ + errQ),
   c_rad + c_dp + c_mfac + c_pow + c_en + c_n2fac + c_rat)

/-! ### Fixed-constant budget absorption: total bit cost ≤ `(4 * M) ^ (r + 10)` -/

private theorem ratEndpointsCost_bound {a b c d M : ℕ} (hM : 1 ≤ M)
    (ha : bitLen a ≤ 5 * M ^ 2) (hb : bitLen b ≤ 2 * M ^ 2)
    (hc : bitLen c ≤ 5 * M ^ 2) (hd : bitLen d ≤ 2 * M ^ 2) :
    ratEndpointsCost a b c d ≤ 1000 * M ^ 4 := by
  unfold ratEndpointsCost
  dsimp only
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hM4 : M ^ 2 ≤ M ^ 4 := by nlinarith
  have hm1 : mulBitCost a d ≤ 10 * M ^ 4 + 1 := by
    unfold mulBitCost
    have := Nat.mul_le_mul ha hd
    have : 5 * M ^ 2 * (2 * M ^ 2) = 10 * M ^ 4 := by ring
    omega
  have hm2 : mulBitCost c b ≤ 10 * M ^ 4 + 1 := by
    unfold mulBitCost
    have := Nat.mul_le_mul hc hb
    have : 5 * M ^ 2 * (2 * M ^ 2) = 10 * M ^ 4 := by ring
    omega
  have hm3 : mulBitCost b d ≤ 4 * M ^ 4 + 1 := by
    unfold mulBitCost
    have := Nat.mul_le_mul hb hd
    have : 2 * M ^ 2 * (2 * M ^ 2) = 4 * M ^ 4 := by ring
    omega
  have hbn1 : bitLen (a * d) ≤ 7 * M ^ 2 := by
    have := bitLen_mul_le a d; omega
  have hbn2 : bitLen (c * b) ≤ 7 * M ^ 2 := by
    have := bitLen_mul_le c b; omega
  have hbden : bitLen (b * d) ≤ 4 * M ^ 2 := by
    have := bitLen_mul_le b d; omega
  have hadd : addBitCost (a * d) (c * b) ≤ 14 * M ^ 2 + 1 := by
    unfold addBitCost; omega
  have hsum_bl : bitLen (a * d + c * b) ≤ 9 * M ^ 2 := by
    have hle : a * d + c * b ≤ 2 * max (a * d) (c * b) := by omega
    have hbl1 := bitLen_mono hle
    have hbl2 := bitLen_mul_le 2 (max (a * d) (c * b))
    have hbl2_2 : bitLen 2 = 2 := by decide
    have hmax : bitLen (max (a * d) (c * b)) ≤ 7 * M ^ 2 := by
      rcases le_total (a * d) (c * b) with h | h
      · rw [max_eq_right h]; exact hbn2
      · rw [max_eq_left h]; exact hbn1
    omega
  have hsq : (bitLen (a * d + c * b) + bitLen (b * d) + 1) ^ 2 ≤ 200 * M ^ 4 := by
    have hbase : bitLen (a * d + c * b) + bitLen (b * d) + 1 ≤ 14 * M ^ 2 := by omega
    have hpow := Nat.pow_le_pow_left hbase 2
    have : (14 * M ^ 2) ^ 2 = 196 * M ^ 4 := by ring
    omega
  omega

theorem planeIntervalCost_budget {N : Vertex → Finset Vertex}
    (lat : N = square ∨ N = honeycomb) {D : ℕ} (hD : 2 ≤ D) (hD4 : D ≤ 4) (b : ℕ) :
    let n := searchRadius D b
    let r := n + 1
    let M := 1 + 2 * r * (r + 1)
    (planeIntervalCost N D b).2 ≤ (4 * M) ^ (r + 10) := by
  dsimp only
  set n := searchRadius D b
  set r := n + 1
  set M := 1 + 2 * r * (r + 1)
  set S := (4 * M) ^ (r + 2)
  have hr_pos : 1 ≤ r := by omega
  have hM_ge : 5 ≤ M := by
    dsimp only [M]; nlinarith
  have hM_pos : 1 ≤ M := by omega
  have hS_pos : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
  have hn2_le_M : n + 2 ≤ M := by
    dsimp only [M, r]; nlinarith
  have hM2 : M ≤ M ^ 2 := by nlinarith
  have hM3 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have hM4 : M ^ 3 ≤ M ^ 4 := by nlinarith
  have hM5 : M ^ 4 ≤ M ^ 5 := by nlinarith
  have hM6 : M ^ 5 ≤ M ^ 6 := by nlinarith
  -- 1. Radius search cost
  have hc_rad : (searchRadiusCost D b).2 ≤ 100 * M ^ 4 := by
    have h1 := searchRadiusCost_cost_le (b := b) hD hD4
    dsimp only at h1
    change (searchRadiusCost D b).2 ≤ 60 * (n + 2) ^ 4 + 200 at h1
    have h2 : (n + 2) ^ 4 ≤ M ^ 4 := Nat.pow_le_pow_left hn2_le_M 4
    have h3 : 200 ≤ 40 * M ^ 4 := by
      have : 5 ≤ M ^ 4 := by nlinarith
      omega
    omega
  -- 2. DP + scan cost
  have hc_dp : (scanCountCost N r).2 ≤ S * (3000 * M ^ 6) :=
    scanCountCost_cost_le lat r
  -- 3. Factorial M! cost
  have hc_mfac : (factCost M).2 ≤ 20 * M ^ 4 := by
    have h1 := factCost_cost_le M
    have hbM : bitLen M ≤ M + 1 := bitLen_le_succ M
    have h2 : M * bitLen M + 1 ≤ 2 * M ^ 2 := by nlinarith
    have h3 : bitLen M * (M * bitLen M + 1) ≤ (M + 1) * (2 * M ^ 2) :=
      Nat.mul_le_mul hbM h2
    have h4 : (M + 1) * (2 * M ^ 2) ≤ 4 * M ^ 3 := by nlinarith
    have h5 : M * (bitLen M * (M * bitLen M + 1) + 1) ≤ M * (4 * M ^ 3 + 1) :=
      Nat.mul_le_mul_left M (by omega)
    nlinarith
  -- 4. Power (D-1)^n and errNum cost
  have hc_pow : (powCost (D - 1) n).2 ≤ 50 * M ^ 2 := by
    have h1 := powCost_cost_le (D - 1) n
    have hbD : bitLen (D - 1) ≤ 4 := (bitLen_le_succ (D - 1)).trans (by omega)
    have h2 : n * bitLen (D - 1) + 1 ≤ 4 * M + 1 := by
      have : n * bitLen (D - 1) ≤ M * 4 := Nat.mul_le_mul (by omega) hbD
      omega
    have h3 : bitLen (D - 1) * (n * bitLen (D - 1) + 1) + 1 ≤ 16 * M + 5 := by
      have := Nat.mul_le_mul hbD h2
      omega
    have h4 : n * (bitLen (D - 1) * (n * bitLen (D - 1) + 1) + 1) ≤ M * (16 * M + 5) :=
      Nat.mul_le_mul (by omega) h3
    nlinarith
  have hc_en : mulBitCost D (powCost (D - 1) n).1 ≤ 30 * M := by
    rw [powCost_fst]
    unfold mulBitCost
    have hbD : bitLen D ≤ 5 := (bitLen_le_succ D).trans (by omega)
    have hbD1 : bitLen (D - 1) ≤ 4 := (bitLen_le_succ (D - 1)).trans (by omega)
    have hp : bitLen ((D - 1) ^ n) ≤ 4 * M + 1 := by
      have h1 := bitLen_pow_le (D - 1) n
      have h2 : n * bitLen (D - 1) ≤ M * 4 := Nat.mul_le_mul (by omega) hbD1
      omega
    have := Nat.mul_le_mul hbD hp
    omega
  -- 5. Factorial (n+2)! cost
  have hc_n2fac : (factCost (n + 2)).2 ≤ 20 * M ^ 4 := by
    have h1 := factCost_cost_le (n + 2)
    have hb : bitLen (n + 2) ≤ M + 1 := (bitLen_le_succ (n + 2)).trans (by omega)
    have h2 : (n + 2) * bitLen (n + 2) + 1 ≤ 2 * M ^ 2 := by
      have : (n + 2) * bitLen (n + 2) ≤ M * (M + 1) := Nat.mul_le_mul hn2_le_M hb
      nlinarith
    have h3 : bitLen (n + 2) * ((n + 2) * bitLen (n + 2) + 1) ≤ (M + 1) * (2 * M ^ 2) :=
      Nat.mul_le_mul hb h2
    have h4 : (M + 1) * (2 * M ^ 2) ≤ 4 * M ^ 3 := by nlinarith
    have h5 : (n + 2) * (bitLen (n + 2) * ((n + 2) * bitLen (n + 2) + 1) + 1) ≤ M * (4 * M ^ 3 + 1) :=
      Nat.mul_le_mul hn2_le_M (by omega)
    nlinarith
  -- 6. Rational endpoints cost
  have hcount_le : (scanCountCost N r).1 ≤ 2 ^ M * M.factorial := by
    rw [scanCountCost_fst, scanCount_eq lat agg_spec r]
    exact scan_weight (by rw [List.reverse_reverse, List.append_nil]) _
  have hb_count : bitLen (scanCountCost N r).1 ≤ 5 * M ^ 2 := by
    have h1 := (bitLen_mono hcount_le).trans (bitLen_two_pow_mul_factorial_sq M)
    have hsq : M * M = M ^ 2 := by ring
    omega
  have hb_mfac : bitLen (factCost M).1 ≤ 2 * M ^ 2 := by
    rw [factCost_fst]
    have h1 := bitLen_factorial_le M
    have h2 : M * bitLen M ≤ M * (M + 1) := Nat.mul_le_mul_left M (bitLen_le_succ M)
    have h3 : M * (M + 1) = M ^ 2 + M := by ring
    have h4 : M + 1 ≤ M ^ 2 := by nlinarith only [hM_ge]
    omega
  have hb_n2fac : bitLen (factCost (n + 2)).1 ≤ 2 * M ^ 2 := by
    rw [factCost_fst]
    have h1 := bitLen_mono (Nat.factorial_le hn2_le_M)
    have h2 := bitLen_factorial_le M
    have h3 : M * bitLen M ≤ M * (M + 1) := Nat.mul_le_mul_left M (bitLen_le_succ M)
    have h4 : M * (M + 1) = M ^ 2 + M := by ring
    have h5 : M + 1 ≤ M ^ 2 := by nlinarith only [hM_ge]
    omega
  have hb_err : bitLen (D * (powCost (D - 1) n).1) ≤ 5 * M ^ 2 := by
    rw [powCost_fst]
    have h1 := bitLen_mul_le D ((D - 1) ^ n)
    have hbD : bitLen D ≤ 5 := (bitLen_le_succ D).trans (by omega)
    have hbD1 : bitLen (D - 1) ≤ 4 := (bitLen_le_succ (D - 1)).trans (by omega)
    have hp : bitLen ((D - 1) ^ n) ≤ 4 * M + 1 := by
      have h2 := bitLen_pow_le (D - 1) n
      have h3 : n * bitLen (D - 1) ≤ M * 4 := Nat.mul_le_mul (by omega) hbD1
      omega
    have h4 : 4 * M + 6 ≤ 5 * M ^ 2 := by nlinarith only [hM_ge]
    omega
  have hc_rat : ratEndpointsCost (scanCountCost N r).1 (factCost M).1
      (D * (powCost (D - 1) n).1) (factCost (n + 2)).1 ≤ 1000 * M ^ 4 :=
    ratEndpointsCost_bound hM_pos hb_count hb_mfac hb_err hb_n2fac
  -- 7. Combine and absorb into `(4 * M) ^ (r + 10)`
  have htotal : (planeIntervalCost N D b).2 ≤ S * (4500 * M ^ 6) := by
    have hdef : (planeIntervalCost N D b).2 =
        (searchRadiusCost D b).2 + (scanCountCost N r).2 + (factCost M).2 +
        (powCost (D - 1) n).2 + mulBitCost D (powCost (D - 1) n).1 +
        (factCost (n + 2)).2 +
        ratEndpointsCost (scanCountCost N r).1 (factCost M).1
          (D * (powCost (D - 1) n).1) (factCost (n + 2)).1 := rfl
    rw [hdef]
    have hother : 100 * M ^ 4 + 20 * M ^ 4 + 50 * M ^ 2 + 30 * M + 20 * M ^ 4 + 1000 * M ^ 4 ≤
        1500 * M ^ 6 := by omega
    have hS_mul : 1500 * M ^ 6 ≤ S * (1500 * M ^ 6) := Nat.le_mul_of_pos_left _ hS_pos
    have hS_add : S * (3000 * M ^ 6) + S * (1500 * M ^ 6) = S * (4500 * M ^ 6) := by ring
    omega
  have habsorb : 4500 * M ^ 6 ≤ (4 * M) ^ 8 := by
    have h4 : 4500 ≤ 4 ^ 8 := by decide
    have hM68 : M ^ 6 ≤ M ^ 8 := Nat.pow_le_pow_right hM_pos (by omega)
    calc 4500 * M ^ 6 ≤ 4 ^ 8 * M ^ 8 := Nat.mul_le_mul h4 hM68
      _ = (4 * M) ^ 8 := (Nat.mul_pow 4 M 8).symm
  calc (planeIntervalCost N D b).2
      ≤ S * (4500 * M ^ 6) := htotal
    _ ≤ (4 * M) ^ (r + 2) * (4 * M) ^ 8 := Nat.mul_le_mul_left S habsorb
    _ = (4 * M) ^ (r + 10) := by rw [← pow_add, show r + 2 + 8 = r + 10 by omega]

/-! ### Correctness and Theorem 6 final integration -/

private theorem planeIntervalCost_fst_eq {N : Vertex → Finset Vertex}
    (lat : N = square ∨ N = honeycomb) (D b : ℕ) :
    let n := searchRadius D b
    let c := PlaneCost.center N (n + 1)
    let δ := twiceError D n / 2
    ((planeIntervalCost N D b).1.1 : ℝ) = c - δ ∧
    ((planeIntervalCost N D b).1.2 : ℝ) = c + δ := by
  set n := searchRadius D b
  set r := n + 1
  set M := 1 + 2 * r * (r + 1)
  have hcenter : (((scanCountCost N r).1 : ℚ) / ((factCost M).1 : ℚ) : ℝ) =
      PlaneCost.center N r := by
    rw [scanCountCost_fst, scanCount_eq lat agg_spec r, factCost_fst]
    unfold PlaneCost.center
    dsimp only
    rw [List.length_reverse, scan_length]
    push_cast
    rfl
  have herr : (((D * (powCost (D - 1) n).1 : ℕ) : ℚ) / ((factCost (n + 2)).1 : ℚ) : ℝ) =
      twiceError D n / 2 := by
    rw [powCost_fst, factCost_fst]
    unfold twiceError
    rw [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    rfl
  have h1 : ((planeIntervalCost N D b).1.1 : ℝ) =
      (((scanCountCost N r).1 : ℚ) / ((factCost M).1 : ℚ) : ℝ) -
      (((D * (powCost (D - 1) n).1 : ℕ) : ℚ) / ((factCost (n + 2)).1 : ℚ) : ℝ) := by
    change (((((scanCountCost N r).1 : ℚ) / ((factCost M).1 : ℚ) -
      ((D * (powCost (D - 1) n).1 : ℕ) : ℚ) / ((factCost (n + 2)).1 : ℚ)) : ℚ) : ℝ) = _
    push_cast
    rfl
  have h2 : ((planeIntervalCost N D b).1.2 : ℝ) =
      (((scanCountCost N r).1 : ℚ) / ((factCost M).1 : ℚ) : ℝ) +
      (((D * (powCost (D - 1) n).1 : ℕ) : ℚ) / ((factCost (n + 2)).1 : ℚ) : ℝ) := by
    change (((((scanCountCost N r).1 : ℚ) / ((factCost M).1 : ℚ) +
      ((D * (powCost (D - 1) n).1 : ℕ) : ℚ) / ((factCost (n + 2)).1 : ℚ)) : ℚ) : ℝ) = _
    push_cast
    rfl
  exact ⟨h1.trans (by rw [hcenter, herr]), h2.trans (by rw [hcenter, herr])⟩

/-- Exact inclusion and width `≤ 2^(-b)` for independent uniform `[0, 1]` clocks
    on the square (`D = 4`) or honeycomb (`D = 3`) lattice. -/
theorem planeIntervalCost_correct {Ω : Type*} [MeasurableSpace Ω]
    {N : Vertex → Finset Vertex} (lat : N = square ∨ N = honeycomb)
    {D : ℕ} (deg : ∀ p, (N p).card ≤ D)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Vertex → Ω → ℝ}
    (hm : ∀ v, Measurable (T v)) (hi : iIndepFun T μ)
    (hd : ∀ v, μ.map (T v) = volume.restrict (Set.Icc (0 : ℝ) 1))
    (b : ℕ) :
    let iv := (planeIntervalCost N D b).1
    μ.real {w | accepts N T w origin} ∈ Set.Icc (iv.1 : ℝ) (iv.2 : ℝ) ∧
    (iv.2 : ℝ) - (iv.1 : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ)) := by
  have he : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  obtain ⟨n', hmin', hmem', hwidth'⟩ :=
    clock_interval lat T μ (uniformClockOrder hm hi hd) hm deg he
  obtain ⟨hok, hmin⟩ := searchRadius_twiceError D b
  set n := searchRadius D b
  have hok' : twiceError D n' ≤ (2 : ℝ) ^ (-(b : ℤ)) := by
    have : (PlaneCost.center N (n' + 1) + twiceError D n' / 2) -
        (PlaneCost.center N (n' + 1) - twiceError D n' / 2) = twiceError D n' := by ring
    linarith
  have hn_eq : n = n' := by
    rcases lt_trichotomy n n' with hlt | heq | hgt
    · exact absurd (hmin' n hlt) (not_lt_of_ge hok)
    · exact heq
    · exact absurd (hmin n' hgt) (not_lt_of_ge hok')
  obtain ⟨hlo, hhi⟩ := planeIntervalCost_fst_eq lat D b
  dsimp only [n] at hn_eq
  dsimp only
  rw [hlo, hhi, hn_eq]
  exact ⟨hmem', hwidth'⟩

/-- Asymptotic `(1 / ε) ^ (2 + η)` bit-complexity bound for `planeIntervalCost`. -/
theorem planeIntervalCost_asymptotic {N : Vertex → Finset Vertex}
    (lat : N = square ∨ N = honeycomb) {D : ℕ} (hD : 2 ≤ D) (hD4 : D ≤ 4)
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℕ, ∀ b ≥ B,
      ((planeIntervalCost N D b).2 : ℝ) ≤ (1 / (2 : ℝ) ^ (-(b : ℤ))) ^ (2 + η) := by
  obtain ⟨δ, hδ_pos, hbud⟩ := budget_exponent hD hD4 10 hη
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
    (planeIntervalCost N D b).2 (planeIntervalCost_budget lat hD hD4 b)

/-- Theorem 6 (unified): on the square (`D = 4`) or honeycomb (`D = 3`) lattice,
    `planeIntervalCost` is a deterministic algorithm producing an exact rational interval
    containing the infinite-lattice RSA density of width `≤ 2^(-b)` in at most
    `(1 / ε)^(2 + η)` bit operations for all sufficiently large `b`. -/
theorem theorem6_plane {Ω : Type*} [MeasurableSpace Ω]
    {N : Vertex → Finset Vertex} (lat : N = square ∨ N = honeycomb)
    {D : ℕ} (hD : 2 ≤ D) (hD4 : D ≤ 4) (deg : ∀ p, (N p).card ≤ D)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Vertex → Ω → ℝ}
    (hm : ∀ v, Measurable (T v)) (hi : iIndepFun T μ)
    (hd : ∀ v, μ.map (T v) = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    (∀ b : ℕ,
      let iv := (planeIntervalCost N D b).1
      μ.real {w | accepts N T w origin} ∈ Set.Icc (iv.1 : ℝ) (iv.2 : ℝ) ∧
      (iv.2 : ℝ) - (iv.1 : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ))) ∧
    (∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ b ≥ B,
      ((planeIntervalCost N D b).2 : ℝ) ≤ (1 / (2 : ℝ) ^ (-(b : ℤ))) ^ (2 + η)) :=
  ⟨fun b => planeIntervalCost_correct lat deg hm hi hd b,
   fun _ hη => planeIntervalCost_asymptotic lat hD hD4 hη⟩

/-- Theorem 6 specialized to the square lattice (`D = 4`). -/
theorem theorem6_square {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Vertex → Ω → ℝ}
    (hm : ∀ v, Measurable (T v)) (hi : iIndepFun T μ)
    (hd : ∀ v, μ.map (T v) = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    (∀ b : ℕ,
      let iv := (planeIntervalCost square 4 b).1
      μ.real {w | accepts square T w origin} ∈ Set.Icc (iv.1 : ℝ) (iv.2 : ℝ) ∧
      (iv.2 : ℝ) - (iv.1 : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ))) ∧
    (∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ b ≥ B,
      ((planeIntervalCost square 4 b).2 : ℝ) ≤ (1 / (2 : ℝ) ^ (-(b : ℤ))) ^ (2 + η)) :=
  theorem6_plane (Or.inl rfl) (by decide) (by decide)
    (fun p => (square_card p).le) hm hi hd

/-- Theorem 6 specialized to the honeycomb lattice (`D = 3`). -/
theorem theorem6_honeycomb {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Vertex → Ω → ℝ}
    (hm : ∀ v, Measurable (T v)) (hi : iIndepFun T μ)
    (hd : ∀ v, μ.map (T v) = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    (∀ b : ℕ,
      let iv := (planeIntervalCost honeycomb 3 b).1
      μ.real {w | accepts honeycomb T w origin} ∈ Set.Icc (iv.1 : ℝ) (iv.2 : ℝ) ∧
      (iv.2 : ℝ) - (iv.1 : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ))) ∧
    (∀ η : ℝ, 0 < η → ∃ B : ℕ, ∀ b ≥ B,
      ((planeIntervalCost honeycomb 3 b).2 : ℝ) ≤ (1 / (2 : ℝ) ^ (-(b : ℤ))) ^ (2 + η)) :=
  theorem6_plane (Or.inr rfl) (by decide) (by decide)
    (fun p => (honeycomb_card p).le) hm hi hd

end RsaMoments.PlaneBits
