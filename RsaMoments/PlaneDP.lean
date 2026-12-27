module
public import RsaMoments.Frontier
public import RsaMoments.PlaneCost
import all RsaMoments.Frontier
import all RsaMoments.PlaneCost

public section
namespace RsaMoments.PlaneDP

open Finset Frontier PlaneCost

/-- Specification of a key-aggregating function on fixed-width bitstring keys.
    PlaneAggregate supplies a concrete implementation satisfying `AggSpec`. -/
@[expose] def AggSpec (agg : List (List Bool × ℕ) → List (List Bool × ℕ)) : Prop :=
  ∀ (w : ℕ) (rows : List (List Bool × ℕ)),
    (∀ r ∈ rows, r.1.length = w) →
    ((agg rows).map Prod.fst).Nodup ∧
    (∀ k, k ∈ (agg rows).map Prod.fst ↔ k ∈ rows.map Prod.fst) ∧
    (∀ k v, (k, v) ∈ agg rows →
      v = ((rows.filter (fun r => r.1 == k)).map Prod.snd).sum)

/-- Boolean counterpart of `Frontier.Entry`. -/
structure BEntry where
  rank : ℕ
  yes : Bool
  hit : Bool
deriving DecidableEq, BEq

@[expose] def BEntry.zero : BEntry := ⟨0, false, false⟩

@[expose] def BEntry.toEntry (e : BEntry) : Entry :=
  ⟨e.rank, e.yes = true, e.hit = true⟩

@[expose] def shiftNat (k i : ℕ) : ℕ :=
  if i < k then i else i + 1

/-- Fixed-width one-hot encoding of `r` in width `M`. -/
@[expose] def oneHot (M r : ℕ) : List Bool :=
  (List.range M).map (· == r)

@[expose] def decodeOneHot : List Bool → ℕ
  | [] => 0
  | true :: _ => 0
  | false :: bs => decodeOneHot bs + 1

@[expose] def encodeEntry (M : ℕ) (e : BEntry) : List Bool :=
  e.yes :: e.hit :: oneHot M e.rank

@[expose] def decodeEntry : List Bool → BEntry
  | y :: h :: rs => ⟨decodeOneHot rs, y, h⟩
  | _ => BEntry.zero

@[expose] def encodeKey (M : ℕ) (es : List BEntry) : List Bool :=
  es.flatMap (encodeEntry M)

@[expose] def decodeKey (M : ℕ) : ℕ → List Bool → List BEntry
  | 0, _ => []
  | n + 1, bs => decodeEntry (bs.take (M + 2)) :: decodeKey M n (bs.drop (M + 2))

section Generic

variable {V : Type*} [DecidableEq V]

/-- Decode a list of `BEntry` aligned with processed list `d` into `Frontier.State V`.
    Vertices outside `d` map to the default zero entry. -/
@[expose] def decodeState : List V → List BEntry → State V
  | [], _ => fun _ => ⟨0, False, False⟩
  | _, [] => fun _ => ⟨0, False, False⟩
  | y :: ys, e :: es => fun z => if z = y then e.toEntry else decodeState ys es z

@[expose] def liveBool (N : V → Finset V) (f : List V) (x : V) : Bool :=
  f.any fun y => decide (y ∈ N x)

@[expose] def xHitBool (N : V → Finset V) (x : V) (gap : ℕ) :
    List V → List BEntry → Bool
  | y :: ys, e :: es =>
      (e.yes && decide (x ∈ N y) && decide (e.rank < gap)) || xHitBool N x gap ys es
  | _, _ => false

@[expose] def updateOld (N : V → Finset V) (x : V) (m : Move) :
    List V → List BEntry → List BEntry
  | y :: ys, e :: es =>
      ⟨shiftNat m.1 e.rank, e.yes,
        e.hit || (m.2 && decide (y ∈ N x) && decide (m.1 ≤ e.rank))⟩ ::
        updateOld N x m ys es
  | _, _ => []

@[expose] def updateList (N : V → Finset V) (d : List V) (x : V) (m : Move)
    (es : List BEntry) : List BEntry :=
  ⟨m.1, m.2, xHitBool N x m.1 d es⟩ :: updateOld N x m d es

@[expose] def goodBool (N : V → Finset V) (root : V) (f : List V) (z : V)
    (e : BEntry) : Bool :=
  (!decide (z = root) || e.yes) &&
  (!e.yes || !e.hit) &&
  (liveBool N f z || e.yes || e.hit)

@[expose] def guardStepList (N : V → Finset V) (root x : V) (f : List V) :
    List V → List BEntry → Bool
  | y :: ys, e :: es =>
      (if decide (y = x) || liveBool N (x :: f) y then goodBool N root f y e else true) &&
      guardStepList N root x f ys es
  | _, _ => true

@[expose] def trimList (N : V → Finset V) (f : List V) :
    List V → List BEntry → List BEntry
  | y :: ys, e :: es =>
      (if liveBool N f y then e else BEntry.zero) :: trimList N f ys es
  | _, _ => []

@[expose] def allMoves (len : ℕ) : List Move :=
  (List.range (len + 1)).flatMap fun gap => [(gap, false), (gap, true)]

@[expose] def expandRow (N : V → Finset V) (root : V) (M : ℕ)
    (d f : List V) (x : V) (row : List Bool × ℕ) : List (List Bool × ℕ) :=
  let es := decodeKey M d.length row.1
  (allMoves d.length).filterMap fun m =>
    let u := updateList N d x m es
    if guardStepList N root x f (x :: d) u then
      some (encodeKey M (trimList N f (x :: d) u), row.2)
    else
      none

@[expose] def stepCandidates (N : V → Finset V) (root : V) (M : ℕ)
    (d f : List V) (x : V) (tbl : List (List Bool × ℕ)) : List (List Bool × ℕ) :=
  tbl.flatMap (expandRow N root M d f x)

@[expose] def stepTable (N : V → Finset V) (root : V) (M : ℕ)
    (agg : List (List Bool × ℕ) → List (List Bool × ℕ))
    (d f : List V) (x : V) (tbl : List (List Bool × ℕ)) : List (List Bool × ℕ) :=
  agg (stepCandidates N root M d f x tbl)

@[expose] def runDP (N : V → Finset V) (root : V) (M : ℕ)
    (agg : List (List Bool × ℕ) → List (List Bool × ℕ)) :
    List V → List V → List (List Bool × ℕ) → List (List Bool × ℕ)
  | _, [], tbl => tbl
  | d, x :: f, tbl => runDP N root M agg (x :: d) f (stepTable N root M agg d f x tbl)

@[expose] def initTable : List (List Bool × ℕ) := [([], 1)]

@[expose] def dpTable (N : V → Finset V) (root : V) (M : ℕ)
    (agg : List (List Bool × ℕ) → List (List Bool × ℕ)) (order : List V) :
    List (List Bool × ℕ) :=
  runDP N root M agg [] order initTable

@[expose] def dpCount (N : V → Finset V) (root : V) (M : ℕ)
    (agg : List (List Bool × ℕ) → List (List Bool × ℕ)) (order : List V) : ℕ :=
  match dpTable N root M agg order with
  | [] => 0
  | (_, w) :: _ => w

/-- Layer invariant for a DP table at cut `(d, f)`. -/
@[expose] def TableInv (N : V → Finset V) (root : V) (M : ℕ) (d f : List V)
    (tbl : List (List Bool × ℕ)) : Prop :=
  (tbl.map Prod.fst).Nodup ∧
  (∀ r ∈ tbl, r.1.length = d.length * (M + 2)) ∧
  (∀ r ∈ tbl,
    let es := decodeKey M d.length r.1
    (∀ e ∈ es, e.rank < M) ∧
    encodeKey M es = r.1 ∧
    (∃ ms, Run N root d f ms (decodeState d es)) ∧
    r.2 = weight N root d f (decodeState d es)) ∧
  (∀ s ms, Run N root d f ms s →
    ∃ r ∈ tbl, decodeState d (decodeKey M d.length r.1) = s)

end Generic

/-- Executable permutation count on the diamond scan of radius `r` for square or honeycomb. -/
@[expose] def scanCount (N : Vertex → Finset Vertex)
    (agg : List (List Bool × ℕ) → List (List Bool × ℕ)) (r : ℕ) : ℕ :=
  dpCount N origin (1 + 2 * r * (r + 1)) agg (scan r)

/-! ### Bitstring encoding and decoding properties -/

theorem oneHot_length (M r : ℕ) : (oneHot M r).length = M := by
  simp [oneHot]

theorem encodeEntry_length (M : ℕ) (e : BEntry) : (encodeEntry M e).length = M + 2 := by
  simp [encodeEntry, oneHot_length]

theorem encodeKey_length (M : ℕ) (es : List BEntry) :
    (encodeKey M es).length = es.length * (M + 2) := by
  induction es with
  | nil => simp [encodeKey]
  | cons e es ih =>
    simp [encodeKey, encodeEntry_length, Nat.succ_mul, Nat.add_comm]

theorem decodeKey_length (M n : ℕ) (bs : List Bool) :
    (decodeKey M n bs).length = n := by
  induction n generalizing bs with
  | zero => simp [decodeKey]
  | succ n ih => simp [decodeKey, ih]

theorem decodeOneHot_oneHot {M r : ℕ} (hr : r < M) :
    decodeOneHot (oneHot M r) = r := by
  induction M generalizing r with
  | zero => omega
  | succ m ih =>
    unfold oneHot
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    cases r with
    | zero =>
      simp [decodeOneHot]
    | succ r' =>
      have hsub : (fun x => (x + 1 == r' + 1)) = (fun x => (x == r')) := by
        funext x; simp
      change decodeOneHot (false :: (List.range m).map (fun x => (x + 1 == r' + 1))) = r' + 1
      rw [hsub]
      simp only [decodeOneHot]
      exact congrArg (· + 1) (ih (by omega))

theorem decodeEntry_encodeEntry {M : ℕ} {e : BEntry} (hr : e.rank < M) :
    decodeEntry (encodeEntry M e) = e := by
  cases e with
  | mk r y h =>
    simp [encodeEntry, decodeEntry, decodeOneHot_oneHot hr]

theorem decodeKey_encodeKey {M : ℕ} {es : List BEntry} (hr : ∀ e ∈ es, e.rank < M) :
    decodeKey M es.length (encodeKey M es) = es := by
  induction es with
  | nil => simp [encodeKey, decodeKey]
  | cons e es ih =>
    have h1 : (encodeEntry M e).length = M + 2 := encodeEntry_length M e
    have he : e.rank < M := hr e (by simp)
    have hes : ∀ e' ∈ es, e'.rank < M := fun e' h => hr e' (by simp [h])
    simp only [List.length_cons, encodeKey, List.flatMap_cons, decodeKey]
    rw [List.take_left' h1, List.drop_left' h1, decodeEntry_encodeEntry he]
    exact congrArg (e :: ·) (ih hes)

/-! ### State encoding and transition equivalence -/

section Proofs

variable {V : Type*} [DecidableEq V]

private theorem shiftNat_eq_shift (k i : ℕ) : shiftNat k i = shift k i := rfl

private theorem BEntry.toEntry_inj {e₁ e₂ : BEntry}
    (h : e₁.toEntry = e₂.toEntry) : e₁ = e₂ := by
  cases e₁ with
  | mk r1 y1 h1 =>
    cases e₂ with
    | mk r2 y2 h2 =>
      simp only [BEntry.toEntry, Entry.mk.injEq] at h
      obtain ⟨rfl, hy, hh⟩ := h
      have hy' : y1 = y2 := by cases y1 <;> cases y2 <;> simp_all
      have hh' : h1 = h2 := by cases h1 <;> cases h2 <;> simp_all
      subst hy'; subst hh'; rfl

private theorem decodeState_notMem {d : List V} {es : List BEntry} {z : V} (hz : z ∉ d) :
    decodeState d es z = ⟨0, False, False⟩ := by
  induction d generalizing es with
  | nil => rfl
  | cons y ys ih =>
    cases es with
    | nil => rfl
    | cons e es =>
      have hne : z ≠ y := fun h => hz (by simp [h])
      have hys : z ∉ ys := fun h => hz (by simp [h])
      simp [decodeState, hne, ih hys]

private theorem decodeState_inj {d : List V} (nd : d.Nodup)
    {es₁ es₂ : List BEntry} (h1 : es₁.length = d.length) (h2 : es₂.length = d.length)
    (heq : decodeState d es₁ = decodeState d es₂) : es₁ = es₂ := by
  induction d generalizing es₁ es₂ with
  | nil =>
    cases es₁ <;> cases es₂ <;> simp_all
  | cons y ys ih =>
    cases es₁ with
    | nil => simp at h1
    | cons e₁ es₁ =>
      cases es₂ with
      | nil => simp at h2
      | cons e₂ es₂ =>
        obtain ⟨hy, nd'⟩ := List.nodup_cons.mp nd
        have he : e₁ = e₂ := by
          have := congrFun heq y
          simp only [decodeState, ↓reduceIte] at this
          exact BEntry.toEntry_inj this
        have htail : decodeState ys es₁ = decodeState ys es₂ := by
          funext z
          by_cases hz : z = y
          · subst hz
            rw [decodeState_notMem hy, decodeState_notMem hy]
          · have := congrFun heq z
            simpa [decodeState, hz] using this
        rw [he, ih nd' (by simpa using h1) (by simpa using h2) htail]

private theorem decodeState_mem_rank_lt {N : V → Finset V} {root : V}
    (sym : ∀ a b, a ∈ N b → b ∈ N a) {d f : List V} {ms : List Move}
    {es : List BEntry} (nd : d.Nodup) (hlen : es.length = d.length)
    (hrun : Run N root d f ms (decodeState d es)) :
    ∀ e ∈ es, e.rank < d.length := by
  obtain ⟨l, A, bld⟩ := hrun.exists_build N
  have htrim := ((run_iff N sym bld nd f _).mp hrun).2
  have hperm := bld.shape.1
  intro e he
  suffices ∀ (d' : List V) (es' : List BEntry),
      d'.Nodup → es'.length = d'.length →
      (∀ z ∈ d', decodeState d' es' z = decodeState d es z) →
      (∀ z ∈ d', z ∈ d) →
      ∀ e' ∈ es', e'.rank < d.length by
    exact this d es nd hlen (fun _ _ => rfl) (fun _ h => h) e he
  intro d' es'
  induction d' generalizing es' with
  | nil =>
    intro _ hl _ _ _ he'
    cases es' <;> simp at hl he'
  | cons y ys ih =>
    intro nd' hl hagree hsub e' he'
    cases es' with
    | nil => simp at hl
    | cons e0 es0 =>
      obtain ⟨hy, ndys⟩ := List.nodup_cons.mp nd'
      rcases List.mem_cons.mp he' with rfl | hmem
      · have hyd : y ∈ d := hsub y (by simp)
        have hval : e'.toEntry = trim N d f (full N l A) y := by
          have := hagree y (by simp)
          simp only [decodeState, ↓reduceIte] at this
          rw [this, htrim]
        have hrank : e'.rank = (trim N d f (full N l A) y).rank :=
          congrArg Entry.rank hval
        rw [hrank]
        classical
        unfold trim
        split_ifs with hc
        · simp only [full]
          exact (List.idxOf_lt_length_of_mem (hperm.mem_iff.mpr hyd)).trans_eq hperm.length_eq
        · have : 0 < d.length := List.length_pos_of_mem hyd
          exact this
      · exact ih es0 ndys (by simpa using hl)
          (fun z hz => by
            have hne : z ≠ y := fun eq => hy (eq ▸ hz)
            have := hagree z (List.mem_cons_of_mem _ hz)
            simpa [decodeState, hne] using this)
          (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
          e' hmem

private theorem liveBool_iff (N : V → Finset V) (f : List V) (x : V) :
    liveBool N f x = true ↔ live N f x := by
  simp [liveBool, live]

private theorem xHitBool_iff (N : V → Finset V) (x : V) (gap : ℕ)
    {d : List V} (nd : d.Nodup) {es : List BEntry} (hlen : es.length = d.length) :
    xHitBool N x gap d es = true ↔
      ∃ y ∈ d, (decodeState d es y).yes ∧ x ∈ N y ∧ (decodeState d es y).rank < gap := by
  induction d generalizing es with
  | nil =>
    cases es <;> simp [xHitBool]
  | cons y ys ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      obtain ⟨hy, nd'⟩ := List.nodup_cons.mp nd
      simp only [xHitBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        ih nd' (by simpa using hlen), List.mem_cons]
      constructor
      · rintro (⟨⟨hyes, hN⟩, hlt⟩ | ⟨z, hz, hzyes, hzN, hzlt⟩)
        · exact ⟨y, Or.inl rfl, by simp [decodeState, BEntry.toEntry, hyes, hN, hlt]⟩
        · have hne : z ≠ y := fun eq => hy (eq ▸ hz)
          exact ⟨z, Or.inr hz, by simpa [decodeState, hne] using And.intro hzyes (And.intro hzN hzlt)⟩
      · rintro ⟨z, rfl | hz, hzyes, hzN, hzlt⟩
        · left
          simp [decodeState, BEntry.toEntry] at hzyes hzlt
          exact ⟨⟨hzyes, hzN⟩, hzlt⟩
        · right
          have hne : z ≠ y := fun eq => hy (eq ▸ hz)
          simp [decodeState, hne] at hzyes hzlt
          exact ⟨z, hz, hzyes, hzN, hzlt⟩

private theorem updateOld_length (N : V → Finset V) (x : V) (m : Move)
    {d : List V} {es : List BEntry} (hlen : es.length = d.length) :
    (updateOld N x m d es).length = d.length := by
  induction d generalizing es with
  | nil => cases es <;> simp [updateOld]
  | cons y ys ih =>
    cases es with
    | nil => simp at hlen
    | cons e es => simp [updateOld, ih (by simpa using hlen)]

private theorem updateList_length (N : V → Finset V) (d : List V) (x : V) (m : Move)
    {es : List BEntry} (hlen : es.length = d.length) :
    (updateList N d x m es).length = (x :: d).length := by
  simp [updateList, updateOld_length N x m hlen]

private theorem trimList_length (N : V → Finset V) (f : List V)
    {d : List V} {es : List BEntry} (hlen : es.length = d.length) :
    (trimList N f d es).length = d.length := by
  induction d generalizing es with
  | nil => cases es <;> simp [trimList]
  | cons y ys ih =>
    cases es with
    | nil => simp at hlen
    | cons e es => simp [trimList, ih (by simpa using hlen)]

private theorem decodeState_updateOld (N : V → Finset V) (x : V) (m : Move)
    {d : List V} (nd : d.Nodup) {es : List BEntry} (hlen : es.length = d.length)
    {z : V} (hz : z ∈ d) (hne : z ≠ x) :
    decodeState d (updateOld N x m d es) z = update N d x m (decodeState d es) z := by
  induction d generalizing es with
  | nil => simp at hz
  | cons y ys ih =>
    cases es with
    | nil => simp at hlen
    | cons e es =>
      obtain ⟨hy, nd'⟩ := List.nodup_cons.mp nd
      by_cases hzy : z = y
      · subst hzy
        simp only [updateOld, decodeState, ↓reduceIte, update, hne, BEntry.toEntry,
          shiftNat_eq_shift, Entry.mk.injEq, true_and]
        simp [Bool.or_eq_true, Bool.and_eq_true, and_assoc]
      · have hzs : z ∈ ys := (List.mem_cons.mp hz).resolve_left hzy
        simp only [updateOld, decodeState, hzy, ↓reduceIte]
        rw [ih nd' (by simpa using hlen) hzs]
        simp [update, hne, hzy]

private theorem decodeState_updateList (N : V → Finset V) (x : V) (m : Move)
    {d : List V} (nd : (x :: d).Nodup) {es : List BEntry} (hlen : es.length = d.length)
    {z : V} (hz : z ∈ x :: d) :
    decodeState (x :: d) (updateList N d x m es) z = update N d x m (decodeState d es) z := by
  obtain ⟨hx, ndd⟩ := List.nodup_cons.mp nd
  by_cases hzx : z = x
  · subst hzx
    simp only [updateList, decodeState, ↓reduceIte, update, BEntry.toEntry, Entry.mk.injEq,
      true_and]
    exact propext (xHitBool_iff N z m.1 ndd hlen)
  · have hzd : z ∈ d := (List.mem_cons.mp hz).resolve_left hzx
    simp only [updateList, decodeState, hzx, ↓reduceIte]
    exact decodeState_updateOld N x m ndd hlen hzd hzx

private theorem goodBool_iff (N : V → Finset V) (root : V) (f : List V) (z : V) (e : BEntry) :
    goodBool N root f z e = true ↔ good N root f z e.toEntry := by
  simp only [goodBool, good, BEntry.toEntry, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, liveBool_iff]
  cases hy : e.yes <;> cases hh : e.hit <;> simp

private theorem guardStepList_iff_aux (N : V → Finset V) (root x : V) (f : List V)
    {xs : List V} (nd : xs.Nodup) {us : List BEntry} (hlen : us.length = xs.length) :
    guardStepList N root x f xs us = true ↔
      ∀ z ∈ xs, z = x ∨ live N (x :: f) z → good N root f z (decodeState xs us z) := by
  induction xs generalizing us with
  | nil =>
    cases us <;> simp [guardStepList]
  | cons y ys ih =>
    cases us with
    | nil => simp at hlen
    | cons u us =>
      obtain ⟨hy, nd'⟩ := List.nodup_cons.mp nd
      simp only [guardStepList, Bool.and_eq_true, ih nd' (by simpa using hlen), List.mem_cons]
      have hcond : (decide (y = x) || liveBool N (x :: f) y) = true ↔
          y = x ∨ live N (x :: f) y := by
        simp [liveBool_iff]
      constructor
      · rintro ⟨h1, h2⟩ z (rfl | hz) hact
        · simp only [decodeState, ↓reduceIte]
          simp only [hcond.mpr hact, ↓reduceIte] at h1
          exact (goodBool_iff N root f z u).mp h1
        · have hne : z ≠ y := fun eq => hy (eq ▸ hz)
          simp only [decodeState, hne, ↓reduceIte]
          exact h2 z hz hact
      · intro h
        refine ⟨?_, ?_⟩
        · split_ifs with hc
          · have := h y (Or.inl rfl) (hcond.mp hc)
            simp only [decodeState, ↓reduceIte] at this
            exact (goodBool_iff N root f y u).mpr this
          · rfl
        · intro z hz hact
          have hne : z ≠ y := fun eq => hy (eq ▸ hz)
          have := h z (Or.inr hz) hact
          simpa [decodeState, hne] using this

private theorem guardStepList_updateList_iff (N : V → Finset V) (root x : V)
    {d f : List V} (nd : (x :: d).Nodup) {m : Move} {es : List BEntry}
    (hlen : es.length = d.length) :
    guardStepList N root x f (x :: d) (updateList N d x m es) = true ↔
      guardStep N root x d f (update N d x m (decodeState d es)) := by
  rw [guardStepList_iff_aux N root x f nd (updateList_length N d x m hlen)]
  unfold guardStep
  constructor <;> intro h z hz hact
  · rw [← decodeState_updateList N x m nd hlen hz]
    exact h z hz hact
  · rw [decodeState_updateList N x m nd hlen hz]
    exact h z hz hact

private theorem decodeState_trimList (N : V → Finset V) (f : List V)
    {xs : List V} (nd : xs.Nodup) {us : List BEntry} (hlen : us.length = xs.length) :
    decodeState xs (trimList N f xs us) = trim N xs f (decodeState xs us) := by
  classical
  funext z
  induction xs generalizing us with
  | nil =>
    cases us <;> simp [decodeState, trim]
  | cons y ys ih =>
    cases us with
    | nil => simp at hlen
    | cons u us =>
      obtain ⟨hy, nd'⟩ := List.nodup_cons.mp nd
      by_cases hzy : z = y
      · subst hzy
        simp only [trimList, decodeState, ↓reduceIte, trim, List.mem_cons, true_or, true_and]
        by_cases hl : live N f z
        · simp [hl, (liveBool_iff N f z).mpr hl]
        · have hlf : liveBool N f z = false := Bool.eq_false_iff.mpr (mt (liveBool_iff N f z).mp hl)
          simp [hl, hlf, BEntry.zero, BEntry.toEntry]
      · simp only [trimList, decodeState, hzy, ↓reduceIte]
        rw [ih nd' (by simpa using hlen)]
        simp [trim, hzy]

private theorem decodeState_trimList_updateList (N : V → Finset V) (x : V) (m : Move)
    {d f : List V} (nd : (x :: d).Nodup) {es : List BEntry} (hlen : es.length = d.length) :
    decodeState (x :: d) (trimList N f (x :: d) (updateList N d x m es)) =
      trim N (x :: d) f (update N d x m (decodeState d es)) := by
  rw [decodeState_trimList N f nd (updateList_length N d x m hlen)]
  classical
  funext z
  unfold trim
  split_ifs with h
  · exact decodeState_updateList N x m nd hlen h.1
  · rfl

/-! ### `allMoves` and candidate properties -/

theorem allMoves_length (len : ℕ) : (allMoves len).length = 2 * (len + 1) := by
  unfold allMoves
  rw [List.length_flatMap]
  have hmap : ((List.range (len + 1)).map fun gap => ([(gap, false), (gap, true)] : List Move).length) =
      List.replicate (len + 1) 2 := by
    apply List.ext_getElem <;> simp
  rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

theorem mem_allMoves {len : ℕ} {m : Move} : m ∈ allMoves len ↔ m.1 ≤ len := by
  cases m with
  | mk k b =>
    unfold allMoves
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq]
    cases b <;> constructor
    · rintro ⟨g, hg, ⟨rfl, _⟩ | ⟨_, h⟩⟩
      · omega
      · contradiction
    · intro hk
      exact ⟨k, by omega, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨g, hg, ⟨_, h⟩ | ⟨rfl, _⟩⟩
      · contradiction
      · omega
    · intro hk
      exact ⟨k, by omega, Or.inr ⟨rfl, rfl⟩⟩

theorem allMoves_nodup (len : ℕ) : (allMoves len).Nodup := by
  unfold allMoves
  rw [List.nodup_flatMap]
  refine ⟨fun g _ => by simp, ?_⟩
  exact List.nodup_range.pairwise_of_forall_ne fun a _ b _ hne => by
    intro m hm1 hm2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm2
    rcases hm1 with rfl | rfl <;> rcases hm2 with h | h <;>
      simp only [Prod.mk.injEq] at h <;> exact hne h.1

theorem expandRow_length_le (N : V → Finset V) (root : V) (M : ℕ)
    (d f : List V) (x : V) (row : List Bool × ℕ) :
    (expandRow N root M d f x row).length ≤ 2 * (d.length + 1) := by
  unfold expandRow
  exact (List.length_filterMap_le _ _).trans_eq (allMoves_length d.length)

theorem stepCandidates_length_le (N : V → Finset V) (root : V) (M : ℕ)
    (d f : List V) (x : V) (tbl : List (List Bool × ℕ)) :
    (stepCandidates N root M d f x tbl).length ≤ tbl.length * (2 * (d.length + 1)) := by
  unfold stepCandidates
  induction tbl with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    exact (Nat.add_le_add (expandRow_length_le N root M d f x r) ih).trans
      (by rw [Nat.add_comm])

theorem stepCandidates_length_le_mul_two_M (N : V → Finset V) (root : V) (M : ℕ)
    (d f : List V) (x : V) (tbl : List (List Bool × ℕ)) (hM : d.length + 1 ≤ M) :
    (stepCandidates N root M d f x tbl).length ≤ tbl.length * (2 * M) := by
  exact (stepCandidates_length_le N root M d f x tbl).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hM))

theorem stepCandidates_key_length (N : V → Finset V) (root : V) (M : ℕ)
    (d f : List V) (x : V) (tbl : List (List Bool × ℕ)) :
    ∀ c ∈ stepCandidates N root M d f x tbl, c.1.length = (x :: d).length * (M + 2) := by
  intro c hc
  simp only [stepCandidates, expandRow, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨r, _, m, _, hsome⟩ := hc
  split_ifs at hsome with hguard
  cases hsome
  rw [encodeKey_length, trimList_length N f (updateList_length N d x m (decodeKey_length M d.length r.1))]

theorem stepCandidates_weight_le (N : V → Finset V) (root : V) (M : ℕ)
    (d f : List V) (x : V) (tbl : List (List Bool × ℕ)) {B : ℕ}
    (hw : ∀ row ∈ tbl, row.2 ≤ B) :
    ∀ c ∈ stepCandidates N root M d f x tbl, c.2 ≤ B := by
  intro c hc
  simp only [stepCandidates, expandRow, List.mem_flatMap, List.mem_filterMap] at hc
  obtain ⟨r, hr, m, _, hsome⟩ := hc
  split_ifs at hsome with hguard
  cases hsome
  exact hw r hr

/-! ### Layer invariant preservation -/

theorem tableInv_init (N : V → Finset V) (root : V) (M : ℕ) (f : List V) :
    TableInv N root M [] f initTable := by
  refine ⟨by simp [initTable], ?_, ?_, ?_⟩
  · intro r hr
    simp only [initTable, List.mem_singleton] at hr
    subst hr; simp
  · intro r hr
    simp only [initTable, List.mem_singleton] at hr
    subst hr
    refine ⟨by simp [decodeKey], by simp [decodeKey, encodeKey], ?_, ?_⟩
    · exact ⟨[], Run.nil f⟩
    · simp only [List.length_nil, decodeKey]
      exact (weight_initial N root f).symm
  · intro s ms hrun
    cases hrun
    exact ⟨([], 1), by simp [initTable], rfl⟩

private theorem filter_stepCandidates_sum (N : V → Finset V) (root : V) (M : ℕ)
    (d f : List V) (x : V) (tbl : List (List Bool × ℕ)) (k : List Bool) :
    (((stepCandidates N root M d f x tbl).filter (fun c => c.1 == k)).map Prod.snd).sum =
      (((tbl.flatMap fun r => (allMoves d.length).map fun m => (r, m)).filter fun rm =>
          let u := updateList N d x rm.2 (decodeKey M d.length rm.1.1)
          guardStepList N root x f (x :: d) u &&
            (encodeKey M (trimList N f (x :: d) u) == k)).map fun rm => rm.1.2).sum := by
  unfold stepCandidates expandRow
  induction tbl with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append]
    rw [ih]
    congr 1
    generalize allMoves d.length = ms
    induction ms with
    | nil => simp
    | cons m ms ihm =>
      simp only [List.filterMap_cons, List.map_cons, List.filter_cons]
      by_cases hg : guardStepList N root x f (x :: d)
          (updateList N d x m (decodeKey M d.length r.1)) = true
      · simp only [hg, ↓reduceIte, Bool.true_and, List.filter_cons]
        by_cases hk : (encodeKey M (trimList N f (x :: d)
            (updateList N d x m (decodeKey M d.length r.1))) == k) = true
        · simp [hk, ihm]
        · simp [hk, ihm]
      · have hgf : guardStepList N root x f (x :: d)
            (updateList N d x m (decodeKey M d.length r.1)) = false :=
          Bool.eq_false_iff.mpr hg
        simp [hgf, ihm]

private theorem eq_of_fst_eq_of_nodup_map_fst {α β : Type*}
    {l : List (α × β)} (hnd : (l.map Prod.fst).Nodup)
    {x y : α × β} (hx : x ∈ l) (hy : y ∈ l) (hxy : x.1 = y.1) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a l ihl =>
    rw [List.map_cons] at hnd
    obtain ⟨ha', hndl'⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp hx with rfl | hx' <;>
      rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact (ha' (hxy ▸ List.mem_map.mpr ⟨y, hy', rfl⟩)).elim
    · exact (ha' (hxy.symm ▸ List.mem_map.mpr ⟨x, hx', rfl⟩)).elim
    · exact ihl hndl' hx' hy'

theorem tableInv_step {N : V → Finset V} {root : V} {M : ℕ}
    {agg : List (List Bool × ℕ) → List (List Bool × ℕ)}
    (sym : ∀ a b, a ∈ N b → b ∈ N a) (hagg : AggSpec agg)
    {d f : List V} {x : V} (nd : (x :: d).Nodup) (hM : (x :: d).length ≤ M)
    {tbl : List (List Bool × ℕ)} (inv : TableInv N root M d (x :: f) tbl) :
    TableInv N root M (x :: d) f (stepTable N root M agg d f x tbl) := by
  obtain ⟨hx, ndd⟩ := List.nodup_cons.mp nd
  obtain ⟨hnd, hlen, hsound, hcov⟩ := inv
  set cands := stepCandidates N root M d f x tbl
  have hcands_len : ∀ c ∈ cands, c.1.length = (x :: d).length * (M + 2) :=
    stepCandidates_key_length N root M d f x tbl
  obtain ⟨hnd', hmem', hsum'⟩ := hagg ((x :: d).length * (M + 2)) cands hcands_len
  -- Helper: every candidate corresponds to a valid Run step
  have cand_valid : ∀ c ∈ cands,
      ∃ es', es'.length = (x :: d).length ∧
        (∀ e ∈ es', e.rank < M) ∧
        c.1 = encodeKey M es' ∧
        (∃ ms', Run N root (x :: d) f ms' (decodeState (x :: d) es')) := by
    intro c hc
    simp only [cands, stepCandidates, expandRow, List.mem_flatMap, List.mem_filterMap] at hc
    obtain ⟨r, hr, m, hm, hsome⟩ := hc
    split_ifs at hsome with hguard
    cases hsome
    set es := decodeKey M d.length r.1
    set u := updateList N d x m es
    set es' := trimList N f (x :: d) u
    have hes_len : es.length = d.length := decodeKey_length M d.length r.1
    have hes'_len : es'.length = (x :: d).length :=
      trimList_length N f (updateList_length N d x m hes_len)
    obtain ⟨_, _, ⟨ms, hrun⟩, _⟩ := hsound r hr
    have hgap : m.1 ≤ d.length := mem_allMoves.mp hm
    have hgs : guardStep N root x d f (update N d x m (decodeState d es)) :=
      (guardStepList_updateList_iff N root x nd hes_len).mp hguard
    have hrun' : Run N root (x :: d) f (m :: ms) (decodeState (x :: d) es') := by
      rw [decodeState_trimList_updateList N x m nd hes_len]
      exact Run.step x m hrun hgap hgs
    have hrank : ∀ e ∈ es', e.rank < M := fun e he =>
      (decodeState_mem_rank_lt sym nd hes'_len hrun' e he).trans_le hM
    exact ⟨es', hes'_len, hrank, rfl, ⟨m :: ms, hrun'⟩⟩
  refine ⟨hnd', ?_, ?_, ?_⟩
  · -- Key lengths
    intro r' hr'
    have h1 : r'.1 ∈ (agg cands).map Prod.fst := List.mem_map.mpr ⟨r', hr', rfl⟩
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp (hmem' r'.1 |>.mp h1)
    rw [← hce]
    exact hcands_len c hc
  · -- Soundness, round-trip, rank bound, weight equality
    intro r' hr'
    have h1 : r'.1 ∈ (agg cands).map Prod.fst := List.mem_map.mpr ⟨r', hr', rfl⟩
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp (hmem' r'.1 |>.mp h1)
    obtain ⟨es', hes'_len, hrank', hck, hrun'⟩ := cand_valid c hc
    have hr'k : r'.1 = encodeKey M es' := hce.symm.trans hck
    have hdec : decodeKey M (x :: d).length r'.1 = es' := by
      rw [hr'k, ← hes'_len]
      exact decodeKey_encodeKey hrank'
    refine ⟨by rwa [hdec], by rw [hdec, hr'k], by rwa [hdec], ?_⟩
    -- Weight equality via `weight_step`
    have hv : r'.2 = ((cands.filter (fun c => c.1 == r'.1)).map Prod.snd).sum :=
      hsum' r'.1 r'.2 hr'
    rw [hv, filter_stepCandidates_sum]
    set t := decodeState (x :: d) (decodeKey M (x :: d).length r'.1)
    set allPairs := tbl.flatMap fun r => (allMoves d.length).map fun m => (r, m)
    set inPairs := allPairs.filter fun rm =>
      let u := updateList N d x rm.2 (decodeKey M d.length rm.1.1)
      guardStepList N root x f (x :: d) u &&
        (encodeKey M (trimList N f (x :: d) u) == r'.1)
    let φ : (List Bool × ℕ) × Move → State V × Move :=
      fun rm => (decodeState d (decodeKey M d.length rm.1.1), rm.2)
    have htbl_nodup : tbl.Nodup := List.Nodup.of_map Prod.fst hnd
    have hall_nodup : allPairs.Nodup := by
      unfold allPairs
      rw [List.nodup_flatMap]
      refine ⟨fun r _ => (allMoves_nodup d.length).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
      exact htbl_nodup.pairwise_of_forall_ne fun r1 _ r2 _ hne => by
        intro p hp1 hp2
        simp only [List.mem_map] at hp1 hp2
        obtain ⟨m1, _, rfl⟩ := hp1
        obtain ⟨m2, _, h⟩ := hp2
        exact hne (Prod.mk.inj h).1.symm
    have hin_nodup : inPairs.Nodup := hall_nodup.filter _
    have hin_mem_tbl : ∀ rm ∈ inPairs, rm.1 ∈ tbl := by
      intro rm hrm
      have := (List.mem_filter.mp hrm).1
      simp only [allPairs, List.mem_flatMap, List.mem_map] at this
      obtain ⟨r, hr, m, _, heq⟩ := this
      cases heq; exact hr
    have hφ_inj : ∀ a ∈ inPairs, ∀ b ∈ inPairs, φ a = φ b → a = b := by
      intro ⟨r1, m1⟩ ha ⟨r2, m2⟩ hb heq
      have hm : m1 = m2 := (Prod.mk.inj heq).2
      have hs : decodeState d (decodeKey M d.length r1.1) =
          decodeState d (decodeKey M d.length r2.1) := (Prod.mk.inj heq).1
      have hes_eq := decodeState_inj ndd (decodeKey_length M d.length r1.1)
        (decodeKey_length M d.length r2.1) hs
      have hr1 := hin_mem_tbl (r1, m1) ha
      have hr2 := hin_mem_tbl (r2, m2) hb
      have hk1 := (hsound r1 hr1).2.1
      have hk2 := (hsound r2 hr2).2.1
      have hkey : r1.1 = r2.1 := by rw [← hk1, ← hk2, hes_eq]
      have hr_eq : r1 = r2 := eq_of_fst_eq_of_nodup_map_fst hnd hr1 hr2 hkey
      cases hr_eq; cases hm; rfl
    have hmap_nodup : (inPairs.map φ).Nodup :=
      List.nodup_map_iff_inj_on hin_nodup |>.mpr hφ_inj
    classical
    have hws := weight_step N root x d f t (inPairs.map φ).toFinset
      (by
        intro a ha
        simp only [List.mem_toFinset, List.mem_map] at ha
        obtain ⟨⟨r, m⟩, hrm, rfl⟩ := ha
        have hfilt := List.mem_filter.mp hrm
        have hmem_all := hfilt.1
        simp only [allPairs, List.mem_flatMap, List.mem_map] at hmem_all
        obtain ⟨r0, hr0, m0, hm0, heq⟩ := hmem_all
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hcond := hfilt.2
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨hguard, hkeq⟩ := hcond
        have hes_len := decodeKey_length M d.length r0.1
        refine ⟨mem_allMoves.mp hm0,
          (guardStepList_updateList_iff N root x nd hes_len).mp hguard, ?_⟩
        rw [← decodeState_trimList_updateList N x m0 nd hes_len]
        have htr_len : (trimList N f (x :: d) (updateList N d x m0 (decodeKey M d.length r0.1))).length =
            (x :: d).length := trimList_length N f (updateList_length N d x m0 hes_len)
        have hrun_s := (hsound r0 hr0).2.2.1
        obtain ⟨ms, hrun_s⟩ := hrun_s
        have hrun_t : Run N root (x :: d) f (m0 :: ms)
            (decodeState (x :: d) (trimList N f (x :: d) (updateList N d x m0 (decodeKey M d.length r0.1)))) := by
          rw [decodeState_trimList_updateList N x m0 nd hes_len]
          exact Run.step x m0 hrun_s (mem_allMoves.mp hm0)
            ((guardStepList_updateList_iff N root x nd hes_len).mp hguard)
        have hrank_tr : ∀ e ∈ trimList N f (x :: d) (updateList N d x m0 (decodeKey M d.length r0.1)),
            e.rank < M := fun e he =>
          (decodeState_mem_rank_lt sym nd htr_len hrun_t e he).trans_le hM
        have hdec_tr : decodeKey M (x :: d).length r'.1 =
            trimList N f (x :: d) (updateList N d x m0 (decodeKey M d.length r0.1)) := by
          rw [← hkeq, ← htr_len]
          exact decodeKey_encodeKey hrank_tr
        simp only [t, hdec_tr])
      (by
        intro s m ms hrun_s hleads
        obtain ⟨hgap, hgs, htrim_eq⟩ := hleads
        obtain ⟨r0, hr0, hs_eq⟩ := hcov s ms hrun_s
        have hes_len := decodeKey_length M d.length r0.1
        have hm0 : m ∈ allMoves d.length := mem_allMoves.mpr hgap
        have hguard : guardStepList N root x f (x :: d)
            (updateList N d x m (decodeKey M d.length r0.1)) = true := by
          rw [guardStepList_updateList_iff N root x nd hes_len, hs_eq]
          exact hgs
        have htr_eq : decodeState (x :: d)
            (trimList N f (x :: d) (updateList N d x m (decodeKey M d.length r0.1))) =
            decodeState (x :: d) (decodeKey M (x :: d).length r'.1) := by
          rw [decodeState_trimList_updateList N x m nd hes_len, hs_eq, htrim_eq]
        have htr_len : (trimList N f (x :: d) (updateList N d x m (decodeKey M d.length r0.1))).length =
            (x :: d).length := trimList_length N f (updateList_length N d x m hes_len)
        have hlist_eq : trimList N f (x :: d) (updateList N d x m (decodeKey M d.length r0.1)) =
            decodeKey M (x :: d).length r'.1 :=
          decodeState_inj nd htr_len (decodeKey_length M (x :: d).length r'.1) htr_eq
        have hkeq : encodeKey M (trimList N f (x :: d)
            (updateList N d x m (decodeKey M d.length r0.1))) = r'.1 := by
          rw [hlist_eq, hdec, hr'k]
        have hin : (r0, m) ∈ inPairs := by
          refine List.mem_filter.mpr ⟨?_, ?_⟩
          · exact List.mem_flatMap.mpr ⟨r0, hr0, List.mem_map.mpr ⟨m, hm0, rfl⟩⟩
          · simp [hguard, hkeq]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(r0, m), hin, by simp [φ, hs_eq]⟩))
    rw [hws, List.sum_toFinset _ hmap_nodup, List.map_map]
    congr 1
    apply List.map_congr_left
    intro rm hrm
    exact (hsound rm.1 (hin_mem_tbl rm hrm)).2.2.2
  · -- Completeness (cover)
    intro t ms' hrun'
    cases hrun' with
    | @step _ _ ms s _ m hrun_s hgap hgs =>
      obtain ⟨r0, hr0, hs_eq⟩ := hcov s ms hrun_s
      have hes_len := decodeKey_length M d.length r0.1
      have hguard : guardStepList N root x f (x :: d)
          (updateList N d x m (decodeKey M d.length r0.1)) = true := by
        rw [guardStepList_updateList_iff N root x nd hes_len, hs_eq]
        exact hgs
      set es' := trimList N f (x :: d) (updateList N d x m (decodeKey M d.length r0.1))
      have hes'_len : es'.length = (x :: d).length :=
        trimList_length N f (updateList_length N d x m hes_len)
      have hdec_es' : decodeState (x :: d) es' = trim N (x :: d) f (update N d x m s) := by
        rw [decodeState_trimList_updateList N x m nd hes_len, hs_eq]
      have hc_mem : (encodeKey M es', r0.2) ∈ cands := by
        refine List.mem_flatMap.mpr ⟨r0, hr0, List.mem_filterMap.mpr ⟨m, mem_allMoves.mpr hgap, ?_⟩⟩
        simp [hguard, es']
      have hk_mem : encodeKey M es' ∈ (agg cands).map Prod.fst :=
        (hmem' (encodeKey M es')).mpr (List.mem_map.mpr ⟨(encodeKey M es', r0.2), hc_mem, rfl⟩)
      obtain ⟨r', hr', hr'k⟩ := List.mem_map.mp hk_mem
      have hrun_es' : Run N root (x :: d) f (m :: ms) (decodeState (x :: d) es') := by
        rw [hdec_es']
        exact Run.step x m hrun_s hgap hgs
      have hrank' : ∀ e ∈ es', e.rank < M := fun e he =>
        (decodeState_mem_rank_lt sym nd hes'_len hrun_es' e he).trans_le hM
      refine ⟨r', hr', ?_⟩
      rw [hr'k, ← hes'_len, decodeKey_encodeKey hrank', hdec_es']

theorem tableInv_runDP {N : V → Finset V} {root : V} {M : ℕ}
    {agg : List (List Bool × ℕ) → List (List Bool × ℕ)}
    (sym : ∀ a b, a ∈ N b → b ∈ N a) (hagg : AggSpec agg) :
    ∀ (f d : List V) (tbl : List (List Bool × ℕ)),
      (d.reverse ++ f).Nodup →
      d.length + f.length ≤ M →
      TableInv N root M d f tbl →
      TableInv N root M (f.reverse ++ d) [] (runDP N root M agg d f tbl) := by
  intro f
  induction f with
  | nil =>
    intro d tbl _ _ inv
    simpa [runDP] using inv
  | cons x f ih =>
    intro d tbl nd hM inv
    have nd' : ((x :: d).reverse ++ f).Nodup := by
      simpa [List.reverse_cons, List.append_assoc] using nd
    have nd_xd : (x :: d).Nodup :=
      List.nodup_reverse.mp (List.nodup_append.mp nd').1
    have hM_xd : (x :: d).length ≤ M := by
      simp only [List.length_cons] at hM ⊢; omega
    have inv' := tableInv_step sym hagg nd_xd hM_xd inv
    have hres := ih (x :: d) (stepTable N root M agg d f x tbl) nd'
      (by simp only [List.length_cons] at hM ⊢; omega) inv'
    simpa [runDP, List.reverse_cons, List.append_assoc] using hres

theorem tableInv_dpTable {N : V → Finset V} {root : V} {M : ℕ}
    {agg : List (List Bool × ℕ) → List (List Bool × ℕ)}
    (sym : ∀ a b, a ∈ N b → b ∈ N a) (hagg : AggSpec agg)
    {order : List V} (nd : order.Nodup) (hM : order.length ≤ M) :
    TableInv N root M order.reverse [] (dpTable N root M agg order) := by
  have h := tableInv_runDP sym hagg order [] initTable (by simpa using nd) (by simpa using hM)
    (tableInv_init N root M order)
  simpa [dpTable] using h

private theorem run_nil_eq_emptyState {N : V → Finset V} {root : V}
    (sym : ∀ a b, a ∈ N b → b ∈ N a) {d : List V} (nd : d.Nodup)
    {ms : List Move} {s : State V} (hrun : Run N root d [] ms s) :
    s = emptyState V := by
  obtain ⟨l, A, bld⟩ := hrun.exists_build N
  have htrim := ((run_iff N sym bld nd [] s).mp hrun).2
  rw [htrim]
  funext z
  simp [trim, live, emptyState]

theorem dpCount_eq {N : V → Finset V} {root : V} {M : ℕ}
    {agg : List (List Bool × ℕ) → List (List Bool × ℕ)}
    (sym : ∀ a b, a ∈ N b → b ∈ N a) (hagg : AggSpec agg)
    {order : List V} (nd : order.Nodup) (hM : order.length ≤ M) :
    dpCount N root M agg order = weight N root order.reverse [] (emptyState V) := by
  have inv := tableInv_dpTable sym hagg (root := root) (M := M) nd hM
  obtain ⟨_, _, hsound, hcov⟩ := inv
  unfold dpCount
  cases htbl : dpTable N root M agg order with
  | nil =>
    symm
    unfold weight
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ms hms
    have hrun := (mem_histories N).mp hms
    obtain ⟨r, hr, _⟩ := hcov (emptyState V) ms hrun
    rw [htbl] at hr
    simp at hr
  | cons row rest =>
    cases row with
    | mk k w =>
      have hmem : (k, w) ∈ dpTable N root M agg order := by rw [htbl]; simp
      obtain ⟨_, _, ⟨ms, hrun⟩, hw⟩ := hsound (k, w) hmem
      have heq := run_nil_eq_emptyState sym (List.nodup_reverse.mpr nd) hrun
      rw [heq] at hw
      exact hw

/-! ### Weight and row-count bounds for aggregation -/

theorem table_key_length {N : V → Finset V} {root : V} {M : ℕ} {d f : List V}
    {tbl : List (List Bool × ℕ)} (inv : TableInv N root M d f tbl) :
    ∀ r ∈ tbl, r.1.length = d.length * (M + 2) :=
  inv.2.1

end Proofs

theorem table_weight_le {V : Type} [DecidableEq V] {N : V → Finset V} {root : V} {M : ℕ}
    {d f : List V} {tbl : List (List Bool × ℕ)} (inv : TableInv N root M d f tbl)
    (hM : d.length ≤ M) :
    ∀ r ∈ tbl, r.2 ≤ 2 ^ M * M.factorial := by
  intro r hr
  rw [(inv.2.2.1 r hr).2.2.2]
  exact (weight_bound N root d f _).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hM) (Nat.factorial_le hM))

/-! ### Specialization to `scan r` on square and honeycomb lattices -/

section Scan

variable {N : Vertex → Finset Vertex}

theorem scanCount_eq (lat : N = square ∨ N = honeycomb)
    {agg : List (List Bool × ℕ) → List (List Bool × ℕ)} (hagg : AggSpec agg) (r : ℕ) :
    scanCount N agg r = weight N origin (scan r).reverse [] (emptyState Vertex) := by
  unfold scanCount
  exact dpCount_eq (symmetric lat) hagg (sort_nodup ..) (scan_length r).le

theorem scan_table_length (lat : N = square ∨ N = honeycomb) {r : ℕ}
    {d f : List Vertex} (cut : d.reverse ++ f = scan r)
    {tbl : List (List Bool × ℕ)}
    (inv : TableInv N origin (1 + 2 * r * (r + 1)) d f tbl) :
    tbl.length ≤ (4 * (1 + 2 * r * (r + 1))) ^ (r + 2) := by
  classical
  set M := 1 + 2 * r * (r + 1)
  obtain ⟨hnd, _, hsound, _⟩ := inv
  have hnd_cut : (d.reverse ++ f).Nodup := by rw [cut]; exact sort_nodup ..
  have hnd_d : d.Nodup := by simpa using (List.nodup_append.mp hnd_cut).1
  let dec : List Bool × ℕ → State Vertex := fun row => decodeState d (decodeKey M d.length row.1)
  have htbl_nd : tbl.Nodup := List.Nodup.of_map Prod.fst hnd
  have hdec_inj : ∀ r1 ∈ tbl, ∀ r2 ∈ tbl, dec r1 = dec r2 → r1 = r2 := by
    intro r1 hr1 r2 hr2 heq
    have hes := decodeState_inj hnd_d (decodeKey_length M d.length r1.1)
      (decodeKey_length M d.length r2.1) heq
    have hkey : r1.1 = r2.1 := by
      rw [← (hsound r1 hr1).2.1, ← (hsound r2 hr2).2.1, hes]
    exact eq_of_fst_eq_of_nodup_map_fst hnd hr1 hr2 hkey
  have hmap_nd : (tbl.map dec).Nodup :=
    (List.nodup_map_iff_inj_on htbl_nd).mpr hdec_inj
  have hcard : (tbl.map dec).toFinset.card = tbl.length := by
    rw [List.toFinset_card_of_nodup hmap_nd, List.length_map]
  rw [← hcard]
  apply scan_states lat cut
  intro t ht
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  exact (hsound row hrow).2.2.1

theorem scan_stepCandidates_length (lat : N = square ∨ N = honeycomb) {r : ℕ}
    {d f : List Vertex} {x : Vertex} (cut : d.reverse ++ x :: f = scan r)
    {tbl : List (List Bool × ℕ)}
    (inv : TableInv N origin (1 + 2 * r * (r + 1)) d (x :: f) tbl) :
    let M := 1 + 2 * r * (r + 1)
    (stepCandidates N origin M d f x tbl).length ≤ (4 * M) ^ (r + 2) * (2 * M) := by
  have hlen := congrArg List.length cut
  rw [List.length_append, List.length_reverse, List.length_cons, scan_length] at hlen
  have hM : d.length + 1 ≤ 1 + 2 * r * (r + 1) := by omega
  exact (stepCandidates_length_le_mul_two_M N origin (1 + 2 * r * (r + 1)) d f x tbl hM).trans
    (Nat.mul_le_mul_right _ (scan_table_length lat cut inv))

theorem scan_table_weight_le {r : ℕ} {d f : List Vertex}
    (cut : d.reverse ++ f = scan r) {tbl : List (List Bool × ℕ)}
    (inv : TableInv N origin (1 + 2 * r * (r + 1)) d f tbl) :
    let M := 1 + 2 * r * (r + 1)
    ∀ row ∈ tbl, row.2 ≤ 2 ^ M * M.factorial := by
  dsimp only
  intro row hrow
  rw [(inv.2.2.1 row hrow).2.2.2]
  exact scan_weight cut _

end Scan

end RsaMoments.PlaneDP
