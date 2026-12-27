module
public import RsaMoments.PlaneCost
public import RsaMoments.PlaneDP
import all RsaMoments.PlaneCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section
namespace RsaMoments.PlaneAggregate

open RsaMoments.PlaneCost RsaMoments.PlaneDP

/-! ### Bit-length and primitive bit-operation cost model -/

/-- Bit-length of a natural number (at least 1). -/
@[expose] def bitLen (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Signed bit-length of an integer (magnitude bits plus sign bit). -/
@[expose] def intBitLen (z : ℤ) : ℕ := bitLen z.natAbs + 1

/-- Bit-operation cost of adding two natural numbers (linear in operand bit-lengths). -/
@[expose] def addBitCost (a b : ℕ) : ℕ := bitLen a + bitLen b + 1

/-- Bit-operation cost of comparing two natural numbers (linear in operand bit-lengths). -/
@[expose] def cmpBitCost (a b : ℕ) : ℕ := bitLen a + bitLen b + 1

/-- Bit-operation cost of schoolbook multiplication of two natural numbers. -/
@[expose] def mulBitCost (a b : ℕ) : ℕ := bitLen a * bitLen b + 1

theorem bitLen_pos (n : ℕ) : 1 ≤ bitLen n := by
  unfold bitLen; omega

theorem bitLen_mono {a b : ℕ} (h : a ≤ b) : bitLen a ≤ bitLen b :=
  Nat.add_le_add_right (Nat.log_mono_right h) 1

theorem bitLen_le_succ (n : ℕ) : bitLen n ≤ n + 1 := by
  unfold bitLen
  exact Nat.add_le_add_right (Nat.log_le_self 2 n) 1

theorem bitLen_two_pow (k : ℕ) : bitLen (2 ^ k) = k + 1 := by
  unfold bitLen
  rw [Nat.log_pow (by decide : 1 < 2)]

theorem bitLen_mul_le (a b : ℕ) : bitLen (a * b) ≤ bitLen a + bitLen b := by
  by_cases ha : a = 0
  · subst ha; simp [bitLen]
  by_cases hb : b = 0
  · subst hb; simp [bitLen]
  have ha_lt : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by decide) a
  have hb_lt : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by decide) b
  have hmul : a * b < 2 ^ (bitLen a + bitLen b) := by
    rw [pow_add]
    exact Nat.mul_lt_mul'' ha_lt hb_lt
  have hlog : Nat.log 2 (a * b) < bitLen a + bitLen b :=
    Nat.log_lt_of_lt_pow (Nat.mul_ne_zero ha hb) hmul
  unfold bitLen at hlog ⊢
  omega

theorem bitLen_pow_le (a k : ℕ) : bitLen (a ^ k) ≤ k * bitLen a + 1 := by
  induction k with
  | zero => simp [bitLen]
  | succ k ih =>
    rw [pow_succ]
    have h := bitLen_mul_le (a ^ k) a
    have : (k + 1) * bitLen a + 1 = k * bitLen a + 1 + bitLen a := by ring
    omega

theorem bitLen_factorial_le (M : ℕ) : bitLen M.factorial ≤ M * bitLen M + 1 :=
  (bitLen_mono (Nat.factorial_le_pow M)).trans (bitLen_pow_le M M)

theorem bitLen_two_pow_mul_factorial (M : ℕ) :
    bitLen (2 ^ M * M.factorial) ≤ M * bitLen M + M + 2 := by
  have h1 := bitLen_mul_le (2 ^ M) M.factorial
  rw [bitLen_two_pow] at h1
  have h2 := bitLen_factorial_le M
  omega

theorem bitLen_two_pow_mul_factorial_sq (M : ℕ) :
    bitLen (2 ^ M * M.factorial) ≤ M * M + 2 * M + 2 := by
  have h1 := bitLen_two_pow_mul_factorial M
  have h2 : M * bitLen M ≤ M * (M + 1) := Nat.mul_le_mul_left M (bitLen_le_succ M)
  nlinarith

theorem addBitCost_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    addBitCost a b ≤ addBitCost a' b' := by
  unfold addBitCost
  have := bitLen_mono ha
  have := bitLen_mono hb
  omega

theorem cmpBitCost_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    cmpBitCost a b ≤ cmpBitCost a' b' := by
  unfold cmpBitCost
  have := bitLen_mono ha
  have := bitLen_mono hb
  omega

theorem mulBitCost_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    mulBitCost a b ≤ mulBitCost a' b' := by
  unfold mulBitCost
  exact Nat.add_le_add_right (Nat.mul_le_mul (bitLen_mono ha) (bitLen_mono hb)) 1

/-! ### Fixed-width bitstring radix aggregation with simultaneous bit-cost tracking -/

/-- Partition rows by the head bit of their key, charging key-copy and weight-copy bits. -/
@[expose] def splitByBitCost :
    List (List Bool × ℕ) → List (List Bool × ℕ) × List (List Bool × ℕ) × ℕ
  | [] => ([], [], 1)
  | (false :: k, v) :: rs =>
      let (z, o, c) := splitByBitCost rs
      ((k, v) :: z, o, c + k.length + bitLen v + 2)
  | (true :: k, v) :: rs =>
      let (z, o, c) := splitByBitCost rs
      (z, (k, v) :: o, c + k.length + bitLen v + 2)
  | ([], _) :: rs =>
      let (z, o, c) := splitByBitCost rs
      (z, o, c + 1)

/-- Sum weights of empty-key rows, charging binary addition bit cost at every step. -/
@[expose] def sumWeightsCost : List (List Bool × ℕ) → ℕ × ℕ
  | [] => (0, 1)
  | (_, v) :: rs =>
      let (s, c) := sumWeightsCost rs
      (v + s, c + addBitCost v s)

/-- Prepend a bit to every key in a list, charging key-copy and weight-copy bits. -/
@[expose] def prependBitCost (b : Bool) :
    List (List Bool × ℕ) → List (List Bool × ℕ) × ℕ
  | [] => ([], 1)
  | (k, v) :: rs =>
      let (res, c) := prependBitCost b rs
      ((b :: k, v) :: res, c + k.length + bitLen v + 2)

/-- Concatenate two row lists, charging key-copy and weight-copy bits for the left list. -/
@[expose] def appendRowsCost :
    List (List Bool × ℕ) → List (List Bool × ℕ) → List (List Bool × ℕ) × ℕ
  | [], ys => (ys, 1)
  | (k, v) :: xs, ys =>
      let (res, c) := appendRowsCost xs ys
      ((k, v) :: res, c + k.length + bitLen v + 2)

/-- Recursive radix aggregation on fixed-width `w` bitstring keys.
    Stops immediately on empty input without generating unused bitstrings. -/
@[expose] def aggAuxCost : ℕ → List (List Bool × ℕ) → List (List Bool × ℕ) × ℕ
  | _, [] => ([], 1)
  | 0, rows =>
      let (s, c) := sumWeightsCost rows
      ([([], s)], c + 1)
  | w + 1, rows =>
      let (z, o, c_split) := splitByBitCost rows
      let (rz, cz) := aggAuxCost w z
      let (ro, co) := aggAuxCost w o
      let (pz, cpz) := prependBitCost false rz
      let (po, cpo) := prependBitCost true ro
      let (res, capp) := appendRowsCost pz po
      (res, c_split + cz + co + cpz + cpo + capp + 1)

/-- Top-level costed aggregation function on fixed-width bitstring keys. -/
@[expose] def aggCost : List (List Bool × ℕ) → List (List Bool × ℕ) × ℕ
  | [] => ([], 1)
  | (k, v) :: rs => aggAuxCost k.length ((k, v) :: rs)

/-- Executable aggregation function satisfying `PlaneDP.AggSpec`. -/
@[expose] def agg (rows : List (List Bool × ℕ)) : List (List Bool × ℕ) :=
  (aggCost rows).1

/-! ### Correctness of `agg` (`PlaneDP.AggSpec agg`) -/

private theorem sumWeightsCost_fst (rows : List (List Bool × ℕ)) :
    (sumWeightsCost rows).1 = (rows.map Prod.snd).sum := by
  induction rows with
  | nil => simp [sumWeightsCost]
  | cons r rs ih =>
    cases r with
    | mk k v => simp [sumWeightsCost, ih]

private theorem prependBitCost_fst (b : Bool) (rows : List (List Bool × ℕ)) :
    (prependBitCost b rows).1 = rows.map (fun r => (b :: r.1, r.2)) := by
  induction rows with
  | nil => simp [prependBitCost]
  | cons r rs ih =>
    cases r with
    | mk k v => simp [prependBitCost, ih]

private theorem appendRowsCost_fst (xs ys : List (List Bool × ℕ)) :
    (appendRowsCost xs ys).1 = xs ++ ys := by
  induction xs with
  | nil => simp [appendRowsCost]
  | cons r rs ih =>
    cases r with
    | mk k v => simp [appendRowsCost, ih]

private theorem splitByBitCost_fst_eq (rows : List (List Bool × ℕ)) :
    (splitByBitCost rows).1 =
      rows.filterMap (fun r => match r.1 with | false :: k => some (k, r.2) | _ => none) := by
  induction rows with
  | nil => simp [splitByBitCost]
  | cons r rs ih =>
    cases r with
    | mk k v =>
      cases k with
      | nil => simp [splitByBitCost, ih]
      | cons b k' =>
        cases b <;> simp [splitByBitCost, ih]

private theorem splitByBitCost_snd_fst_eq (rows : List (List Bool × ℕ)) :
    (splitByBitCost rows).2.1 =
      rows.filterMap (fun r => match r.1 with | true :: k => some (k, r.2) | _ => none) := by
  induction rows with
  | nil => simp [splitByBitCost]
  | cons r rs ih =>
    cases r with
    | mk k v =>
      cases k with
      | nil => simp [splitByBitCost, ih]
      | cons b k' =>
        cases b <;> simp [splitByBitCost, ih]

private theorem splitByBitCost_lengths {w : ℕ} {rows : List (List Bool × ℕ)}
    (hlen : ∀ r ∈ rows, r.1.length = w + 1) :
    (splitByBitCost rows).1.length + (splitByBitCost rows).2.1.length = rows.length ∧
    (∀ r ∈ (splitByBitCost rows).1, r.1.length = w) ∧
    (∀ r ∈ (splitByBitCost rows).2.1, r.1.length = w) := by
  induction rows with
  | nil => simp [splitByBitCost]
  | cons r rs ih =>
    cases r with
    | mk k v =>
      have hr : k.length = w + 1 := hlen (k, v) (by simp)
      have hrs : ∀ r' ∈ rs, r'.1.length = w + 1 := fun r' hr' => hlen r' (by simp [hr'])
      obtain ⟨hl, hz, ho⟩ := ih hrs
      rcases hsp : splitByBitCost rs with ⟨z, o, c⟩
      simp only [hsp] at hl hz ho
      cases k with
      | nil => simp at hr
      | cons b k' =>
        have hk' : k'.length = w := by simpa using hr
        cases b
        · refine ⟨by simp [splitByBitCost, hsp]; omega, ?_, by simpa [splitByBitCost, hsp] using ho⟩
          intro r' hr'
          simp only [splitByBitCost, hsp, List.mem_cons] at hr'
          rcases hr' with rfl | hr'
          · exact hk'
          · exact hz r' hr'
        · refine ⟨by simp [splitByBitCost, hsp]; omega, by simpa [splitByBitCost, hsp] using hz, ?_⟩
          intro r' hr'
          simp only [splitByBitCost, hsp, List.mem_cons] at hr'
          rcases hr' with rfl | hr'
          · exact hk'
          · exact ho r' hr'

private theorem splitByBitCost_filter_sum_false (rows : List (List Bool × ℕ)) (k : List Bool) :
    (((splitByBitCost rows).1.filter (fun r => r.1 == k)).map Prod.snd).sum =
      ((rows.filter (fun r => r.1 == false :: k)).map Prod.snd).sum := by
  induction rows with
  | nil => simp [splitByBitCost]
  | cons r rs ih =>
    cases r with
    | mk k0 v =>
      cases k0 with
      | nil => simp [splitByBitCost, ih]
      | cons b k' =>
        cases b
        · simp only [splitByBitCost, List.filter_cons]
          by_cases hk : (k' == k) = true
          · have hk2 : ((false :: k') == (false :: k)) = true := by simpa using hk
            simp [hk, hk2, ih]
          · have hk1 : (k' == k) = false := Bool.eq_false_iff.mpr hk
            have hk2 : ((false :: k') == (false :: k)) = false := by simpa using hk1
            simp [hk1, hk2, ih]
        · simp [splitByBitCost, ih]

private theorem splitByBitCost_filter_sum_true (rows : List (List Bool × ℕ)) (k : List Bool) :
    (((splitByBitCost rows).2.1.filter (fun r => r.1 == k)).map Prod.snd).sum =
      ((rows.filter (fun r => r.1 == true :: k)).map Prod.snd).sum := by
  induction rows with
  | nil => simp [splitByBitCost]
  | cons r rs ih =>
    cases r with
    | mk k0 v =>
      cases k0 with
      | nil => simp [splitByBitCost, ih]
      | cons b k' =>
        cases b
        · simp [splitByBitCost, ih]
        · simp only [splitByBitCost, List.filter_cons]
          by_cases hk : (k' == k) = true
          · have hk2 : ((true :: k') == (true :: k)) = true := by simpa using hk
            simp [hk, hk2, ih]
          · have hk1 : (k' == k) = false := Bool.eq_false_iff.mpr hk
            have hk2 : ((true :: k') == (true :: k)) = false := by simpa using hk1
            simp [hk1, hk2, ih]

private theorem mem_map_fst_splitByBitCost_false (rows : List (List Bool × ℕ)) (k : List Bool) :
    k ∈ (splitByBitCost rows).1.map Prod.fst ↔ (false :: k) ∈ rows.map Prod.fst := by
  rw [splitByBitCost_fst_eq]
  simp only [List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨⟨k', v⟩, ⟨⟨k0, v0⟩, hr, hsome⟩, rfl⟩
    cases k0 with
    | nil => simp at hsome
    | cons b k1 =>
      cases b
      · simp at hsome
        obtain ⟨rfl, rfl⟩ := hsome
        exact ⟨(false :: k1, v0), hr, rfl⟩
      · simp at hsome
  · rintro ⟨⟨k0, v0⟩, hr, hkeq⟩
    dsimp only at hkeq
    subst hkeq
    exact ⟨(k, v0), ⟨(false :: k, v0), hr, by simp⟩, rfl⟩

private theorem mem_map_fst_splitByBitCost_true (rows : List (List Bool × ℕ)) (k : List Bool) :
    k ∈ (splitByBitCost rows).2.1.map Prod.fst ↔ (true :: k) ∈ rows.map Prod.fst := by
  rw [splitByBitCost_snd_fst_eq]
  simp only [List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨⟨k', v⟩, ⟨⟨k0, v0⟩, hr, hsome⟩, rfl⟩
    cases k0 with
    | nil => simp at hsome
    | cons b k1 =>
      cases b
      · simp at hsome
      · simp at hsome
        obtain ⟨rfl, rfl⟩ := hsome
        exact ⟨(true :: k1, v0), hr, rfl⟩
  · rintro ⟨⟨k0, v0⟩, hr, hkeq⟩
    dsimp only at hkeq
    subst hkeq
    exact ⟨(k, v0), ⟨(true :: k, v0), hr, by simp⟩, rfl⟩

theorem aggAuxCost_spec :
    ∀ (w : ℕ) (rows : List (List Bool × ℕ)),
      (∀ r ∈ rows, r.1.length = w) →
      ((aggAuxCost w rows).1.map Prod.fst).Nodup ∧
      (∀ k, k ∈ (aggAuxCost w rows).1.map Prod.fst ↔ k ∈ rows.map Prod.fst) ∧
      (∀ k v, (k, v) ∈ (aggAuxCost w rows).1 →
        v = ((rows.filter (fun r => r.1 == k)).map Prod.snd).sum) ∧
      (aggAuxCost w rows).1.length ≤ rows.length := by
  intro w
  induction w with
  | zero =>
    intro rows hlen
    cases rows with
    | nil =>
      simp [aggAuxCost]
    | cons r rs =>
      have hall_nil : ∀ x ∈ r :: rs, x.1 = [] := fun x hx =>
        List.eq_nil_of_length_eq_zero (hlen x hx)
      have hfilt : (r :: rs).filter (fun x => x.1 == []) = r :: rs := by
        apply List.filter_eq_self.mpr
        intro x hx
        simp [hall_nil x hx]
      refine ⟨by simp [aggAuxCost], ?_, ?_, ?_⟩
      · intro k
        change k ∈ [[]] ↔ k ∈ (r :: rs).map Prod.fst
        rw [List.mem_singleton]
        constructor
        · rintro rfl
          exact List.mem_map.mpr ⟨r, by simp, hall_nil r (by simp)⟩
        · intro hk
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
          exact hall_nil x hx
      · intro k v hmem
        simp only [aggAuxCost, List.mem_singleton, Prod.mk.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        rw [hfilt, sumWeightsCost_fst]
      · simp [aggAuxCost]
  | succ w ih =>
    intro rows hlen
    cases rows with
    | nil =>
      simp [aggAuxCost]
    | cons r0 rs0 =>
      set rows := r0 :: rs0
      set z := (splitByBitCost rows).1
      set o := (splitByBitCost rows).2.1
      obtain ⟨hsum_len, hz_len, ho_len⟩ := splitByBitCost_lengths hlen
      obtain ⟨hz_nd, hz_mem, hz_sum, hz_card⟩ := ih z hz_len
      obtain ⟨ho_nd, ho_mem, ho_sum, ho_card⟩ := ih o ho_len
      have hres : (aggAuxCost (w + 1) rows).1 =
          (aggAuxCost w z).1.map (fun r => (false :: r.1, r.2)) ++
          (aggAuxCost w o).1.map (fun r => (true :: r.1, r.2)) := by
        simp [aggAuxCost, z, o, appendRowsCost_fst, prependBitCost_fst]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hres, List.map_append, List.map_map, List.map_map, List.nodup_append]
        refine ⟨?_, ?_, ?_⟩
        · have : ((aggAuxCost w z).1.map (Prod.fst ∘ fun r => (false :: r.1, r.2))) =
              ((aggAuxCost w z).1.map Prod.fst).map (false :: ·) := by
            simp [List.map_map, Function.comp_def]
          rw [this]
          exact hz_nd.map (fun _ _ h => List.cons.inj h |>.2)
        · have : ((aggAuxCost w o).1.map (Prod.fst ∘ fun r => (true :: r.1, r.2))) =
              ((aggAuxCost w o).1.map Prod.fst).map (true :: ·) := by
            simp [List.map_map, Function.comp_def]
          rw [this]
          exact ho_nd.map (fun _ _ h => List.cons.inj h |>.2)
        · intro a ha b hb
          simp only [List.mem_map, Function.comp_apply] at ha hb
          obtain ⟨⟨ka, _⟩, _, rfl⟩ := ha
          obtain ⟨⟨kb, _⟩, _, rfl⟩ := hb
          simp
      · intro k
        rw [hres, List.map_append, List.mem_append]
        cases k with
        | nil =>
          constructor
          · rintro (h | h) <;> simp at h
          · intro h
            obtain ⟨x, hx, hxk⟩ := List.mem_map.mp h
            have := hlen x hx
            rw [hxk] at this
            simp at this
        | cons b k' =>
          cases b
          · constructor
            · rintro (h | h)
              · simp only [List.map_map, List.mem_map, Function.comp_apply] at h
                obtain ⟨⟨k1, v1⟩, hmem1, heq⟩ := h
                have hk1 : k1 = k' := (List.cons.inj heq).2
                subst hk1
                exact (mem_map_fst_splitByBitCost_false rows k1).mp
                  ((hz_mem k1).mp (List.mem_map.mpr ⟨(k1, v1), hmem1, rfl⟩))
              · simp only [List.map_map, List.mem_map, Function.comp_apply] at h
                obtain ⟨⟨k1, v1⟩, _, heq⟩ := h
                simp at heq
            · intro h
              left
              simp only [List.map_map, List.mem_map, Function.comp_apply]
              have h1 := (hz_mem k').mpr ((mem_map_fst_splitByBitCost_false rows k').mpr h)
              obtain ⟨⟨k1, v1⟩, hmem1, heq⟩ := List.mem_map.mp h1
              dsimp only at heq
              subst heq
              exact ⟨(k1, v1), hmem1, rfl⟩
          · constructor
            · rintro (h | h)
              · simp only [List.map_map, List.mem_map, Function.comp_apply] at h
                obtain ⟨⟨k1, v1⟩, _, heq⟩ := h
                simp at heq
              · simp only [List.map_map, List.mem_map, Function.comp_apply] at h
                obtain ⟨⟨k1, v1⟩, hmem1, heq⟩ := h
                have hk1 : k1 = k' := (List.cons.inj heq).2
                subst hk1
                exact (mem_map_fst_splitByBitCost_true rows k1).mp
                  ((ho_mem k1).mp (List.mem_map.mpr ⟨(k1, v1), hmem1, rfl⟩))
            · intro h
              right
              simp only [List.map_map, List.mem_map, Function.comp_apply]
              have h1 := (ho_mem k').mpr ((mem_map_fst_splitByBitCost_true rows k').mpr h)
              obtain ⟨⟨k1, v1⟩, hmem1, heq⟩ := List.mem_map.mp h1
              dsimp only at heq
              subst heq
              exact ⟨(k1, v1), hmem1, rfl⟩
      · intro k v hmem
        rw [hres, List.mem_append, List.mem_map, List.mem_map] at hmem
        rcases hmem with ⟨⟨k', v'⟩, hm, heq⟩ | ⟨⟨k', v'⟩, hm, heq⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          rw [hz_sum k' v' hm]
          exact splitByBitCost_filter_sum_false rows k'
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          rw [ho_sum k' v' hm]
          exact splitByBitCost_filter_sum_true rows k'
      · rw [hres, List.length_append, List.length_map, List.length_map]
        dsimp only [z, o] at hz_card ho_card ⊢
        omega

/-- `agg` satisfies `PlaneDP.AggSpec`. -/
theorem agg_spec : AggSpec agg := by
  intro w rows hlen
  cases rows with
  | nil =>
    simp [agg, aggCost]
  | cons r rs =>
    cases r with
    | mk k v =>
      have hk : k.length = w := hlen (k, v) (by simp)
      have hspec := aggAuxCost_spec w ((k, v) :: rs) hlen
      simpa [agg, aggCost, hk] using And.intro hspec.1 (And.intro hspec.2.1 hspec.2.2.1)

/-! ### Bit-cost upper bound for `aggCost` -/

private theorem sumWeightsCost_cost_le (rows : List (List Bool × ℕ)) {W : ℕ}
    (hsum : (rows.map Prod.snd).sum ≤ W) :
    (sumWeightsCost rows).2 ≤ rows.length * (2 * bitLen W + 1) + 1 := by
  induction rows with
  | nil => simp [sumWeightsCost]
  | cons r rs ih =>
    cases r with
    | mk k v =>
      simp only [List.map_cons, List.sum_cons] at hsum
      have hv : v ≤ W := by omega
      have hrs : (rs.map Prod.snd).sum ≤ W := by omega
      have hih := ih hrs
      have hadd : addBitCost v (sumWeightsCost rs).1 ≤ 2 * bitLen W + 1 := by
        rw [sumWeightsCost_fst]
        unfold addBitCost
        have h1 := bitLen_mono hv
        have h2 := bitLen_mono hrs
        omega
      simp only [sumWeightsCost, List.length_cons]
      rw [Nat.succ_mul]
      omega

private theorem splitByBitCost_cost_le {w W : ℕ} {rows : List (List Bool × ℕ)}
    (hlen : ∀ r ∈ rows, r.1.length = w + 1)
    (hw : ∀ r ∈ rows, r.2 ≤ W) :
    (splitByBitCost rows).2.2 ≤ rows.length * (w + bitLen W + 2) + 1 := by
  induction rows with
  | nil => simp [splitByBitCost]
  | cons r rs ih =>
    cases r with
    | mk k v =>
      have hk : k.length = w + 1 := hlen (k, v) (by simp)
      have hv : v ≤ W := hw (k, v) (by simp)
      have hbv : bitLen v ≤ bitLen W := bitLen_mono hv
      have hih := ih (fun r' hr' => hlen r' (by simp [hr'])) (fun r' hr' => hw r' (by simp [hr']))
      rcases hsp : splitByBitCost rs with ⟨z, o, c⟩
      simp only [hsp] at hih
      cases k with
      | nil => simp at hk
      | cons b k' =>
        have hk' : k'.length = w := by simpa using hk
        cases b <;> simp only [splitByBitCost, hsp, List.length_cons, hk'] <;>
          rw [Nat.succ_mul] <;> omega

private theorem prependBitCost_cost_le (b : Bool) {w W : ℕ} {rows : List (List Bool × ℕ)}
    (hlen : ∀ r ∈ rows, r.1.length = w) (hw : ∀ r ∈ rows, r.2 ≤ W) :
    (prependBitCost b rows).2 ≤ rows.length * (w + bitLen W + 2) + 1 := by
  induction rows with
  | nil => simp [prependBitCost]
  | cons r rs ih =>
    cases r with
    | mk k v =>
      have hk : k.length = w := hlen (k, v) (by simp)
      have hbv : bitLen v ≤ bitLen W := bitLen_mono (hw (k, v) (by simp))
      have hih := ih (fun r' hr' => hlen r' (by simp [hr'])) (fun r' hr' => hw r' (by simp [hr']))
      simp only [prependBitCost, List.length_cons, Nat.succ_mul, hk]
      omega

private theorem appendRowsCost_cost_le {w W : ℕ} {xs ys : List (List Bool × ℕ)}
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
      simp only [appendRowsCost, List.length_cons, Nat.succ_mul, hk]
      omega

private theorem weight_le_group_sum {rows : List (List Bool × ℕ)} {r : List Bool × ℕ}
    (hr : r ∈ rows) :
    r.2 ≤ ((rows.filter (fun x => x.1 == r.1)).map Prod.snd).sum := by
  induction rows with
  | nil => simp at hr
  | cons a rs ih =>
    rcases List.mem_cons.mp hr with rfl | hr'
    · simp
    · simp only [List.filter_cons]
      split_ifs
      · simp only [List.map_cons, List.sum_cons]
        have := ih hr'
        omega
      · exact ih hr'

theorem aggAuxCost_cost_le :
    ∀ (w : ℕ) (rows : List (List Bool × ℕ)) (W : ℕ),
      (∀ r ∈ rows, r.1.length = w) →
      (∀ k, ((rows.filter (fun r => r.1 == k)).map Prod.snd).sum ≤ W) →
      rows ≠ [] →
      (aggAuxCost w rows).2 ≤ rows.length * (w + 1) * (3 * w + 3 * bitLen W + 16) := by
  intro w
  induction w with
  | zero =>
    intro rows W hlen hsum hne
    cases rows with
    | nil => exact (hne rfl).elim
    | cons r rs =>
      have hall_nil : ∀ x ∈ r :: rs, x.1 = [] := fun x hx =>
        List.eq_nil_of_length_eq_zero (hlen x hx)
      have hfilt : (r :: rs).filter (fun x => x.1 == []) = r :: rs := by
        apply List.filter_eq_self.mpr
        intro x hx; simp [hall_nil x hx]
      have htot : ((r :: rs).map Prod.snd).sum ≤ W := by
        have := hsum []
        rwa [hfilt] at this
      have hc := sumWeightsCost_cost_le (r :: rs) htot
      simp only [aggAuxCost]
      have hlen_pos : 1 ≤ (r :: rs).length := by simp
      nlinarith
  | succ w ih =>
    intro rows W hlen hsum hne
    cases rows with
    | nil => exact (hne rfl).elim
    | cons r0 rs0 =>
      set rows := r0 :: rs0
      have hrows_pos : 1 ≤ rows.length := by simp [rows]
      have hw_rows : ∀ r ∈ rows, r.2 ≤ W := fun r hr =>
        (weight_le_group_sum hr).trans (hsum r.1)
      obtain ⟨hzo_len, hz_len, ho_len⟩ := splitByBitCost_lengths hlen
      set z := (splitByBitCost rows).1
      set o := (splitByBitCost rows).2.1
      have hz_sum : ∀ k, ((z.filter (fun r => r.1 == k)).map Prod.snd).sum ≤ W := fun k => by
        rw [splitByBitCost_filter_sum_false]; exact hsum (false :: k)
      have ho_sum : ∀ k, ((o.filter (fun r => r.1 == k)).map Prod.snd).sum ≤ W := fun k => by
        rw [splitByBitCost_filter_sum_true]; exact hsum (true :: k)
      set K := 3 * w + 3 * bitLen W + 16
      have hcz_co : (aggAuxCost w z).2 + (aggAuxCost w o).2 ≤
          rows.length * (w + 1) * K + 1 := by
        by_cases hz : z = []
        · have ho_ne : o ≠ [] := by
            intro ho0; rw [hz, ho0] at hzo_len; simp at hzo_len
          have hcz : (aggAuxCost w z).2 = 1 := by simp [hz, aggAuxCost]
          have hco := ih o W ho_len ho_sum ho_ne
          have ho_eq : o.length = rows.length := by rw [hz] at hzo_len; simpa using hzo_len
          rw [hcz]; rw [ho_eq] at hco
          dsimp only [K]
          omega
        · by_cases ho : o = []
          · have hco : (aggAuxCost w o).2 = 1 := by simp [ho, aggAuxCost]
            have hcz := ih z W hz_len hz_sum hz
            have hz_eq : z.length = rows.length := by rw [ho] at hzo_len; simpa using hzo_len
            rw [hco]; rw [hz_eq] at hcz
            dsimp only [K]
            omega
          · have hcz := ih z W hz_len hz_sum hz
            have hco := ih o W ho_len ho_sum ho
            have hcomb : z.length * (w + 1) * K + o.length * (w + 1) * K =
                rows.length * (w + 1) * K := by
              rw [← Nat.add_mul, ← Nat.add_mul, hzo_len]
            dsimp only [K] at hcomb ⊢
            omega
      have hspec_z := aggAuxCost_spec w z hz_len
      have hspec_o := aggAuxCost_spec w o ho_len
      have hrz_len : ∀ r ∈ (aggAuxCost w z).1, r.1.length = w := by
        intro r hr
        have h1 := (hspec_z.2.1 r.1).mp (List.mem_map.mpr ⟨r, hr, rfl⟩)
        obtain ⟨x, hx, hxk⟩ := List.mem_map.mp h1
        rw [← hxk]; exact hz_len x hx
      have hro_len : ∀ r ∈ (aggAuxCost w o).1, r.1.length = w := by
        intro r hr
        have h1 := (hspec_o.2.1 r.1).mp (List.mem_map.mpr ⟨r, hr, rfl⟩)
        obtain ⟨x, hx, hxk⟩ := List.mem_map.mp h1
        rw [← hxk]; exact ho_len x hx
      have hrz_w : ∀ r ∈ (aggAuxCost w z).1, r.2 ≤ W := fun r hr => by
        rw [hspec_z.2.2.1 r.1 r.2 hr]; exact hz_sum r.1
      have hro_w : ∀ r ∈ (aggAuxCost w o).1, r.2 ≤ W := fun r hr => by
        rw [hspec_o.2.2.1 r.1 r.2 hr]; exact ho_sum r.1
      have hcsplit := splitByBitCost_cost_le hlen hw_rows
      have hcpz := prependBitCost_cost_le false hrz_len hrz_w
      have hcpo := prependBitCost_cost_le true hro_len hro_w
      have hpz_len : ∀ r ∈ (prependBitCost false (aggAuxCost w z).1).1, r.1.length = w + 1 := by
        intro r hr
        rw [prependBitCost_fst, List.mem_map] at hr
        obtain ⟨x, hx, rfl⟩ := hr
        simp [hrz_len x hx]
      have hpz_w : ∀ r ∈ (prependBitCost false (aggAuxCost w z).1).1, r.2 ≤ W := by
        intro r hr
        rw [prependBitCost_fst, List.mem_map] at hr
        obtain ⟨x, hx, rfl⟩ := hr
        exact hrz_w x hx
      have hcapp := appendRowsCost_cost_le (ys := (prependBitCost true (aggAuxCost w o).1).1)
        hpz_len hpz_w
      have hpz_card : (prependBitCost false (aggAuxCost w z).1).1.length ≤ z.length := by
        rw [prependBitCost_fst, List.length_map]; exact hspec_z.2.2.2
      have hrz_card : (aggAuxCost w z).1.length ≤ z.length := hspec_z.2.2.2
      have hro_card : (aggAuxCost w o).1.length ≤ o.length := hspec_o.2.2.2
      have hcpz' : (prependBitCost false (aggAuxCost w z).1).2 ≤
          z.length * (w + bitLen W + 2) + 1 :=
        hcpz.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hrz_card) 1)
      have hcpo' : (prependBitCost true (aggAuxCost w o).1).2 ≤
          o.length * (w + bitLen W + 2) + 1 :=
        hcpo.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hro_card) 1)
      have hcapp' : (appendRowsCost (prependBitCost false (aggAuxCost w z).1).1
          (prependBitCost true (aggAuxCost w o).1).1).2 ≤
          z.length * (w + 1 + bitLen W + 2) + 1 :=
        hcapp.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hpz_card) 1)
      have hstep : (aggAuxCost (w + 1) rows).2 =
          (splitByBitCost rows).2.2 + (aggAuxCost w z).2 + (aggAuxCost w o).2 +
          (prependBitCost false (aggAuxCost w z).1).2 +
          (prependBitCost true (aggAuxCost w o).1).2 +
          (appendRowsCost (prependBitCost false (aggAuxCost w z).1).1
            (prependBitCost true (aggAuxCost w o).1).1).2 + 1 := by
        simp [aggAuxCost, z, o]
      rw [hstep]
      have hz_le : z.length ≤ rows.length := by omega
      have hmul_z : z.length * (w + 1 + bitLen W + 2) ≤ rows.length * (w + bitLen W + 3) := by
        have : w + 1 + bitLen W + 2 = w + bitLen W + 3 := by omega
        rw [this]
        exact Nat.mul_le_mul_right _ hz_le
      have hzo_mul : z.length * (w + bitLen W + 2) + o.length * (w + bitLen W + 2) =
          rows.length * (w + bitLen W + 2) := by
        rw [← Nat.add_mul, hzo_len]
      have h_rhs : rows.length * (w + 1) * K + rows.length * (3 * w + 3 * bitLen W + 13) ≤
          rows.length * (w + 1 + 1) * (3 * (w + 1) + 3 * bitLen W + 16) := by
        dsimp only [K]
        nlinarith
      nlinarith

theorem aggCost_cost_le {w W : ℕ} {rows : List (List Bool × ℕ)}
    (hlen : ∀ r ∈ rows, r.1.length = w)
    (hsum : ∀ k, ((rows.filter (fun r => r.1 == k)).map Prod.snd).sum ≤ W) :
    (aggCost rows).2 ≤ rows.length * (w + 1) * (3 * w + 3 * bitLen W + 16) + 1 := by
  cases rows with
  | nil => simp [aggCost]
  | cons r rs =>
    cases r with
    | mk k v =>
      have hk : k.length = w := hlen (k, v) (by simp)
      simp only [aggCost, hk]
      exact (aggAuxCost_cost_le w ((k, v) :: rs) W hlen hsum (by simp)).trans (Nat.le_succ _)

/-! ### Executable integer radius search -/

theorem twiceError_le_two_pow_neg_iff (D b n : ℕ) :
    twiceError D n ≤ (2 : ℝ) ^ (-(b : ℤ)) ↔
      2 ^ (b + 1) * D * (D - 1) ^ n ≤ (n + 2).factorial := by
  unfold twiceError
  rw [zpow_neg, zpow_natCast]
  have h2b : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hfac : (0 : ℝ) < ((n + 2).factorial : ℝ) := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hfac, mul_comm ((2 : ℝ) ^ b)⁻¹, le_mul_inv_iff₀ h2b]
  have hcast : ((2 ^ (b + 1) * D * (D - 1) ^ n : ℕ) : ℝ) =
      2 * ((D : ℝ) * ((D - 1 : ℕ) : ℝ) ^ n) * (2 : ℝ) ^ b := by
    push_cast [pow_succ]
    ring
  rw [← hcast]
  exact_mod_cast Iff.rfl

theorem radius_exists (D b : ℕ) :
    ∃ n, 2 ^ (b + 1) * D * (D - 1) ^ n ≤ (n + 2).factorial := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  obtain ⟨n, hn, _⟩ := least_radius D hpos
  exact ⟨n, (twiceError_le_two_pow_neg_iff D b n).mp hn⟩

/-- Compute `2 ^ (b + 1) * D` by repeated doubling, charging binary addition bit cost. -/
@[expose] def pow2MulCost : ℕ → ℕ → ℕ × ℕ
  | 0, D => (D + D, addBitCost D D)
  | b + 1, D =>
      let (v, c) := pow2MulCost b D
      (v + v, c + addBitCost v v)

theorem pow2MulCost_fst (b D : ℕ) : (pow2MulCost b D).1 = 2 ^ (b + 1) * D := by
  induction b with
  | zero => simp [pow2MulCost]; ring
  | succ b ih =>
    simp only [pow2MulCost, ih, pow_succ]
    ring

theorem pow2MulCost_cost_le (b D : ℕ) :
    (pow2MulCost b D).2 ≤ (b + 1) * (2 * (b + 1 + bitLen D) + 1) := by
  induction b with
  | zero =>
    simp only [pow2MulCost, addBitCost]
    omega
  | succ b ih =>
    simp only [pow2MulCost]
    have hv : (pow2MulCost b D).1 = 2 ^ (b + 1) * D := pow2MulCost_fst b D
    have hbv : bitLen (pow2MulCost b D).1 ≤ b + 1 + 1 + bitLen D := by
      rw [hv]
      have h1 := bitLen_mul_le (2 ^ (b + 1)) D
      rw [bitLen_two_pow] at h1
      omega
    have hadd : addBitCost (pow2MulCost b D).1 (pow2MulCost b D).1 ≤
        2 * (b + 1 + 1 + bitLen D) + 1 := by
      unfold addBitCost; omega
    nlinarith

/-- Pure integer loop searching for the least `n` with `2^(b+1) * D * (D-1)^n ≤ (n+2)!`.
    `Nat.find` is used only in `termination_by` (erased at runtime). -/
@[expose] def searchRadiusLoop (D b n lhs rhs acc : ℕ)
    (hEx : ∃ k, 2 ^ (b + 1) * D * (D - 1) ^ k ≤ (k + 2).factorial)
    (hle : n ≤ Nat.find hEx)
    (hlhs : lhs = 2 ^ (b + 1) * D * (D - 1) ^ n)
    (hrhs : rhs = (n + 2).factorial) : ℕ × ℕ :=
  let c_cmp := cmpBitCost lhs rhs
  if h : lhs ≤ rhs then
    (n, acc + c_cmp)
  else
    let c_mul1 := mulBitCost lhs (D - 1)
    let c_mul2 := mulBitCost rhs (n + 3)
    searchRadiusLoop D b (n + 1) (lhs * (D - 1)) (rhs * (n + 3))
      (acc + c_cmp + c_mul1 + c_mul2) hEx
      (by
        have hne : n ≠ Nat.find hEx := by
          rintro heq
          exact h (hlhs ▸ hrhs ▸ (heq ▸ Nat.find_spec hEx))
        omega)
      (by rw [hlhs, mul_assoc, ← pow_succ])
      (by
        rw [hrhs, mul_comm, show n + 3 = (n + 2) + 1 by omega, ← Nat.factorial_succ])
termination_by Nat.find hEx - n
decreasing_by
  have hne : n ≠ Nat.find hEx := by
    rintro heq
    exact h (hlhs ▸ hrhs ▸ (heq ▸ Nat.find_spec hEx))
  omega

/-- Executable integer radius search for `ε = 2^(-b)` and degree bound `D`. -/
@[expose] def searchRadiusCost (D b : ℕ) : ℕ × ℕ :=
  let p := pow2MulCost b D
  searchRadiusLoop D b 0 p.1 2 p.2 (radius_exists D b) (Nat.zero_le _)
    (by simp [p, pow2MulCost_fst]) (by decide)

/-- Least `n` (representing radius `r = n + 1`) found by integer search. -/
@[expose] def searchRadius (D b : ℕ) : ℕ := (searchRadiusCost D b).1

private theorem searchRadiusLoop_spec (D b n lhs rhs acc : ℕ)
    (hEx : ∃ k, 2 ^ (b + 1) * D * (D - 1) ^ k ≤ (k + 2).factorial)
    (hle : n ≤ Nat.find hEx)
    (hlhs : lhs = 2 ^ (b + 1) * D * (D - 1) ^ n)
    (hrhs : rhs = (n + 2).factorial)
    (hprev : ∀ m < n, (m + 2).factorial < 2 ^ (b + 1) * D * (D - 1) ^ m) :
    let res := (searchRadiusLoop D b n lhs rhs acc hEx hle hlhs hrhs).1
    n ≤ res ∧
    2 ^ (b + 1) * D * (D - 1) ^ res ≤ (res + 2).factorial ∧
    (∀ m < res, (m + 2).factorial < 2 ^ (b + 1) * D * (D - 1) ^ m) := by
  unfold searchRadiusLoop
  dsimp only
  split_ifs with h
  · refine ⟨le_rfl, hlhs ▸ hrhs ▸ h, hprev⟩
  · have hlt : (n + 2).factorial < 2 ^ (b + 1) * D * (D - 1) ^ n := by
      rw [← hlhs, ← hrhs]; omega
    have hprev' : ∀ m < n + 1, (m + 2).factorial < 2 ^ (b + 1) * D * (D - 1) ^ m := by
      intro m hm
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt' | rfl
      · exact hprev m hlt'
      · exact hlt
    have hne : n ≠ Nat.find hEx := by
      rintro heq
      exact h (hlhs ▸ hrhs ▸ (heq ▸ Nat.find_spec hEx))
    have ih := searchRadiusLoop_spec D b (n + 1) (lhs * (D - 1)) (rhs * (n + 3))
      (acc + cmpBitCost lhs rhs + mulBitCost lhs (D - 1) + mulBitCost rhs (n + 3)) hEx
      (by omega)
      (by rw [hlhs, mul_assoc, ← pow_succ])
      (by rw [hrhs, mul_comm, show n + 3 = (n + 2) + 1 by omega, ← Nat.factorial_succ])
      hprev'
    exact ⟨by omega, ih.2.1, ih.2.2⟩
termination_by Nat.find hEx - n
decreasing_by
  have hne : n ≠ Nat.find hEx := by
    rintro heq
    exact h (hlhs ▸ hrhs ▸ (heq ▸ Nat.find_spec hEx))
  omega

theorem searchRadius_spec (D b : ℕ) :
    let n := searchRadius D b
    2 ^ (b + 1) * D * (D - 1) ^ n ≤ (n + 2).factorial ∧
    (∀ m < n, (m + 2).factorial < 2 ^ (b + 1) * D * (D - 1) ^ m) := by
  have h := searchRadiusLoop_spec D b 0 (pow2MulCost b D).1 2 (pow2MulCost b D).2
    (radius_exists D b) (Nat.zero_le _)
    (by simp [pow2MulCost_fst]) (by decide) (by intro m hm; omega)
  exact ⟨h.2.1, h.2.2⟩

theorem searchRadius_twiceError (D b : ℕ) :
    let n := searchRadius D b
    twiceError D n ≤ (2 : ℝ) ^ (-(b : ℤ)) ∧
    (∀ m < n, (2 : ℝ) ^ (-(b : ℤ)) < twiceError D m) := by
  obtain ⟨hok, hmin⟩ := searchRadius_spec D b
  refine ⟨(twiceError_le_two_pow_neg_iff D b _).mpr hok, fun m hm => ?_⟩
  by_contra hle
  push Not at hle
  have := (twiceError_le_two_pow_neg_iff D b m).mp hle
  have := hmin m hm
  omega

theorem searchRadius_b_le {D b : ℕ} (hD : 2 ≤ D) :
    let n := searchRadius D b
    b ≤ (n + 2) * bitLen (n + 2) + 1 := by
  dsimp only
  set n := searchRadius D b
  have hok := (searchRadius_spec D b).1
  have h1 : 1 ≤ D * (D - 1) ^ n := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  have h2b : 2 ^ b ≤ (n + 2).factorial := by
    calc 2 ^ b ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ b)
      _ = 2 ^ (b + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ 2 ^ (b + 1) * (D * (D - 1) ^ n) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (b + 1) * D * (D - 1) ^ n := (Nat.mul_assoc _ _ _).symm
      _ ≤ (n + 2).factorial := hok
  have hbl := bitLen_mono h2b
  rw [bitLen_two_pow] at hbl
  have hfac := bitLen_factorial_le (n + 2)
  omega

private theorem searchRadiusLoop_ge_and_ok (D b n lhs rhs acc : ℕ)
    (hEx : ∃ k, 2 ^ (b + 1) * D * (D - 1) ^ k ≤ (k + 2).factorial)
    (hle : n ≤ Nat.find hEx)
    (hlhs : lhs = 2 ^ (b + 1) * D * (D - 1) ^ n)
    (hrhs : rhs = (n + 2).factorial) :
    let res := (searchRadiusLoop D b n lhs rhs acc hEx hle hlhs hrhs).1
    n ≤ res ∧ 2 ^ (b + 1) * D * (D - 1) ^ res ≤ (res + 2).factorial := by
  unfold searchRadiusLoop
  dsimp only
  split_ifs with h
  · exact ⟨le_rfl, hlhs ▸ hrhs ▸ h⟩
  · have hne : n ≠ Nat.find hEx := by
      rintro heq
      exact h (hlhs ▸ hrhs ▸ (heq ▸ Nat.find_spec hEx))
    have ih := searchRadiusLoop_ge_and_ok D b (n + 1) (lhs * (D - 1)) (rhs * (n + 3))
      (acc + cmpBitCost lhs rhs + mulBitCost lhs (D - 1) + mulBitCost rhs (n + 3)) hEx
      (by omega)
      (by rw [hlhs, mul_assoc, ← pow_succ])
      (by rw [hrhs, mul_comm, show n + 3 = (n + 2) + 1 by omega, ← Nat.factorial_succ])
    exact ⟨by omega, ih.2⟩
termination_by Nat.find hEx - n
decreasing_by
  have hne : n ≠ Nat.find hEx := by
    rintro heq
    exact h (hlhs ▸ hrhs ▸ (heq ▸ Nat.find_spec hEx))
  omega

private theorem searchRadiusLoop_cost_le (D b n lhs rhs acc : ℕ)
    (hEx : ∃ k, 2 ^ (b + 1) * D * (D - 1) ^ k ≤ (k + 2).factorial)
    (hle : n ≤ Nat.find hEx)
    (hlhs : lhs = 2 ^ (b + 1) * D * (D - 1) ^ n)
    (hrhs : rhs = (n + 2).factorial)
    (hD : 2 ≤ D) (hD4 : D ≤ 4) :
    let res := (searchRadiusLoop D b n lhs rhs acc hEx hle hlhs hrhs).1
    (searchRadiusLoop D b n lhs rhs acc hEx hle hlhs hrhs).2 ≤
      acc + (res - n + 1) * (2 * bitLen (res + 2).factorial + 1 +
        2 * (bitLen (res + 2).factorial * bitLen (res + 3) + 1)) := by
  unfold searchRadiusLoop
  dsimp only
  split_ifs with h
  · dsimp only
    simp only [Nat.sub_self, Nat.zero_add, Nat.one_mul]
    have h1 : cmpBitCost lhs rhs ≤ 2 * bitLen (n + 2).factorial + 1 := by
      unfold cmpBitCost
      have hl : lhs ≤ (n + 2).factorial := hrhs ▸ h
      have hbl1 := bitLen_mono hl
      have hbl2 : bitLen rhs = bitLen (n + 2).factorial := by rw [hrhs]
      omega
    omega
  · set lhs' := lhs * (D - 1)
    set rhs' := rhs * (n + 3)
    set acc' := acc + cmpBitCost lhs rhs + mulBitCost lhs (D - 1) + mulBitCost rhs (n + 3)
    have hne : n ≠ Nat.find hEx := by
      rintro heq
      exact h (hlhs ▸ hrhs ▸ (heq ▸ Nat.find_spec hEx))
    have hlhs' : lhs' = 2 ^ (b + 1) * D * (D - 1) ^ (n + 1) := by
      dsimp only [lhs']; rw [hlhs, mul_assoc, ← pow_succ]
    have hrhs' : rhs' = (n + 1 + 2).factorial := by
      dsimp only [rhs']; rw [hrhs, mul_comm, show n + 3 = (n + 2) + 1 by omega, ← Nat.factorial_succ]
    have hih := searchRadiusLoop_cost_le D b (n + 1) lhs' rhs' acc' hEx (by omega) hlhs' hrhs' hD hD4
    have hge := searchRadiusLoop_ge_and_ok D b (n + 1) lhs' rhs' acc' hEx (by omega) hlhs' hrhs'
    set res := (searchRadiusLoop D b (n + 1) lhs' rhs' acc' hEx (by omega) hlhs' hrhs').1
    have hres_ge : n + 1 ≤ res := hge.1
    have hres_ok : 2 ^ (b + 1) * D * (D - 1) ^ res ≤ (res + 2).factorial := hge.2
    have hlhs_le : lhs ≤ (res + 2).factorial := by
      rw [hlhs]
      calc 2 ^ (b + 1) * D * (D - 1) ^ n
          ≤ 2 ^ (b + 1) * D * (D - 1) ^ res :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ (res + 2).factorial := hres_ok
    have hrhs_le : rhs ≤ (res + 2).factorial := by
      rw [hrhs]; exact Nat.factorial_le (by omega)
    have hcmp : cmpBitCost lhs rhs ≤ 2 * bitLen (res + 2).factorial + 1 := by
      unfold cmpBitCost
      have h1 := bitLen_mono hlhs_le
      have h2 := bitLen_mono hrhs_le
      omega
    have hmul1 : mulBitCost lhs (D - 1) ≤ bitLen (res + 2).factorial * bitLen (res + 3) + 1 := by
      exact mulBitCost_mono hlhs_le (by omega)
    have hmul2 : mulBitCost rhs (n + 3) ≤ bitLen (res + 2).factorial * bitLen (res + 3) + 1 := by
      exact mulBitCost_mono hrhs_le (by omega)
    have hsub : res - n + 1 = (res - (n + 1) + 1) + 1 := by omega
    change (searchRadiusLoop D b (n + 1) lhs' rhs' acc' hEx (by omega) hlhs' hrhs').2 ≤
      acc + (res - n + 1) * (2 * bitLen (res + 2).factorial + 1 +
        2 * (bitLen (res + 2).factorial * bitLen (res + 3) + 1))
    rw [hsub, Nat.add_mul, Nat.one_mul]
    dsimp only [acc'] at hih ⊢
    omega
termination_by Nat.find hEx - n
decreasing_by
  have hne : n ≠ Nat.find hEx := by
    rintro heq
    exact h (hlhs ▸ hrhs ▸ (heq ▸ Nat.find_spec hEx))
  omega

theorem searchRadiusCost_cost_le {D b : ℕ} (hD : 2 ≤ D) (hD4 : D ≤ 4) :
    let n := searchRadius D b
    (searchRadiusCost D b).2 ≤ 60 * (n + 2) ^ 4 + 200 := by
  dsimp only
  set n := searchRadius D b
  set t := n + 2
  have ht : 2 ≤ t := by omega
  have hloop := searchRadiusLoop_cost_le D b 0 (pow2MulCost b D).1 2 (pow2MulCost b D).2
    (radius_exists D b) (Nat.zero_le _)
    (by simp [pow2MulCost_fst]) (by decide) hD hD4
  have hc0 := pow2MulCost_cost_le b D
  have hb : b ≤ t * bitLen t + 1 := searchRadius_b_le hD
  have hbl_t : bitLen t ≤ t + 1 := bitLen_le_succ t
  have hbl_t1 : bitLen (t + 1) ≤ t + 2 := bitLen_le_succ (t + 1)
  have hbl_D : bitLen D ≤ 5 := (bitLen_le_succ D).trans (by omega)
  have hbl_fac : bitLen t.factorial ≤ t * (t + 1) + 1 := by
    have h1 := bitLen_factorial_le t
    have h2 : t * bitLen t ≤ t * (t + 1) := Nat.mul_le_mul_left _ hbl_t
    omega
  have hb_le : b ≤ 2 * t ^ 2 := by
    have h1 : t * bitLen t ≤ t * (t + 1) := Nat.mul_le_mul_left _ hbl_t
    nlinarith
  have hc0_le : (pow2MulCost b D).2 ≤ 40 * t ^ 4 + 100 := by
    have h1 : (pow2MulCost b D).2 ≤ (b + 1) * (2 * b + 13) :=
      hc0.trans (Nat.mul_le_mul_left _ (by omega))
    have h2 : (b + 1) * (2 * b + 13) ≤ (2 * t ^ 2 + 1) * (4 * t ^ 2 + 13) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : (2 * t ^ 2 + 1) * (4 * t ^ 2 + 13) = 8 * t ^ 4 + 30 * t ^ 2 + 13 := by ring
    have ht2 : t ^ 2 ≤ t ^ 4 := by
      calc t ^ 2 = t ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ t ^ 2 * t ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
        _ = t ^ 4 := by ring
    omega
  have hfac_le : bitLen t.factorial ≤ 2 * t ^ 2 := by nlinarith
  have ht1_le : bitLen (t + 1) ≤ 2 * t := by omega
  have hstep_le : 2 * bitLen t.factorial + 1 +
      2 * (bitLen t.factorial * bitLen (t + 1) + 1) ≤ 20 * t ^ 3 := by
    have hmul : bitLen t.factorial * bitLen (t + 1) ≤ (2 * t ^ 2) * (2 * t) :=
      Nat.mul_le_mul hfac_le ht1_le
    have h4 : (2 * t ^ 2) * (2 * t) = 4 * t ^ 3 := by ring
    have ht2 : t ^ 2 ≤ t ^ 3 := by
      calc t ^ 2 = t ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ t ^ 2 * t := Nat.mul_le_mul_left _ (by omega)
        _ = t ^ 3 := by ring
    have ht3 : 8 ≤ t ^ 3 := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ t ^ 3 := Nat.pow_le_pow_left ht 3
    omega
  have hloop2 : (n + 1) * (2 * bitLen t.factorial + 1 +
      2 * (bitLen t.factorial * bitLen (t + 1) + 1)) ≤ 20 * t ^ 4 := by
    calc (n + 1) * (2 * bitLen t.factorial + 1 +
          2 * (bitLen t.factorial * bitLen (t + 1) + 1))
        ≤ t * (20 * t ^ 3) := Nat.mul_le_mul (by omega) hstep_le
      _ = 20 * t ^ 4 := by ring
  have h3 : (searchRadiusCost D b).2 ≤
      (pow2MulCost b D).2 + (n + 1) * (2 * bitLen t.factorial + 1 +
      2 * (bitLen t.factorial * bitLen (t + 1) + 1)) := by
    simpa [searchRadiusCost, n, searchRadius, t] using hloop
  omega

end RsaMoments.PlaneAggregate
