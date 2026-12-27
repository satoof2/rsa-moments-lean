module
public import RsaMoments.GeneralCost
public import Mathlib.Data.Finset.Sort
public import Mathlib.Logic.Relation
import all RsaMoments.GeneralCost

public section
namespace RsaMoments.LayerCode
open Finset

/-! ## Lexicographic order on `List Bool` and vertex sorting by name -/

/-- Lexicographic `≤` on `List Bool`. -/
@[expose] def listBoolLe : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then listBoolLe as bs else !a

private theorem listBoolLe_refl (l : List Bool) : listBoolLe l l = true := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [listBoolLe, ih]

private theorem listBoolLe_trans : ∀ {l₁ l₂ l₃ : List Bool},
    listBoolLe l₁ l₂ = true → listBoolLe l₂ l₃ = true → listBoolLe l₁ l₃ = true
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [listBoolLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [listBoolLe] at h
  | a :: as, b :: bs, c :: cs, h₁, h₂ => by
    cases a <;> cases b <;> cases c <;> simp [listBoolLe] at h₁ h₂ ⊢
    · exact listBoolLe_trans h₁ h₂
    · exact listBoolLe_trans h₁ h₂

private theorem listBoolLe_antisymm : ∀ {l₁ l₂ : List Bool},
    listBoolLe l₁ l₂ = true → listBoolLe l₂ l₁ = true → l₁ = l₂
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [listBoolLe] at h
  | _ :: _, [], h, _ => by simp [listBoolLe] at h
  | a :: as, b :: bs, h₁, h₂ => by
    cases a <;> cases b <;> simp [listBoolLe] at h₁ h₂
    · exact congrArg (false :: ·) (listBoolLe_antisymm h₁ h₂)
    · exact congrArg (true :: ·) (listBoolLe_antisymm h₁ h₂)

private theorem listBoolLe_total : ∀ (l₁ l₂ : List Bool),
    listBoolLe l₁ l₂ = true ∨ listBoolLe l₂ l₁ = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inr rfl
  | a :: as, b :: bs => by
    cases a <;> cases b <;> simp [listBoolLe]
    · exact listBoolLe_total as bs
    · exact listBoolLe_total as bs

/-- Total order on vertices induced by `name : V → List Bool`. -/
@[expose] def nameLe {V : Type*} (name : V → List Bool) (v w : V) : Prop :=
  listBoolLe (name v) (name w) = true

instance {V : Type*} (name : V → List Bool) : DecidableRel (nameLe name) :=
  fun v w => inferInstanceAs (Decidable (listBoolLe (name v) (name w) = true))

theorem nameLe_isTrans {V : Type*} (name : V → List Bool) :
    IsTrans V (nameLe name) :=
  ⟨fun _ _ _ h₁ h₂ => listBoolLe_trans h₁ h₂⟩

theorem nameLe_isTotal {V : Type*} (name : V → List Bool) :
    Std.Total (nameLe name) :=
  ⟨fun v w => listBoolLe_total (name v) (name w)⟩

theorem nameLe_isAntisymm {V : Type*} {name : V → List Bool}
    (hname : Function.Injective name) : Std.Antisymm (nameLe name) :=
  ⟨fun _ _ h₁ h₂ => hname (listBoolLe_antisymm h₁ h₂)⟩

/-- Neighbors of `v` sorted by `name`, omitting the parent port when `parent = some p`. -/
@[expose] def childPorts {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (name : V → List Bool) (hname : Function.Injective name)
    (v : V) : Option V → List V
  | none =>
    haveI := nameLe_isTrans name
    haveI := nameLe_isTotal name
    haveI := nameLe_isAntisymm hname
    (adj v).sort (nameLe name)
  | some p =>
    haveI := nameLe_isTrans name
    haveI := nameLe_isTotal name
    haveI := nameLe_isAntisymm hname
    ((adj v).erase p).sort (nameLe name)

private theorem mem_childPorts_none {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (name : V → List Bool) (hname : Function.Injective name)
    (v w : V) :
    w ∈ childPorts adj name hname v none ↔ w ∈ adj v := by
  have := nameLe_isTrans name
  have := nameLe_isTotal name
  have := nameLe_isAntisymm hname
  simp [childPorts]

private theorem mem_childPorts_some {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (name : V → List Bool) (hname : Function.Injective name)
    (v p w : V) :
    w ∈ childPorts adj name hname v (some p) ↔ w ≠ p ∧ w ∈ adj v := by
  have := nameLe_isTrans name
  have := nameLe_isTotal name
  have := nameLe_isAntisymm hname
  simp [childPorts]

private theorem length_childPorts_none {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (name : V → List Bool) (hname : Function.Injective name)
    (v : V) :
    (childPorts adj name hname v none).length = (adj v).card := by
  have := nameLe_isTrans name
  have := nameLe_isTotal name
  have := nameLe_isAntisymm hname
  simp [childPorts]

private theorem length_childPorts_some {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (name : V → List Bool) (hname : Function.Injective name)
    (v p : V) :
    (childPorts adj name hname v (some p)).length = ((adj v).erase p).card := by
  have := nameLe_isTrans name
  have := nameLe_isTotal name
  have := nameLe_isAntisymm hname
  simp [childPorts]

/-! ## Properties of `layer adj root j` -/

/-- Reachability inside a vertex subset `s`. -/
@[expose] def ReachableIn {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (s : Finset V) : V → V → Prop :=
  Relation.ReflTransGen (fun u w => u ∈ s ∧ w ∈ s ∧ w ∈ adj u)

private theorem reachableIn_mono {V : Type*} [DecidableEq V]
    {adj : V → Finset V} {s t : Finset V} (hst : s ⊆ t) {u w : V}
    (h : ReachableIn adj s u w) : ReachableIn adj t u w := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨ha, hb, hadj⟩
    exact Relation.ReflTransGen.tail ih ⟨hst ha, hst hb, hadj⟩

theorem mem_layer_props {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (root : V) :
    ∀ j s, s ∈ layer adj root j →
      root ∈ s ∧ s.card = j + 1 ∧ ∀ v ∈ s, ReachableIn adj s root v := by
  intro j
  induction j with
  | zero =>
    intro s hs
    simp only [layer, mem_singleton] at hs
    subst hs
    refine ⟨mem_singleton_self root, card_singleton root, fun v hv => ?_⟩
    rw [mem_singleton.mp hv]
    exact Relation.ReflTransGen.refl
  | succ j ih =>
    intro s hs
    rw [layer, mem_biUnion] at hs
    rcases hs with ⟨s', hs', hmem⟩
    rw [mem_image] at hmem
    rcases hmem with ⟨v, hv, rfl⟩
    obtain ⟨hroot, hcard, hreach⟩ := ih s' hs'
    rw [mem_boundary] at hv
    rcases hv with ⟨⟨u, hu, huv⟩, hvnot⟩
    refine ⟨mem_insert_of_mem hroot, by rw [card_insert_of_notMem hvnot, hcard], ?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl | hw'
    · exact Relation.ReflTransGen.tail
        (reachableIn_mono (subset_insert w s') (hreach u hu))
        ⟨mem_insert_of_mem hu, mem_insert_self w s', huv⟩
    · exact reachableIn_mono (subset_insert v s') (hreach w hw')

theorem mem_layer_root {V : Type*} [DecidableEq V]
    {adj : V → Finset V} {root : V} {j : ℕ} {s : Finset V}
    (hs : s ∈ layer adj root j) : root ∈ s :=
  (mem_layer_props adj root j s hs).1

theorem mem_layer_card {V : Type*} [DecidableEq V]
    {adj : V → Finset V} {root : V} {j : ℕ} {s : Finset V}
    (hs : s ∈ layer adj root j) : s.card = j + 1 :=
  (mem_layer_props adj root j s hs).2.1

theorem mem_layer_connected {V : Type*} [DecidableEq V]
    {adj : V → Finset V} {root : V} {j : ℕ} {s : Finset V}
    (hs : s ∈ layer adj root j) : ∀ v ∈ s, ReachableIn adj s root v :=
  (mem_layer_props adj root j s hs).2.2

/-! ## Slot indexing for BFS -/

/-- Number of slots allocated to the `t`-th expanded vertex (`d` for root, `d - 1` otherwise). -/
@[expose] def slotWidth (d : ℕ) : ℕ → ℕ
  | 0 => d
  | _ + 1 => d - 1

/-- Starting slot offset for the `t`-th expanded vertex. -/
@[expose] def slotBase (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => d + (d - 1) * t

private theorem slotBase_add_width (d t : ℕ) :
    slotBase d t + slotWidth d t = slotBase d (t + 1) := by
  cases t with
  | zero => simp [slotBase, slotWidth]
  | succ t =>
    simp only [slotBase, slotWidth]
    rw [Nat.mul_succ, Nat.add_assoc]

private theorem slotBase_mono {d a b : ℕ} (h : a ≤ b) :
    slotBase d a ≤ slotBase d b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    calc slotBase d a ≤ slotBase d _ := ih
      _ ≤ slotBase d _ + slotWidth d _ := Nat.le_add_right _ _
      _ = slotBase d _ := slotBase_add_width d _

private theorem slotBase_succ_eq_slots (d j : ℕ) :
    slotBase d (j + 1) = GeneralCost.slots d j := by
  unfold GeneralCost.slots slotBase
  rfl

/-! ## BFS Encoder and Decoder -/

/-- State of the BFS encoder. -/
structure EncState (V : Type*) (n : ℕ) where
  pending : List (V × Option V)
  visited : Finset V
  code : Finset (Fin n)

/-- State of the BFS decoder. -/
structure DecState (V : Type*) where
  pending : List (V × Option V)
  visited : Finset V

/-- Scan ports `0, ..., k - 1` of vertex `v` during encoding. -/
@[expose] def encScanPorts {V : Type*} [DecidableEq V] {n : ℕ}
    (s : Finset V) (v : V) (ports : List V) (base : ℕ)
    (st : EncState V n) : (k : ℕ) → base + k ≤ n → EncState V n
  | 0, _ => st
  | k + 1, hk =>
    let st' := encScanPorts s v ports base st k (by omega)
    match ports[k]? with
    | some w =>
      if w ∈ s ∧ w ∉ st'.visited then
        { pending := st'.pending ++ [(w, some v)]
          visited := insert w st'.visited
          code := insert ⟨base + k, by omega⟩ st'.code }
      else st'
    | none => st'

/-- Scan ports `0, ..., k - 1` of vertex `v` during decoding. -/
@[expose] def decScanPorts {V : Type*} [DecidableEq V] {n : ℕ}
    (code : Finset (Fin n)) (v : V) (ports : List V) (base : ℕ)
    (st : DecState V) : (k : ℕ) → base + k ≤ n → DecState V
  | 0, _ => st
  | k + 1, hk =>
    let st' := decScanPorts code v ports base st k (by omega)
    match ports[k]? with
    | some w =>
      if ⟨base + k, by omega⟩ ∈ code then
        { pending := st'.pending ++ [(w, some v)]
          visited := insert w st'.visited }
      else st'
    | none => st'

/-- Run `m` steps of BFS encoding (expanding up to `m` vertices). -/
def encRun {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (root : V) (name : V → List Bool) (hname : Function.Injective name)
    (d j : ℕ) (s : Finset V) :
    (m : ℕ) → m ≤ j + 1 → EncState V (GeneralCost.slots d j)
  | 0, _ => { pending := [(root, none)], visited := {root}, code := ∅ }
  | m + 1, hm =>
    let st := encRun adj root name hname d j s m (by omega)
    match st.pending with
    | [] => st
    | (v, parent) :: rest =>
      encScanPorts s v (childPorts adj name hname v parent) (slotBase d m)
        { st with pending := rest } (slotWidth d m)
        (by
          rw [slotBase_add_width, ← slotBase_succ_eq_slots]
          exact slotBase_mono hm)

/-- Run `m` steps of BFS decoding (expanding up to `m` vertices). -/
def decRun {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (root : V) (name : V → List Bool) (hname : Function.Injective name)
    (d j : ℕ) (code : Finset (Fin (GeneralCost.slots d j))) :
    (m : ℕ) → m ≤ j + 1 → DecState V
  | 0, _ => { pending := [(root, none)], visited := {root} }
  | m + 1, hm =>
    let st := decRun adj root name hname d j code m (by omega)
    match st.pending with
    | [] => st
    | (v, parent) :: rest =>
      decScanPorts code v (childPorts adj name hname v parent) (slotBase d m)
        { st with pending := rest } (slotWidth d m)
        (by
          rw [slotBase_add_width, ← slotBase_succ_eq_slots]
          exact slotBase_mono hm)

/-- BFS encoding of a vertex set `s` into `Fin (slots d j)`. -/
def encode {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (root : V) (name : V → List Bool) (hname : Function.Injective name)
    (d j : ℕ) (s : Finset V) : Finset (Fin (GeneralCost.slots d j)) :=
  (encRun adj root name hname d j s (j + 1) le_rfl).code

/-- BFS decoding of a code in `Fin (slots d j)` back to a vertex set. -/
def decode {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (root : V) (name : V → List Bool) (hname : Function.Injective name)
    (d j : ℕ) (code : Finset (Fin (GeneralCost.slots d j))) : Finset V :=
  (decRun adj root name hname d j code (j + 1) le_rfl).visited

/-! ## Slot range and monotonicity properties of `encScanPorts` / `encRun` -/

private theorem encScanPorts_code_lt {V : Type*} [DecidableEq V] {n : ℕ}
    (s : Finset V) (v : V) (ports : List V) (base : ℕ) (st : EncState V n)
    (hcode : ∀ x ∈ st.code, x.val < base) :
    ∀ (k : ℕ) (hk : base + k ≤ n) (x : Fin n),
      x ∈ (encScanPorts s v ports base st k hk).code → x.val < base + k := by
  intro k
  induction k with
  | zero =>
    intro hk x hx
    simpa [encScanPorts] using hcode x hx
  | succ k ih =>
    intro hk x hx
    simp only [encScanPorts] at hx
    split at hx
    · split_ifs at hx
      · rcases mem_insert.mp hx with rfl | hx'
        · dsimp; omega
        · exact Nat.lt_succ_of_lt (ih (by omega) x hx')
      · exact Nat.lt_succ_of_lt (ih (by omega) x hx)
    · exact Nat.lt_succ_of_lt (ih (by omega) x hx)

private theorem encScanPorts_code_subset {V : Type*} [DecidableEq V] {n : ℕ}
    (s : Finset V) (v : V) (ports : List V) (base : ℕ) (st : EncState V n) :
    ∀ (k : ℕ) (hk : base + k ≤ n),
      st.code ⊆ (encScanPorts s v ports base st k hk).code := by
  intro k
  induction k with
  | zero => intro _; exact subset_refl _
  | succ k ih =>
    intro hk
    simp only [encScanPorts]
    split
    · split_ifs
      · exact subset_trans (ih (by omega)) (subset_insert _ _)
      · exact ih (by omega)
    · exact ih (by omega)

private theorem encScanPorts_code_mem_lt {V : Type*} [DecidableEq V] {n : ℕ}
    (s : Finset V) (v : V) (ports : List V) (base : ℕ) (st : EncState V n) :
    ∀ (k : ℕ) (hk : base + k ≤ n) (x : Fin n),
      x.val < base →
      (x ∈ (encScanPorts s v ports base st k hk).code ↔ x ∈ st.code) := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro hk x hx
    simp only [encScanPorts]
    split
    · split_ifs
      · rw [mem_insert]
        have hne : x ≠ ⟨base + k, by omega⟩ := by
          intro heq
          have := congrArg Fin.val heq
          dsimp at this
          omega
        simp [hne, ih (by omega) x hx]
      · exact ih (by omega) x hx
    · exact ih (by omega) x hx

private theorem encScanPorts_code_mem_step {V : Type*} [DecidableEq V] {n : ℕ}
    (s : Finset V) (v : V) (ports : List V) (base : ℕ) (st : EncState V n) :
    ∀ (k₁ k₂ : ℕ) (hk₁₂ : k₁ ≤ k₂) (hk₂ : base + k₂ ≤ n) (x : Fin n),
      x.val < base + k₁ →
      (x ∈ (encScanPorts s v ports base st k₂ hk₂).code ↔
       x ∈ (encScanPorts s v ports base st k₁ (by omega)).code) := by
  intro k₁ k₂ hk₁₂
  induction hk₁₂ with
  | refl => intro _ _ _; rfl
  | @step m h ih =>
    intro hk₂ x hx
    simp only [encScanPorts]
    split
    · split_ifs
      · rw [mem_insert]
        have hne : x ≠ ⟨base + m, by omega⟩ := by
          intro heq
          have hval := congrArg Fin.val heq
          dsimp at hval
          have hm : k₁ ≤ m := h
          omega
        simp [hne, ih (by omega) x hx]
      · exact ih (by omega) x hx
    · exact ih (by omega) x hx

private theorem encRun_code_lt {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (root : V) (name : V → List Bool) (hname : Function.Injective name)
    (d j : ℕ) (s : Finset V) :
    ∀ (m : ℕ) (hm : m ≤ j + 1) (x : Fin (GeneralCost.slots d j)),
      x ∈ (encRun adj root name hname d j s m hm).code → x.val < slotBase d m := by
  intro m
  induction m with
  | zero =>
    intro _ x hx
    simp [encRun] at hx
  | succ m ih =>
    intro hm x hx
    simp only [encRun] at hx
    cases hpend : (encRun adj root name hname d j s m (by omega)).pending with
    | nil =>
      rw [hpend] at hx
      exact lt_of_lt_of_le (ih (by omega) x hx) (slotBase_mono (Nat.le_succ m))
    | cons hd rest =>
      rcases hd with ⟨v, parent⟩
      rw [hpend] at hx
      have hlt := encScanPorts_code_lt s v (childPorts adj name hname v parent) (slotBase d m)
        { (encRun adj root name hname d j s m (by omega)) with pending := rest }
        (ih (by omega)) (slotWidth d m) _ x hx
      rwa [slotBase_add_width] at hlt

private theorem encRun_code_mem_lt {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (root : V) (name : V → List Bool) (hname : Function.Injective name)
    (d j : ℕ) (s : Finset V) :
    ∀ (m₁ m₂ : ℕ) (hm₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ j + 1) (x : Fin (GeneralCost.slots d j)),
      x.val < slotBase d m₁ →
      (x ∈ (encRun adj root name hname d j s m₂ hm₂).code ↔
       x ∈ (encRun adj root name hname d j s m₁ (by omega)).code) := by
  intro m₁ m₂ hm₁₂
  induction hm₁₂ with
  | refl => intro _ _ _; rfl
  | @step m h ih =>
    intro hm₂ x hx
    have hx' : x.val < slotBase d m := lt_of_lt_of_le hx (slotBase_mono h)
    simp only [encRun]
    split
    · exact ih (by omega) x hx
    · rw [encScanPorts_code_mem_lt _ _ _ (slotBase d m) _ (slotWidth d m) _ x hx']
      exact ih (by omega) x hx

/-! ## Lockstep equivalence between `encRun` and `decRun` -/

private theorem decScanPorts_eq_encScanPorts {V : Type*} [DecidableEq V] {n : ℕ}
    (s : Finset V) (v : V) (ports : List V) (base : ℕ)
    (stE : EncState V n) (stD : DecState V)
    (hp : stD.pending = stE.pending) (hv : stD.visited = stE.visited)
    (hcodeLt : ∀ x ∈ stE.code, x.val < base)
    (fullCode : Finset (Fin n)) (w : ℕ) (hw : base + w ≤ n)
    (hagree : ∀ x : Fin n, base ≤ x.val → x.val < base + w →
      (x ∈ fullCode ↔ x ∈ (encScanPorts s v ports base stE w hw).code)) :
    ∀ (k : ℕ) (hkw : k ≤ w),
      (decScanPorts fullCode v ports base stD k (by omega)).pending =
        (encScanPorts s v ports base stE k (by omega)).pending ∧
      (decScanPorts fullCode v ports base stD k (by omega)).visited =
        (encScanPorts s v ports base stE k (by omega)).visited := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨hp, hv⟩
  | succ k ih =>
    intro hkw
    obtain ⟨ihp, ihv⟩ := ih (by omega)
    simp only [decScanPorts, encScanPorts]
    cases hget : ports[k]? with
    | none => exact ⟨ihp, ihv⟩
    | some u =>
      have hslot : (⟨base + k, by omega⟩ : Fin n) ∈ fullCode ↔
          u ∈ s ∧ u ∉ (encScanPorts s v ports base stE k (by omega)).visited := by
        rw [hagree ⟨base + k, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
        rw [encScanPorts_code_mem_step s v ports base stE (k + 1) w hkw hw
          ⟨base + k, by omega⟩ (by dsimp; omega)]
        simp only [encScanPorts, hget]
        have hnot : (⟨base + k, by omega⟩ : Fin n) ∉
            (encScanPorts s v ports base stE k (by omega)).code := by
          intro hmem
          have := encScanPorts_code_lt s v ports base stE hcodeLt k (by omega)
            ⟨base + k, by omega⟩ hmem
          dsimp at this
          omega
        split_ifs with hcond
        · simp [hcond]
        · simp [hcond, hnot]
      dsimp only
      by_cases hcond : u ∈ s ∧ u ∉ (encScanPorts s v ports base stE k (by omega)).visited
      · have hmem : (⟨base + k, by omega⟩ : Fin n) ∈ fullCode := hslot.mpr hcond
        simp [hcond, hmem, ihp, ihv]
      · have hmem : (⟨base + k, by omega⟩ : Fin n) ∉ fullCode := fun h => hcond (hslot.mp h)
        simp [hcond, hmem, ihp, ihv]

private theorem decRun_eq_encRun {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (root : V) (name : V → List Bool) (hname : Function.Injective name)
    (d j : ℕ) (s : Finset V) :
    ∀ (m : ℕ) (hm : m ≤ j + 1),
      (decRun adj root name hname d j (encode adj root name hname d j s) m hm).pending =
        (encRun adj root name hname d j s m hm).pending ∧
      (decRun adj root name hname d j (encode adj root name hname d j s) m hm).visited =
        (encRun adj root name hname d j s m hm).visited := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨rfl, rfl⟩
  | succ m ih =>
    intro hm
    obtain ⟨ihp, ihv⟩ := ih (by omega)
    simp only [decRun, encRun]
    rw [ihp]
    cases hpend : (encRun adj root name hname d j s m (by omega)).pending with
    | nil => exact ⟨by simp [ihp, hpend], ihv⟩
    | cons hd rest =>
      rcases hd with ⟨v, parent⟩
      have hagree : ∀ x : Fin (GeneralCost.slots d j),
          slotBase d m ≤ x.val → x.val < slotBase d m + slotWidth d m →
          (x ∈ encode adj root name hname d j s ↔
           x ∈ (encScanPorts s v (childPorts adj name hname v parent) (slotBase d m)
             { (encRun adj root name hname d j s m (by omega)) with pending := rest }
             (slotWidth d m) (by
               rw [slotBase_add_width, ← slotBase_succ_eq_slots]
               exact slotBase_mono hm)).code) := by
        intro x _ hxhi
        rw [slotBase_add_width] at hxhi
        unfold encode
        rw [encRun_code_mem_lt adj root name hname d j s (m + 1) (j + 1) hm le_rfl x hxhi]
        simp [encRun, hpend]
      exact decScanPorts_eq_encScanPorts s v (childPorts adj name hname v parent)
        (slotBase d m)
        { (encRun adj root name hname d j s m (by omega)) with pending := rest }
        { (decRun adj root name hname d j (encode adj root name hname d j s) m (by omega)) with
          pending := rest }
        rfl ihv
        (encRun_code_lt adj root name hname d j s m (by omega))
        (encode adj root name hname d j s) (slotWidth d m)
        (by
          rw [slotBase_add_width, ← slotBase_succ_eq_slots]
          exact slotBase_mono hm)
        hagree (slotWidth d m) le_rfl

/-! ## BFS invariants for `encScanPorts` and `encRun` -/

private structure ScanInv {V : Type*} [DecidableEq V] {n : ℕ}
    (adj : V → Finset V) (s : Finset V) (expanded : Finset V) (base : ℕ)
    (st : EncState V n) (k : ℕ) : Prop where
  visited_sub : st.visited ⊆ s
  expanded_sub : expanded ⊆ st.visited
  pending_nodup : (st.pending.map Prod.fst).Nodup
  pending_mem : ∀ u, u ∈ st.pending.map Prod.fst ↔ u ∈ st.visited ∧ u ∉ expanded
  pending_parent : ∀ u p, (u, some p) ∈ st.pending → p ∈ adj u ∧ p ∈ st.visited
  pending_some : ∀ u op, (u, op) ∈ st.pending → op.isSome
  code_lt : ∀ x ∈ st.code, x.val < base + k
  code_card : st.code.card + 1 = st.visited.card

private theorem encScanPorts_inv {V : Type*} [DecidableEq V] {n : ℕ}
    (adj : V → Finset V) (hsymm : ∀ v w, w ∈ adj v → v ∈ adj w)
    (s : Finset V) (expanded : Finset V) (v : V) (hv_vis : v ∈ expanded)
    (ports : List V) (hports : ∀ w ∈ ports, w ∈ adj v)
    (base : ℕ) (st : EncState V n)
    (hinit : ScanInv adj s expanded base st 0) :
    ∀ (k : ℕ) (hk : base + k ≤ n),
      ScanInv adj s expanded base (encScanPorts s v ports base st k hk) k ∧
      st.visited ⊆ (encScanPorts s v ports base st k hk).visited ∧
      (∀ i, i < k → ∀ w, ports[i]? = some w → w ∈ s →
        w ∈ (encScanPorts s v ports base st k hk).visited) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨hinit, subset_refl _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ k ih =>
    intro hk
    obtain ⟨hinv, hsub, hcov⟩ := ih (by omega)
    set st' := encScanPorts s v ports base st k (by omega)
    have hrec : encScanPorts s v ports base st (k + 1) hk =
        match ports[k]? with
        | some w =>
          if w ∈ s ∧ w ∉ st'.visited then
            { pending := st'.pending ++ [(w, some v)]
              visited := insert w st'.visited
              code := insert ⟨base + k, by omega⟩ st'.code }
          else st'
        | none => st' := rfl
    rw [hrec]
    cases hget : ports[k]? with
    | none =>
      refine ⟨?_, hsub, ?_⟩
      · exact
          { visited_sub := hinv.visited_sub
            expanded_sub := hinv.expanded_sub
            pending_nodup := hinv.pending_nodup
            pending_mem := hinv.pending_mem
            pending_parent := hinv.pending_parent
            pending_some := hinv.pending_some
            code_lt := fun x hx => Nat.lt_succ_of_lt (hinv.code_lt x hx)
            code_card := hinv.code_card }
      · intro i hi w hw hws
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · exact hcov i hi' w hw hws
        · rw [hget] at hw; cases hw
    | some w =>
      have hw_adj : w ∈ adj v := hports w (List.mem_of_getElem? hget)
      dsimp only
      split_ifs with hcond
      · rcases hcond with ⟨hws, hwnot⟩
        have hwnot_exp : w ∉ expanded := fun h => hwnot (hinv.expanded_sub h)
        have hwnot_pend : w ∉ st'.pending.map Prod.fst := by
          rw [hinv.pending_mem]; intro h; exact hwnot h.1
        have hslot_not : (⟨base + k, by omega⟩ : Fin n) ∉ st'.code := by
          intro hmem
          have := hinv.code_lt _ hmem
          dsimp at this
          omega
        refine ⟨?_, subset_trans hsub (subset_insert w _), ?_⟩
        · exact
            { visited_sub := insert_subset_iff.mpr ⟨hws, hinv.visited_sub⟩
              expanded_sub := subset_trans hinv.expanded_sub (subset_insert w _)
              pending_nodup := by
                rw [List.map_append, List.map_singleton, List.nodup_append]
                refine ⟨hinv.pending_nodup, List.nodup_singleton w, ?_⟩
                intro a ha b hb
                simp only [List.mem_singleton] at hb
                subst hb
                intro heq; subst heq; exact hwnot_pend ha
              pending_mem := by
                intro u
                simp only [List.map_append, List.map_singleton, List.mem_append,
                  List.mem_singleton, mem_insert]
                rw [hinv.pending_mem u]
                constructor
                · rintro (⟨hu1, hu2⟩ | rfl)
                  · exact ⟨Or.inr hu1, hu2⟩
                  · exact ⟨Or.inl rfl, hwnot_exp⟩
                · rintro ⟨rfl | hu1, hu2⟩
                  · exact Or.inr rfl
                  · exact Or.inl ⟨hu1, hu2⟩
              pending_parent := by
                intro u p hup
                simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq,
                  Option.some.injEq] at hup
                rcases hup with hup | ⟨rfl, rfl⟩
                · obtain ⟨h1, h2⟩ := hinv.pending_parent u p hup
                  exact ⟨h1, mem_insert_of_mem h2⟩
                · exact ⟨hsymm p u hw_adj, mem_insert_of_mem (hinv.expanded_sub hv_vis)⟩
              pending_some := by
                intro u op uop
                simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at uop
                rcases uop with uop | ⟨rfl, rfl⟩
                · exact hinv.pending_some u op uop
                · rfl
              code_lt := by
                intro x hx
                rcases mem_insert.mp hx with rfl | hx'
                · dsimp; omega
                · exact Nat.lt_succ_of_lt (hinv.code_lt x hx')
              code_card := by
                rw [card_insert_of_notMem hslot_not, card_insert_of_notMem hwnot]
                have := hinv.code_card
                omega }
        · intro i hi u hu hus
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
          · exact mem_insert_of_mem (hcov i hi' u hu hus)
          · rw [hget] at hu
            cases hu
            exact mem_insert_self w _
      · refine ⟨?_, hsub, ?_⟩
        · exact
            { visited_sub := hinv.visited_sub
              expanded_sub := hinv.expanded_sub
              pending_nodup := hinv.pending_nodup
              pending_mem := hinv.pending_mem
              pending_parent := hinv.pending_parent
              pending_some := hinv.pending_some
              code_lt := fun x hx => Nat.lt_succ_of_lt (hinv.code_lt x hx)
              code_card := hinv.code_card }
        · intro i hi u hu hus
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
          · exact hcov i hi' u hu hus
          · rw [hget] at hu
            cases hu
            by_contra hunot
            exact hcond ⟨hus, hunot⟩

/-- Reachability closure: if `expanded = visited`, then `s ⊆ visited`. -/
private theorem visited_eq_of_closed {V : Type*} [DecidableEq V]
    {adj : V → Finset V} {root : V} {s visited : Finset V}
    (hroot : root ∈ visited)
    (hconn : ∀ v ∈ s, ReachableIn adj s root v)
    (hclosed : ∀ u ∈ visited, ∀ w ∈ s, w ∈ adj u → w ∈ visited)
    (hsub : visited ⊆ s) : visited = s := by
  apply Subset.antisymm hsub
  intro w hw
  have hpath := hconn w hw
  clear hw
  induction hpath with
  | refl => exact hroot
  | tail _ hstep ih =>
    rcases hstep with ⟨_, hws, hadj⟩
    exact hclosed _ ih _ hws hadj

private theorem encRun_inv {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (root : V)
    (hsymm : ∀ v w, w ∈ adj v → v ∈ adj w)
    {d : ℕ} (hdeg : ∀ v, (adj v).card ≤ d)
    (name : V → List Bool) (hname : Function.Injective name)
    (j : ℕ) (s : Finset V) (hs : s ∈ layer adj root j) :
    ∀ (m : ℕ) (hm : m ≤ j + 1),
      ∃ expanded : Finset V,
        let st := encRun adj root name hname d j s m hm
        root ∈ st.visited ∧
        st.visited ⊆ s ∧
        expanded ⊆ st.visited ∧
        expanded.card = m ∧
        (st.pending.map Prod.fst).Nodup ∧
        (∀ u, u ∈ st.pending.map Prod.fst ↔ u ∈ st.visited ∧ u ∉ expanded) ∧
        (∀ u p, (u, some p) ∈ st.pending → p ∈ adj u ∧ p ∈ st.visited) ∧
        (m = 0 ∨ ∀ u op, (u, op) ∈ st.pending → op.isSome) ∧
        (∀ u ∈ expanded, ∀ w ∈ s, w ∈ adj u → w ∈ st.visited) ∧
        st.code.card + 1 = st.visited.card := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨∅, ?_⟩
    simp only [encRun]
    refine ⟨mem_singleton_self root,
      singleton_subset_iff.mpr (mem_layer_root hs),
      empty_subset _, card_empty, List.nodup_singleton root, ?_, ?_, Or.inl trivial, ?_, ?_⟩
    · intro u; simp
    · intro u p h; simp at h
    · intro u hu; simp at hu
    · simp
  | succ m ih =>
    intro hm
    obtain ⟨expanded, hroot, hvis_sub, hexp_sub, hexp_card, hpend_nodup, hpend_mem,
      hpend_par, hpend_some, hclosed, hcode_card⟩ := ih (by omega)
    set st := encRun adj root name hname d j s m (by omega)
    have hpend_ne : st.pending ≠ [] := by
      intro hnil
      have hexp_eq : expanded = st.visited := by
        apply Subset.antisymm hexp_sub
        intro u hu
        by_contra hunot
        have := (hpend_mem u).mpr ⟨hu, hunot⟩
        rw [hnil] at this
        simp at this
      have hvis_eq : st.visited = s :=
        visited_eq_of_closed hroot (mem_layer_connected hs)
          (by simpa [hexp_eq] using hclosed) hvis_sub
      have hscard := mem_layer_card hs
      rw [← hvis_eq, ← hexp_eq, hexp_card] at hscard
      omega
    cases hpend : st.pending with
    | nil => exact absurd hpend hpend_ne
    | cons hd rest =>
      rcases hd with ⟨v, parent⟩
      have hv_mem : v ∈ st.visited ∧ v ∉ expanded := by
        rw [← hpend_mem v, hpend]
        simp
      have hrest_nodup : (rest.map Prod.fst).Nodup ∧ v ∉ rest.map Prod.fst := by
        rw [hpend, List.map_cons, List.nodup_cons] at hpend_nodup
        exact ⟨hpend_nodup.2, hpend_nodup.1⟩
      have hrest_mem : ∀ u, u ∈ rest.map Prod.fst ↔ u ∈ st.visited ∧ u ∉ insert v expanded := by
        intro u
        have hu := hpend_mem u
        rw [hpend, List.map_cons, List.mem_cons] at hu
        rw [mem_insert, not_or]
        constructor
        · intro hru
          have ⟨h1, h2⟩ := hu.mp (Or.inr hru)
          have hne : u ≠ v := fun heq => hrest_nodup.2 (heq ▸ hru)
          exact ⟨h1, hne, h2⟩
        · rintro ⟨h1, hne, h2⟩
          rcases hu.mpr ⟨h1, h2⟩ with rfl | hru
          · exact absurd rfl hne
          · exact hru
      have hrest_some : ∀ u op, (u, op) ∈ rest → op.isSome := by
        rcases hpend_some with rfl | hsome
        · simp [st, encRun] at hpend
          rcases hpend with ⟨_, rfl⟩
          intro u op h; simp at h
        · intro u op h
          exact hsome u op (by rw [hpend]; exact List.mem_cons_of_mem _ h)
      have hrest_par : ∀ u p, (u, some p) ∈ rest → p ∈ adj u ∧ p ∈ st.visited := by
        intro u p h
        exact hpend_par u p (by rw [hpend]; exact List.mem_cons_of_mem _ h)
      have hports_sub : ∀ w ∈ childPorts adj name hname v parent, w ∈ adj v := by
        intro w hw
        cases parent with
        | none => exact (mem_childPorts_none adj name hname v w).mp hw
        | some p => exact ((mem_childPorts_some adj name hname v p w).mp hw).2
      have hports_len : (childPorts adj name hname v parent).length ≤ slotWidth d m := by
        cases m with
        | zero =>
          simp [st, encRun] at hpend
          rcases hpend with ⟨⟨rfl, rfl⟩, rfl⟩
          rw [length_childPorts_none, slotWidth]
          exact hdeg root
        | succ m' =>
          have hpar_some : parent.isSome := by
            rcases hpend_some with h0 | hsome
            · omega
            · exact hsome v parent (by rw [hpend]; exact List.mem_cons_self ..)
          cases parent with
          | none => simp at hpar_some
          | some p =>
            have hp_adj : p ∈ adj v :=
              (hpend_par v p (by rw [hpend]; exact List.mem_cons_self ..)).1
            rw [length_childPorts_some, slotWidth, card_erase_of_mem hp_adj]
            exact Nat.sub_le_sub_right (hdeg v) 1
      have hinit : ScanInv adj s (insert v expanded) (slotBase d m)
          { st with pending := rest } 0 :=
        { visited_sub := hvis_sub
          expanded_sub := insert_subset_iff.mpr ⟨hv_mem.1, hexp_sub⟩
          pending_nodup := hrest_nodup.1
          pending_mem := hrest_mem
          pending_parent := hrest_par
          pending_some := hrest_some
          code_lt := fun x hx => by
            simpa using encRun_code_lt adj root name hname d j s m (by omega) x hx
          code_card := hcode_card }
      have hscan := encScanPorts_inv adj hsymm s (insert v expanded) v (mem_insert_self v expanded)
        (childPorts adj name hname v parent) hports_sub (slotBase d m)
        { st with pending := rest } hinit (slotWidth d m)
        (by
          rw [slotBase_add_width, ← slotBase_succ_eq_slots]
          exact slotBase_mono hm)
      obtain ⟨hinv', hvis_grow, hcov⟩ := hscan
      refine ⟨insert v expanded, ?_⟩
      have hstep_eq : encRun adj root name hname d j s (m + 1) hm =
          encScanPorts s v (childPorts adj name hname v parent) (slotBase d m)
            { st with pending := rest } (slotWidth d m)
            (by
              rw [slotBase_add_width, ← slotBase_succ_eq_slots]
              exact slotBase_mono hm) := by
        simp [encRun, st, hpend]
      rw [hstep_eq]
      refine ⟨hvis_grow hroot, hinv'.visited_sub, hinv'.expanded_sub,
        by rw [card_insert_of_notMem hv_mem.2, hexp_card],
        hinv'.pending_nodup, hinv'.pending_mem, hinv'.pending_parent,
        Or.inr hinv'.pending_some, ?_, hinv'.code_card⟩
      intro u hu w hws hadj
      rcases mem_insert.mp hu with rfl | hu'
      · cases parent with
        | none =>
          have hw_in : w ∈ childPorts adj name hname u none :=
            (mem_childPorts_none adj name hname u w).mpr hadj
          obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hw_in
          exact hcov i (lt_of_lt_of_le hi hports_len) w
            (by rw [List.getElem?_eq_getElem hi, hget]) hws
        | some p =>
          by_cases hwp : w = p
          · subst hwp
            have hp_vis : w ∈ st.visited :=
              (hpend_par u w (by rw [hpend]; exact List.mem_cons_self ..)).2
            exact hvis_grow hp_vis
          · have hw_in : w ∈ childPorts adj name hname u (some p) :=
              (mem_childPorts_some adj name hname u p w).mpr ⟨hwp, hadj⟩
            obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hw_in
            exact hcov i (lt_of_lt_of_le hi hports_len) w
              (by rw [List.getElem?_eq_getElem hi, hget]) hws
      · exact hvis_grow (hclosed u hu' w hws hadj)

/-! ## Size and recovery theorems, and unconditional layer upper bound -/

theorem encode_card {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (root : V)
    (hsymm : ∀ v w, w ∈ adj v → v ∈ adj w)
    {d : ℕ} (hdeg : ∀ v, (adj v).card ≤ d)
    (name : V → List Bool) (hname : Function.Injective name)
    (j : ℕ) (s : Finset V) (hs : s ∈ layer adj root j) :
    (encode adj root name hname d j s).card = j := by
  obtain ⟨expanded, _, hvis_sub, hexp_sub, hexp_card, _, _, _, _, _, hcode_card⟩ :=
    encRun_inv adj root hsymm hdeg name hname j s hs (j + 1) le_rfl
  have hvis_eq : (encRun adj root name hname d j s (j + 1) le_rfl).visited = s := by
    apply eq_of_subset_of_card_le hvis_sub
    calc s.card = j + 1 := mem_layer_card hs
      _ = expanded.card := hexp_card.symm
      _ ≤ (encRun adj root name hname d j s (j + 1) le_rfl).visited.card :=
        card_le_card hexp_sub
  rw [hvis_eq, mem_layer_card hs] at hcode_card
  exact Nat.add_right_cancel hcode_card

theorem decode_encode {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (root : V)
    (hsymm : ∀ v w, w ∈ adj v → v ∈ adj w)
    {d : ℕ} (hdeg : ∀ v, (adj v).card ≤ d)
    (name : V → List Bool) (hname : Function.Injective name)
    (j : ℕ) (s : Finset V) (hs : s ∈ layer adj root j) :
    decode adj root name hname d j (encode adj root name hname d j s) = s := by
  unfold decode
  rw [(decRun_eq_encRun adj root name hname d j s (j + 1) le_rfl).2]
  obtain ⟨expanded, _, hvis_sub, hexp_sub, hexp_card, _, _, _, _, _, _⟩ :=
    encRun_inv adj root hsymm hdeg name hname j s hs (j + 1) le_rfl
  apply eq_of_subset_of_card_le hvis_sub
  calc s.card = j + 1 := mem_layer_card hs
    _ = expanded.card := hexp_card.symm
    _ ≤ (encRun adj root name hname d j s (j + 1) le_rfl).visited.card :=
      card_le_card hexp_sub

/-- Unconditional upper bound on `layer adj root j` for a symmetric simple graph of
maximum degree `≤ d` (`3 ≤ d`) with injective vertex names. -/
theorem layer_card_bound {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (root : V)
    {d : ℕ} (hd : 3 ≤ d)
    (hsymm : ∀ v w, w ∈ adj v → v ∈ adj w)
    (_hirrefl : ∀ v, v ∉ adj v)
    (hdeg : ∀ v, (adj v).card ≤ d)
    (name : V → List Bool) (hname : Function.Injective name)
    (j : ℕ) :
    ((layer adj root j).card : ℝ) ≤
      (((d : ℝ) - 1) / (d - 2)) ^ d * GeneralCost.growth d ^ j :=
  GeneralCost.layer_bound adj root hd j
    (encode adj root name hname d j)
    (decode adj root name hname d j)
    (fun s hs => encode_card adj root hsymm hdeg name hname j s hs)
    (fun s hs => decode_encode adj root hsymm hdeg name hname j s hs)

/-- Corollary using `GeneralCost.LocalAccess` directly. -/
theorem layer_card_bound_of_localAccess {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (root : V)
    {d : ℕ} (hd : 3 ≤ d)
    (hsymm : ∀ v w, w ∈ adj v → v ∈ adj w)
    (hirrefl : ∀ v, v ∉ adj v)
    (hdeg : ∀ v, (adj v).card ≤ d)
    (la : GeneralCost.LocalAccess adj root)
    (j : ℕ) :
    ((layer adj root j).card : ℝ) ≤
      (((d : ℝ) - 1) / (d - 2)) ^ d * GeneralCost.growth d ^ j :=
  layer_card_bound adj root hd hsymm hirrefl hdeg la.name la.unique j

end RsaMoments.LayerCode
