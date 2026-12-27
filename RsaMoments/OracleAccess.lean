module

public import RsaMoments.GeneralAlgorithm

public section
namespace RsaMoments.OracleAccess

open Finset RsaMoments RsaMoments.GeneralCost RsaMoments.GeneralAlgorithm

/-! ## Section 1: Binary names, serialized name-list lengths, and primitive name operations -/

/-- Binary name of a vertex. -/
abbrev Name := List Bool

/-- Cost of reading or copying a single binary name (its bits plus delimiter). -/
@[expose] def nameReadCost (s : Name) : ℕ := copyCost s.length

/-- Cost of reading the root's binary name from the input. -/
@[expose] def rootReadCost (rootName : Name) : ℕ := nameReadCost rootName

/-- Serialized bit length of a list of binary names, including per-name separators
    and an end-of-list delimiter (`1` for the empty list). -/
@[expose] def nameListBits : List Name → ℕ
  | [] => 1
  | s :: ss => (s.length + 1) + nameListBits ss

/-- Strict lexicographic order on binary names induced by `listBoolCmp`. -/
@[expose] def nameStrLt (s₁ s₂ : Name) : Prop :=
  listBoolCmp s₁ s₂ = .lt

theorem nameListBits_pos (ss : List Name) : 1 ≤ nameListBits ss := by
  induction ss with
  | nil => simp [nameListBits]
  | cons s ss ih => simp only [nameListBits]; omega

theorem nameListBits_mem_le {s : Name} {ss : List Name} (h : s ∈ ss) :
    s.length + 1 ≤ nameListBits ss := by
  induction ss with
  | nil => simp at h
  | cons t ts ih =>
    simp only [nameListBits]
    rcases List.mem_cons.mp h with rfl | hts
    · omega
    · have := ih hts; omega

theorem nameListBits_le_of_bound {M : ℕ} :
    ∀ {ss : List Name}, (∀ s ∈ ss, s.length ≤ M) →
      nameListBits ss ≤ ss.length * (M + 1) + 1
  | [], _ => by simp [nameListBits]
  | s :: ss, h => by
    simp only [nameListBits, List.length_cons]
    have hs : s.length ≤ M := h s (by simp)
    have ih := nameListBits_le_of_bound (M := M) (ss := ss) (fun t ht => h t (by simp [ht]))
    nlinarith

theorem nameListBits_append (xs ys : List Name) :
    nameListBits (xs ++ ys) + 1 = nameListBits xs + nameListBits ys := by
  induction xs with
  | nil => simp [nameListBits]; omega
  | cons s ss ih => simp only [List.cons_append, nameListBits]; omega

theorem nameListBits_append_le (xs ys : List Name) :
    nameListBits (xs ++ ys) ≤ nameListBits xs + nameListBits ys := by
  have := nameListBits_append xs ys; omega

theorem listBoolCmp_eq_iff : ∀ {l₁ l₂ : Name}, listBoolCmp l₁ l₂ = .eq ↔ l₁ = l₂
  | [], [] => by simp [listBoolCmp]
  | [], _ :: _ => by simp [listBoolCmp]
  | _ :: _, [] => by simp [listBoolCmp]
  | a :: as, b :: bs => by
    cases a <;> cases b <;> simp [listBoolCmp, listBoolCmp_eq_iff]

theorem listBoolCmp_refl (l : Name) : listBoolCmp l l = .eq :=
  listBoolCmp_eq_iff.mpr rfl

theorem listBoolCmp_lt_trans : ∀ {l₁ l₂ l₃ : Name},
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

theorem listBoolCmp_gt_iff : ∀ {l₁ l₂ : Name},
    listBoolCmp l₁ l₂ = .gt ↔ listBoolCmp l₂ l₁ = .lt
  | [], [] => by simp [listBoolCmp]
  | [], _ :: _ => by simp [listBoolCmp]
  | _ :: _, [] => by simp [listBoolCmp]
  | a :: as, b :: bs => by
    cases a <;> cases b <;> simp [listBoolCmp, listBoolCmp_gt_iff]

theorem listBoolCmp_lt_irrefl (l : Name) : listBoolCmp l l ≠ .lt := by
  rw [listBoolCmp_refl]; decide

theorem nameStrLt_trans {s₁ s₂ s₃ : Name}
    (h₁ : nameStrLt s₁ s₂) (h₂ : nameStrLt s₂ s₃) : nameStrLt s₁ s₃ :=
  listBoolCmp_lt_trans h₁ h₂

theorem nameStrLt_irrefl (s : Name) : ¬ nameStrLt s s :=
  listBoolCmp_lt_irrefl s

/-! ## Section 2: Walk-based distance and layer distance bounds -/

/-- `WithinDist adj u v m` holds when there is a walk of length `≤ m` from `u` to `v`
    in the graph with adjacency `adj`. -/
inductive WithinDist {V : Type*} (adj : V → Finset V) : V → V → ℕ → Prop
  | refl (u : V) (m : ℕ) : WithinDist adj u u m
  | step {u v w : V} {m : ℕ} : WithinDist adj u v m → w ∈ adj v → WithinDist adj u w (m + 1)

theorem WithinDist.mono {V : Type*} {adj : V → Finset V} {u v : V} {m m' : ℕ}
    (h : WithinDist adj u v m) (hm : m ≤ m') : WithinDist adj u v m' := by
  induction h generalizing m' with
  | refl _ => exact WithinDist.refl u m'
  | @step v w k _ hadj ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hm
    have hk : k + 1 + k' = (k + k') + 1 := by omega
    rw [hk]
    exact WithinDist.step (ih (by omega)) hadj

theorem WithinDist.zero_iff {V : Type*} {adj : V → Finset V} {u v : V} :
    WithinDist adj u v 0 ↔ u = v := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact WithinDist.refl u 0

theorem WithinDist.succ_iff {V : Type*} {adj : V → Finset V} {u w : V} {m : ℕ} :
    WithinDist adj u w (m + 1) ↔ u = w ∨ ∃ v, WithinDist adj u v m ∧ w ∈ adj v := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | step hv hadj => exact Or.inr ⟨_, hv, hadj⟩
  · rintro (rfl | ⟨v, hv, hadj⟩)
    · exact WithinDist.refl u (m + 1)
    · exact WithinDist.step hv hadj

/-- Every vertex in any connected set in `layer adj root j` lies within walk distance `≤ j`
    of `root`. Proved by induction on `j` (layer `0` and boundary insertion). -/
theorem mem_layer_withinDist {V : Type*} [DecidableEq V]
    (adj : V → Finset V) (root : V) :
    ∀ j s, s ∈ layer adj root j → ∀ v ∈ s, WithinDist adj root v j := by
  intro j
  induction j with
  | zero =>
    intro s hs v hv
    simp only [layer, mem_singleton] at hs
    subst hs
    rw [mem_singleton.mp hv]
    exact WithinDist.refl root 0
  | succ j ih =>
    intro s hs v hv
    rw [layer, mem_biUnion] at hs
    rcases hs with ⟨s', hs', hmem⟩
    rw [mem_image] at hmem
    rcases hmem with ⟨u, hu, rfl⟩
    rcases mem_insert.mp hv with rfl | hv'
    · rw [mem_boundary] at hu
      rcases hu with ⟨⟨w, hw, hwu⟩, _⟩
      exact WithinDist.step (ih s' hs' w hw) hwu
    · exact (ih s' hs' v hv').mono (Nat.le_succ j)

/-- Every neighbor of a vertex in `s ∈ layer adj root j` lies within walk distance `≤ j + 1`
    of `root`. -/
theorem mem_layer_neighbor_withinDist {V : Type*} [DecidableEq V]
    {adj : V → Finset V} {root : V} {j : ℕ} {s : Finset V}
    (hs : s ∈ layer adj root j) {v w : V} (hv : v ∈ s) (hw : w ∈ adj v) :
    WithinDist adj root w (j + 1) :=
  WithinDist.step (mem_layer_withinDist adj root j s hs v hv) hw

/-- Every boundary vertex of `s ∈ layer adj root j` lies within walk distance `≤ j + 1`
    of `root`. -/
theorem mem_boundary_layer_withinDist {V : Type*} [DecidableEq V]
    {adj : V → Finset V} {root : V} {j : ℕ} {s : Finset V}
    (hs : s ∈ layer adj root j) {u : V} (hu : u ∈ boundary adj s) :
    WithinDist adj root u (j + 1) := by
  rw [mem_boundary] at hu
  rcases hu with ⟨⟨v, hv, hvu⟩, _⟩
  exact mem_layer_neighbor_withinDist hs hv hvu

/-! ## Section 3: Name-based local access oracle contract -/

/-- Pure executable name-based local oracle interface (values only; no vertex type `V`,
    no decoding, and no cost counter). -/
structure NameOracleInterface where
  rootName : Name
  enumNeighbors : Name → List Name

/-- Name-based local oracle equipped with its external primitive enumeration cost function. -/
structure PricedNameOracle extends NameOracleInterface where
  enumCost : Name → ℕ

/-- Combined value-and-cost view of the external neighbor-name enumerator. -/
@[expose] def PricedNameOracle.enumNeighborsWithCost (oracle : PricedNameOracle)
    (s : Name) : List Name × ℕ :=
  (oracle.enumNeighbors s, oracle.enumCost s)

/-- Cost of holding / copying the neighbor-name list returned by the oracle. -/
@[expose] def neighborHoldCost (oracle : NameOracleInterface) (s : Name) : ℕ :=
  nameListBits (oracle.enumNeighbors s)

/-- Uniform name-based local access contract for a graph of maximum degree `≤ d`
    with family-uniform polynomial parameters `(C, degree)`.
    - The executable enumerator `enumNeighbors : Name → List Name` and its cost
      `enumCost : Name → ℕ` act purely on binary names (external primitive allowed by §6).
    - On valid vertex names `name v`, `enumNeighbors (name v)` equals `(neighbors v).map name`.
    - `enumCost (name v)` includes writing out the returned neighbor-name list (with delimiters).
    - Both name lengths and enumeration costs are bounded by `C * (m + 1) ^ degree`
      within walk distance `m` of `root`. -/
structure NameLocalOracle (V : Type*) [DecidableEq V] (d C degree : ℕ)
    extends PricedNameOracle where
  root : V
  neighbors : V → List V
  neighbors_nodup : ∀ v, (neighbors v).Nodup
  symm : ∀ u v, u ∈ neighbors v → v ∈ neighbors u
  irrefl : ∀ v, v ∉ neighbors v
  deg : ∀ v, (neighbors v).length ≤ d
  name : V → Name
  unique : Function.Injective name
  rootName_eq : rootName = name root
  enumNeighbors_eq : ∀ v, enumNeighbors (name v) = (neighbors v).map name
  enumCost_ge_output : ∀ v, nameListBits (enumNeighbors (name v)) ≤ enumCost (name v)
  name_len_bound : ∀ m v, WithinDist (fun u => (neighbors u).toFinset) root v m →
    (name v).length ≤ C * (m + 1) ^ degree
  enumCost_bound : ∀ m v, WithinDist (fun u => (neighbors u).toFinset) root v m →
    enumCost (name v) ≤ C * (m + 1) ^ degree

/-- Adjacency finset induced by `NameLocalOracle.neighbors`. -/
@[expose] def NameLocalOracle.adj {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) (v : V) : Finset V :=
  (O.neighbors v).toFinset

theorem NameLocalOracle.adj_symm {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) {u v : V} (h : u ∈ O.adj v) : v ∈ O.adj u := by
  simp only [NameLocalOracle.adj, List.mem_toFinset] at h ⊢
  exact O.symm u v h

theorem NameLocalOracle.adj_irrefl {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) (v : V) : v ∉ O.adj v := by
  simp only [NameLocalOracle.adj, List.mem_toFinset]
  exact O.irrefl v

theorem NameLocalOracle.adj_deg {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) (v : V) : (O.adj v).card ≤ d := by
  rw [NameLocalOracle.adj, List.toFinset_card_of_nodup (O.neighbors_nodup v)]
  exact O.deg v

theorem NameLocalOracle.one_le_C {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) : 1 ≤ C := by
  have h1 : 1 ≤ nameListBits (O.enumNeighbors (O.name O.root)) := nameListBits_pos _
  have h2 : nameListBits (O.enumNeighbors (O.name O.root)) ≤ O.enumCost (O.name O.root) :=
    O.enumCost_ge_output O.root
  have h3 : O.enumCost (O.name O.root) ≤ C * (0 + 1) ^ degree :=
    O.enumCost_bound 0 O.root (WithinDist.refl O.root 0)
  simp only [Nat.zero_add, one_pow, mul_one] at h3
  omega

/-- Root name length bound (`≤ C`). -/
theorem NameLocalOracle.rootName_length_le {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) : O.rootName.length ≤ C := by
  rw [O.rootName_eq]
  simpa using O.name_len_bound 0 O.root (WithinDist.refl O.root 0)

/-- Root name reading cost bound (`≤ C + 1`). -/
theorem NameLocalOracle.rootReadCost_le {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) : rootReadCost O.rootName ≤ C + 1 := by
  unfold rootReadCost nameReadCost copyCost
  have := O.rootName_length_le
  omega

/-- Holding cost of returned neighbor names is bounded by `enumCost`. -/
theorem NameLocalOracle.neighborHoldCost_le_enumCost {V : Type*} [DecidableEq V]
    {d C degree : ℕ} (O : NameLocalOracle V d C degree) (v : V) :
    neighborHoldCost O.toNameOracleInterface (O.name v) ≤ O.enumCost (O.name v) :=
  O.enumCost_ge_output v

/-- Holding cost of returned neighbor names within walk distance `m`. -/
theorem NameLocalOracle.neighborHoldCost_withinDist_le {V : Type*} [DecidableEq V]
    {d C degree : ℕ} (O : NameLocalOracle V d C degree) {m : ℕ} {v : V}
    (hv : WithinDist O.adj O.root v m) :
    neighborHoldCost O.toNameOracleInterface (O.name v) ≤ C * (m + 1) ^ degree :=
  (O.neighborHoldCost_le_enumCost v).trans (O.enumCost_bound m v hv)

/-- Combined enumeration + returned-name holding cost within walk distance `m`. -/
theorem NameLocalOracle.enumAndHoldCost_withinDist_le {V : Type*} [DecidableEq V]
    {d C degree : ℕ} (O : NameLocalOracle V d C degree) {m : ℕ} {v : V}
    (hv : WithinDist O.adj O.root v m) :
    O.enumCost (O.name v) + neighborHoldCost O.toNameOracleInterface (O.name v) ≤
      2 * C * (m + 1) ^ degree := by
  have h1 := O.enumCost_bound m v hv
  have h2 := O.neighborHoldCost_withinDist_le hv
  calc O.enumCost (O.name v) + neighborHoldCost O.toNameOracleInterface (O.name v)
      ≤ C * (m + 1) ^ degree + C * (m + 1) ^ degree := Nat.add_le_add h1 h2
    _ = 2 * C * (m + 1) ^ degree := by ring

/-- Conversion from `NameLocalOracle V d C degree` to `LocalGraphOracle V d (2 * C) degree`,
    setting `bits v := O.enumCost (O.name v)` and using `mem_layer_withinDist`. -/
@[expose] def NameLocalOracle.toLocalGraphOracle {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) : LocalGraphOracle V d (2 * C) degree where
  root := O.root
  neighbors := O.neighbors
  neighbors_nodup := O.neighbors_nodup
  symm := O.symm
  irrefl := O.irrefl
  deg := O.deg
  name := O.name
  unique := O.unique
  bits := fun v => O.enumCost (O.name v)
  bound := by
    intro j s hs v hv
    have hdist : WithinDist (fun u => (O.neighbors u).toFinset) O.root v j :=
      mem_layer_withinDist (fun u => (O.neighbors u).toFinset) O.root j s hs v hv
    have hlen := O.name_len_bound j v hdist
    have hcost := O.enumCost_bound j v hdist
    calc (O.name v).length + O.enumCost (O.name v)
        ≤ C * (j + 1) ^ degree + C * (j + 1) ^ degree := Nat.add_le_add hlen hcost
      _ = 2 * C * (j + 1) ^ degree := by ring

/-- Layer cardinality bound obtained by converting `NameLocalOracle` to `LocalGraphOracle`
    and applying `LayerCode.layer_card_bound_of_localAccess`. -/
theorem NameLocalOracle.layer_card_bound {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) (hd : 3 ≤ d) (j : ℕ) :
    ((layer O.adj O.root j).card : ℝ) ≤ (((d : ℝ) - 1) / (d - 2)) ^ d * growth d ^ j :=
  O.toLocalGraphOracle.layer_card_bound hd j

/-- Layer-level bounds on name length, enumeration cost, holding cost, and neighbor name lengths
    for any vertex `v ∈ s` with `s ∈ layer O.adj O.root j`. -/
theorem NameLocalOracle.layer_vertex_bounds {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) {j : ℕ} {s : Finset V}
    (hs : s ∈ layer O.adj O.root j) {v : V} (hv : v ∈ s) :
    (O.name v).length ≤ C * (j + 1) ^ degree ∧
    O.enumCost (O.name v) ≤ C * (j + 1) ^ degree ∧
    nameListBits (O.enumNeighbors (O.name v)) ≤ C * (j + 1) ^ degree ∧
    ∀ u ∈ O.neighbors v, (O.name u).length ≤ C * (j + 2) ^ degree := by
  have hdist : WithinDist O.adj O.root v j := mem_layer_withinDist O.adj O.root j s hs v hv
  refine ⟨O.name_len_bound j v hdist, O.enumCost_bound j v hdist,
    O.neighborHoldCost_withinDist_le hdist, fun u hu => ?_⟩
  have hu_adj : u ∈ O.adj v := List.mem_toFinset.mpr hu
  exact O.name_len_bound (j + 1) u (WithinDist.step hdist hu_adj)

/-! ## Section 4: Preservation of equality, lexicographic order, and neighbor enumeration -/

theorem NameLocalOracle.name_eq_iff {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) {u v : V} :
    O.name u = O.name v ↔ u = v :=
  O.unique.eq_iff

theorem NameLocalOracle.name_beq_iff {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) {u v : V} :
    (O.name u == O.name v) = true ↔ u = v := by
  simp [O.unique.eq_iff]

theorem NameLocalOracle.map_name_inj {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) :
    Function.Injective (List.map O.name) :=
  List.map_injective_iff.mpr O.unique

theorem NameLocalOracle.map_name_eq_iff {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) {l₁ l₂ : List V} :
    l₁.map O.name = l₂.map O.name ↔ l₁ = l₂ :=
  O.map_name_inj.eq_iff

theorem NameLocalOracle.listBoolCmp_name_eq_iff {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) {u v : V} :
    listBoolCmp (O.name u) (O.name v) = .eq ↔ u = v :=
  nameCmp_eq_iff O.unique

theorem NameLocalOracle.listBoolCmp_name_lt_iff {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) {u v : V} :
    nameStrLt (O.name u) (O.name v) ↔ nameLt O.name u v :=
  Iff.rfl

theorem NameLocalOracle.listBoolCmp_name_gt_iff {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) {u v : V} :
    listBoolCmp (O.name u) (O.name v) = .gt ↔ nameLt O.name v u :=
  nameCmp_gt_iff

theorem pairwise_map_name_iff {V : Type*} (name : V → Name) (l : List V) :
    (l.map name).Pairwise nameStrLt ↔ l.Pairwise (nameLt name) :=
  List.pairwise_map

theorem NameLocalOracle.enumNeighbors_mem_iff {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) (v u : V) :
    O.name u ∈ O.enumNeighbors (O.name v) ↔ u ∈ O.neighbors v := by
  rw [O.enumNeighbors_eq, List.mem_map]
  constructor
  · rintro ⟨w, hw, hEq⟩
    exact O.unique hEq ▸ hw
  · intro hu
    exact ⟨u, hu, rfl⟩

theorem NameLocalOracle.enumNeighbors_nodup {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) (v : V) :
    (O.enumNeighbors (O.name v)).Nodup := by
  rw [O.enumNeighbors_eq]
  exact (O.neighbors_nodup v).map O.unique

theorem NameLocalOracle.enumNeighbors_length {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) (v : V) :
    (O.enumNeighbors (O.name v)).length = (O.neighbors v).length := by
  rw [O.enumNeighbors_eq, List.length_map]

theorem NameLocalOracle.enumNeighbors_length_le {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) (v : V) :
    (O.enumNeighbors (O.name v)).length ≤ d := by
  rw [O.enumNeighbors_length]
  exact O.deg v

/-! ## Section 5: Pure name-list operations and correspondence with `GeneralAlgorithm` -/

/-- Pure three-way lexicographic comparison of name lists (no `V`, no cost counter). -/
@[expose] def nameSetCmp : List Name → List Name → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | s :: ss, t :: tt =>
    match listBoolCmp s t with
    | .eq => nameSetCmp ss tt
    | .lt => .lt
    | .gt => .gt

/-- Bit cost of `nameSetCmp` (scanning aligned names with `cmpBitsCost`). -/
@[expose] def nameSetCmpCost : List Name → List Name → ℕ
  | [], [] => 1
  | [], _ :: _ => 1
  | _ :: _, [] => 1
  | s :: ss, t :: tt =>
    let c := cmpBitsCost s.length t.length
    match listBoolCmp s t with
    | .eq => c + nameSetCmpCost ss tt
    | .lt => c
    | .gt => c

/-- Strict lexicographic order on `List Name`. -/
@[expose] def nameSetLt (xs ys : List Name) : Prop :=
  nameSetCmp xs ys = .lt

theorem nameSetCmp_eq_iff : ∀ {xs ys : List Name}, nameSetCmp xs ys = .eq ↔ xs = ys
  | [], [] => by simp [nameSetCmp]
  | [], _ :: _ => by simp [nameSetCmp]
  | _ :: _, [] => by simp [nameSetCmp]
  | s :: ss, t :: tt => by
    simp only [nameSetCmp]
    cases h : listBoolCmp s t with
    | lt =>
      simp only [reduceCtorEq, false_iff]
      intro heq
      have hst : s = t := (List.cons.inj heq).1
      subst hst
      exact listBoolCmp_lt_irrefl s h
    | gt =>
      simp only [reduceCtorEq, false_iff]
      intro heq
      have hst : s = t := (List.cons.inj heq).1
      subst hst
      exact listBoolCmp_lt_irrefl s (listBoolCmp_gt_iff.mp h)
    | eq =>
      have hst : s = t := listBoolCmp_eq_iff.mp h
      subst hst
      simp [nameSetCmp_eq_iff]

theorem nameSetCmp_gt_iff : ∀ {xs ys : List Name},
    nameSetCmp xs ys = .gt ↔ nameSetLt ys xs
  | [], [] => by simp [nameSetLt, nameSetCmp]
  | [], _ :: _ => by simp [nameSetLt, nameSetCmp]
  | _ :: _, [] => by simp [nameSetLt, nameSetCmp]
  | s :: ss, t :: tt => by
    simp only [nameSetLt, nameSetCmp]
    cases h : listBoolCmp s t with
    | lt =>
      have h' : listBoolCmp t s = .gt := listBoolCmp_gt_iff.mpr h
      simp [h']
    | gt =>
      have h' : listBoolCmp t s = .lt := listBoolCmp_gt_iff.mp h
      simp [h']
    | eq =>
      have hst : s = t := listBoolCmp_eq_iff.mp h
      subst hst
      simp [listBoolCmp_refl, nameSetCmp_gt_iff, nameSetLt]

theorem nameSetLt_trans : ∀ {xs ys zs : List Name},
    nameSetLt xs ys → nameSetLt ys zs → nameSetLt xs zs
  | [], [], _, h, _ => by simp [nameSetLt, nameSetCmp] at h
  | [], _ :: _, [], _, h => by simp [nameSetLt, nameSetCmp] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [nameSetLt, nameSetCmp] at h
  | _ :: _, _ :: _, [], _, h => by simp [nameSetLt, nameSetCmp] at h
  | s :: ss, t :: tt, u :: uu, h₁, h₂ => by
    simp only [nameSetLt, nameSetCmp] at h₁ h₂ ⊢
    cases hst : listBoolCmp s t <;> rw [hst] at h₁
    · cases htu : listBoolCmp t u <;> rw [htu] at h₂
      · rw [listBoolCmp_lt_trans hst htu]
      · have htu_eq : t = u := listBoolCmp_eq_iff.mp htu
        subst htu_eq
        rw [hst]
      · simp at h₂
    · have hst_eq : s = t := listBoolCmp_eq_iff.mp hst
      subst hst_eq
      cases htu : listBoolCmp s u with
      | lt => simp
      | eq =>
        rw [htu] at h₂
        exact nameSetLt_trans h₁ h₂
      | gt =>
        rw [htu] at h₂
        simp at h₂
    · simp at h₁

theorem nameSetLt_irrefl (xs : List Name) : ¬ nameSetLt xs xs := by
  have h : nameSetCmp xs xs = .eq := nameSetCmp_eq_iff.mpr rfl
  simp [nameSetLt, h]

theorem nameSetCmp_map_name {V : Type*} (name : V → Name) :
    ∀ (l₁ l₂ : List V), nameSetCmp (l₁.map name) (l₂.map name) = (setCmp name l₁ l₂).1
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | u :: us, v :: vs => by
    simp only [List.map_cons, nameSetCmp, setCmp, nameCmp]
    cases listBoolCmp (name u) (name v) with
    | lt => rfl
    | gt => rfl
    | eq => exact nameSetCmp_map_name name us vs

theorem nameSetCmpCost_map_name {V : Type*} (name : V → Name) :
    ∀ (l₁ l₂ : List V), nameSetCmpCost (l₁.map name) (l₂.map name) = (setCmp name l₁ l₂).2
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | u :: us, v :: vs => by
    simp only [List.map_cons, nameSetCmpCost, setCmp, nameCmp]
    cases listBoolCmp (name u) (name v) with
    | lt => rfl
    | gt => rfl
    | eq => simp [nameSetCmpCost_map_name name us vs]

theorem nameSetCmpCost_le {M : ℕ} :
    ∀ {xs ys : List Name},
      (∀ s ∈ xs, s.length ≤ M) →
      (∀ t ∈ ys, t.length ≤ M) →
      nameSetCmpCost xs ys ≤ (xs.length + 1) * (2 * M + 1)
  | [], [], _, _ => by simp [nameSetCmpCost]
  | [], _ :: _, _, _ => by simp [nameSetCmpCost]
  | _ :: _, [], _, _ => by simp [nameSetCmpCost]; nlinarith
  | s :: ss, t :: tt, h₁, h₂ => by
    simp only [nameSetCmpCost]
    have hs : s.length ≤ M := h₁ s (by simp)
    have ht : t.length ≤ M := h₂ t (by simp)
    have hc : cmpBitsCost s.length t.length ≤ 2 * M + 1 := by
      unfold cmpBitsCost; omega
    cases listBoolCmp s t with
    | lt => simp only [List.length_cons]; nlinarith
    | gt => simp only [List.length_cons]; nlinarith
    | eq =>
      have ih := nameSetCmpCost_le (M := M) (xs := ss) (ys := tt)
        (fun x hx => h₁ x (by simp [hx]))
        (fun x hx => h₂ x (by simp [hx]))
      simp only [List.length_cons]
      nlinarith

/-- Pure linear membership check on a list of binary names. -/
@[expose] def memNameList (s : Name) : List Name → Bool
  | [] => false
  | t :: ts =>
    match listBoolCmp s t with
    | .eq => true
    | _ => memNameList s ts

/-- Bit cost of `memNameList`. -/
@[expose] def memNameListCost (s : Name) : List Name → ℕ
  | [] => 1
  | t :: ts =>
    let c := cmpBitsCost s.length t.length
    match listBoolCmp s t with
    | .eq => c
    | _ => c + memNameListCost s ts

theorem memNameList_iff (s : Name) : ∀ xs : List Name, memNameList s xs = true ↔ s ∈ xs
  | [] => by simp [memNameList]
  | t :: ts => by
    simp only [memNameList]
    cases h : listBoolCmp s t with
    | eq =>
      have hst : s = t := listBoolCmp_eq_iff.mp h
      subst hst; simp
    | lt =>
      have hne : s ≠ t := fun heq => by subst heq; exact listBoolCmp_lt_irrefl s h
      simp [memNameList_iff s ts, hne]
    | gt =>
      have hne : s ≠ t := fun heq => by
        subst heq; exact listBoolCmp_lt_irrefl s (listBoolCmp_gt_iff.mp h)
      simp [memNameList_iff s ts, hne]

theorem memNameList_map_name {V : Type*} (name : V → Name) (u : V) :
    ∀ l : List V, memNameList (name u) (l.map name) = (memSorted name u l).1
  | [] => rfl
  | v :: vs => by
    simp only [List.map_cons, memNameList, memSorted, nameCmp]
    cases listBoolCmp (name u) (name v) with
    | eq => rfl
    | lt => exact memNameList_map_name name u vs
    | gt => exact memNameList_map_name name u vs

theorem memNameListCost_map_name {V : Type*} (name : V → Name) (u : V) :
    ∀ l : List V, memNameListCost (name u) (l.map name) = (memSorted name u l).2
  | [] => rfl
  | v :: vs => by
    simp only [List.map_cons, memNameListCost, memSorted, nameCmp]
    cases listBoolCmp (name u) (name v) with
    | eq => rfl
    | lt => simp [memNameListCost_map_name name u vs]
    | gt => simp [memNameListCost_map_name name u vs]

theorem memNameListCost_le {M : ℕ} {s : Name} (hs : s.length ≤ M) :
    ∀ {xs : List Name}, (∀ t ∈ xs, t.length ≤ M) →
      memNameListCost s xs ≤ (xs.length + 1) * (2 * M + 1)
  | [], _ => by simp [memNameListCost]
  | t :: ts, hxs => by
    simp only [memNameListCost]
    have ht : t.length ≤ M := hxs t (by simp)
    have hc : cmpBitsCost s.length t.length ≤ 2 * M + 1 := by
      unfold cmpBitsCost; omega
    have ih := memNameListCost_le (xs := ts) hs (fun x hx => hxs x (by simp [hx]))
    cases listBoolCmp s t <;> simp only [List.length_cons] <;> nlinarith

/-- Pure deduplicated insertion of a binary name into a strictly sorted name list. -/
@[expose] def insertNameDedup (s : Name) : List Name → List Name
  | [] => [s]
  | t :: ts =>
    match listBoolCmp s t with
    | .lt => s :: t :: ts
    | .eq => t :: ts
    | .gt => t :: insertNameDedup s ts

/-- Bit cost of `insertNameDedup`. -/
@[expose] def insertNameDedupCost (s : Name) : List Name → ℕ
  | [] => copyCost s.length
  | t :: ts =>
    let c := cmpBitsCost s.length t.length
    match listBoolCmp s t with
    | .lt => c + copyCost s.length
    | .eq => c
    | .gt => c + copyCost t.length + insertNameDedupCost s ts

theorem insertNameDedup_mem (s : Name) :
    ∀ (xs : List Name) (x : Name), x ∈ insertNameDedup s xs ↔ x = s ∨ x ∈ xs
  | [], x => by simp [insertNameDedup]
  | t :: ts, x => by
    simp only [insertNameDedup]
    cases h : listBoolCmp s t with
    | lt => simp
    | eq =>
      have hst : s = t := listBoolCmp_eq_iff.mp h
      subst hst; simp
    | gt =>
      simp only [List.mem_cons, insertNameDedup_mem s ts x]
      tauto

theorem insertNameDedup_pairwise (s : Name) :
    ∀ {xs : List Name}, xs.Pairwise nameStrLt → (insertNameDedup s xs).Pairwise nameStrLt
  | [], _ => by simp [insertNameDedup]
  | t :: ts, hxs => by
    rw [List.pairwise_cons] at hxs
    simp only [insertNameDedup]
    cases h : listBoolCmp s t with
    | lt =>
      rw [List.pairwise_cons, List.pairwise_cons]
      refine ⟨fun x hx => ?_, hxs.1, hxs.2⟩
      rcases List.mem_cons.mp hx with rfl | hts
      · exact h
      · exact nameStrLt_trans h (hxs.1 x hts)
    | eq =>
      rw [List.pairwise_cons]; exact hxs
    | gt =>
      rw [List.pairwise_cons]
      refine ⟨fun x hx => ?_, insertNameDedup_pairwise s hxs.2⟩
      rcases (insertNameDedup_mem s ts x).mp hx with rfl | hts
      · exact listBoolCmp_gt_iff.mp h
      · exact hxs.1 x hts

theorem insertNameDedup_length_le (s : Name) :
    ∀ xs : List Name, (insertNameDedup s xs).length ≤ xs.length + 1
  | [] => by simp [insertNameDedup]
  | t :: ts => by
    simp only [insertNameDedup]
    cases listBoolCmp s t with
    | lt => simp
    | eq => simp
    | gt =>
      have ih := insertNameDedup_length_le s ts
      simp only [List.length_cons]
      omega

theorem insertNameDedup_nameListBits_le (s : Name) :
    ∀ xs : List Name, nameListBits (insertNameDedup s xs) ≤ nameListBits xs + (s.length + 1)
  | [] => by simp [insertNameDedup, nameListBits]
  | t :: ts => by
    simp only [insertNameDedup]
    cases listBoolCmp s t with
    | lt => simp [nameListBits]; omega
    | eq => simp [nameListBits]
    | gt =>
      have ih := insertNameDedup_nameListBits_le s ts
      simp only [nameListBits]
      omega

theorem insertNameDedup_map_name {V : Type*} (name : V → Name) (u : V) :
    ∀ l : List V, insertNameDedup (name u) (l.map name) = (insertVertDedup name u l).1.map name
  | [] => rfl
  | v :: vs => by
    simp only [List.map_cons, insertNameDedup, insertVertDedup, nameCmp]
    cases listBoolCmp (name u) (name v) with
    | lt => rfl
    | eq => rfl
    | gt => simp [insertNameDedup_map_name name u vs]

theorem insertNameDedupCost_map_name {V : Type*} (name : V → Name) (u : V) :
    ∀ l : List V, insertNameDedupCost (name u) (l.map name) = (insertVertDedup name u l).2
  | [] => rfl
  | v :: vs => by
    simp only [List.map_cons, insertNameDedupCost, insertVertDedup, nameCmp]
    cases listBoolCmp (name u) (name v) with
    | lt => rfl
    | eq => rfl
    | gt => simp [insertNameDedupCost_map_name name u vs]

theorem insertNameDedupCost_le {M : ℕ} {s : Name} (hs : s.length ≤ M) :
    ∀ {xs : List Name}, (∀ t ∈ xs, t.length ≤ M) →
      insertNameDedupCost s xs ≤ (xs.length + 1) * (3 * M + 2)
  | [], _ => by simp [insertNameDedupCost, copyCost]; omega
  | t :: ts, hxs => by
    simp only [insertNameDedupCost]
    have ht : t.length ≤ M := hxs t (by simp)
    have hc : cmpBitsCost s.length t.length ≤ 2 * M + 1 := by
      unfold cmpBitsCost; omega
    have hcs : copyCost s.length ≤ M + 1 := by unfold copyCost; omega
    have hct : copyCost t.length ≤ M + 1 := by unfold copyCost; omega
    cases listBoolCmp s t with
    | lt => simp only [List.length_cons]; nlinarith
    | eq => simp only [List.length_cons]; nlinarith
    | gt =>
      have ih := insertNameDedupCost_le (xs := ts) hs (fun x hx => hxs x (by simp [hx]))
      simp only [List.length_cons]
      nlinarith

/-! ## Section 6: Pure name-based boundary enumeration and cost accounting -/

/-- Add all neighbor names in `nbrs` not in `l` into the sorted accumulator `acc`
    (pure value procedure, no `V` or cost counter). -/
@[expose] def addNeighborNames (l : List Name) : List Name → List Name → List Name
  | [], acc => acc
  | s :: ss, acc =>
    if memNameList s l then
      addNeighborNames l ss acc
    else
      addNeighborNames l ss (insertNameDedup s acc)

/-- Bit cost of `addNeighborNames` following its exact recursion. -/
@[expose] def addNeighborNamesCost (l : List Name) : List Name → List Name → ℕ
  | [], _ => 1
  | s :: ss, acc =>
    let c₁ := memNameListCost s l
    if memNameList s l then
      c₁ + addNeighborNamesCost l ss acc
    else
      let acc₁ := insertNameDedup s acc
      let c₂ := insertNameDedupCost s acc
      c₁ + c₂ + addNeighborNamesCost l ss acc₁

/-- Pure boundary enumeration on binary names by scanning `vs ⊆ l`. -/
@[expose] def boundaryNamesAux (enumNeighbors : Name → List Name) (l : List Name) :
    List Name → List Name → List Name
  | [], acc => acc
  | s :: ss, acc =>
    let acc₁ := addNeighborNames l (enumNeighbors s) acc
    boundaryNamesAux enumNeighbors l ss acc₁

/-- Bit cost of `boundaryNamesAux`, explicitly charging both `oracle.enumCost s`
    and `neighborHoldCost` (holding/scanning the returned neighbor list) plus
    `addNeighborNamesCost`. -/
@[expose] def boundaryNamesAuxCost (oracle : PricedNameOracle) (l : List Name) :
    List Name → List Name → ℕ
  | [], _ => 1
  | s :: ss, acc =>
    let nbrs := oracle.enumNeighbors s
    let cEnum := oracle.enumCost s
    let cHold := nameListBits nbrs
    let cAdd := addNeighborNamesCost l nbrs acc
    let acc₁ := addNeighborNames l nbrs acc
    cEnum + cHold + cAdd + boundaryNamesAuxCost oracle l ss acc₁

/-- Sorted deduplicated boundary names of `l` (pure value procedure). -/
@[expose] def boundaryNames (enumNeighbors : Name → List Name) (l : List Name) : List Name :=
  boundaryNamesAux enumNeighbors l l []

/-- Bit cost of `boundaryNames` (includes enumeration, returned-name holding, and dedup). -/
@[expose] def boundaryNamesCost (oracle : PricedNameOracle) (l : List Name) : ℕ :=
  boundaryNamesAuxCost oracle l l []

theorem addNeighborNames_mem (l : List Name) :
    ∀ (nbrs acc : List Name) (x : Name),
      x ∈ addNeighborNames l nbrs acc ↔ x ∈ acc ∨ (x ∈ nbrs ∧ x ∉ l)
  | [], acc, x => by simp [addNeighborNames]
  | s :: ss, acc, x => by
    simp only [addNeighborNames]
    cases h : memNameList s l with
    | true =>
      have hs : s ∈ l := (memNameList_iff s l).mp h
      simp only [ite_true, addNeighborNames_mem l ss acc x, List.mem_cons]
      constructor
      · rintro (hx | ⟨hx, hxl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨Or.inr hx, hxl⟩
      · rintro (hx | ⟨rfl | hx, hxl⟩)
        · exact Or.inl hx
        · exact absurd hs hxl
        · exact Or.inr ⟨hx, hxl⟩
    | false =>
      have hs : s ∉ l := fun hmem => by
        have := (memNameList_iff s l).mpr hmem
        rw [h] at this; exact Bool.false_ne_true this
      simp only [Bool.false_eq_true, ite_false, addNeighborNames_mem l ss _ x,
        insertNameDedup_mem s acc x, List.mem_cons]
      constructor
      · rintro ((rfl | hx) | ⟨hx, hxl⟩)
        · exact Or.inr ⟨Or.inl rfl, hs⟩
        · exact Or.inl hx
        · exact Or.inr ⟨Or.inr hx, hxl⟩
      · rintro (hx | ⟨rfl | hx, hxl⟩)
        · exact Or.inl (Or.inr hx)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨hx, hxl⟩

theorem addNeighborNames_pairwise (l : List Name) :
    ∀ (nbrs : List Name) {acc : List Name}, acc.Pairwise nameStrLt →
      (addNeighborNames l nbrs acc).Pairwise nameStrLt
  | [], _, hacc => hacc
  | s :: ss, acc, hacc => by
    simp only [addNeighborNames]
    split
    · exact addNeighborNames_pairwise l ss hacc
    · exact addNeighborNames_pairwise l ss (insertNameDedup_pairwise s hacc)

theorem addNeighborNames_length_le (l : List Name) :
    ∀ (nbrs acc : List Name),
      (addNeighborNames l nbrs acc).length ≤ acc.length + nbrs.length
  | [], acc => by simp [addNeighborNames]
  | s :: ss, acc => by
    simp only [addNeighborNames]
    split
    · have ih := addNeighborNames_length_le l ss acc
      simp only [List.length_cons]; omega
    · have h1 := insertNameDedup_length_le s acc
      have ih := addNeighborNames_length_le l ss (insertNameDedup s acc)
      simp only [List.length_cons]; omega

theorem addNeighborNames_map_name {V : Type*} (name : V → Name) (l : List V) :
    ∀ (nbrs acc : List V),
      addNeighborNames (l.map name) (nbrs.map name) (acc.map name) =
        (addNeighborsBoundary name l nbrs acc).1.map name
  | [], acc => rfl
  | u :: us, acc => by
    simp only [List.map_cons, addNeighborNames, addNeighborsBoundary, memNameList_map_name]
    split
    · exact addNeighborNames_map_name name l us acc
    · rw [insertNameDedup_map_name]
      exact addNeighborNames_map_name name l us (insertVertDedup name u acc).1

theorem boundaryNamesAux_map_name {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) (l : List V) :
    ∀ (vs acc : List V),
      boundaryNamesAux O.enumNeighbors (l.map O.name) (vs.map O.name) (acc.map O.name) =
        (boundaryListAux O.neighbors O.name (fun v => O.enumCost (O.name v)) l vs acc).1.map O.name
  | [], acc => rfl
  | v :: vs, acc => by
    simp only [List.map_cons, boundaryNamesAux, boundaryListAux, O.enumNeighbors_eq]
    rw [addNeighborNames_map_name]
    exact boundaryNamesAux_map_name O l vs
      (addNeighborsBoundary O.name l (O.neighbors v) acc).1

/-- Exact correspondence between pure name-based `boundaryNames` and `GeneralAlgorithm.boundaryList`. -/
theorem boundaryNames_map_name {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) (l : List V) :
    boundaryNames O.enumNeighbors (l.map O.name) =
      (boundaryList O.neighbors O.name (fun v => O.enumCost (O.name v)) l).1.map O.name :=
  boundaryNamesAux_map_name O l l []

theorem boundaryNames_toFinset {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) (l : List V) :
    (boundaryNames O.enumNeighbors (l.map O.name)).toFinset =
      (boundary O.adj l.toFinset).image O.name := by
  have h : (boundaryList O.neighbors O.name (fun v => O.enumCost (O.name v)) l).1.toFinset =
      boundary O.adj l.toFinset :=
    boundaryList_toFinset O.toLocalGraphOracle l
  rw [boundaryNames_map_name, ← h]
  ext x
  simp [List.mem_toFinset, Finset.mem_image]

theorem boundaryNames_pairwise {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) (l : List V) :
    (boundaryNames O.enumNeighbors (l.map O.name)).Pairwise nameStrLt := by
  rw [boundaryNames_map_name, pairwise_map_name_iff]
  exact boundaryList_pairwise O.toLocalGraphOracle l

theorem boundaryNames_length_le {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) (l : List V) :
    (boundaryNames O.enumNeighbors (l.map O.name)).length ≤ d * l.length := by
  rw [boundaryNames_map_name, List.length_map]
  exact boundaryList_length_le O.toLocalGraphOracle l

theorem addNeighborNamesCost_le {M : ℕ} {l : List Name}
    (hl : ∀ t ∈ l, t.length ≤ M) :
    ∀ (nbrs acc : List Name),
      (∀ s ∈ nbrs, s.length ≤ M) →
      (∀ t ∈ acc, t.length ≤ M) →
      addNeighborNamesCost l nbrs acc ≤
        1 + nbrs.length * ((l.length + 1) * (2 * M + 1) +
          (acc.length + nbrs.length + 1) * (3 * M + 2))
  | [], _, _, _ => by simp [addNeighborNamesCost]
  | s :: ss, acc, hnbrs, hacc => by
    simp only [addNeighborNamesCost]
    have hs : s.length ≤ M := hnbrs s (by simp)
    have hss : ∀ x ∈ ss, x.length ≤ M := fun x hx => hnbrs x (by simp [hx])
    have hc1 := memNameListCost_le hs hl
    split
    · have ih := addNeighborNamesCost_le hl ss acc hss hacc
      have hmono : ss.length * ((l.length + 1) * (2 * M + 1) +
          (acc.length + ss.length + 1) * (3 * M + 2)) ≤
          ss.length * ((l.length + 1) * (2 * M + 1) +
          (acc.length + (ss.length + 1) + 1) * (3 * M + 2)) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
      simp only [List.length_cons]
      nlinarith
    · have hc2 := insertNameDedupCost_le hs hacc
      have hacc1 : ∀ x ∈ insertNameDedup s acc, x.length ≤ M := by
        intro x hx
        rcases (insertNameDedup_mem s acc x).mp hx with rfl | hmem
        · exact hs
        · exact hacc x hmem
      have hlen1 := insertNameDedup_length_le s acc
      have ih := addNeighborNamesCost_le hl ss (insertNameDedup s acc) hss hacc1
      have hmono : (insertNameDedup s acc).length + ss.length + 1 ≤
          acc.length + (ss.length + 1) + 1 := by omega
      have hih' : addNeighborNamesCost l ss (insertNameDedup s acc) ≤
          1 + ss.length * ((l.length + 1) * (2 * M + 1) +
          (acc.length + (ss.length + 1) + 1) * (3 * M + 2)) :=
        ih.trans (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hmono) _)) 1)
      have hc2' : insertNameDedupCost s acc ≤
          (acc.length + (ss.length + 1) + 1) * (3 * M + 2) :=
        hc2.trans (Nat.mul_le_mul_right _ (by omega))
      simp only [List.length_cons]
      nlinarith

theorem boundaryNamesAuxCost_le (oracle : PricedNameOracle) {d M : ℕ}
    {l : List Name} (hl : ∀ t ∈ l, t.length ≤ M) :
    ∀ (vs acc : List Name),
      (∀ s ∈ vs,
        (oracle.enumNeighbors s).length ≤ d ∧
        oracle.enumCost s ≤ M ∧
        nameListBits (oracle.enumNeighbors s) ≤ M ∧
        ∀ u ∈ oracle.enumNeighbors s, u.length ≤ M) →
      (∀ t ∈ acc, t.length ≤ M) →
      boundaryNamesAuxCost oracle l vs acc ≤
        1 + vs.length * (2 * M + 1 + d * ((l.length + 1) * (2 * M + 1) +
          (acc.length + d * vs.length + 1) * (3 * M + 2)))
  | [], _, _, _ => by simp [boundaryNamesAuxCost]
  | s :: ss, acc, hvs, hacc => by
    simp only [boundaryNamesAuxCost]
    obtain ⟨hdeg, hcost, hhold, hnbrs⟩ := hvs s (by simp)
    have hvs' : ∀ t ∈ ss,
        (oracle.enumNeighbors t).length ≤ d ∧
        oracle.enumCost t ≤ M ∧
        nameListBits (oracle.enumNeighbors t) ≤ M ∧
        ∀ u ∈ oracle.enumNeighbors t, u.length ≤ M :=
      fun t ht => hvs t (by simp [ht])
    have hcAdd := addNeighborNamesCost_le hl (oracle.enumNeighbors s) acc hnbrs hacc
    have hacc1 : ∀ x ∈ addNeighborNames l (oracle.enumNeighbors s) acc, x.length ≤ M := by
      intro x hx
      rcases (addNeighborNames_mem l (oracle.enumNeighbors s) acc x).mp hx with h | ⟨h, _⟩
      · exact hacc x h
      · exact hnbrs x h
    have hlen1 := addNeighborNames_length_le l (oracle.enumNeighbors s) acc
    have ih := boundaryNamesAuxCost_le oracle (d := d) hl ss
      (addNeighborNames l (oracle.enumNeighbors s) acc) hvs' hacc1
    have hbound1 : acc.length + (oracle.enumNeighbors s).length + 1 ≤
        acc.length + d * (ss.length + 1) + 1 := by nlinarith
    have hcAdd' : addNeighborNamesCost l (oracle.enumNeighbors s) acc ≤
        1 + d * ((l.length + 1) * (2 * M + 1) +
          (acc.length + d * (ss.length + 1) + 1) * (3 * M + 2)) := by
      calc addNeighborNamesCost l (oracle.enumNeighbors s) acc
          ≤ 1 + (oracle.enumNeighbors s).length * ((l.length + 1) * (2 * M + 1) +
              (acc.length + (oracle.enumNeighbors s).length + 1) * (3 * M + 2)) := hcAdd
        _ ≤ 1 + d * ((l.length + 1) * (2 * M + 1) +
              (acc.length + d * (ss.length + 1) + 1) * (3 * M + 2)) :=
            Nat.add_le_add_left
              (Nat.mul_le_mul hdeg (Nat.add_le_add_left (Nat.mul_le_mul_right _ hbound1) _)) 1
    have hbound2 : (addNeighborNames l (oracle.enumNeighbors s) acc).length + d * ss.length + 1 ≤
        acc.length + d * (ss.length + 1) + 1 := by nlinarith
    have ih' : boundaryNamesAuxCost oracle l ss (addNeighborNames l (oracle.enumNeighbors s) acc) ≤
        1 + ss.length * (2 * M + 1 + d * ((l.length + 1) * (2 * M + 1) +
          (acc.length + d * (ss.length + 1) + 1) * (3 * M + 2))) :=
      ih.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hbound2) _)) _)) 1)
    simp only [List.length_cons]
    nlinarith

/-- Explicit polynomial cost bound for `boundaryNamesCost` on any vertex list `l`
    representing a set in `layer O.adj O.root j`, with `M = C * (j + 2) ^ degree`. -/
theorem boundaryNamesCost_layer_le {V : Type*} [DecidableEq V] {d C degree : ℕ}
    (O : NameLocalOracle V d C degree) {j : ℕ} {s : Finset V}
    (hs : s ∈ layer O.adj O.root j) {l : List V} (hl : ∀ v ∈ l, v ∈ s) :
    let M := C * (j + 2) ^ degree
    boundaryNamesCost O.toPricedNameOracle (l.map O.name) ≤
      1 + l.length * (2 * M + 1 + d * ((l.length + 1) * (2 * M + 1) +
        (d * l.length + 1) * (3 * M + 2))) := by
  intro M
  have hpow : C * (j + 1) ^ degree ≤ M :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) degree)
  have hmem_len : ∀ t ∈ l.map O.name, t.length ≤ M := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨v, hv, rfl⟩
    exact (O.layer_vertex_bounds hs (hl v hv)).1.trans hpow
  have hvs : ∀ t ∈ l.map O.name,
      (O.enumNeighbors t).length ≤ d ∧
      O.enumCost t ≤ M ∧
      nameListBits (O.enumNeighbors t) ≤ M ∧
      ∀ u ∈ O.enumNeighbors t, u.length ≤ M := by
    intro t ht
    rcases List.mem_map.mp ht with ⟨v, hv, rfl⟩
    obtain ⟨_, hcost, hhold, hnbrs⟩ := O.layer_vertex_bounds hs (hl v hv)
    refine ⟨O.enumNeighbors_length_le v, hcost.trans hpow, hhold.trans hpow, fun u hu => ?_⟩
    rw [O.enumNeighbors_eq, List.mem_map] at hu
    rcases hu with ⟨w, hw, rfl⟩
    exact hnbrs w hw
  have hbound := boundaryNamesAuxCost_le O.toPricedNameOracle (d := d) hmem_len (l.map O.name) []
    hvs (fun _ h => by simp at h)
  simpa [boundaryNamesCost, List.length_map] using hbound

end RsaMoments.OracleAccess
