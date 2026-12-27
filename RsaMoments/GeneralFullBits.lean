module
public import RsaMoments.GeneralAlgorithm
public import RsaMoments.OracleAccess
import all RsaMoments.GeneralCost
import all RsaMoments.RationalApprox

public section
namespace RsaMoments.GeneralAlgorithm
@[expose] def mergeShared {V : Type*} (name : V → List Bool) :
    List (List V × ℕ) → List (List V × ℕ) → List (List V × ℕ) × ℕ
  | [], ys => (ys, 0)
  | xs, [] => (xs, 0)
  | (k₁, w₁) :: xs, (k₂, w₂) :: ys =>
    let cmp := setCmp name k₁ k₂
    let c₁ := cmp.2
    match cmp.1 with
    | .lt =>
      let (res, c₂) := mergeShared name xs ((k₂, w₂) :: ys)
      ((k₁, w₁) :: res, c₁ + c₂)
    | .gt =>
      let (res, c₂) := mergeShared name ((k₁, w₁) :: xs) ys
      ((k₂, w₂) :: res, c₁ + c₂)
    | .eq =>
      let (res, c₂) := mergeShared name xs ys
      ((k₁, w₁ + w₂) :: res, c₁ + addCost (natBits w₁) (natBits w₂) + c₂)
termination_by xs ys => xs.length + ys.length

variable {V : Type*} (name : V → List Bool)
abbrev Rows (V : Type*) := List (List V × ℕ)

theorem mergeShared_eq (xs ys : Rows V) :
    mergeShared name xs ys = mergeAgg name xs ys := by
  cases xs with
  | nil => simp [mergeShared, mergeAgg]
  | cons x xs =>
    cases ys with
    | nil => simp [mergeShared, mergeAgg]
    | cons y ys =>
      unfold mergeShared mergeAgg
      dsimp only
      cases h : (setCmp name x.1 y.1).1
      · rw [mergeShared_eq xs (y :: ys)]
      · rw [mergeShared_eq xs ys]
      · rw [mergeShared_eq (x :: xs) ys]
termination_by xs.length + ys.length
decreasing_by all_goals simp +arith

/-- H includes delimiters. A length pass, binary halving, take/drop and merge
    each use at most eight row scans per input, including the shared tail.
    The first pair carries the original arithmetic and comparison charges. -/
@[expose] def sortFull (H : ℕ) (xs : Rows V) : (Rows V × ℕ) × ℕ :=
  let n := xs.length
  if _h : n ≤ 1 then ( (xs, 0), H + 4)
  else
    let l := sortFull H (xs.take (n / 2))
    let r := sortFull H (xs.drop (n / 2))
    let m := mergeShared name l.1.1 r.1.1
    ((m.1, l.1.2 + r.1.2 + m.2),
      l.2 + r.2 + n * (32 * (H + natBits n + 4)))
termination_by xs.length
decreasing_by all_goals simp; omega

theorem sortFull_eq (H : ℕ) (xs : Rows V) :
    (sortFull name H xs).1 = mergeSortAgg name xs := by
  unfold sortFull mergeSortAgg
  dsimp only
  split
  · rfl
  · rw [mergeShared_eq, sortFull_eq H (xs.take (xs.length / 2)),
        sortFull_eq H (xs.drop (xs.length / 2))]
termination_by xs.length
decreasing_by all_goals simp; omega

theorem sortFull_extra (H B : ℕ) : ∀ (k : ℕ) (xs : Rows V),
    xs.length ≤ 2 ^ k → natBits xs.length ≤ B →
    (sortFull name H xs).2 ≤ max 1 xs.length * (k+1) * (32 * (H+B+4))
  | k, xs, hk, hb => by
    unfold sortFull
    dsimp only
    split
    · exact le_trans (by omega : H + 4 ≤ 32 * (H+B+4))
        (Nat.le_mul_of_pos_left _ (by positivity))
    · rename_i ht
      cases k with
      | zero => simp at hk; omega
      | succ k =>
        rw [pow_succ] at hk
        set L := xs.take (xs.length / 2)
        set R := xs.drop (xs.length / 2)
        have hl : L.length = xs.length / 2 := by simp [L]; omega
        have hr : R.length = xs.length - xs.length / 2 := by simp [R]
        have l := sortFull_extra H B k L (by omega) ((natBits_mono (by omega)).trans hb)
        have r := sortFull_extra H B k R (by omega) ((natBits_mono (by omega)).trans hb)
        refine (Nat.add_le_add (Nat.add_le_add l r)
          (Nat.mul_le_mul_left xs.length (Nat.mul_le_mul_left 32
            (show H + natBits xs.length + 4 ≤ H+B+4 by omega)))).trans ?_
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul,
          show max 1 L.length + max 1 R.length = xs.length by omega,
          max_eq_right (by omega : 1 ≤ xs.length)]
        exact le_of_eq (by ring)

/-- Sequential lookup with a binary countdown. Each entry has a tag and
    a delimiter before each magnitude bit. The selected word is copied. -/
@[expose] def readMoment : List ℕ → ℕ → ℕ × ℕ
  | [], i => (0, natBits i + 4)
  | a :: _, 0 => (a, 4 * (natBits a + 2))
  | a :: as, i+1 =>
    let r := readMoment as i
    (r.1, 4 * (natBits a + natBits (i+1) + 2) + r.2)

theorem readMoment_eq (as : List ℕ) (i : ℕ) :
    (readMoment as i).1 = as.getD i 0 := by
  induction as generalizing i with
  | nil => simp [readMoment, List.getD]
  | cons a as ih => cases i <;> simp [readMoment, List.getD, ih, List.getElem?_cons_succ]

theorem readMoment_cost (as : List ℕ) (i W : ℕ) (h : ∀ a ∈ as, natBits a ≤ W) :
    (readMoment as i).2 ≤ (as.length+1) * (4 * (W + natBits i + 2)) := by
  induction as generalizing i with
  | nil => simp [readMoment]; omega
  | cons a as ih =>
    have ha := h a (by simp)
    cases i with
    | zero =>
      simp only [readMoment, List.length_cons, Nat.succ_mul]
      omega
    | succ i =>
      have ht := ih i (fun b hb => h b (by simp [hb]))
      have hm := Nat.mul_le_mul_left (as.length+1) (Nat.mul_le_mul_left 4
        (show W + natBits i + 2 ≤ W + natBits (i+1) + 2 by gcongr; exact natBits_mono (Nat.le_succ i)))
      simp only [readMoment, List.length_cons]
      rw [Nat.succ_mul (as.length+1)]
      omega

theorem sortFull_cost (H K M W : ℕ) (xs : Rows V)
    (hx : ∀ p ∈ xs, p.1.length ≤ K ∧ ∀ u ∈ p.1, (name u).length ≤ M)
    (hw : totalWeight xs ≤ W) :
    (sortFull name H xs).1.2 + (sortFull name H xs).2 ≤
    xs.length * natBits xs.length *
      ((K+1)*(2*M+1) + addCost (natBits W) (natBits W)) +
    max 1 xs.length * (natBits xs.length+1) * (32*(H+natBits xs.length+4)) := by
  rw [sortFull_eq]
  exact Nat.add_le_add (mergeSortAgg_cost_le xs hx hw)
    (sortFull_extra name H _ _ xs (le_of_lt (Nat.lt_pow_succ_log_self (by omega) xs.length)) le_rfl)

variable [DecidableEq V] {d C degree : ℕ} (G : LocalGraphOracle V d C degree)

theorem entry_count (e : List V × ℕ) :
    (extendEntry G e).1.length ≤ d * e.1.length := by
  simp only [extendEntry, emitExtensions_length]
  exact boundaryList_length_le G _

/-- Charge the left spine of each append, including copying the rows.
    The right spine is shared. -/
@[expose] def extendFull (H : ℕ) : Rows V → (Rows V × ℕ) × ℕ
  | [] => (([], 0), 1)
  | e :: es =>
    let a := extendEntry G e
    let b := extendFull H es
    ((a.1 ++ b.1.1, a.2 + b.1.2), (a.1.length+1)*(H+4)+b.2)

theorem extendFull_spec (H : ℕ) (xs : Rows V) :
    (extendFull G H xs).1 = extendLayer G xs ∧
    (extendFull G H xs).2 = ((extendLayer G xs).1.length + xs.length)*(H+4)+1 := by
  induction xs with
  | nil => simp [extendFull, extendLayer]
  | cons e es ih =>
    simp only [extendFull, extendLayer, ih.1, ih.2, List.length_append, List.length_cons]
    simp; ring

/-- One sequential read even on the constant branch. Only index i
    is used by evalRateGTerm. -/
@[expose] def termFull (c : QPair) (as : List ℕ) (n i : ℕ) : (QPair × ℕ) × ℕ :=
  let a := readMoment as i
  (evalRateGTerm c (fun _ => a.1) n i, a.2 + 4*(natBits n + natBits i + 2))

theorem termFull_eq (c : QPair) (as : List ℕ) (n i : ℕ) :
    (termFull c as n i).1 = evalRateGTerm c (fun j => as.getD j 0) n i := by
  cases n <;> cases i <;> simp [termFull, evalRateGTerm, readMoment_eq]

open RsaMoments.RationalApprox

/-- A padded binary counter uses B bits. A tick includes the zero test,
    decrement, branch and return. Counters themselves are erased only
    when they are proof instrumentation, never for loop control. -/
@[expose] def ticks (B : ℕ) : ℕ → ℕ
  | 0 => 4*B
  | i+1 => 4*B + ticks B i

theorem ticks_eq (B i : ℕ) : ticks B i = (i+1)*(4*B) := by
  induction i with
  | zero => simp [ticks]
  | succ i ih => rw [ticks, ih]; ring

/-- Exponents n and b in the stopping test. Fixed scans include
    constructing c, the cubic power, initialisation and the final radius
    computation (charged again at every test). -/
@[expose] def testControl (d n b : ℕ) :=
  let B := natBits n + natBits b + natBits d + 4
  2*ticks B n + ticks B b + 128*B

theorem testControl_le (d n b N : ℕ) (h : n ≤ N) :
    testControl d n b ≤ (8*(N+1)+4*(b+1)+128)*((N+1)+(b+1)+(d+1)+4) := by
  simp only [testControl, ticks_eq]
  have hn := (natBits_le_self_add_one n).trans (Nat.add_le_add_right h 1)
  have hb := natBits_le_self_add_one b
  have hd := natBits_le_self_add_one d
  calc
    _ = (8*(n+1)+4*(b+1)+128)*(natBits n+natBits b+natBits d+4) := by ring
    _ ≤ _ := by gcongr

@[expose] def searchFull (d b : ℕ) (hd : 3 ≤ d) (n : ℕ)
    (lo : 2*(d-2) ≤ n) (hi : n ≤ stopN d b hd) : (ℕ × ℕ) × ℕ :=
  let test := checkStop d n b
  let fee := testControl d n b
  if ok : test.1 = true then ((n, test.2), fee)
  else
    have ne : n ≠ stopN d b hd := by
      intro e
      apply ok
      exact (checkStop_iff hd lo).mpr (e.symm ▸ stopN_diam_le hd b)
    let r := searchFull d b hd (n+1) (by omega) (by omega)
    ((r.1.1, test.2+r.1.2), fee+r.2)
termination_by stopN d b hd - n

theorem searchFull_spec (b : ℕ) (hd : 3 ≤ d) (n : ℕ)
    (lo : 2*(d-2) ≤ n) (hi : n ≤ stopN d b hd) :
    (searchFull d b hd n lo hi).1 = findStopNAux d b hd n lo hi ∧
    (searchFull d b hd n lo hi).2 ≤
      (stopN d b hd - n + 1)*((8*(stopN d b hd+1)+4*(b+1)+128)*((stopN d b hd+1)+(b+1)+(d+1)+4)) := by
  unfold searchFull findStopNAux
  dsimp only
  have h := testControl_le d n b _ hi
  rw [Nat.succ_mul (stopN d b hd - n)]
  split
  · exact ⟨rfl, by omega⟩
  · rename_i hn
    have ne : n ≠ stopN d b hd := by
      intro e
      apply hn
      exact (checkStop_iff hd lo).mpr (e.symm ▸ stopN_diam_le hd b)
    obtain ⟨eq, cost⟩ := searchFull_spec b hd (n+1) (by omega) (by omega)
    rw [show stopN d b hd - (n+1) + 1 = stopN d b hd - n by omega] at cost
    rw [eq]
    exact ⟨rfl, by omega⟩
termination_by stopN d b hd - n

/-- Each bit, including the numerator sign, is preceded by a one.
    A zero terminates each component. -/
@[expose] def writePair (q : QPair) : ℕ :=
  2 * intBits q.num + 1 + (2 * natBits q.den + 1)

theorem writeInterval_le (center radius : QPair) :
    writePair center + writePair radius ≤ 4*(center.bits + radius.bits + 1) := by
  unfold writePair QPair.bits
  omega

open RsaMoments RsaMoments.LayerCode RsaMoments.GeneralCost

/-- Prefix every name bit by one, terminate names by zero, tag each
    list cell and end, and use the same binary convention for weights. -/
@[expose] def rowWidth (d C degree N : ℕ) : ℕ :=
  (N+2)*(2*(C*(N+2)^degree)+2) + 2*((N+1)*(d*(N+2)+1)+1)+4

theorem layer_sizes (hd : 3 ≤ d) {j N : ℕ} (hj : j < N)
    {L : Rows V} (hL : LayerInv G j L) :
    (extendLayer G L).1.length ≤ L.length * (d*(j+1)) ∧
    natBits (extendLayer G L).1.length ≤ 2*d+3*d*N+2 ∧
    natBits (totalWeight (extendLayer G L).1) ≤ (N+1)*(d*(N+2)+1)+1 ∧
    ∀ p ∈ (extendLayer G L).1,
      p.1.length * (2*(C*(N+2)^degree)+2) + 2*natBits p.2+4 ≤ rowWidth d C degree N ∧
      ∀ u ∈ p.1, (G.name u).length ≤ C*(N+2)^degree := by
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
  have aux : ∀ E : Rows V, (∀ e ∈ E, e.1.length = j+1) →
      (extendLayer G E).1.length ≤ E.length * (d*(j+1)) := by
    intro E
    induction E with
    | nil => simp [extendLayer]
    | cons e es ih =>
      intro he
      have ha := entry_count G e
      rw [(he e (by simp))] at ha
      simp only [extendLayer, List.length_append, List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm (_ * _)]
      exact Nat.add_le_add ha (ih (fun x hx => he x (by simp [hx])))
  have ht := aux L (fun p hp => (htouch p hp).1)
  have hext_len := ht.trans (Nat.mul_le_mul_left L.length
    (Nat.mul_le_mul_left d (show j+1 ≤ N+1 by omega)))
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
  refine ⟨ht, hext_bits, (natBits_mono hWj1).trans hwBits, ?_⟩
  intro p hp
  have hw := (natBits_mono ((weight_le_totalWeight hp).trans hWj1)).trans hwBits
  exact ⟨Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_right _ (hext_keys p hp).1) (Nat.mul_le_mul_left 2 hw)) 4,
    (hext_keys p hp).2⟩
open RsaMoments.OracleAccess

@[expose] def encodeRows (l : Rows V) : Rows Name :=
  l.map fun p => (p.1.map name, p.2)

@[expose] def namedMerge : Rows Name → Rows Name → Rows Name
  | [], ys => ys
  | xs, [] => xs
  | (x,a)::xs, (y,b)::ys =>
    match nameSetCmp x y with
    | .lt => (x,a)::namedMerge xs ((y,b)::ys)
    | .eq => (x,a+b)::namedMerge xs ys
    | .gt => (y,b)::namedMerge ((x,a)::xs) ys
termination_by xs ys => xs.length + ys.length

omit [DecidableEq V] in
theorem namedMerge_eq (xs ys : Rows V) :
    namedMerge (encodeRows name xs) (encodeRows name ys) =
      encodeRows name (mergeShared name xs ys).1 := by
  cases xs with
  | nil => simp [encodeRows, namedMerge, mergeShared]
  | cons x xs =>
    cases ys with
    | nil => simp [encodeRows, namedMerge, mergeShared]
    | cons y ys =>
      obtain ⟨x,a⟩ := x
      obtain ⟨y,b⟩ := y
      simp only [encodeRows, List.map_cons, namedMerge, mergeShared, nameSetCmp_map_name]
      cases h : (setCmp name x y).1
      · simpa [encodeRows] using namedMerge_eq xs ((y,b)::ys)
      · simpa [encodeRows] using namedMerge_eq xs ys
      · simpa [encodeRows] using namedMerge_eq ((x,a)::xs) ys
termination_by xs.length + ys.length
decreasing_by all_goals simp +arith

@[expose] def namedSort (xs : Rows Name) : Rows Name :=
  let n := xs.length
  if _ : n ≤ 1 then xs else
    namedMerge (namedSort (xs.take (n/2))) (namedSort (xs.drop (n/2)))
termination_by xs.length
decreasing_by all_goals simp; omega

omit [DecidableEq V] in
theorem namedSort_eq (xs : Rows V) :
    namedSort (encodeRows name xs) = encodeRows name (mergeSortAgg name xs).1 := by
  unfold namedSort mergeSortAgg
  simp only [encodeRows, List.length_map, ← List.map_take, ← List.map_drop]
  split
  · rfl
  · change namedMerge (namedSort (encodeRows name (xs.take _)))
      (namedSort (encodeRows name (xs.drop _))) = _
    rw [namedSort_eq (xs.take (xs.length/2)), namedSort_eq (xs.drop (xs.length/2)),
      namedMerge_eq, mergeShared_eq]
    rfl
termination_by xs.length
decreasing_by all_goals simp; omega

variable (O : NameLocalOracle V d C degree)

@[expose] def namedExtend (enum : Name → List Name) : Rows Name → Rows Name
  | [] => []
  | (l,w)::es =>
    (boundaryNames enum l).map (fun u => (insertNameDedup u l,w)) ++ namedExtend enum es

omit [DecidableEq V] in
theorem namedEmit_eq (l : List V) (w : ℕ) (us : List V) :
    (us.map name).map (fun u => (insertNameDedup u (l.map name),w)) =
      encodeRows name (emitExtensions name l w us).1 := by
  induction us <;> simp_all [encodeRows, emitExtensions, insertNameDedup_map_name]

theorem namedExtend_eq (xs : Rows V) :
    namedExtend O.enumNeighbors (encodeRows O.name xs) =
      encodeRows O.name (extendLayer O.toLocalGraphOracle xs).1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change namedExtend _ ((x.1.map O.name,x.2)::encodeRows O.name xs) = _
    rw [namedExtend, boundaryNames_map_name, namedEmit_eq, ih]
    simp only [encodeRows, extendLayer, List.map_append, extendEntry]
    rfl

@[expose] def namedMoments (enum : Name → List Name) : ℕ → Rows Name → List ℕ
  | 0, _ => []
  | 1, xs => [(sumLayerWeights xs).1]
  | n+2, xs => (sumLayerWeights xs).1 ::
      namedMoments enum (n+1) (namedSort (namedExtend enum xs))

omit [DecidableEq V] in
theorem namedSum_eq (xs : Rows V) (a : ℕ) :
    sumLayerWeightsAux (encodeRows name xs) a = sumLayerWeightsAux xs a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    change sumLayerWeightsAux ((x.1.map name,x.2)::encodeRows name xs) a = _
    simp only [sumLayerWeightsAux, ih]

theorem namedMoments_eq : ∀ (n : ℕ) (xs : Rows V),
    namedMoments O.enumNeighbors n (encodeRows O.name xs) =
      (computeMomentsAux O.toLocalGraphOracle n xs).1
  | 0, _ => rfl
  | 1, xs => by simp [namedMoments, computeMomentsAux, sumLayerWeights, namedSum_eq]
  | n+2, xs => by
    simp only [namedMoments, computeMomentsAux, sumLayerWeights, namedSum_eq,
      namedExtend_eq, namedSort_eq, namedMoments_eq (n+1), layerStep]
    rfl

/-- Per entry, scan the source and each emitted row, including the
    boundary list. Insertions share tails. Comparisons, additions and
    enumeration calls are charged by the original trace. -/
@[expose] def layerExtra (H : ℕ) (xs : Rows V) : ℕ :=
  let e := extendFull G H xs
  e.2 + (sortFull G.name H e.1.1).2 + (xs.length+1)*(H+4)

@[expose] def layerFactor (d C degree N : ℕ) :=
  let H := rowWidth d C degree N
  let D := d*(N+1)
  let B := 2*d+3*d*N+2
  (D+1)*(H+4)+1 + (D+1)*(B+1)*(32*(H+B+4)) + (H+4)

theorem layerExtra_le (hd : 3 ≤ d) {j N : ℕ} (hj : j < N)
    {xs : Rows V} (hx : LayerInv G j xs) :
    layerExtra G (rowWidth d C degree N) xs ≤
      (xs.length+1)*layerFactor d C degree N := by
  obtain ⟨ht,hb,_⟩ := layer_sizes G hd hj hx
  let H := rowWidth d C degree N
  let t := (extendLayer G xs).1.length
  let B := 2*d+3*d*N+2
  let D := d*(N+1)
  have h : t ≤ xs.length*D :=
    ht.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  have m : max 1 t ≤ (xs.length+1)*(D+1) := by apply max_le <;> nlinarith
  have a : t + xs.length ≤ (xs.length+1)*(D+1) := by nlinarith
  have s := sortFull_extra G.name H B (natBits t) (extendLayer G xs).1
    (le_of_lt (Nat.lt_pow_succ_log_self (by omega) t)) hb
  unfold layerExtra
  simp only [(extendFull_spec G (rowWidth d C degree N) xs).1, (extendFull_spec G (rowWidth d C degree N) xs).2]
  have z := Nat.mul_le_mul_right (H+4) a
  have y := Nat.mul_le_mul_right (32*(H+B+4)) (Nat.mul_le_mul_right (B+1) m)
  have u := Nat.mul_le_mul_right (32*(H+B+4)) (Nat.mul_le_mul_left (max 1 t)
    (Nat.add_le_add_right hb 1))
  change (t+xs.length)*(H+4)+1 + _ + (xs.length+1)*(H+4) ≤
    (xs.length+1)*((D+1)*(H+4)+1 + (D+1)*(B+1)*(32*(H+B+4)) + (H+4))
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right z 1)
    (s.trans (u.trans y))) le_rfl).trans (by nlinarith)

@[expose] def momentExtra (H : ℕ) : ℕ → Rows V → ℕ
  | 0, _ => 1
  | 1, xs => (xs.length+1)*(H+4)
  | n+2, xs => layerExtra G H xs + momentExtra H (n+1) (layerStep G xs).1

omit [DecidableEq V] in
theorem sum_scans (xs : Rows V) (a : ℕ) :
    xs.length ≤ (sumLayerWeightsAux xs a).2 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    have := ih (a+x.2)
    simp only [sumLayerWeightsAux, List.length_cons, addCost]
    omega

theorem momentExtra_le (hd : 3 ≤ d) (N : ℕ) :
    ∀ (n j : ℕ) (xs : Rows V), j+n ≤ N → LayerInv G j xs →
      momentExtra G (rowWidth d C degree N) n xs ≤
      ((computeMomentsAux G n xs).2+n+1)*layerFactor d C degree N
  | 0, _, _, _, _ => by simp [momentExtra, computeMomentsAux, layerFactor]; omega
  | 1, j, xs, _, _ => by
    simp only [momentExtra, computeMomentsAux, sumLayerWeights]
    exact Nat.mul_le_mul (by have := sum_scans xs 0; omega)
      (by unfold layerFactor; dsimp; omega)
  | n+2, j, xs, hj, hx => by
    have s := sum_scans xs 0
    have a := layerExtra_le G hd (show j < N by omega) hx
    have b := momentExtra_le hd N (n+1) (j+1) _ (by omega) (layerStep_preserves_inv G hx)
    simp only [momentExtra, computeMomentsAux, sumLayerWeights]
    refine (Nat.add_le_add a b).trans ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
open Finset

/-- The six variable powers/factorials in a rate term, plus the integral
    summation and each of its powers. Charge the integral on every rate
    term, including i=0. Width N+2 also covers j+k+1. -/
@[expose] def innerControl (N n i : ℕ) :=
  let B := N+2
  128*B + 3*ticks B i + 2*ticks B (n-i) + ticks B n +
    ∑ k ∈ range N, (ticks B k + 16*B)

theorem innerControl_le {N n i : ℕ} (hn : n < N) (hi : i ≤ n) :
    innerControl N n i ≤ 256*(N+2)^3 := by
  let B := N+2
  have aux (k : ℕ) (hk : k ≤ N) : ticks B k ≤ B*(4*B) := by
    rw [ticks_eq]
    exact Nat.mul_le_mul_right _ (by dsimp [B]; omega)
  have hs : ∑ k ∈ range N, (ticks B k + 16*B) ≤ N*(B*(4*B)+16*B) := by
    simpa using sum_le_card_nsmul (range N) (fun k => ticks B k + 16*B)
      (B*(4*B)+16*B) (fun k hk => Nat.add_le_add_right (aux k (mem_range.mp hk).le) _)
  have h := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (le_refl (128*B)) (Nat.mul_le_mul_left 3 (aux i (by omega))))
    (Nat.mul_le_mul_left 2 (aux (n-i) (by omega)))) (aux n hn.le)) hs
  exact h.trans (by dsimp [B]; nlinarith [Nat.zero_le (N^3)])

 /-- Binary index updates, including factorial, power and integral loops,
    at each outer and inner summand. -/
@[expose] def tableExtra (as : List ℕ) (N : ℕ) : ℕ :=
  ∑ n ∈ range N, ∑ i ∈ range (n+1),
    ((readMoment as i).2 + 4*(natBits n + natBits i + 2) + innerControl N n i)

@[expose] def tableBound (d N : ℕ) :=
  let W := (N+1)*(d*(N+2)+1)+1
  N*(N+1)*((N+1)*(4*(W+(N+1)+2))+4*(N+1+(N+1)+2)+256*(N+2)^3)

theorem tableExtra_le (hd : 3 ≤ d) (N : ℕ) :
    tableExtra (computeMoments G N).1 N ≤ tableBound d N := by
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
  have len := (computeMoments_correct G N).1
  have h : ∀ a ∈ (computeMoments G N).1, natBits a ≤ W := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    simpa [List.getD, hi] using hA_bits i (by omega)
  unfold tableExtra tableBound
  dsimp only
  rw [Nat.mul_assoc]
  have aux : ∀ (m k T : ℕ) (f : ℕ → ℕ), m ≤ k →
      (∀ i ∈ range m, f i ≤ T) → ∑ i ∈ range m, f i ≤ k*T := by
    intro m k T f hm hf
    exact (sum_le_card_nsmul _ _ _ hf).trans (by simp; gcongr)
  apply aux N N _ _ le_rfl
  intro n hn
  have hn' := mem_range.mp hn
  apply aux (n+1) (N+1) _ _ (by omega)
  · intro i hi
    have hi' := mem_range.mp hi
    have u : natBits i ≤ N+1 := (natBits_le_self_add_one i).trans (by omega)
    have v : natBits n ≤ N+1 := (natBits_le_self_add_one n).trans (by omega)
    have t := readMoment_cost _ i W h
    rw [len] at t
    refine Nat.add_le_add (Nat.add_le_add (t.trans ?_) ?_) (innerControl_le hn' (by omega))
    · gcongr
    · omega

theorem sum_output (f : ℕ → QPair × ℕ) (n : ℕ) :
    (qSum f n).1.bits ≤ 2*(qSum f n).2 + 2 := by
  cases n with
  | zero => simp [qSum, qOfNat_bits, natBits]
  | succ n =>
    have h := qAdd_bits (qSum f n).1 (f n).1
    simp only [qSum]
    refine h.trans ?_
    simp only [qAdd, QPair.bits, addCost]
    omega

theorem center_output (d N : ℕ) (A : ℕ → ℕ) :
    (evalCenterQ d N A).1.bits ≤ 2*(evalCenterQ d N A).2+2 := by
  simp only [evalCenterQ]
  exact (sum_output _ _).trans (by omega)

/-- The second enumeration charge covers holding the returned names.
    The remaining two copies of the trace pay for cell tags, branch
    dispatch and the reconstruction of shared list spines. -/
theorem hold_le_boundary (l vs acc : List V) :
    ((vs.map O.name).map (neighborHoldCost O.toNameOracleInterface)).sum ≤
    (boundaryListAux O.neighbors O.name (fun v => O.enumCost (O.name v)) l vs acc).2 := by
  induction vs generalizing acc with
  | nil => simp [boundaryListAux]
  | cons v vs ih =>
    simp only [List.map_cons, List.sum_cons, boundaryListAux]
    exact Nat.add_le_add ((O.enumCost_ge_output v).trans (Nat.le_add_right _ _)) (ih _)

/-- The graph trace is instrumentation for the name procedure. A unit
    includes a constant number of bit operations. Names and immutable
    suffixes are shared until a charged scan or copy. -/
@[expose] def fullCharge (hd : 3 ≤ d) (b : ℕ) : ℕ :=
  let alg := generalAlgorithm O.toLocalGraphOracle hd b
  let N := alg.order
  let search := searchFull d b hd (2*(d-2)) le_rfl (stopN_ge hd b)
  4*alg.totalCost + rootReadCost O.rootName + search.2 +
    momentExtra O.toLocalGraphOracle (rowWidth d (2*C) degree N) N [([O.root],1)] +
    tableExtra (computeMoments O.toLocalGraphOracle N).1 N +
    writePair alg.center + writePair alg.radius

@[expose] def surcharge (d C degree N b : ℕ) :=
  4 + (C+1) + (N+1)*((8*(N+1)+4*(b+1)+128)*((N+1)+(b+1)+(d+1)+4)) +
    (N+1)*layerFactor d (2*C) degree N + tableBound d N +
    4*(2+2+20*(N+2)*(d+N+4)+1)

theorem fullCharge_le (hd : 3 ≤ d) (b : ℕ) :
    fullCharge O hd b ≤ ((generalAlgorithm O.toLocalGraphOracle hd b).totalCost+1)*
      surcharge d C degree (stopN d b hd) b := by
  let N := stopN d b hd
  let g := O.toLocalGraphOracle
  let a := generalAlgorithm g hd b
  let T := a.totalCost
  have ord : a.order = N := findStopN_eq hd
  have mc : (computeMoments g N).2 ≤ T := by
    simp only [T,a,generalAlgorithm,findStopN_eq,N]
    omega
  have ctr : a.center.bits ≤ 2*T+2 := by
    simp only [T,a,generalAlgorithm]
    exact (center_output _ _ _).trans (by omega)
  have rad : a.radius.bits ≤ 20*(N+2)*(d+N+4) := by
    simp only [a,generalAlgorithm,findStopN_eq]
    exact (evalErrorRadiusQ_bits_and_cost d N).1
  have io := writeInterval_le a.center a.radius
  have out : writePair a.center + writePair a.radius ≤
      (T+1)*(4*(2+2+20*(N+2)*(d+N+4)+1)) := by
    refine io.trans ?_
    have w := Nat.le_mul_of_pos_left (20*(N+2)*(d+N+4)) (Nat.succ_pos T)
    nlinarith
  have mm := momentExtra_le g hd N N 0 _ (by omega) (layerInv_zero g)
  have m := mm.trans (Nat.mul_le_mul_right (layerFactor d (2*C) degree N)
    (show (computeMoments g N).2+N+1 ≤ (T+1)*(N+1) by nlinarith))
  have ss := (searchFull_spec b hd (2*(d-2)) le_rfl (stopN_ge hd b)).2
  have s := ss.trans (show _ ≤ (N+1)*((8*(N+1)+4*(b+1)+128)*((N+1)+(b+1)+(d+1)+4)) from
    Nat.mul_le_mul_right _ (by dsimp [N]; omega))
  have lift : ∀ {x y : ℕ}, x ≤ y → x ≤ (T+1)*y :=
    fun h => h.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  unfold fullCharge
  dsimp only
  rw [show (generalAlgorithm O.toLocalGraphOracle hd b).order = N from ord,
    Nat.add_assoc _ (writePair _) (writePair _)]
  unfold surcharge
  rw [Nat.mul_add (T+1), Nat.mul_add (T+1), Nat.mul_add (T+1),
      Nat.mul_add (T+1), Nat.mul_add (T+1)]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (by change 4*T ≤ (T+1)*4; omega) (lift O.rootReadCost_le))
    (lift s)) (by rw [← Nat.mul_assoc]; exact m)) (lift (tableExtra_le g hd N))) out
private def PolyFee (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ (A : ℝ) (k : ℕ), 0 < A ∧ ∀ (n b : ℕ) (x : ℝ), 1 ≤ x →
    (n : ℝ) ≤ x → (b : ℝ) ≤ x → (f n b : ℝ) ≤ A*x^k

private theorem feeConst (c : ℕ) : PolyFee (fun _ _ => c) :=
  ⟨c+1,0,by positivity,fun _ _ _ _ _ _ => by simp⟩

private theorem feeN : PolyFee (fun n _ => n) :=
  ⟨1,1,by norm_num,fun _ _ _ _ h _ => by simpa⟩

private theorem feeB : PolyFee (fun _ b => b) :=
  ⟨1,1,by norm_num,fun _ _ _ _ _ h => by simpa⟩

private theorem feeAdd {f g : ℕ → ℕ → ℕ} (a : PolyFee f) (b : PolyFee g) :
    PolyFee (fun n i => f n i + g n i) := by
  obtain ⟨A,k,ha,hf⟩ := a
  obtain ⟨B,j,hb,hg⟩ := b
  refine ⟨A+B,k+j,by positivity,?_⟩
  intro n i x hx hn hi
  rw [Nat.cast_add, add_mul]
  exact add_le_add ((hf n i x hx hn hi).trans (by gcongr; omega))
    ((hg n i x hx hn hi).trans (by gcongr; omega))

private theorem feeMul {f g : ℕ → ℕ → ℕ} (a : PolyFee f) (b : PolyFee g) :
    PolyFee (fun n i => f n i * g n i) := by
  obtain ⟨A,k,ha,hf⟩ := a
  obtain ⟨B,j,hb,hg⟩ := b
  refine ⟨A*B,k+j,by positivity,?_⟩
  intro n i x hx hn hi
  have hx0 : 0 < x := by linarith
  rw [Nat.cast_mul, pow_add, mul_mul_mul_comm A B]
  exact mul_le_mul (hf n i x hx hn hi) (hg n i x hx hn hi) (by positivity) (by positivity)

private theorem feePow {f : ℕ → ℕ → ℕ} {j : ℕ} (a : PolyFee f) :
    PolyFee (fun n i => f n i ^ j) := by
  obtain ⟨A,k,ha,hf⟩ := a
  refine ⟨A^j,k*j,by positivity,?_⟩
  intro n i x hx hn hi
  rw [Nat.cast_pow, pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hf n i x hx hn hi) _

private theorem surcharge_poly (d C degree : ℕ) : PolyFee (surcharge d C degree) := by
  unfold surcharge layerFactor rowWidth tableBound
  dsimp only
  with_reducible repeat' first | exact feeN | exact feeB | apply feeConst | apply feeAdd | apply feeMul | apply feePow

open RsaMoments.Law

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

theorem moment_growth (hd : 3 ≤ d) (N : ℕ) :
    let T := (computeMoments G N).2
    let X := momentExtra G (rowWidth d C degree N) N [([G.root],1)]
    ((4*T+X : ℕ) : ℝ) ≤ growth d ^ N *
      ((N * ((2 : ℝ)^d) * layerOverhead d C degree N + N + 1) *
        (4 + (layerFactor d C degree N : ℝ))) := by
  intro T X
  have hα_gt1 := one_lt_growth hd
  have hα_pos : 0 < growth d := by linarith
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
  have hm : X ≤ (T+N+1)*layerFactor d C degree N :=
    momentExtra_le G hd N N 0 _ (by omega) (layerInv_zero G)
  have hu : 4*T+X ≤ (T+N+1)*(4+layerFactor d C degree N) := by nlinarith
  refine (Nat.cast_le.mpr hu).trans ?_
  push_cast
  rw [← mul_assoc (growth d ^ N)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have ht := hcast.trans (mul_le_mul_of_nonneg_right hsum_card (by positivity))
  have hg := one_le_pow₀ (n := N) hα_gt1.le
  dsimp [T]
  nlinarith [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) N)]

theorem surcharge_log (d C degree : ℕ) (hd : 3 ≤ d) :
    ∃ (A : ℝ) (k : ℕ), 0 < A ∧ ∀ b : ℕ, 1 ≤ b →
      let eps : ℝ := (2 : ℝ)^(-(b : ℤ))
      (surcharge d C degree (stopN d b hd) b : ℝ) ≤ A*(Real.log (1/eps)+1)^k := by
  obtain ⟨C₀, hstop_asymp⟩ := RationalApprox.stopN_le_asymp hd
  have hR_gt1 : (1 : ℝ) < 1 / q d := one_lt_inv_q hd
  have hlogR_pos : (0 : ℝ) < Real.log (1 / q d) := Real.log_pos hR_gt1
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let K_L : ℝ := 3 / Real.log (1 / q d) + 1 / Real.log 2 + |C₀| + 4
  have hK_L_pos : 0 < K_L := by
    have h1 : 0 < 3 / Real.log (1 / q d) := div_pos (by norm_num) hlogR_pos
    have h2 : 0 < 1 / Real.log 2 := div_pos one_pos hlog2_pos
    have h3 : 0 ≤ |C₀| := abs_nonneg C₀
    dsimp [K_L]; linarith
  obtain ⟨A,k,ha,h⟩ := surcharge_poly d C degree
  refine ⟨A*K_L^k,k,by positivity,?_⟩
  intro b hb
  dsimp only
  let eps : ℝ := (2 : ℝ) ^ (-(b : ℤ))
  let L : ℝ := Real.log (1 / eps)
  let N : ℕ := stopN d b hd
  let S : ℝ := ((N : ℝ) + 1) + ((b : ℝ) + 1)
  have h1_div_eps : 1 / eps = (2 : ℝ) ^ b := by
    dsimp [eps]; rw [zpow_neg, zpow_natCast, one_div, inv_inv]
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
  rw [mul_assoc, ← mul_pow]
  exact h N b _ (by dsimp [S] at hNb_le; linarith [Nat.cast_nonneg (α := ℝ) N])
    (by dsimp [S] at hNb_le; linarith [Nat.cast_nonneg (α := ℝ) b])
    (by dsimp [S] at hNb_le; linarith [Nat.cast_nonneg (α := ℝ) N])

/-- Executable value path with a root name and enumeration primitive.
    All additional counters are proof instrumentation. -/
@[expose] def namedInterval (root : Name) (enum : Name → List Name) (hd : 3 ≤ d) (b : ℕ) :
    ℕ × QPair × QPair :=
  let N := (searchFull d b hd (2*(d-2)) le_rfl (stopN_ge hd b)).1.1
  let as := namedMoments enum N [([root],1)]
  (N, (evalCenterQ d N (fun i => (readMoment as i).1)).1, (evalErrorRadiusQ d N).1)

theorem namedInterval_eq (hd : 3 ≤ d) (b : ℕ) :
    namedInterval O.rootName O.enumNeighbors hd b =
      let a := generalAlgorithm O.toLocalGraphOracle hd b
      (a.order,a.center,a.radius) := by
  have h (n : ℕ) : namedMoments O.enumNeighbors n [([O.rootName],1)] =
      (computeMoments O.toLocalGraphOracle n).1 := by
    rw [O.rootName_eq]
    exact namedMoments_eq O n [([O.root],1)]
  simp only [namedInterval, (searchFull_spec b hd _ le_rfl (stopN_ge hd b)).1,
    h, readMoment_eq, generalAlgorithm, findStopN]

@[expose] def fullAlgorithm (hd : 3 ≤ d) (b : ℕ) : GeneralResult :=
  let r := namedInterval O.rootName O.enumNeighbors hd b
  ⟨r.1, r.2.1, r.2.2, fullCharge O hd b⟩

theorem theorem5_full_bits {d C degree : ℕ} (hd : 3 ≤ d) :
    ∃ (K : ℝ) (k : ℕ), 0 < K ∧
      ∀ (V : Type*) [DecidableEq V] (O : NameLocalOracle V d C degree),
        ∃ L : ℝ,
          Filter.Tendsto (fun n => (rootProb O.adj O.root (region O.adj O.root n) : ℝ))
            Filter.atTop (nhds L) ∧
          ∀ b : ℕ, 1 ≤ b →
            let res := fullAlgorithm O hd b
            let eps := (2 : ℝ)^(-(b : ℤ))
            res.center.Valid ∧ res.radius.Valid ∧
            0 ≤ (res.radius.toRat : ℝ) ∧
            |L - (res.center.toRat : ℝ)| ≤ (res.radius.toRat : ℝ) ∧
            2 * (res.radius.toRat : ℝ) ≤ eps ∧
            (res.totalCost : ℝ) ≤
              (1 / eps) ^ (Real.log (growth d) / Real.log (1 / q d)) *
                K * (Real.log (1/eps)+1)^k := by
  obtain ⟨K,k,hK,h⟩ := theorem5_general_graph (C := 2*C) (degree := degree) hd
  obtain ⟨A,j,hA,ha⟩ := surcharge_log d C degree hd
  refine ⟨(K+1)*A,k+j,by positivity,?_⟩
  intro V inst O
  obtain ⟨L,hl,hr⟩ := h V O.toLocalGraphOracle
  refine ⟨L,hl,?_⟩
  intro b hb
  obtain ⟨acc,width,cost⟩ := hr b hb
  simp only [fullAlgorithm,namedInterval_eq]
  have hv := generalAlgorithm_valid_and_values O.toLocalGraphOracle hd b
  refine ⟨hv.2.1,hv.2.2.2.1,(abs_nonneg _).trans acc,acc,width,?_⟩
  let eps := (2 : ℝ)^(-(b : ℤ))
  let x := Real.log (1/eps)+1
  let p := Real.log (growth d) / Real.log (1 / q d)
  let E := (1/eps)^p
  have he : 1 ≤ 1/eps := by
    simp only [eps,zpow_neg,zpow_natCast,one_div,inv_inv]
    exact one_le_pow₀ (by norm_num)
  have hx : 1 ≤ x := le_add_of_nonneg_left (Real.log_nonneg he)
  have hp : 0 ≤ p := div_nonneg (Real.log_nonneg (one_lt_growth hd).le)
    (Real.log_nonneg (one_lt_inv_q hd).le)
  have hE : 1 ≤ E := Real.one_le_rpow he hp
  have hex : 1 ≤ E*x^k := one_le_mul_of_one_le_of_one_le hE (one_le_pow₀ hx)
  let T := (generalAlgorithm O.toLocalGraphOracle hd b).totalCost
  have ht : (T : ℝ)+1 ≤ E*(K+1)*x^k := by
    rw [mul_add, mul_one, add_mul]
    exact add_le_add cost hex
  have hc := Nat.cast_le (α := ℝ) |>.mpr (fullCharge_le O hd b)
  push_cast at hc
  refine hc.trans ?_
  calc
    _ ≤ E*(K+1)*x^k * (A*x^j) :=
      mul_le_mul ht (ha b hb) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) T])
    _ = E*((K+1)*A)*x^(k+j) := by rw [pow_add]; ring
end RsaMoments.GeneralAlgorithm
