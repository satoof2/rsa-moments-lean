module
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.List.Lemmas
public import RsaMoments.Greedy
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Data.List.InsertIdx

public section
namespace RsaMoments
variable {V : Type*} [DecidableEq V] (N : V → Finset V)

/-- Blocked vertices, test set, order. Return the first hit index and full stopped trace. -/
def scan (B S : Finset V) : List V → ℕ × List V
  | [] => (0, [])
  | a :: l =>
    if a ∈ B then ((scan B S l).1 + 1, (scan B S l).2)
    else if a ∈ S then (0, a :: (scan B (S ∪ N a) l).2)
    else ((scan (B ∪ N a) S l).1 + 1, (scan (B ∪ N a) S l).2)

def deletions (S : Finset V) (l : List V) := (scan N ∅ S l).2


theorem scan_stop (l : List V) (B S : Finset V) :
    (scan N B S l).2 = [] ↔ Disjoint S (greedy N (l.filter fun x => x ∉ B)) := by
  induction l generalizing B with
  | nil =>
    have e : greedy N [] = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun _ h => List.not_mem_nil (greedy_mem N h)
    simp [scan, e]
  | cons a l ih =>
    by_cases hb : a ∈ B
    · simpa [scan, hb] using ih B
    have e : ((l.filter fun x => x ∉ B).filter fun x => x ∉ N a) =
        l.filter fun x => x ∉ B ∪ N a := by
      simp [List.filter_filter, Bool.and_comm]
    rw [List.filter_cons_of_pos (by simpa using hb), greedy_cons, e,
      Finset.disjoint_insert_right, ← ih]
    by_cases ha : a ∈ S <;> simp [scan, hb, ha]

theorem scan_bound (l : List V) (B S : Finset V) : (scan N B S l).1 ≤ l.length := by
  induction l generalizing B with
  | nil => simp [scan]
  | cons a l ih =>
    rw [scan]
    split_ifs <;> simp [ih]

private theorem absent (x : V) (l : List V) (B S : Finset V)
    (h : x ∈ B ∨ x ∉ l) : (scan N B S l).2.head? ≠ some x := by
  induction l generalizing B with
  | nil => simp [scan]
  | cons a l ih =>
    rw [scan]
    split_ifs with b s
    · exact ih B (h.imp_right fun u m => u (List.mem_cons_of_mem _ m))
    · simp only [List.head?_cons, ne_eq, Option.some.injEq]
      rintro rfl
      exact h.elim b fun u => u (by simp)
    · exact ih _ (h.imp (fun m => Finset.mem_union_left _ m)
        fun u m => u (List.mem_cons_of_mem _ m))

variable (sym : ∀ x y, x ∈ N y → y ∈ N x)
include sym in
theorem reverse_insert (x : V) (l : List V) (B S : Finset V)
    (hx : x ∉ l) (hs : x ∈ S) (i : ℕ) (hi : i ≤ l.length) :
    let p := scan N B S (l.insertIdx i x)
    let q := scan N B (S ∪ N x) l
    (p.2.head? = some x ↔ x ∉ B ∧ i ≤ q.1) ∧
    (p.2.head? = some x → p = (i, x :: q.2)) := by
  dsimp only
  induction l generalizing B i with
  | nil =>
    obtain rfl := Nat.eq_zero_of_le_zero hi
    by_cases b : x ∈ B <;> simp [scan, b, hs]
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at hx
    obtain ⟨ne, hn⟩ := hx
    cases i with
    | zero =>
      by_cases b : x ∈ B
      · rw [List.insertIdx_zero, scan, ite_eq_left b]; simp [b, absent N x (a :: l) B S (.inl b)]
      · simp [scan, b, hs]
    | succ i =>
      rw [List.insertIdx_succ_cons, scan, scan]
      have step := fun B => ih B hn
      have h := Nat.le_of_succ_le_succ hi
      by_cases b : a ∈ B
      · simp only [ite_eq_left b, Nat.succ_le_succ_iff]
        exact ⟨(step B i h).1, fun m => by rw [(step B i h).2 m]⟩
      by_cases s : a ∈ S
      · simp [b, s, Ne.symm ne]
      by_cases t : a ∈ N x
      · have f := absent N x (l.insertIdx i x) (B ∪ N a) S
          (.inl (Finset.mem_union_right _ (sym _ _ t)))
        simp [b, s, t, f]
      have u : x ∉ N a := fun m => t (sym _ _ m)
      simp only [ite_eq_right b, ite_eq_right s, ite_eq_right (show a ∉ S ∪ N x by simp [s,t]),
        Nat.succ_le_succ_iff]
      refine ⟨?_, fun m => by rw [(step (B ∪ N a) i h).2 m]⟩
      simpa [u] using (step (B ∪ N a) i h).1


private theorem erase_slot (x : V) (l : List V) (hx : x ∉ l) (i : ℕ) :
    (l.insertIdx i x).erase x = l := by
  induction l generalizing i with
  | nil => cases i <;> simp
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at hx
    cases i with
    | zero => simp
    | succ i => rw [List.insertIdx_succ_cons, List.erase_cons_tail (by simp [Ne.symm hx.1]),
        ih hx.2]

private theorem has_slot (x : V) (l : List V) (hx : x ∈ l) :
    ∃ i ≤ (l.erase x).length, (l.erase x).insertIdx i x = l := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases e : a = x
    · subst a; exact ⟨0, Nat.zero_le _, by simp⟩
    obtain ⟨i,h,r⟩ := ih (by simpa [Ne.symm e] using hx)
    rw [List.erase_cons_tail (by simp [e])]
    exact ⟨i+1, Nat.succ_le_succ h, by rw [List.insertIdx_succ_cons,r]⟩

private theorem slot_mem {s : Finset V} {x : V} (hx : x ∈ s) (l : List V)
    (i : ℕ) (hi : i ≤ l.length) :
    l.insertIdx i x ∈ orders s ↔ l ∈ orders (s.erase x) := by
  have p := List.perm_insertIdx x l hi
  rw [mem_orders, mem_orders, p.nodup_iff, List.nodup_cons]
  simp only [p.mem_iff, List.mem_cons, Finset.mem_erase]
  grind


open Finset

private theorem order_length {s : Finset V} {l : List V} (h : l ∈ orders s) :
    l.length = s.card := by
  obtain ⟨hd,hm⟩ := mem_orders.mp h
  rw [← List.toFinset_card_of_nodup hd, show l.toFinset = s by ext; simp [hm]]

theorem sum_slots {s : Finset V} {x : V} (hx : x ∈ s) (f : List V → ℚ) :
    ∑ l ∈ orders s, f l =
    ∑ l ∈ orders (s.erase x), ∑ i ∈ range (l.length + 1), f (l.insertIdx i x) := by
  let t := orders (s.erase x)
  have fresh : ∀ l ∈ t, x ∉ l := fun l h m =>
    (mem_erase.mp (((mem_orders.mp h).2 x).mp m)).1 rfl
  symm
  rw [← sum_sigma (σ := fun _ => ℕ) t (fun l => range (l.length+1))
    (fun p => f (p.1.insertIdx p.2 x))]
  apply sum_bij (fun p _ => p.1.insertIdx p.2 x)
  · intro p hp
    obtain ⟨hl,hi⟩ := mem_sigma.mp hp
    exact (slot_mem hx _ _ (Nat.le_of_lt_succ (mem_range.mp hi))).mpr hl
  · rintro ⟨a,i⟩ ha ⟨b,j⟩ hb e
    simp only [mem_sigma, mem_range, Nat.lt_succ_iff] at ha hb
    change a.insertIdx i x = b.insertIdx j x at e
    have ab := congrArg (fun l : List V => l.erase x) e
    rw [erase_slot x a (fresh _ ha.1), erase_slot x b (fresh _ hb.1)] at ab
    subst b
    rw [List.injOn_insertIdx_index_of_notMem a x (fresh _ ha.1) ha.2 hb.2 e]
  · intro l hl
    obtain ⟨i,h,e⟩ := has_slot x l (((mem_orders.mp hl).2 x).mpr hx)
    exact ⟨⟨l.erase x,i⟩, mem_sigma.mpr ⟨(slot_mem hx _ _ h).mp (e.symm ▸ hl),
      mem_range.mpr (Nat.lt_succ_of_le h)⟩, e⟩
  · intros; rfl

include sym in
theorem sum_first {s S : Finset V} {x : V} (hx : x ∈ s) (hs : x ∈ S)
    (f : ℕ → List V → ℚ) :
    ∑ l ∈ orders s with (deletions N S l).head? = some x,
      f (scan N ∅ S l).1 (deletions N S l) =
    ∑ l ∈ orders (s.erase x), ∑ i ∈ range ((scan N ∅ (S ∪ N x) l).1 + 1),
      f i (x :: deletions N (S ∪ N x) l) := by
  rw [sum_filter, sum_slots hx]
  refine sum_congr rfl fun l hl => ?_
  have hn : x ∉ l := fun m => (mem_erase.mp (((mem_orders.mp hl).2 x).mp m)).1 rfl
  have eq : range ((scan N ∅ (S ∪ N x) l).1 + 1) =
      (range (l.length + 1)).filter fun i => i ≤ (scan N ∅ (S ∪ N x) l).1 := by
    ext i
    simp only [mem_filter, mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨h.trans (scan_bound N l _ _),h⟩, And.right⟩
  rw [eq, sum_filter]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨h,r⟩ := reverse_insert N sym x l ∅ S hn hs i (Nat.le_of_lt_succ (mem_range.mp hi))
  unfold deletions
  simp only [notMem_empty, not_false_eq_true, true_and] at h
  split_ifs <;> simp_all


private def W : ℕ → ℕ → ℚ
  | 0, _ => 1
  | k+1, n => ∑ i ∈ range (n+1), W k i

private theorem W_zero (k : ℕ) : W k 0 = 1 := by
  induction k <;> simp [W, *]

private theorem W_pos (k n : ℕ) : 0 < W k n := by
  induction k generalizing n with
  | zero => simp [W]
  | succ k ih =>
    rw [W]
    exact sum_pos (fun i _ => ih i) (nonempty_range_iff.mpr (Nat.succ_ne_zero _))

private theorem W_step (k n : ℕ) :
    ((k : ℚ)+1) * W (k+1) n = ((n : ℚ)+1) * W k (n+1) := by
  induction k generalizing n with
  | zero => simp [W]
  | succ k ih =>
    induction n with
    | zero =>
      have h := ih 0
      rw [W_zero, zero_add, Nat.cast_zero, zero_add, one_mul, mul_one] at h
      rw [W_zero, W, sum_range_succ, sum_range_one, W_zero, ← h]
      push_cast; ring
    | succ n hn =>
      have d (j m : ℕ) : W (j+1) (m+1) = W (j+1) m + W j (m+1) := by
        rw [W, sum_range_succ, ← W]
      rw [d, d k (n+1)]
      push_cast at *
      have e := ih (n+1)
      push_cast at e
      linear_combination hn + e

theorem scan_empty_gap (l : List V) (B S : Finset V)
    (h : (scan N B S l).2 = []) : (scan N B S l).1 = l.length := by
  induction l generalizing B with
  | nil => rfl
  | cons a l ih =>
    rw [scan] at h ⊢
    split_ifs at h ⊢ <;> simp_all

theorem scan_head {l : List V} {B S : Finset V} {x : V}
    (h : (scan N B S l).2.head? = some x) : x ∈ S ∧ x ∈ l := by
  induction l generalizing B with
  | nil => simp [scan] at h
  | cons a l ih =>
    rw [scan] at h
    split_ifs at h with b s
    · exact ⟨(ih h).1,List.mem_cons_of_mem _ (ih h).2⟩
    · simp at h; subst x; simp [s]
    · exact ⟨(ih h).1,List.mem_cons_of_mem _ (ih h).2⟩


private theorem W_one (n : ℕ) : W 1 n = n + (1 : ℚ) := by simp [W]

private noncomputable def mass (s S : Finset V) (a : List V) (k : ℕ) :=
  ∑ l ∈ orders s with deletions N S l = a, W k (scan N ∅ S l).1

include sym in
private theorem mass_step {s S : Finset V} {x : V} (hx : x ∈ s) (hs : x ∈ S)
    (a : List V) (k : ℕ) :
    mass N s S (x :: a) k = mass N (s.erase x) (S ∪ N x) a (k+1) := by
  have e := sum_first N sym hx hs (fun i b => if b = x :: a then W k i else 0)
  rw [← sum_filter, filter_filter] at e
  have eq : ∀ b : List V, (b.head? = some x ∧ b = x :: a) ↔ b = x :: a := by
    intro b; exact ⟨And.right,fun h => ⟨by rw [h]; rfl,h⟩⟩
  simp only [eq] at e
  unfold mass
  rw [e, sum_filter]
  refine sum_congr rfl fun l _ => ?_
  by_cases h : deletions N (S ∪ N x) l = a <;> simp [h,W]

include sym in
private theorem mass_formula (a : List V) (s S : Finset V) (k : ℕ) :
    mass N s S a k = mass N s S a 0 * W k s.card / W k a.length := by
  induction a generalizing s S k with
  | nil =>
    rw [List.length_nil,W_zero,div_one]
    unfold mass
    rw [sum_mul]
    refine sum_congr rfl fun l hl => ?_
    obtain ⟨ho,he⟩ := mem_filter.mp hl
    rw [scan_empty_gap N l ∅ S he,order_length ho,W,one_mul]
  | cons x a ih =>
    by_cases h : x ∈ S ∧ x ∈ s
    · rw [mass_step N sym h.2 h.1, mass_step N sym h.2 h.1, ih _ _ (k+1), ih _ _ (0+1),
        List.length_cons, ← card_erase_add_one h.2]
      generalize (s.erase x).card = n
      have e (m : ℕ) : W (k+1) m = (m+1 : ℚ) * W k (m+1) / (k+1 : ℚ) := by
        apply (eq_div_iff (by positivity)).mpr
        rw [mul_comm,W_step]
      rw [e,e,W_one,W_one]
      have p := W_pos k (a.length+1)
      field_simp
    · have empty : (orders s).filter (fun l => deletions N S l = x :: a) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro l hl
        obtain ⟨ho,he⟩ := mem_filter.mp hl
        have m := scan_head N (l := l) (B := ∅) (S := S) (x := x)
          (by change (deletions N S l).head? = _; rw [he]; rfl)
        exact h ⟨m.1, ((mem_orders.mp ho).2 x).mp m.2⟩
      simp [mass,empty]


theorem scan_congr (l : List V) (B S T : Finset V)
    (h : ∀ y ∈ l, y ∈ S ↔ y ∈ T) : scan N B S l = scan N B T l := by
  induction l generalizing B S T with
  | nil => rfl
  | cons a l ih =>
    have t : ∀ y ∈ l, y ∈ S ↔ y ∈ T := fun y m => h y (List.mem_cons_of_mem _ m)
    have u : ∀ y ∈ l, y ∈ S ∪ N a ↔ y ∈ T ∪ N a := by
      intro y m; simp [t y m]
    simp only [scan,h a (by simp),ih B S T t,ih (B ∪ N a) S T t,
      ih B _ _ u]

theorem root_head (x : V) (l : List V) :
    (deletions N {x} l).head? = some x ↔ x ∈ greedy N l := by
  have stop : deletions N {x} l = [] ↔ x ∉ greedy N l := by
    simpa [deletions] using scan_stop N l ∅ {x}
  cases e : deletions N {x} l with
  | nil => simp [stop.mp e]
  | cons y ys =>
    have m := scan_head N (l := l) (B := ∅) (S := {x}) (x := y)
      (by change (deletions N {x} l).head? = _; rw [e]; rfl)
    have eq := mem_singleton.mp m.1
    have hx : x ∈ greedy N l := by
      by_contra hn
      exact List.cons_ne_nil _ _ (e.symm.trans (stop.mpr hn))
    simp [eq,hx]

include sym in
theorem gap_sum (s S : Finset V) :
    ∑ l ∈ orders s, ((scan N ∅ S l).1 + 1 : ℚ) =
    ∑ l ∈ orders s, (s.card + 1 : ℚ) / ((deletions N S l).length + 1 : ℚ) := by
  have fiber := fun f : List V → ℚ =>
    sum_fiberwise_of_maps_to (s := orders s) (t := (orders s).image (deletions N S))
      (g := deletions N S) (fun _ h => mem_image_of_mem _ h) f
  rw [← fiber, ← fiber (fun l => (s.card + 1 : ℚ) / ((deletions N S l).length + 1 : ℚ))]
  refine sum_congr rfl fun a _ => ?_
  have e := mass_formula N sym a s S 1
  simp only [mass,W_one] at e
  rw [e,sum_mul,sum_div]
  refine sum_congr rfl fun l hl => ?_
  rw [(mem_filter.mp hl).2,W,one_mul]


def J (x : V) (l : List V) := (deletions N (N x) l).length

include sym in
theorem root_representation {s : Finset V} {x : V} (hx : x ∈ s) :
    (((orders s).filter fun l => x ∈ greedy N l).card : ℚ) / (orders s).card =
    (∑ l ∈ orders (s.erase x), 1 / (J N x l + 1 : ℚ)) / (orders (s.erase x)).card := by
  have count := sum_first N sym hx (mem_singleton_self x) (fun _ _ => (1 : ℚ))
  simp only [root_head, sum_const, nsmul_eq_mul, mul_one, card_range, Nat.cast_add,
    Nat.cast_one] at count
  have total := sum_slots hx (fun _ => (1 : ℚ))
  simp only [sum_const, nsmul_eq_mul, mul_one, card_range, Nat.cast_add,
    Nat.cast_one] at total
  have d : ((orders s).card : ℚ) =
      ((s.erase x).card + 1 : ℚ) * (orders (s.erase x)).card := by
    rw [total, mul_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun l hl => by rw [order_length hl]
  have c : (((orders s).filter fun l => x ∈ greedy N l).card : ℚ) =
      ((s.erase x).card + 1 : ℚ) * ∑ l ∈ orders (s.erase x), 1 / (J N x l + 1 : ℚ) := by
    rw [count,mul_sum]
    unfold J
    simp only [← mul_div_assoc, mul_one, ← gap_sum N sym]
    refine sum_congr rfl fun l hl => ?_
    have hn : x ∉ l := fun m => (mem_erase.mp (((mem_orders.mp hl).2 x).mp m)).1 rfl
    rw [scan_congr N l ∅ ({x} ∪ N x) (N x) (by
      intro y hy; simp [show y ≠ x from fun e => hn (e ▸ hy)])]
  rw [c,d,mul_div_mul_left _ _ (by positivity)]

include sym in
theorem deletion_replay {S : Finset V} {l : List V} {x : V}
    (hd : l.Nodup) (h : (deletions N S l).head? = some x) :
    deletions N S l = x :: deletions N (S ∪ N x) (l.erase x) := by
  obtain ⟨hs,hm⟩ := scan_head N h
  obtain ⟨i,hi,e⟩ := has_slot x l hm
  have r := reverse_insert N sym x (l.erase x) ∅ S hd.not_mem_erase hs i hi
  rw [e] at r
  exact congrArg Prod.snd (r.2 h)


omit [DecidableEq V] in
private theorem find_congr {p q : V → Bool} (l : List V)
    (h : ∀ y ∈ l, p y = q y) : l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.find?_cons, List.find?_cons, h a (by simp),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- The first deletion is the earliest accepted test vertex in the original order. -/
theorem scan_first (l : List V) (hd : l.Nodup) (B S : Finset V) :
    (scan N B S l).2.head? =
      l.find? (fun y => decide (y ∈ S ∧ y ∈ greedy N (l.filter fun z => z ∉ B))) := by
  induction l generalizing B with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    by_cases b : a ∈ B
    · have m : a ∉ greedy N (l.filter fun z => z ∉ B) :=
        fun h => hn (List.mem_filter.mp (greedy_mem N h)).1
      simp [decide_not] at m
      simp [scan,b,m,ih ht B]
    have e : ((l.filter fun x => x ∉ B).filter fun x => x ∉ N a) =
        l.filter fun x => x ∉ B ∪ N a := by
      simp [List.filter_filter, Bool.and_comm]
    rw [List.filter_cons_of_pos (by simpa using b), greedy_cons,e,List.find?_cons,scan,
      ite_eq_right b]
    by_cases s : a ∈ S
    · simp [s]
    · simp only [s, false_and, decide_false,
        ↓reduceIte,ih ht]
      apply find_congr
      intro y hy
      simp [show y ≠ a from fun eq => hn (eq ▸ hy)]

theorem first_deletion (l : List V) (hd : l.Nodup) (S : Finset V) :
    (deletions N S l).head? = l.find? (fun y => decide (y ∈ S ∧ y ∈ greedy N l)) := by
  simpa [deletions] using scan_first N l hd ∅ S

include sym in
theorem deletion_gap {S : Finset V} {l : List V} {x : V}
    (hd : l.Nodup) (h : (deletions N S l).head? = some x) :
    (scan N ∅ S l).1 ≤ (scan N ∅ (S ∪ N x) (l.erase x)).1 := by
  obtain ⟨hs,hm⟩ := scan_head N h
  obtain ⟨i,hi,e⟩ := has_slot x l hm
  have r := reverse_insert N sym x (l.erase x) ∅ S hd.not_mem_erase hs i hi
  rw [e] at r
  rw [r.2 h]
  exact (r.1.mp h).2


theorem deletions_stop (S : Finset V) (l : List V) :
    deletions N S l = [] ↔ Disjoint S (greedy N l) := by
  simpa [deletions] using scan_stop N l ∅ S

include sym in
theorem replay_erase {S : Finset V} {l : List V} {x : V}
    (hd : l.Nodup) (h : (deletions N S l).head? = some x) :
    deletions N S l = x :: deletions N ((S ∪ N x).erase x) (l.erase x) := by
  rw [deletion_replay N sym hd h]
  unfold deletions
  rw [scan_congr N (l.erase x) ∅ (S ∪ N x) ((S ∪ N x).erase x) (by
    intro y hy
    have ne : y ≠ x := fun e => hd.not_mem_erase (e ▸ hy : x ∈ l.erase x)
    simp [ne])]

theorem stopped_trace (S : Finset V) (l a : List V) :
    deletions N S l = a ↔ a <+: deletions N S l ∧
      (deletions N S l).length = a.length := by
  constructor
  · intro h; simp [h]
  · rintro ⟨⟨b,h⟩,e⟩
    rw [← h,List.length_append] at e
    have hb : b = [] := List.length_eq_zero_iff.mp (by omega)
    simp [← h,hb]

end RsaMoments
