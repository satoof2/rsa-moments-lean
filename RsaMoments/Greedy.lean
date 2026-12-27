module
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.Rat.Defs

public section
namespace RsaMoments
variable {V : Type*} [DecidableEq V]

def remaining (s : Finset V) (l : List V) := l.filter fun y => y ∉ s

def greedy (N : V → Finset V) : List V → Finset V
  | [] => ∅
  | x :: xs => insert x (greedy N (remaining (N x) xs))
termination_by l => l.length
decreasing_by unfold remaining; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem greedy_cons (N : V → Finset V) (x : V) (xs : List V) :
    greedy N (x :: xs) = insert x (greedy N (xs.filter fun y => y ∉ N x)) := by
  rw [greedy]; rfl

theorem greedy_mem (N : V → Finset V) {l : List V} {x : V}
    (h : x ∈ greedy N l) : x ∈ l := by
  induction l using greedy.induct N with
  | case1 => simp [greedy] at h
  | case2 y ys ih =>
    rw [greedy_cons, Finset.mem_insert] at h
    exact List.mem_cons.mpr (h.imp_right fun hx => (List.mem_filter.mp (ih hx)).1)

theorem greedy_independent (N : V → Finset V)
    (sym : ∀ x y, x ∈ N y → y ∈ N x) (l : List V) :
    ∀ x ∈ greedy N l, ∀ y ∈ greedy N l, x ≠ y → y ∉ N x := by
  induction l using greedy.induct N with
  | case1 => simp [greedy]
  | case2 a t ih =>
    have aux : ∀ x ∈ greedy N (t.filter fun y => y ∉ N a), x ∉ N a :=
      fun _ h => of_decide_eq_true (List.mem_filter.mp (greedy_mem N h)).2
    rw [greedy_cons]
    simp only [Finset.mem_insert]
    rintro x (rfl | hx) y (rfl | hy) ne
    · exact (ne rfl).elim
    · exact aux _ hy
    · exact fun h => aux _ hx (sym _ _ h)
    · exact ih _ hx _ hy ne

noncomputable def orders (s : Finset V) := s.toList.permutations.toFinset

noncomputable def probability (s : Finset V) (p : List V → Prop) [DecidablePred p] : ℚ :=
  ((orders s).filter p).card / ((orders s).card : ℚ)

theorem mem_orders {s : Finset V} {l : List V} :
    l ∈ orders s ↔ l.Nodup ∧ ∀ x, x ∈ l ↔ x ∈ s := by
  rw [orders, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.symm.nodup s.nodup_toList, fun x => h.mem_iff.trans Finset.mem_toList⟩
  · rintro ⟨hd, hm⟩
    exact (List.perm_ext_iff_of_nodup hd s.nodup_toList).mpr fun x =>
      (hm x).trans Finset.mem_toList.symm

private theorem relabel {a b : List V} (h : a.Perm b) (hd : a.Nodup) :
    ∃ e : Equiv.Perm V, a.map e = b ∧ ∀ x ∉ a, e x = x := by
  induction h with
  | nil => exact ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩
  | cons x h ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hd
    obtain ⟨e, he, hf⟩ := ih ht
    exact ⟨e, by rw [List.map_cons, hf x hx, he], fun y hy =>
      hf y (fun m => hy (List.mem_cons_of_mem _ m))⟩
  | swap x y l =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hd
    have fix : ∀ z ∈ l, Equiv.swap x y z = z := by
      intro z hz
      apply Equiv.swap_apply_of_ne_of_ne <;> intro eq <;> subst z <;> simp_all
    refine ⟨Equiv.swap x y, ?_, ?_⟩
    · simp [List.map_congr_left fix]
    · intro z hz
      simp only [List.mem_cons, not_or] at hz
      exact Equiv.swap_apply_of_ne_of_ne hz.2.1 hz.1
  | trans h k ih ik =>
    obtain ⟨e, he, hf⟩ := ih hd
    obtain ⟨f, fe, ff⟩ := ik (h.nodup hd)
    refine ⟨e.trans f, ?_, fun x hx => ?_⟩
    · rw [← fe, ← he, List.map_map]; rfl
    · exact (congrArg f (hf x hx)).trans (ff x (mt h.mem_iff.mpr hx))

def restrictOrder (t : Finset V) (l : List V) := l.filter fun x => x ∈ t

theorem restrict_mem_orders {s t : Finset V} (sub : t ⊆ s) {l : List V}
    (hl : l ∈ orders s) : restrictOrder t l ∈ orders t := by
  obtain ⟨hd, hm⟩ := mem_orders.mp hl
  refine mem_orders.mpr ⟨hd.filter _, fun x => ?_⟩
  simp [restrictOrder, hm, and_iff_right_of_imp (show x ∈ t → x ∈ s from fun h => sub h)]

private theorem map_fiber {s t : Finset V} (sub : t ⊆ s)
    (e : Equiv.Perm V) (fix : ∀ x ∉ t, e x = x) (a l : List V)
    (hl : l ∈ (orders s).filter fun u => restrictOrder t u = a) :
    l.map e ∈ (orders s).filter fun u => restrictOrder t u = a.map e := by
  have keep (r : Finset V) (hr : t ⊆ r) (x : V) : e x ∈ r ↔ x ∈ r := by
    by_cases hx : x ∈ r
    · refine iff_of_true (by_contra fun hn => ?_) hx
      exact hn ((e.injective (fix (e x) (mt (@hr _) hn))).symm ▸ hx)
    · rw [fix x (mt (@hr _) hx)]
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp hl
  obtain ⟨hd, hs⟩ := mem_orders.mp hm
  apply Finset.mem_filter.mpr
  constructor
  · refine mem_orders.mpr ⟨hd.map e.injective, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := e.surjective x
    simp [hs, keep s sub]
  · have eq : (fun x => decide (x ∈ t)) ∘ e = fun x => decide (x ∈ t) := by
      funext x
      simp [keep t (Finset.Subset.refl t)]
    unfold restrictOrder at *
    rw [List.filter_map, eq, he]

theorem restrict_uniform {s t : Finset V} (sub : t ⊆ s) {a b : List V}
    (ha : a ∈ orders t) (hb : b ∈ orders t) :
    probability s (fun l => restrictOrder t l = a) =
    probability s (fun l => restrictOrder t l = b) := by
  obtain ⟨da, ma⟩ := mem_orders.mp ha
  obtain ⟨db, mb⟩ := mem_orders.mp hb
  obtain ⟨e, he, hf⟩ := relabel ((List.perm_ext_iff_of_nodup da db).mpr
    fun x => (ma x).trans (mb x).symm) da
  have fix : ∀ x ∉ t, e x = x := fun x hx => hf x (mt (ma x).mp hx)
  have inv : ∀ x ∉ t, e.symm x = x := fun x hx =>
    e.injective ((e.apply_symm_apply x).trans (fix x hx).symm)
  unfold probability
  congr 2
  refine Finset.card_bij' (fun l _ => l.map e) (fun l _ => l.map e.symm) ?_ ?_ ?_ ?_
  · intro l hl
    simpa only [he] using map_fiber sub e fix a l hl
  · intro l hl
    simpa [← he, List.map_map, Function.comp_def] using map_fiber sub e.symm inv b l hl
  · intros; simp [List.map_map, Function.comp_def]
  · intros; simp [List.map_map, Function.comp_def]

end RsaMoments
