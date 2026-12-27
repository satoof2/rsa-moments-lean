module
public import RsaMoments.Greedy
import all RsaMoments.Greedy
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
public section
open Filter Finset
namespace RsaMoments
noncomputable section
variable {V : Type*} [DecidableEq V]

variable (N : V → Finset V)

private theorem blocker {l : List V} {x : V} (hx : x ∈ l) (hn : x ∉ greedy N l) :
    ∃ y ∈ greedy N l, x ∈ N y ∧ [y,x].Sublist l := by
  induction l using greedy.induct N with
  | case1 => simp at hx
  | case2 a t ih =>
    rw [greedy_cons] at hn ⊢
    simp only [mem_insert, not_or] at hn
    have ht := (List.mem_cons.mp hx).resolve_left hn.1
    by_cases h : x ∈ N a
    · exact ⟨a, mem_insert_self .., h, (List.singleton_sublist.mpr ht).cons_cons a⟩
    obtain ⟨y,hy,e,p⟩ := ih (by simpa [remaining] using And.intro ht h) hn.2
    exact ⟨y,mem_insert_of_mem hy,e,(p.trans (List.filter_sublist)).cons a⟩

omit [DecidableEq V] in
private theorem merge {x y : V} {l p : List V} (nd : l.Nodup)
    (h : [x,y].Sublist l) (k : (y::p).Sublist l) : (x::y::p).Sublist l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
    replace h := List.sublist_cons_iff.mp h
    replace k := List.sublist_cons_iff.mp k
    rcases h with h|⟨r,e,h⟩ <;> rcases k with k|⟨s,f,k⟩
    · exact (ih ht h k).cons a
    · cases f
      exact (ha (h.subset (show y ∈ [x,y] by simp))).elim
    · cases e
      exact k.cons_cons x
    · cases e
      cases f
      exact (ha (h.subset (by simp))).elim

@[expose] def region (x : V) : ℕ → Finset V
  | 0 => {x}
  | n+1 => insert x ((N x).biUnion fun y => region y n)

@[expose] def routes (x : V) (A : Finset V) : ℕ → Finset (List V)
  | 0 => {[x]}
  | n+1 => A.biUnion fun y => (routes y ((N y).erase x) n).image (List.cons x)

@[expose] def selected (s : Finset V) (l : List V) := greedy N (restrictOrder s l)

private theorem step {x : V} {l : List V} {s t : Finset V}
    (sym : ∀ x y, x ∈ N y → y ∈ N x)
    (hx : x ∈ t) (hl : x ∈ l) (hs : x ∈ selected N s l) (ht : x ∉ selected N t l) :
    ∃ y ∈ N x, [x,y].Sublist l.reverse ∧ y ∈ selected N t l ∧ y ∉ selected N s l := by
  obtain ⟨y,hy,e,p⟩ := blocker N (l := restrictOrder t l) (by simp [restrictOrder,hx,hl]) ht
  have q : [y,x].Sublist l := p.trans List.filter_sublist
  refine ⟨y,sym _ _ e,by simpa using q.reverse,hy,fun h => ?_⟩
  by_cases he : y = x
  · subst y
    exact ht hy
  exact greedy_independent N sym _ _ h _ hs he e


theorem descending {l : List V} (nd : l.Nodup)
    (sym : ∀ x y, x ∈ N y → y ∈ N x)
    (n : ℕ) {x : V} {s t A : Finset V}
    (bs : region N x n ⊆ s) (bt : region N x n ⊆ t)
    (cover : ∀ z ∈ t ∪ s, z ∈ l)
    (allow : ∀ y ∈ N x, [x,y].Sublist l.reverse → y ∈ A)
    (hs : x ∈ selected N s l) (ht : x ∉ selected N t l) :
    ∃ p, x::p ∈ routes N x A n ∧ (x::p).Sublist l.reverse := by
  induction n generalizing x s t A with
  | zero =>
    exact ⟨[],by simp [routes], List.singleton_sublist.mpr (by
      rw [List.mem_reverse]; exact cover x (mem_union_right _ (bs (by simp [region]))) )⟩
  | succ n ih =>
    have hx := bt (show x ∈ region N x (n+1) by simp [region])
    obtain ⟨y,e,q,hy,hn⟩ := step N sym hx (cover x (mem_union_left _ hx)) hs ht
    have sub : region N y n ⊆ region N x (n+1) := fun z hz => by
      rw [region]; exact mem_insert_of_mem (mem_biUnion.mpr ⟨y,e,hz⟩)
    have nr := List.nodup_reverse.mpr nd
    have a : ∀ z ∈ N y, [y,z].Sublist l.reverse → z ∈ (N y).erase x := by
      intro z ez hz
      refine mem_erase.mpr ⟨?_,ez⟩
      rintro rfl
      have bad := nr.sublist (merge nr q hz)
      simp at bad
    obtain ⟨p,hp,hq⟩ := ih (sub.trans bt) (sub.trans bs) (by rwa [union_comm]) a hy hn
    refine ⟨y::p,?_,merge nr q hq⟩
    rw [routes]
    exact mem_biUnion.mpr ⟨y,allow y e q,mem_image.mpr ⟨_,hp,rfl⟩⟩


theorem routes_length {x : V} {A : Finset V} {n : ℕ} {p : List V}
    (h : p ∈ routes N x A n) : p.length = n+1 := by
  induction n generalizing x A p with
  | zero => simp [routes] at h; simp [h]
  | succ n ih =>
    rw [routes] at h
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    simp [ih hq]

theorem routes_bound {d : ℕ} (deg : ∀ x, (N x).card ≤ d)
    (sym : ∀ x y, x ∈ N y → y ∈ N x)
    (n : ℕ) (x : V) (A : Finset V) (sub : A ⊆ N x) :
    (routes N x A (n+1)).card ≤ A.card * (d-1)^n := by
  induction n generalizing x A with
  | zero =>
    rw [routes]
    exact card_biUnion_le.trans (by simp [routes])
  | succ n ih =>
    rw [routes]
    refine card_biUnion_le.trans ?_
    rw [← sum_const_nat (s := A) (m := (d-1)^(n+1)) (f := fun _ => (d-1)^(n+1)) (by simp)]
    refine sum_le_sum fun y hy => card_image_le.trans ((ih y _ (erase_subset ..)).trans ?_)
    rw [card_erase_of_mem (sym _ _ (sub hy)), pow_succ']
    exact Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (deg y) _)

private theorem orderCount (s : Finset V) : (orders s).card = s.card.factorial := by
  rw [orders,List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList),
    List.length_permutations,length_toList]

private def avg (s : Finset V) (f : List V → ℝ) :=
  (∑ l ∈ orders s, f l) / (orders s).card

private theorem marginal {s t : Finset V} (sub : t ⊆ s) (f : List V → ℝ) :
    avg s (fun l => f (restrictOrder t l)) = avg t f := by
  have pos (u : Finset V) : 0 < (orders u).card := by rw [orderCount]; exact Nat.factorial_pos _
  obtain ⟨a,ha⟩ := card_pos.mp (pos t)
  let c := ((orders s).filter fun l => restrictOrder t l = a).card
  have sum (g : List V → ℝ) :
      (∑ l ∈ orders s, g (restrictOrder t l)) = c * ∑ b ∈ orders t, g b := by
    rw [← sum_fiberwise_of_maps_to (t := orders t) (g := restrictOrder t)
      (fun _ h => restrict_mem_orders sub h), mul_sum]
    refine sum_congr rfl fun b hb => ?_
    have eq := restrict_uniform sub hb ha
    unfold probability at eq
    have ec : ((orders s).filter fun l => restrictOrder t l = b).card = c := by
      exact_mod_cast (div_left_inj₀ (show ((orders s).card : ℚ) ≠ 0 by exact_mod_cast (pos s).ne')).mp eq
    rw [← ec, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun l hl => congrArg g (mem_filter.mp hl).2
  have e := sum (fun _ => 1)
  simp at e
  unfold avg
  rw [sum,div_eq_div_iff (by exact_mod_cast (pos s).ne') (by exact_mod_cast (pos t).ne'),e]
  ring


private def hit (p l : List V) : ℝ := if p.Sublist l.reverse then 1 else 0

private theorem hit_bound (s : Finset V) (p : List V) :
    avg s (hit p) ≤ 1 / (p.length.factorial : ℝ) := by
  by_cases h : ∃ l ∈ orders s, p.Sublist l.reverse
  · obtain ⟨l,hl,hp⟩ := h
    have q : p.reverse.Sublist l := by simpa using hp.reverse
    have nd := (mem_orders.mp hl).1.sublist q
    let t := p.reverse.toFinset
    have sub : t ⊆ s := fun x hx => (mem_orders.mp hl).2 x |>.mp (q.subset (List.mem_toFinset.mp hx))
    have len : t.card = p.length := by unfold t; rw [List.toFinset_card_of_nodup nd,List.length_reverse]
    let f := fun b : List V => if b = p.reverse then (1:ℝ) else 0
    have he : avg t f = 1 / (p.length.factorial : ℝ) := by
      have mem : p.reverse ∈ orders t := mem_orders.mpr ⟨nd,by simp [t]⟩
      simp [avg,f,mem,orderCount,len]
    rw [← he,← marginal sub]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun b hb => ?_
    unfold hit
    split
    next h =>
      have m := restrict_mem_orders sub hb
      have e : p.reverse.Sublist b := by simpa using h.reverse
      have k : p.reverse.Sublist (restrictOrder t b) := by
        have a := e.filter (fun x => decide (x ∈ t))
        rwa [List.filter_eq_self.mpr (by simp [t])] at a
      have perm := List.mem_permutations.mp (List.mem_toFinset.mp m)
      have eq := k.eq_of_length (by rw [List.length_reverse,perm.length_eq,length_toList,len])
      simp [f,← eq]
    next => simp [f]; split <;> norm_num
  · push Not at h
    have e : (∑ b ∈ orders s, hit p b) = 0 :=
      sum_eq_zero fun b hb => by simp [hit,h b hb]
    rw [avg,e,zero_div]
    positivity

@[expose] def rootProb (x : V) (s : Finset V) : ℚ := probability s fun l => x ∈ greedy N l

private theorem coupling {s u : Finset V} (sub : s ⊆ u) (x : V) :
    (rootProb N x s : ℝ) = avg u (fun l => if x ∈ selected N s l then 1 else 0) := by
  unfold selected
  rw [marginal sub (fun l => if x ∈ greedy N l then 1 else 0)]
  simp [rootProb,probability,avg]

theorem region_bound {d : ℕ} (deg : ∀ x, (N x).card ≤ d)
    (sym : ∀ x y, x ∈ N y → y ∈ N x)
    (n : ℕ) (x : V) {s t : Finset V}
    (bs : region N x (n+1) ⊆ s) (bt : region N x (n+1) ⊆ t) :
    dist (rootProb N x s : ℝ) (rootProb N x t : ℝ) ≤
      (d : ℝ) * ((d-1 : ℕ) : ℝ)^n / (n+2).factorial := by
  let u := s ∪ t
  let P := routes N x (N x) (n+1)
  rw [Real.dist_eq,coupling N (show s ⊆ u from subset_union_left) x,
    coupling N (show t ⊆ u from subset_union_right) x,avg,avg,← sub_div,abs_div,
    abs_of_nonneg (show (0:ℝ) ≤ (orders u).card by positivity),← sum_sub_distrib]
  calc
    _ ≤ avg u (fun l => ∑ p ∈ P, hit p l) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun l hl => ?_)
      have pos (p : List V) (_ : p ∈ P) : 0 ≤ hit p l := by unfold hit; split <;> norm_num
      have one (h : ∃ p, x::p ∈ P ∧ (x::p).Sublist l.reverse) :
          1 ≤ ∑ p ∈ P, hit p l := by
        obtain ⟨p,hp,hq⟩ := h
        simpa [hit,hq] using single_le_sum pos hp
      obtain ⟨nd,hm⟩ := mem_orders.mp hl
      split <;> split <;> simp only [sub_self,abs_zero,sub_zero,abs_one,zero_sub,abs_neg]
      · exact sum_nonneg pos
      · exact one (descending N nd sym _ bs bt (by rw [union_comm]; exact fun z => (hm z).mpr)
          (fun _ e _ => e) ‹_› ‹_›)
      · exact one (descending N nd sym _ bt bs (fun z => (hm z).mpr) (fun _ e _ => e) ‹_› ‹_›)
      · exact sum_nonneg pos
    _ = ∑ p ∈ P, avg u (hit p) := by unfold avg; rw [sum_comm,div_eq_mul_inv,sum_mul]; simp only [div_eq_mul_inv]
    _ ≤ ∑ _p ∈ P, 1 / ((n+2).factorial : ℝ) := by
      exact sum_le_sum fun p hp => by simpa [routes_length N hp] using hit_bound u p
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (routes_bound N deg sym n x (N x) Subset.rfl).trans
        (Nat.mul_le_mul_right _ (deg x))



open scoped Topology

theorem region_mono (x : V) : Monotone (region N x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero => simp [region]
  | succ n ih =>
    rw [region,region]
    exact insert_subset_insert x (biUnion_mono fun y _ => ih y)

theorem root_limit {d : ℕ} (deg : ∀ x, (N x).card ≤ d)
    (sym : ∀ x y, x ∈ N y → y ∈ N x) (x : V) :
    ∃ L : ℝ, ∀ S : ℕ → Finset V, (∀ r, ∀ᶠ i in atTop, region N x r ⊆ S i) →
      Tendsto (fun i => (rootProb N x (S i) : ℝ)) atTop (𝓝 L) := by
  let f := fun i => (rootProb N x (region N x i) : ℝ)
  have small (ε : ℝ) (he : 0 < ε) :
      ∃ r, ∀ s t, region N x r ⊆ s → region N x r ⊆ t →
        dist (rootProb N x s : ℝ) (rootProb N x t : ℝ) < ε := by
    have ht := ((Real.summable_pow_div_factorial ((d-1 : ℕ) : ℝ)).tendsto_atTop_zero).const_mul (d : ℝ)
    rw [mul_zero] at ht
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
    refine ⟨n+1,fun s t hs ht' => (region_bound N deg sym n x hs ht').trans_lt ?_⟩
    apply lt_of_le_of_lt _ hn
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast Nat.factorial_le (Nat.le_add_right n 2))
  have c : CauchySeq f := by
    refine Metric.cauchySeq_iff.mpr fun ε he => ?_
    obtain ⟨r,h⟩ := small ε he
    exact ⟨r,fun _ hm _ hn => h _ _ (region_mono N x hm) (region_mono N x hn)⟩
  obtain ⟨L,hL⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨L,fun S hS => Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨r,h⟩ := small _ (half_pos he)
  filter_upwards [hS r,eventually_ge_atTop r,Metric.tendsto_nhds.mp hL _ (half_pos he)] with i hi hr hl
  exact lt_of_le_of_lt (dist_triangle _ (f i) _) (by
    simpa [f] using add_lt_add (h _ _ hi (region_mono N x hr)) hl)

theorem region_tendsto {d : ℕ} (deg : ∀ x, (N x).card ≤ d)
    (sym : ∀ x y, x ∈ N y → y ∈ N x) (x : V) :
    ∃ L : ℝ, Tendsto (fun i => (rootProb N x (region N x i) : ℝ)) atTop (𝓝 L) := by
  obtain ⟨L,h⟩ := root_limit N deg sym x
  exact ⟨L,h _ fun r => (eventually_ge_atTop r).mono fun _ hi => region_mono N x hi⟩

theorem root_limit_bounds {a b : ℚ} {L : ℝ} {p : ℕ → ℚ}
    (h : Tendsto (fun i => (p i : ℝ)) atTop (𝓝 L))
    (bounds : ∀ᶠ i in atTop, a ≤ p i ∧ p i ≤ b) :
    (a : ℝ) ≤ L ∧ L ≤ (b : ℝ) := by
  exact ⟨ge_of_tendsto h (bounds.mono fun i hi => by exact_mod_cast hi.1),
    le_of_tendsto h (bounds.mono fun i hi => by exact_mod_cast hi.2)⟩

end
end RsaMoments
