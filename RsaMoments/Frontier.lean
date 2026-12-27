module
public import RsaMoments.Limit
import all RsaMoments.Limit
import all RsaMoments.Greedy
import Mathlib.Data.List.Basic

public section
namespace RsaMoments.Frontier
open Finset
variable {V : Type*} [DecidableEq V] (N : V → Finset V)

def blocked (l : List V) (A : Finset V) (x : V) : Prop :=
  ∃ y ∈ A, x ∈ N y ∧ l.idxOf y < l.idxOf x

def labels (l : List V) (A : Finset V) : Prop :=
  ∀ x ∈ l, x ∈ A ↔ ¬ blocked N l A x

private theorem earlier {x y : V} {l : List V} (nd : l.Nodup)
    (h : [y,x].Sublist l) : l.idxOf y < l.idxOf x := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp nd
    rcases List.sublist_cons_iff.mp h with h|⟨r,e,h⟩
    · have hy : y ≠ a := fun e => ha (e ▸ h.subset (by simp : y ∈ [y,x]))
      have hx : x ≠ a := fun e => ha (e ▸ h.subset (by simp : x ∈ [y,x]))
      simpa [List.idxOf_cons, hy,hx, Ne.symm hy, Ne.symm hx] using ih ht h
    · cases e
      have hx : x ≠ y := fun e => ha (e ▸ List.singleton_sublist.mp h)
      simp [Ne.symm hx]

theorem greedy_labels (sym : ∀ x y, x ∈ N y → y ∈ N x)
    {l : List V} (nd : l.Nodup) : labels N l (greedy N l) := by
  intro x hx
  constructor
  · rintro h ⟨y,hy,e,lt⟩
    exact greedy_independent N sym l y hy x h (by rintro rfl; exact Nat.lt_irrefl _ lt) e
  · intro h
    by_contra hn
    obtain ⟨y,hy,e,p⟩ := RsaMoments.blocker N hx hn
    exact h ⟨y,hy,e,earlier nd p⟩

theorem unique_labels (sym : ∀ x y, x ∈ N y → y ∈ N x)
    {l : List V} (nd : l.Nodup) {A : Finset V} (sub : ∀ y ∈ A, y ∈ l)
    (ok : labels N l A) : A = greedy N l := by
  ext x
  suffices ∀ n, ∀ z : V, l.idxOf z < n → (z ∈ A ↔ z ∈ greedy N l) from
    this _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro z hz
    by_cases m : z ∈ l
    · rw [ok z m, greedy_labels N sym nd z m]
      unfold blocked
      exact not_congr (exists_congr fun y => by
        by_cases h : l.idxOf y < l.idxOf z
        · rw [ih y (by omega)]
        · simp [h])
    · exact iff_of_false (fun h => m (sub z h)) (fun h => m (greedy_mem N h))

structure Entry where
  rank : ℕ
  yes : Prop
  hit : Prop

abbrev State (V : Type*) := V → Entry
abbrev Move := ℕ × Bool

def live (f : List V) (x : V) := ∃ y ∈ f, y ∈ N x

noncomputable def trim (d f : List V) (s : State V) : State V := by
  classical
  exact fun x => if x ∈ d ∧ live N f x then s x else ⟨0,False,False⟩

def full (l : List V) (A : Finset V) : State V :=
  fun x => ⟨l.idxOf x, x ∈ A, blocked N l A x⟩

def shift (k i : ℕ) := if i < k then i else i+1

def update (d : List V) (x : V) (m : Move) (s : State V) : State V :=
  fun z => if z = x then
    ⟨m.1,m.2 = true, ∃ y ∈ d, (s y).yes ∧ x ∈ N y ∧ (s y).rank < m.1⟩
  else
    ⟨shift m.1 (s z).rank, (s z).yes,
      (s z).hit ∨ (m.2 = true ∧ z ∈ N x ∧ m.1 ≤ (s z).rank)⟩

def good (root : V) (f : List V) (z : V) (e : Entry) :=
  (z = root → e.yes) ∧ (e.yes → ¬e.hit) ∧ (¬ live N f z → ¬e.yes → e.hit)

def valid (root : V) (d f : List V) (s : State V) :=
  ∀ z ∈ d, good N root f z (s z)

def guardStep (root x : V) (d f : List V) (u : State V) :=
  ∀ z ∈ x::d, z = x ∨ live N (x::f) z → good N root f z (u z)

def add (x : V) (b : Bool) (A : Finset V) := if b then insert x A else A

private theorem mem_add {x z : V} {b : Bool} {A : Finset V} :
    z ∈ add x b A ↔ z ∈ A ∨ z = x ∧ b = true := by
  cases b <;> simp [add,or_comm]

private theorem rank_new {p q : List V} {x : V} (h : x ∉ p ++ q) :
    (p ++ x::q).idxOf x = p.length := by
  simp only [List.mem_append, not_or] at h
  simp [List.idxOf_append_of_notMem h.1]

private theorem rank_old {p q : List V} {x z : V} (ne : z ≠ x) :
    (p ++ x::q).idxOf z = shift p.length ((p++q).idxOf z) := by
  by_cases hz : z ∈ p
  · simp [List.idxOf_append_of_mem hz,shift,List.idxOf_lt_length_of_mem hz]
  · simp [List.idxOf_append_of_notMem hz,Ne.symm ne,shift]; omega

private theorem shift_lt {k i j : ℕ} : shift k i < shift k j ↔ i < j := by
  unfold shift; split_ifs <;> omega

variable {d f p q : List V} {x root : V} {A : Finset V} {b : Bool}

private theorem inserted
    (fresh : x ∉ d) (perm : (p++q).Perm d) (sub : ∀ y ∈ A, y ∈ d)
    (f : List V) (b : Bool) (z : V) (hz : z ∈ x::d)
    (active : z = x ∨ live N (x::f) z) :
    update N d x (p.length,b) (trim N d (x::f) (full N (p++q) A)) z =
    full N (p++x::q) (add x b A) z := by
  classical
  have hx := rank_new (p := p) (q := q) (mt perm.mem_iff.mp fresh)
  have ne : ∀ y ∈ A, y ≠ x := fun y h e => fresh (e ▸ sub y h)
  have keep (y) (hy : y ∈ d) (e : x ∈ N y) :
      trim N d (x::f) (full N (p++q) A) y = full N (p++q) A y := by
    have hl : live N (x::f) y := ⟨x,by simp,e⟩
    simp [trim,hy,hl]
  by_cases h : z = x
  · subst z
    have ha : x ∉ A := fun h => fresh (sub _ h)
    simp only [update,↓reduceIte,full,hx,mem_add,ha,false_or,true_and]
    congr 1
    apply propext
    constructor
    · rintro ⟨y,hy,yes,e,lt⟩
      rw [keep y hy e] at yes lt
      refine ⟨y,mem_add.mpr (.inl yes),e,?_⟩
      rw [rank_old (ne y yes),hx]
      change (p++q).idxOf y < p.length at lt
      simp [shift,lt]
    · rintro ⟨y,hy,e,lt⟩
      rcases mem_add.mp hy with hy|⟨rfl,_⟩
      · refine ⟨y,sub y hy,?_⟩
        rw [keep y (sub y hy) e]
        rw [rank_old (ne y hy),hx] at lt
        refine ⟨hy,e,?_⟩
        simp only [full]
        unfold shift at lt; split at lt <;> omega
      · exact (Nat.lt_irrefl _ lt).elim
  · have hd := (List.mem_cons.mp hz).resolve_left h
    have hl := active.resolve_left h
    simp only [update,↓reduceIte,trim,hd,hl,true_and,full,rank_old h,
      mem_add,h,false_and,or_false]
    congr 1
    apply propext
    constructor
    · rintro (⟨y,hy,e,lt⟩|⟨hb,e,le⟩)
      · refine ⟨y,mem_add.mpr (.inl hy),e,?_⟩
        rwa [rank_old (ne y hy),rank_old h,shift_lt]
      · refine ⟨x,mem_add.mpr (.inr ⟨rfl,hb⟩),e,?_⟩
        rw [hx,rank_old h]; unfold shift; split <;> omega
    · rintro ⟨y,hy,e,lt⟩
      rcases mem_add.mp hy with hy|⟨rfl,hb⟩
      · rw [rank_old (ne y hy),rank_old h,shift_lt] at lt
        exact .inl ⟨y,hy,e,lt⟩
      · rw [hx,rank_old h] at lt
        refine .inr ⟨hb,e,?_⟩
        unfold shift at lt; split at lt <;> omega

private theorem step_valid (sym : ∀ x y, x ∈ N y → y ∈ N x)
    (fresh : x ∉ d) (perm : (p++q).Perm d) (sub : ∀ y ∈ A, y ∈ d) :
    valid N root (x::d) f (full N (p++x::q) (add x b A)) ↔
    valid N root d (x::f) (full N (p++q) A) ∧
    guardStep N root x d f
      (update N d x (p.length,b) (trim N d (x::f) (full N (p++q) A))) := by
  have old (z) (hz : z ∈ d) :
      good N root f z (full N (p++x::q) (add x b A) z) ↔
      good N root (x::f) z (full N (p++q) A z) ∧
        (live N (x::f) z → good N root f z (full N (p++x::q) (add x b A) z)) := by
    have ne : z ≠ x := fun e => fresh (e ▸ hz)
    have hit : blocked N (p++q) A z → blocked N (p++x::q) (add x b A) z := by
      rintro ⟨y,hy,e,lt⟩
      have ny : y ≠ x := fun eq => fresh (eq ▸ sub y hy)
      refine ⟨y,mem_add.mpr (.inl hy),e,?_⟩
      rwa [rank_old ny,rank_old ne,shift_lt]
    have back (hn : ¬live N (x::f) z) :
        blocked N (p++x::q) (add x b A) z → blocked N (p++q) A z := by
      rintro ⟨y,hy,e,lt⟩
      rcases mem_add.mp hy with hy|⟨rfl,_⟩
      · have ny : y ≠ x := fun eq => fresh (eq ▸ sub y hy)
        rw [rank_old ny,rank_old ne,shift_lt] at lt
        exact ⟨y,hy,e,lt⟩
      · exact (hn ⟨_,by simp,sym _ _ e⟩).elim
    have later : live N f z → live N (x::f) z := by
      rintro ⟨y,h,e⟩
      exact ⟨y,List.mem_cons_of_mem _ h,e⟩
    simp only [good,full,mem_add,ne,false_and,or_false]
    grind
  constructor
  · intro h
    refine ⟨fun z hz => ((old z hz).mp (h z (List.mem_cons_of_mem _ hz))).1,?_⟩
    intro z hz act
    rw [inserted N fresh perm sub f b z hz act]
    exact h z hz
  · rintro ⟨v,g⟩ z hz
    have aux (act : z = x ∨ live N (x::f) z) := by
      have t := g z hz act
      rw [inserted N fresh perm sub f b z hz act] at t
      exact t
    rcases List.mem_cons.mp hz with eq|m
    · exact aux (.inl eq)
    · exact (old z m).mpr ⟨v z m,fun a => aux (.inr a)⟩

/-- Both lists are in reverse processing order. -/
inductive Build : List V → List Move → List V → Finset V → Prop
  | nil : Build [] [] [] ∅
  | step {d : List V} {ms : List Move} {p q : List V} {A : Finset V}
      (x : V) (b : Bool) (prev : Build d ms (p++q) A) :
      Build (x::d) ((p.length,b)::ms) (p++x::q) (add x b A)

inductive Run (root : V) : List V → List V → List Move → State V → Prop
  | nil (f : List V) : Run root [] f [] (fun _ => ⟨0,False,False⟩)
  | step {d f : List V} {ms : List Move} {s : State V} (x : V) (m : Move)
      (prev : Run root d (x::f) ms s) (gap : m.1 ≤ d.length)
      (ok : guardStep N root x d f (update N d x m s)) :
      Run root (x::d) f (m::ms) (trim N (x::d) f (update N d x m s))

variable {ms : List Move} {l : List V}

theorem Build.shape (h : Build d ms l A) :
    l.Perm d ∧ ∀ y ∈ A, y ∈ d := by
  induction h with
  | nil => simp
  | step x b _ ih =>
    refine ⟨List.perm_middle.trans (ih.1.cons x),?_⟩
    intro y hy
    rcases mem_add.mp hy with hy|⟨rfl,_⟩
    · exact List.mem_cons_of_mem _ (ih.2 y hy)
    · simp

def encode : List V → List V → Finset V → List Move
  | [],_,_ => []
  | x::xs,l,A => (l.idxOf x,decide (x ∈ A)) :: encode xs (l.erase x) (A.erase x)

def decode : List V → List Move → List V × Finset V
  | x::xs,(k,b)::ms =>
    let t := decode xs ms
    (t.1.take k ++ x::t.1.drop k, add x b t.2)
  | _,_ => ([],∅)

theorem Build.decode_eq (h : Build d ms l A) : decode d ms = (l,A) := by
  induction h with
  | nil => rfl
  | step x b _ ih => simp [decode,ih]

theorem Build.encode_eq (h : Build d ms l A) (nd : d.Nodup) :
    encode d l A = ms := by
  induction h with
  | nil => rfl
  | @step d ms p q A x b prev ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have hx : x ∉ p++q := mt prev.shape.1.mem_iff.mp fresh
    have ha : x ∉ A := fun h => fresh (prev.shape.2 _ h)
    have hp : x ∉ p := fun h => hx (List.mem_append.mpr (.inl h))
    rw [encode,rank_new hx,List.erase_append_right _ hp,List.erase_cons_head]
    cases b <;> simp [add,ha,ih nd]

theorem build_encode (nd : d.Nodup) (perm : l.Perm d) (sub : ∀ y ∈ A, y ∈ d) :
    Build d (encode d l A) l A := by
  induction d generalizing l A with
  | nil =>
    have : A = ∅ := by ext y; simp; exact fun h => by simpa using sub y h
    subst A
    simp at perm
    subst l
    exact .nil
  | cons x d ih =>
    obtain ⟨p,q,rfl⟩ := List.append_of_mem (perm.mem_iff.mpr (by simp : x ∈ x::d))
    have pm : (p++q).Perm d := (List.perm_middle.symm.trans perm).cons_inv
    have s : ∀ y ∈ A.erase x, y ∈ d := by
      intro y h
      obtain ⟨ne,m⟩ := mem_erase.mp h
      exact (List.mem_cons.mp (sub y m)).resolve_left ne
    have t := Build.step x (decide (x ∈ A)) (ih nd.of_cons pm s)
    have eq : add x (decide (x ∈ A)) (A.erase x) = A := by
      by_cases h : x ∈ A <;> simp [add,h,Finset.erase_eq_of_notMem]
    rw [eq] at t
    rw [t.encode_eq nd]
    exact t

theorem Run.exists_build {s : State V} (h : Run N root d f ms s) :
    ∃ l A, Build d ms l A := by
  induction h with
  | nil => exact ⟨_,_,.nil⟩
  | @step d f ms s x m _ gap _ ih =>
    obtain ⟨l,A,t⟩ := ih
    have le := gap.trans_eq t.shape.1.length_eq.symm
    have prev : Build d ms (l.take m.1 ++ l.drop m.1) A := by simpa using t
    have next := Build.step x m.2 prev
    rw [List.length_take,min_eq_left le] at next
    exact ⟨_,_,next⟩

theorem run_iff (sym : ∀ x y, x ∈ N y → y ∈ N x)
    (h : Build d ms l A) (nd : d.Nodup) (f : List V) (s : State V) :
    Run N root d f ms s ↔ valid N root d f (full N l A) ∧
      s = trim N d f (full N l A) := by
  induction h generalizing f s with
  | nil =>
    have eq : trim N ([] : List V) f (full N [] ∅) = fun _ => ⟨0,False,False⟩ := by
      funext z; simp [trim]
    rw [eq]
    constructor
    · intro h; cases h; exact ⟨by simp [valid],rfl⟩
    · rintro ⟨_,rfl⟩; exact .nil _
  | @step d ms p q A x b prev ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨pm,sub⟩ := prev.shape
    have eq : trim N (x::d) f
        (update N d x (p.length,b) (trim N d (x::f) (full N (p++q) A))) =
        trim N (x::d) f (full N (p++x::q) (add x b A)) := by
      funext z
      unfold trim
      split
      · next h =>
          obtain ⟨m,y,hy,e⟩ := h
          exact inserted N fresh pm sub f b z m (.inr ⟨y,List.mem_cons_of_mem _ hy,e⟩)
      · rfl
    rw [step_valid N sym fresh pm sub]
    constructor
    · intro r
      cases r with
      | step _ _ prevRun _ ok =>
        obtain ⟨v,rfl⟩ := (ih nd _ _).mp prevRun
        exact ⟨⟨v,ok⟩,eq⟩
    · rintro ⟨⟨v,ok⟩,rfl⟩
      rw [← eq]
      exact .step _ _ ((ih nd _ _).mpr ⟨v,rfl⟩) (by rw [← pm.length_eq,List.length_append]; omega) ok

def choices : List V → Finset (List Move)
  | [] => {[]}
  | _::d => ((range (d.length+1) ×ˢ (univ : Finset Bool)) ×ˢ choices d).image
      fun t => t.1 :: t.2

theorem Run.mem_choices {s : State V} (h : Run N root d f ms s) : ms ∈ choices d := by
  induction h with
  | nil => simp [choices]
  | step x m _ gap _ ih =>
    rw [choices]
    exact mem_image.mpr ⟨(m,_),mem_product.mpr
      ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le gap),mem_univ _⟩,ih⟩,rfl⟩

noncomputable def histories (root : V) (d f : List V) (s : State V) : Finset (List Move) := by
  classical
  exact (choices d).filter fun ms => Run N root d f ms s

noncomputable def weight (root : V) (d f : List V) (s : State V) :=
  (histories N root d f s).card

def emptyState (V : Type*) : State V := fun _ => ⟨0,False,False⟩

theorem mem_histories {s : State V} :
    ms ∈ histories N root d f s ↔ Run N root d f ms s := by
  classical
  unfold histories
  exact mem_filter.trans ⟨And.right,fun h => ⟨h.mem_choices N,h⟩⟩

theorem final_run (sym : ∀ x y, x ∈ N y → y ∈ N x)
    (nd : d.Nodup) (hr : root ∈ d) (h : Build d ms l A) :
    Run N root d [] ms (emptyState V) ↔ A = greedy N l ∧ root ∈ A := by
  obtain ⟨pm,sub⟩ := h.shape
  have nl := pm.symm.nodup nd
  rw [run_iff N sym h nd]
  constructor
  · rintro ⟨v,_⟩
    refine ⟨unique_labels N sym nl (fun y hy => pm.mem_iff.mpr (sub y hy)) ?_,
      (v root hr).1 rfl⟩
    intro z hz
    obtain ⟨_,yes,no⟩ := v z (pm.mem_iff.mp hz)
    exact ⟨yes,fun hn => Classical.byContradiction fun ha => hn (no (by simp [live]) ha)⟩
  · rintro ⟨rfl,hroot⟩
    constructor
    · intro z hz
      have eq := greedy_labels N sym nl z (pm.mem_iff.mpr hz)
      exact ⟨fun e => e.symm ▸ hroot,eq.mp,fun _ hn => Classical.byContradiction fun h => hn (eq.mpr h)⟩
    · funext z; simp [trim,live,emptyState]

theorem weight_eq (sym : ∀ x y, x ∈ N y → y ∈ N x)
    (nd : d.Nodup) (hr : root ∈ d) :
    weight N root d [] (emptyState V) =
      ((orders d.toFinset).filter fun l => root ∈ greedy N l).card := by
  classical
  have pm (l : List V) : l ∈ orders d.toFinset ↔ l.Perm d := by
    rw [mem_orders]
    constructor
    · rintro ⟨nl,h⟩
      exact (List.perm_ext_iff_of_nodup nl nd).mpr fun y => (h y).trans List.mem_toFinset
    · intro h
      exact ⟨h.symm.nodup nd,fun y => h.mem_iff.trans List.mem_toFinset.symm⟩
  let goodOrders := (orders d.toFinset).filter fun l => root ∈ greedy N l
  have build (l) (hl : l ∈ goodOrders) :=
    build_encode nd ((pm l).mp (mem_filter.mp hl).1)
      (A := greedy N l) (fun _ h => ((pm l).mp (mem_filter.mp hl).1).mem_iff.mp (greedy_mem N h))
  unfold weight
  symm
  apply Finset.card_bij (fun l _ => encode d l (greedy N l))
  · intro l hl
    exact (mem_histories N).mpr ((final_run N sym nd hr (build l hl)).mpr
      ⟨rfl,(mem_filter.mp hl).2⟩)
  · intro l hl k hk eq
    have e := congrArg (decode d) eq
    rw [(build l hl).decode_eq,(build k hk).decode_eq] at e
    exact (Prod.mk.inj e).1
  · intro ms hm
    have r := (mem_histories N).mp hm
    obtain ⟨l,A,h⟩ := r.exists_build N
    obtain ⟨rfl,ha⟩ := (final_run N sym nd hr h).mp r
    exact ⟨l,mem_filter.mpr ⟨(pm l).mpr h.shape.1,ha⟩,h.encode_eq nd⟩

theorem weight_probability (sym : ∀ x y, x ∈ N y → y ∈ N x)
    (nd : d.Nodup) (hr : root ∈ d) :
    (weight N root d [] (emptyState V) : ℚ) / d.length.factorial =
      rootProb N root d.toFinset := by
  rw [weight_eq N sym nd hr,rootProb,probability,RsaMoments.orderCount,
    List.toFinset_card_of_nodup nd]


theorem Run.deterministic {s t : State V} (h : Run N root d f ms s)
    (k : Run N root d f ms t) : s = t := by
  induction h generalizing t with
  | nil => cases k; rfl
  | step x m _ _ _ ih =>
    cases k with
    | step _ _ prev _ _ => rw [ih prev]

theorem weight_initial (root : V) (f : List V) :
    weight N root [] f (emptyState V) = 1 := by
  have e : histories N root [] f (emptyState V) = {[]} := by
    ext ms
    rw [mem_histories,mem_singleton]
    constructor
    · intro h; cases h; rfl
    · rintro rfl; exact .nil _
  rw [weight,e,card_singleton]

def leads (root x : V) (d f : List V) (t : State V) (a : State V × Move) :=
  a.2.1 ≤ d.length ∧ guardStep N root x d f (update N d x a.2 a.1) ∧
    trim N (x::d) f (update N d x a.2 a.1) = t

/-- Sum over incoming state/move pairs. Zero-weight predecessors may be omitted. -/
theorem weight_step (root x : V) (d f : List V) (t : State V)
    (incoming : Finset (State V × Move))
    (sound : ∀ a ∈ incoming, leads N root x d f t a)
    (cover : ∀ s m ms, Run N root d (x::f) ms s →
      leads N root x d f t (s,m) → (s,m) ∈ incoming) :
    weight N root (x::d) f t =
      ∑ a ∈ incoming, weight N root d (x::f) a.1 := by
  classical
  unfold weight
  rw [← Finset.card_sigma (σ := fun _ : State V × Move => List Move)]
  symm
  apply Finset.card_bij (fun a _ => a.1.2 :: a.2)
  · rintro ⟨⟨s,m⟩,ms⟩ ha
    obtain ⟨hi,hm⟩ := mem_sigma.mp ha
    obtain ⟨gap,ok,eq⟩ := sound _ hi
    rw [mem_histories,← eq]
    exact .step x m ((mem_histories N).mp hm) gap ok
  · rintro ⟨⟨s,m⟩,ms⟩ ha ⟨⟨u,n⟩,ns⟩ hb eq
    change m::ms = n::ns at eq
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    have e : s = u := Run.deterministic N ((mem_histories N).mp (mem_sigma.mp ha).2)
      ((mem_histories N).mp (mem_sigma.mp hb).2)
    cases e; rfl
  · intro ms hm
    cases (mem_histories N).mp hm with
    | @step _ _ tail s _ m prev gap ok =>
      exact ⟨⟨(s,m),tail⟩,mem_sigma.mpr ⟨cover s m tail prev ⟨gap,ok,rfl⟩,
        (mem_histories N).mpr prev⟩,rfl⟩

end RsaMoments.Frontier
