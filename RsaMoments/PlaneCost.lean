module
public import RsaMoments.Graph
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import RsaMoments.InfiniteClocks
import Mathlib.Tactic.Linarith
public import RsaMoments.Frontier
import all RsaMoments.Frontier
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

public section
namespace RsaMoments.PlaneCost
open Finset Frontier

def inside (r : ℕ) (p : Vertex) : Prop :=
  - (r : ℤ) ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ r ∧
  - (r : ℤ) ≤ p.1 - p.2 ∧ p.1 - p.2 ≤ r

variable {N : Vertex → Finset Vertex} (lat : N = square ∨ N = honeycomb)
include lat

theorem edge {p q : Vertex} (h : q ∈ N p) :
    (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
    (q.1 = p.1 ∧ (q.2 = p.2 + 1 ∨ q.2 = p.2 - 1)) := by
  rcases lat with rfl|rfl <;>
    simp only [square,honeycomb,mem_insert,mem_singleton,Prod.ext_iff] at h
  · tauto
  · split at h <;> tauto

theorem ball (r : ℕ) {p : Vertex} (hp : p ∈ region N origin r) : inside r p := by
  suffices ∀ n k : ℕ, ∀ x, inside k x → p ∈ region N x n → inside (k+n) p by
    simpa using this r 0 origin (by simp [inside,origin]) hp
  intro n
  induction n with
  | zero => intro k x hx h; simp [region] at h; subst x; simpa
  | succ n ih =>
    intro k x hx h
    rw [region,mem_insert] at h
    rcases h with rfl|h
    · unfold inside at *
      omega
    obtain ⟨y,hy,hm⟩ := mem_biUnion.mp h
    have e := edge lat hy
    rw [show k + (n+1) = k+1+n by omega]
    apply ih _ y _ hm
    unfold inside at *
    omega

@[expose] def before (s b : ℤ) (p : Vertex) :=
  p.1+p.2 < s ∨ (p.1+p.2 = s ∧ p.1 ≤ b)

theorem width (r : ℕ) (s b : ℤ) (A : Finset Vertex)
    (cut : ∀ p ∈ A, inside r p ∧ before s b p ∧ ∃ q ∈ N p, ¬ before s b q) :
    A.card ≤ r+2 := by
  have band (p) (hp : p ∈ A) :
      s - 1 - r ≤ 2*p.1 ∧ 2*p.1 ≤ s+r ∧
      ((p.1+p.2 = s ∧ p.1 ≤ b) ∨ (p.1+p.2 = s-1 ∧ b ≤ p.1)) := by
    obtain ⟨hi,hb,q,hq,hn⟩ := cut p hp
    have e := edge lat hq
    unfold before at hb hn
    unfold inside at hi
    omega
  let key := fun p : Vertex => (p.1 - (s-r)/2 + if p.1+p.2 = s then 0 else 1).toNat
  rw [← card_range (r+2)]
  apply card_le_card_of_injOn key
  · intro p hp
    have h := band p hp
    rw [SetLike.mem_coe,mem_range]
    unfold key
    split <;> omega
  · intro p hp q hq eq
    have a := band p hp
    have c := band q hq
    unfold key at eq
    apply Prod.ext <;> split_ifs at eq <;> omega

omit lat in
theorem weight_bound {V : Type} [DecidableEq V] (G : V → Finset V)
    (x : V) (d f : List V) (t : State V) :
    weight G x d f t ≤ 2^d.length * d.length.factorial := by
  classical
  unfold weight histories
  refine (card_filter_le ..).trans ?_
  induction d with
  | nil => simp [choices]
  | cons a d ih =>
    rw [choices]
    refine card_image_le.trans ?_
    rw [card_product,card_product,card_range,card_univ,Fintype.card_bool,
      List.length_cons,pow_succ,Nat.factorial_succ]
    exact (Nat.mul_le_mul_left _ ih).trans (by ring_nf; exact le_rfl)

omit lat
theorem states {x : Vertex} {d f : List Vertex} {M : ℕ}
    (sym : ∀ a b, a ∈ N b → b ∈ N a) (nd : d.Nodup) (len : d.length ≤ M)
    (A : Finset Vertex) (active : ∀ p, p ∈ A ↔ p ∈ d ∧ live N f p)
    (S : Finset (State Vertex)) (reach : ∀ t ∈ S, ∃ ms, Run N x d f ms t) :
    S.card ≤ (4*M)^A.card := by
  classical
  have shape (t : ↥S) : (∀ p ∈ A, (t.val p).rank < M) ∧
      ∀ p ∉ A, t.val p = ⟨0,False,False⟩ := by
    obtain ⟨ms,h⟩ := reach _ t.property
    obtain ⟨l,B,bld⟩ := h.exists_build
    rw [((run_iff N sym bld nd f _).mp h).2]
    constructor
    · intro p hp
      have u := (active p).mp hp
      simp [trim,u,full]
      exact (List.idxOf_lt_length_of_mem (bld.shape.1.mem_iff.mpr u.1)).trans_le
        (bld.shape.1.length_eq.le.trans len)
    · intro p hp
      simp [trim,← active,hp]
  let code : ↥S → (↥A → Fin M × Bool × Bool) := fun t p =>
    (⟨(t.val p).rank,(shape t).1 _ p.property⟩,decide (t.val p).yes,decide (t.val p).hit)
  have inj : Function.Injective code := by
    intro t u eq
    apply Subtype.ext
    funext p
    by_cases hp : p ∈ A
    · have e := congrFun eq ⟨p,hp⟩
      simp only [code,Prod.mk.injEq,Fin.mk.injEq,decide_eq_decide] at e
      cases ht : t.val p
      cases hu : u.val p
      simp [ht,hu] at e
      simp [e]
    · rw [(shape t).2 p hp,(shape u).2 p hp]
  simpa [Fintype.card_fun,mul_comm] using Fintype.card_le_of_injective code inj

open Filter Topology
theorem enclosure {D n : ℕ} (deg : ∀ p, (N p).card ≤ D)
    (sym : ∀ a b, a ∈ N b → b ∈ N a) {L : ℝ}
    (lim : Tendsto (fun i => (rootProb N origin (region N origin i) : ℝ)) atTop (𝓝 L))
    (d : List Vertex) (nd : d.Nodup) (hr : origin ∈ d)
    (cover : region N origin (n+1) ⊆ d.toFinset) :
    dist (((weight N origin d [] (emptyState Vertex) : ℚ) / d.length.factorial : ℚ) : ℝ) L ≤
      (D : ℝ) * ((D-1 : ℕ) : ℝ)^n / (n+2).factorial := by
  rw [weight_probability N sym nd hr]
  apply le_of_tendsto (tendsto_const_nhds.dist lim)
  filter_upwards [eventually_ge_atTop (n+1)] with i hi
  exact region_bound N deg sym n origin cover (region_mono N origin hi)


/-- One group after sorting by destination. Charge one full-width addition per row. -/
def reduceRows (bits : ℕ) : List ℕ → ℕ × ℕ
  | [] => (0,0)
  | a::l => let z := reduceRows bits l; (a+z.1,bits+z.2)

theorem reduceRows_spec (bits : ℕ) (l : List ℕ) :
    reduceRows bits l = (l.sum,l.length*bits) := by
  induction l with
  | nil => simp [reduceRows]
  | cons a l ih => simp [reduceRows,ih,Nat.add_mul,Nat.add_comm]

theorem group_step (root x : Vertex) (d f : List Vertex) (t : State Vertex)
    (rows : List (State Vertex × Move)) (nd : rows.Nodup)
    (sound : ∀ a ∈ rows, leads N root x d f t a)
    (cover : ∀ s m ms, Run N root d (x::f) ms s →
      leads N root x d f t (s,m) → (s,m) ∈ rows)
    (bits : ℕ) :
    reduceRows bits (rows.map fun a => weight N root d (x::f) a.1) =
      (weight N root (x::d) f t,rows.length*bits) := by
  classical
  rw [reduceRows_spec,List.length_map,weight_step N root x d f t rows.toFinset
    (by simpa using sound) (by simpa using cover),List.sum_toFinset _ nd]

theorem layer_cost {M r k : ℕ} (count : k ≤ (4*M)^(r+2))
    (insertCost sortPerRow bits : ℕ) :
    k * (2*M) * (insertCost + sortPerRow + bits) ≤
    (4*M)^(r+2) * (2*M) * (insertCost + sortPerRow + bits) :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ count)

/-- Index n represents radius n+1. -/
noncomputable def twiceError (D n : ℕ) : ℝ :=
  2 * ((D : ℝ) * ((D-1 : ℕ) : ℝ)^n / (n+2).factorial)

theorem least_radius (D : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ n, twiceError D n ≤ ε ∧ ∀ m < n, ε < twiceError D m := by
  classical
  have ht := ((Real.summable_pow_div_factorial ((D-1 : ℕ) : ℝ)).tendsto_atTop_zero).const_mul (D : ℝ)
  rw [mul_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (half_pos he))).exists
  have ex : ∃ i, twiceError D i ≤ ε := by
    refine ⟨n,?_⟩
    unfold twiceError
    rw [mul_comm 2,← le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    apply le_trans _ (le_of_lt hn)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast Nat.factorial_le (Nat.le_add_right n 2))
  exact ⟨Nat.find ex,Nat.find_spec ex,fun _ h => lt_of_not_ge (Nat.find_min ex h)⟩


def patch (r t n : ℕ) : Finset Vertex :=
  (range n ×ˢ range n).image fun ij =>
    ((ij.1 : ℤ) + ij.2 + t - r, (ij.1 : ℤ) - ij.2)

def diamond (r : ℕ) := patch r 0 (r+1) ∪ patch r 1 r

theorem patch_card (r t n : ℕ) : (patch r t n).card = n*n := by
  unfold patch
  rw [card_image_of_injOn,card_product,card_range]
  intro a _ b _ e
  simp only [Prod.mk.injEq] at e
  apply Prod.ext <;> omega

theorem diamond_card (r : ℕ) : (diamond r).card = 1+2*r*(r+1) := by
  unfold diamond
  rw [card_union_of_disjoint,patch_card,patch_card]
  · ring
  rw [disjoint_left]
  intro p h k
  simp only [patch,mem_image,Prod.ext_iff] at h k
  obtain ⟨a,_,ha⟩ := h
  obtain ⟨b,_,hb⟩ := k
  omega

theorem mem_diamond {r : ℕ} {p : Vertex} : p ∈ diamond r ↔ inside r p := by
  simp only [diamond,mem_union,patch,mem_image,mem_product,mem_range,Prod.ext_iff,inside]
  constructor
  · rintro (⟨a,ha,e⟩|⟨a,ha,e⟩) <;> omega
  · intro h
    let a := ((p.1+p.2+r)/2).toNat
    let b := ((p.1-p.2+r)/2).toNat
    by_cases g : (p.1+p.2+r)%2 = 0
    · left; exact ⟨(a,b),by dsimp [a,b]; omega,by dsimp [a,b]; omega⟩
    · right; exact ⟨(a,b),by dsimp [a,b]; omega,by dsimp [a,b]; omega⟩

@[expose] def prior (p q : Vertex) := before (q.1+q.2) q.1 p

instance : DecidableRel prior := fun p q => by simp only [prior,before]; infer_instance
instance : IsTrans Vertex prior := ⟨by intros; unfold prior before at *; omega⟩
instance : Std.Total prior := ⟨by intros; unfold prior before; omega⟩
instance : Std.Antisymm prior := ⟨by intros; unfold prior before at *; apply Prod.ext <;> omega⟩

def scan (r : ℕ) := (diamond r).sort prior

theorem scan_length (r : ℕ) : (scan r).length = 1+2*r*(r+1) := by
  rw [scan,length_sort,diamond_card]

include lat in
theorem scan_width {r : ℕ} {d f : List Vertex} (splitAt : d.reverse ++ f = scan r)
    (A : Finset Vertex) (active : ∀ p, p ∈ A ↔ p ∈ d ∧ live N f p) :
    A.card ≤ r+2 := by
  have ord : (d.reverse ++ f).Pairwise prior := splitAt.symm ▸
    (show (scan r).Pairwise prior from pairwise_sort ..)
  have nd : (d.reverse ++ f).Nodup := by rw [splitAt]; exact sort_nodup ..
  have cross := (List.pairwise_append.mp ord).2.2
  have dis := (List.nodup_append.mp nd).2.2
  cases d with
  | nil =>
    have : A = ∅ := by ext; simp [active]
    simp [this]
  | cons z d =>
    apply width lat r (z.1+z.2) z.1
    intro p hp
    obtain ⟨m,q,hq,e⟩ := (active p).mp hp
    have pm := List.mem_reverse.mpr m
    have zm : z ∈ (z::d).reverse := by simp
    refine ⟨?_,?_,q,e,?_⟩
    · have h := List.mem_append_left f pm
      rw [splitAt,scan,mem_sort] at h
      exact mem_diamond.mp h
    · have o := (List.pairwise_append.mp ord).1
      rw [List.reverse_cons,List.pairwise_append] at o
      rcases List.mem_cons.mp m with rfl|u
      · unfold before; omega
      · exact o.2.2 p (List.mem_reverse.mpr u) z (by simp)
    · intro bad
      have eq := Std.Antisymm.antisymm (r := prior) _ _ (cross _ zm _ hq) bad
      exact dis z zm q hq eq

include lat

theorem symmetric : ∀ a b, a ∈ N b → b ∈ N a := by
  rcases lat with rfl|rfl
  · exact fun _ _ h => square_symm h
  · exact fun _ _ h => honeycomb_symm h

theorem scan_states {r : ℕ} {d f : List Vertex} (cut : d.reverse ++ f = scan r)
    (S : Finset (State Vertex)) (reach : ∀ t ∈ S, ∃ ms, Run N origin d f ms t) :
    S.card ≤ (4*(1+2*r*(r+1)))^(r+2) := by
  classical
  let A := d.toFinset.filter (live N f)
  have h : ∀ p, p ∈ A ↔ p ∈ d ∧ live N f p := by simp [A]
  have nd : (d.reverse ++ f).Nodup := by rw [cut]; exact sort_nodup ..
  have len := congrArg List.length cut
  rw [List.length_append,List.length_reverse,scan_length] at len
  exact (states (symmetric lat) (by simpa using (List.nodup_append.mp nd).1)
    (M := 1+2*r*(r+1)) (by omega) A h S reach).trans
    (Nat.pow_le_pow_right (by positivity) (scan_width lat cut A h))

open MeasureTheory
open scoped ENNReal

noncomputable def center (G : Vertex → Finset Vertex) (r : ℕ) : ℝ :=
  let d := (scan r).reverse
  (((weight G origin d [] (emptyState Vertex) : ℚ) / d.length.factorial : ℚ) : ℝ)

theorem clock_interval {Ω : Type*} [MeasurableSpace Ω] (T : Vertex → Ω → ℝ)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : ∀ l : List Vertex, l.Nodup →
      μ {w | l.Pairwise (fun x y => T x w < T y w)} =
        (↑(Nat.factorial l.length) : ℝ≥0∞)⁻¹)
    (hm : ∀ x, Measurable (T x)) {D : ℕ} (deg : ∀ p, (N p).card ≤ D)
    {ε : ℝ} (he : 0 < ε) :
    ∃ n, (∀ m < n, ε < twiceError D m) ∧
      let c := center N (n+1)
      let δ := twiceError D n / 2
      μ.real {w | accepts N T w origin} ∈ Set.Icc (c-δ) (c+δ) ∧
      (c+δ) - (c-δ) ≤ ε := by
  obtain ⟨n,hn,minimal⟩ := least_radius D he
  refine ⟨n,minimal,?_⟩
  have lim := clock_limit N T μ law hm deg (symmetric lat) origin (region N origin)
    (fun r => (eventually_ge_atTop r).mono fun _ h => region_mono N origin h)
  have b : dist (center N (n+1)) (μ.real {w | accepts N T w origin}) ≤ twiceError D n / 2 := by
    unfold twiceError
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    apply enclosure deg (symmetric lat) lim (scan (n+1)).reverse
    · rw [List.nodup_reverse]; exact sort_nodup ..
    · simp [scan,mem_diamond,inside,origin]; omega
    · intro p hp
      simpa [scan,mem_diamond] using ball lat (n+1) hp
  rw [Real.dist_eq,abs_le] at b
  dsimp only [Set.mem_Icc]
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩


omit lat
open Real

theorem log_lower {D k : ℕ} (hd : 2 ≤ D) (hu : D ≤ 4)
    {ε : ℝ} (he : 0 < ε) (prev : ε < twiceError D k) :
    let r : ℝ := ↑(k+2 : ℕ)
    r * log r - 12*r ≤ log (1/ε) := by
  have dp : (0:ℝ) < D := by positivity
  have dm : (0:ℝ) < ((D-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < D-1 by omega)
  have h := Real.log_le_log he prev.le
  unfold twiceError at h
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_div (by positivity) (by positivity),
    Real.log_mul dp.ne' (by positivity),Real.log_pow] at h
  have st := Stirling.le_log_factorial_stirling (n := k+2) (by omega)
  have l1 := Real.log_nonneg (show (1:ℝ) ≤ ↑(k+2 : ℕ) by exact_mod_cast (by omega : 1 ≤ k+2))
  have l2 := Real.log_nonneg (show (1:ℝ) ≤ 2*Real.pi by linarith [Real.two_le_pi])
  have d4 : (D : ℝ) ≤ 4 := by exact_mod_cast hu
  have d3 : ((D-1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show D-1 ≤ 3 by omega)
  have l3 := mul_le_mul_of_nonneg_left ((Real.log_le_self dm.le).trans d3) (Nat.cast_nonneg (α := ℝ) k)
  dsimp only
  rw [one_div,Real.log_inv]
  push_cast at st l1 ⊢
  linarith [Real.log_le_self dp.le,Real.log_le_self (by norm_num : (0:ℝ) ≤ 2),
    Nat.cast_nonneg (α := ℝ) k]

theorem log_budget {r C : ℕ} (hr : 1 ≤ r) :
    Real.log (((4*(1+2*r*(r+1)))^(r+C) : ℕ) : ℝ) ≤
      2*(r:ℝ)*Real.log r + (20+22*C)*r := by
  have a : (1:ℝ) ≤ r := by exact_mod_cast hr
  have b : (0:ℝ) < r := by positivity
  have h := Real.log_le_log (show (0:ℝ) < 4*(1+2*(r:ℝ)*(r+1)) by positivity)
    (show (4:ℝ)*(1+2*(r:ℝ)*(r+1)) ≤ 20*(r:ℝ)^2 by nlinarith)
  rw [Real.log_mul (x := 20) (by norm_num) (by positivity),Real.log_pow] at h
  push_cast at h ⊢
  rw [Real.log_pow]
  push_cast
  have t := mul_le_mul_of_nonneg_left h (show 0 ≤ (r:ℝ)+C by positivity)
  have u := mul_le_mul_of_nonneg_left (Real.log_le_self (by norm_num : (0:ℝ) ≤ 20))
    (show 0 ≤ (r:ℝ)+C by positivity)
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_self b.le) (Nat.cast_nonneg (α := ℝ) C),
    mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) C)]


theorem small_cutoff {D : ℕ} (hd : 2 ≤ D) (K : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n ≤ K, δ ≤ twiceError D n := by
  have pos (n : ℕ) : 0 < twiceError D n := by
    have dm : 0 < D-1 := by omega
    unfold twiceError
    positivity
  induction K with
  | zero => exact ⟨_,pos 0,by intro n h; obtain rfl := Nat.eq_zero_of_le_zero h; exact le_rfl⟩
  | succ k ih =>
    obtain ⟨δ,p,h⟩ := ih
    refine ⟨min δ (twiceError D (k+1)),lt_min p (pos _),?_⟩
    intro n hn
    rcases Nat.eq_or_lt_of_le hn with rfl|lt
    · exact min_le_right ..
    · exact (min_le_left ..).trans (h n (by omega))

theorem budget_exponent {D : ℕ} (hd : 2 ≤ D) (hu : D ≤ 4) (C : ℕ)
    {η : ℝ} (hp : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ n, twiceError D n ≤ ε → (∀ m < n, ε < twiceError D m) →
      ∀ cost : ℕ, cost ≤ (4*(1+2*(n+1)*(n+1+1)))^(n+1+C) →
        (cost : ℝ) ≤ (1/ε) ^ (2+η) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (Real.exp ((44+22*C+12*η)/η))
  obtain ⟨δ,p,h⟩ := small_cutoff hd K
  refine ⟨δ,p,?_⟩
  intro ε he small n hn prev cost hc
  have nk : K < n := by
    by_contra! le
    exact (not_lt_of_ge ((h n le).trans hn)) small
  cases n with
  | zero => omega
  | succ k =>
    let r := k+2
    have rp : 1 ≤ r := by unfold r; omega
    have big : (K : ℝ) < (r : ℝ) := by exact_mod_cast (show K < r by unfold r; omega)
    have l := (Real.lt_log_iff_exp_lt (show 0 < (r:ℝ) by positivity)).mpr (hK.trans big)
    have e := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hp).mp l).le (Nat.cast_nonneg (α := ℝ) r)
    have lo : (r:ℝ)*log r - 12*r ≤ log (1/ε) := log_lower hd hu he (prev k (by omega))
    refine le_trans (Nat.cast_le.mpr hc) ?_
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_rpow (by positivity)]
    refine (log_budget (C := C) rp).trans ?_
    linarith only [e,mul_le_mul_of_nonneg_left lo (show 0 ≤ 2+η by positivity)]


theorem scan_weight {r : ℕ} {d f : List Vertex} (cut : d.reverse ++ f = scan r)
    (t : State Vertex) :
    let M := 1+2*r*(r+1)
    weight N origin d f t ≤ 2^M * M.factorial := by
  have len := congrArg List.length cut
  rw [List.length_append,List.length_reverse,scan_length] at len
  have h : d.length ≤ 1+2*r*(r+1) := by omega
  exact (weight_bound N origin d f t).trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) (Nat.factorial_le h))

theorem log_upper {D n : ℕ} (hd : 2 ≤ D) {ε : ℝ} (he : 0 < ε)
    (ok : twiceError D n ≤ ε) :
    let r : ℝ := ↑(n+1 : ℕ)
    log (1/ε) ≤ r * log r + 5*r := by
  let r := n+1
  have a : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by unfold r; omega)
  have b : (0:ℝ) < r := by linarith
  have d : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  have u : (1:ℝ) ≤ ((D-1 : ℕ):ℝ) := by exact_mod_cast (show 1 ≤ D-1 by omega)
  have v : 1 ≤ (D:ℝ)*((D-1 : ℕ):ℝ)^n := one_le_mul_of_one_le_of_one_le d (one_le_pow₀ u)
  have h : 1/ε ≤ ((r+1).factorial : ℝ) := by
    rw [div_le_iff₀ he,mul_comm]
    unfold twiceError at ok
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at ok
    exact le_trans (by linarith : 1 ≤ 2*((D:ℝ)*((D-1 : ℕ):ℝ)^n)) ok
  have p : ((r+1).factorial : ℝ) ≤ ((r:ℝ)+1)^(r+1) := by
    exact_mod_cast Nat.factorial_le_pow (r+1)
  have q := Real.log_le_log (by positivity) (h.trans p)
  rw [Real.log_pow] at q
  push_cast at q
  have w := Real.log_le_log (by positivity : (0:ℝ) < r+1)
    (show (r:ℝ)+1 ≤ 2*r by linarith)
  rw [Real.log_mul (by norm_num) b.ne'] at w
  have z : log ((r:ℝ)+1) ≤ 2 + log r := by linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 2)]
  change log (1/ε) ≤ (r:ℝ)*log r + 5*r
  linarith [mul_le_mul_of_nonneg_left z (show (0:ℝ) ≤ r+1 by positivity),Real.log_le_self b.le]

end RsaMoments.PlaneCost
