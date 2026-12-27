module
public import RsaMoments.Limit
import all RsaMoments.Limit
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

public section
namespace RsaMoments
variable {V Ω : Type*} (N : V → Finset V) (T : V → Ω → ℝ)

def falls (w : Ω) : ℕ → V → Prop
  | 0, _ => True
  | n+1, x => ∃ y ∈ N x, T y w < T x w ∧ falls w n y

def trial (w : Ω) : ℕ → V → Prop
  | 0, _ => False
  | n+1, x => ∀ y ∈ N x, T y w < T x w → ¬ trial w n y

def accepts (w : Ω) (x : V) := ∃ n, ¬ falls N T w n x ∧ trial N T w n x

theorem falls_sub (M : V → Finset V) (sub : ∀ x, M x ⊆ N x)
    (w : Ω) (n : ℕ) (x : V) : falls M T w n x → falls N T w n x := by
  induction n generalizing x with
  | zero => exact id
  | succ n ih =>
    rintro ⟨y,h,e,p⟩
    exact ⟨y,sub x h,e,ih y p⟩

theorem trial_stable (w : Ω) (n m : ℕ) (x : V) (h : ¬ falls N T w n x)
    (le : n ≤ m) : trial N T w n x ↔ trial N T w m x := by
  induction n generalizing x m with
  | zero => exact (h trivial).elim
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [trial]
      exact forall_congr' fun y => forall_congr' fun hy => forall_congr' fun e =>
        not_congr (ih m y (fun p => h ⟨y,hy,e,p⟩) (by omega))

theorem accepts_trial (w : Ω) (n : ℕ) (x : V) (h : ¬ falls N T w n x) :
    accepts N T w x ↔ trial N T w n x := by
  refine ⟨?_,fun p => ⟨n,h,p⟩⟩
  rintro ⟨m,k,p⟩
  exact (trial_stable N T w n (max n m) x h (le_max_left ..)).mpr
    ((trial_stable N T w m _ x k (le_max_right n m)).mp p)

theorem accepts_iff (w : Ω) (x : V) (h : ∃ n, ¬ falls N T w n x) :
    accepts N T w x ↔ ∀ y ∈ N x, T y w < T x w → ¬ accepts N T w y := by
  obtain ⟨_|n,h⟩ := h
  · exact (h trivial).elim
  rw [accepts_trial N T w _ x h, trial]
  exact forall_congr' fun y => forall_congr' fun hy => forall_congr' fun e =>
    not_congr (accepts_trial N T w n y (fun p => h ⟨y,hy,e,p⟩)).symm

theorem measurable_accepts [Countable V] [MeasurableSpace Ω] (hm : ∀ x, Measurable (T x)) (x : V) :
    MeasurableSet {w | accepts N T w x} := by
  have both (n : ℕ) (z : V) : MeasurableSet {w | falls N T w n z} ∧
      MeasurableSet {w | trial N T w n z} := by
    induction n generalizing z with
    | zero => simp [falls, trial]
    | succ n ih =>
      classical
      constructor
      · simp only [falls, Set.ofPred_exists, Set.ofPred_and]
        exact MeasurableSet.iUnion fun y => (MeasurableSet.const _).inter
          ((measurableSet_lt (hm y) (hm z)).inter (ih y).1)
      · simp only [trial, imp_iff_not_or, Set.ofPred_forall, Set.ofPred_or]
        exact MeasurableSet.iInter fun y => (MeasurableSet.iInter fun _ => MeasurableSet.const False).union
          ((measurableSet_lt (hm y) (hm z)).compl.union (ih y).2.compl)
  simp only [accepts, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n => (both n x).1.compl.inter (both n x).2

theorem falls_route [DecidableEq V] (w : Ω) (n : ℕ) (x : V)
    (h : falls N T w n x) (A : Finset V)
    (ha : ∀ y ∈ N x, T y w < T x w → y ∈ A) :
    ∃ p ∈ routes N x A n, p.reverse.Pairwise (fun a b => T a w < T b w) ∧
      ∀ z ∈ p, T z w ≤ T x w := by
  induction n generalizing x A with
  | zero => exact ⟨[x],by simp [routes],by simp,by simp⟩
  | succ n ih =>
    obtain ⟨y,hy,e,q⟩ := h
    obtain ⟨p,hp,ord,b⟩ := ih y q ((N y).erase x) fun z hz ez =>
      Finset.mem_erase.mpr ⟨by rintro rfl; exact (lt_asymm e ez),hz⟩
    refine ⟨x::p, ?_, ?_, ?_⟩
    · rw [routes]
      exact Finset.mem_biUnion.mpr ⟨y,ha y hy e,Finset.mem_image_of_mem _ hp⟩
    · rw [List.reverse_cons, List.pairwise_append]
      exact ⟨ord,by simp,fun a ha b' hb => by
        simp at hb
        subst b'
        exact (b a (List.mem_reverse.mp ha)).trans_lt e⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact le_rfl
      · exact (b z hz).trans e.le

open MeasureTheory
open scoped ENNReal
variable [MeasurableSpace Ω] (μ : Measure Ω)
    (law : ∀ l : List V, l.Nodup →
      μ {w | l.Pairwise (fun x y => T x w < T y w)} =
        (↑(Nat.factorial l.length) : ℝ≥0∞)⁻¹)

include law in
theorem falls_bound [DecidableEq V] {d : ℕ} (deg : ∀ x, (N x).card ≤ d)
    (sym : ∀ x y, x ∈ N y → y ∈ N x) (n : ℕ) (x : V) :
    μ {w | falls N T w (n+1) x} ≤
      ↑(d * (d-1)^n) * (↑(n+2).factorial : ℝ≥0∞)⁻¹ := by
  let S := routes N x (N x) (n+1)
  let E := fun p : List V => {w | p.reverse.Pairwise (fun a b => T a w < T b w)}
  calc
    _ ≤ μ (⋃ p ∈ S, E p) := measure_mono fun w hw => by
      obtain ⟨p,hp,o,_⟩ := falls_route N T w _ x hw (N x) fun _ h _ => h
      exact Set.mem_iUnion₂.mpr ⟨p,hp,o⟩
    _ ≤ ∑ p ∈ S, μ (E p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _p ∈ S, (↑(n+2).factorial : ℝ≥0∞)⁻¹ := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases h : E p = ∅
      · simp [h]
      obtain ⟨w,hw⟩ := Set.nonempty_iff_ne_empty.mpr h
      have nd : p.reverse.Nodup := List.Pairwise.imp
        (fun {a b} (e : T a w < T b w) eq => by subst b; exact lt_irrefl _ e) hw
      unfold E
      rw [law _ nd, List.length_reverse, routes_length N hp]
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((routes_bound N deg sym n x _ le_rfl).trans
        (Nat.mul_le_mul_right _ (deg x)))) (by positivity)

open Filter Topology
include law in
theorem ae_stops [Countable V] [DecidableEq V] [IsProbabilityMeasure μ]
    {d : ℕ} (deg : ∀ x, (N x).card ≤ d)
    (sym : ∀ x y, x ∈ N y → y ∈ N x) :
    ∀ᵐ w ∂μ, ∀ x, ∃ n, ¬ falls N T w n x := by
  rw [ae_all_iff]
  intro x
  rw [ae_iff]
  let B := {w | ¬ ∃ n, ¬ falls N T w n x}
  change μ B = 0
  suffices hh : (μ B).toReal = 0 from (ENNReal.toReal_eq_zero_iff _ |>.mp hh).resolve_right (measure_ne_top μ B)
  have ht := (Real.summable_pow_div_factorial ((d-1 : ℕ) : ℝ)).tendsto_atTop_zero.const_mul (d : ℝ)
  rw [mul_zero] at ht
  refine le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun n => ?_)) ENNReal.toReal_nonneg
  have hb := (measure_mono (μ := μ) (show B ⊆ {w | falls N T w (n+1) x} from
    fun w h => Classical.byContradiction fun k => h ⟨_,k⟩)).trans (falls_bound N T μ law deg sym n x)
  have hr := ENNReal.toReal_mono (by finiteness) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_pow, ← div_eq_mul_inv] at hr
  rw [← mul_div_assoc]
  exact hr.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.factorial_le (Nat.le_add_right n 2)))

variable [DecidableEq V]
open Finset

omit [MeasurableSpace Ω] in
theorem agrees (sym : ∀ x y, x ∈ N y → y ∈ N x)
    (w : Ω) (s : Finset V) (l : List V) (hl : l ∈ orders s)
    (o : l.Pairwise (fun a b => T a w < T b w))
    (n : ℕ) (x : V) (h : ¬ falls N T w n x) (sub : region N x n ⊆ s) :
    accepts N T w x ↔ x ∈ greedy N l := by
  induction n generalizing x with
  | zero => exact (h trivial).elim
  | succ n ih =>
    rw [accepts_iff N T w x ⟨_,h⟩]
    rw [region] at sub
    have aux (y) (hy : y ∈ N x) (e : T y w < T x w) :=
      ih y (fun p => h ⟨y,hy,e,p⟩) (fun _ hz => sub (mem_insert_of_mem
        (mem_biUnion.mpr ⟨y,hy,hz⟩)))
    constructor
    · intro a
      by_contra b
      obtain ⟨y,hy,k,p⟩ := blocker N ((mem_orders.mp hl).2 x |>.mpr
        (sub (mem_insert_self ..))) b
      have e : T y w < T x w := by simpa using o.sublist p
      exact a y (sym _ _ k) e ((aux y (sym _ _ k) e).mpr hy)
    · intro a y hy e b
      exact greedy_independent N sym l x a y ((aux y hy e).mp b)
        (by intro eq; subst y; exact lt_irrefl _ e) hy

def sortedEvent (l : List V) := {w | l.Pairwise (fun a b => T a w < T b w)}

omit [DecidableEq V] in
theorem sorted_meas (hm : ∀ x, Measurable (T x)) (l : List V) :
    MeasurableSet (sortedEvent T l) := by
  induction l with
  | nil => simp [sortedEvent]
  | cons a l ih =>
    simp only [sortedEvent, List.pairwise_cons, Set.ofPred_and]
    apply MeasurableSet.inter _ ih
    clear ih
    induction l with
    | nil => simp
    | cons b l ih =>
      simp only [List.forall_mem_cons, Set.ofPred_and]
      exact (measurableSet_lt (hm a) (hm b)).inter ih


include law in
theorem order_mass [IsProbabilityMeasure μ] (hm : ∀ x, Measurable (T x))
    (s : Finset V) (u : Finset (List V)) (hu : u ⊆ orders s) :
    μ.real (⋃ l ∈ u, sortedEvent T l) = (u.card : ℝ) / (orders s).card := by
  have perm (l) (hl : l ∈ u) : l.Perm s.toList := by
    simpa [orders,List.mem_permutations] using hu hl
  have dis : Set.PairwiseDisjoint (↑u) (sortedEvent T) := by
    intro l hl k hk ne
    apply Set.disjoint_left.mpr
    intro w a b
    exact ne (List.Perm.eq_of_pairwise (le := fun i j => T i w < T j w)
      (fun _ _ _ _ e f => (lt_asymm e f).elim) a b
      ((perm l hl).trans (perm k hk).symm))
  rw [measureReal_biUnion_finset dis (fun l _ => sorted_meas T hm l), orderCount]
  simp_rw [div_eq_mul_inv]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro l hl
  unfold Measure.real sortedEvent
  rw [law l (mem_orders.mp (hu hl)).1, (perm l hl).length_eq, length_toList,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]


variable [IsProbabilityMeasure μ] (hm : ∀ x, Measurable (T x))

def finiteAccept (x : V) (s : Finset V) :=
  ⋃ l ∈ (orders s).filter (fun l => x ∈ greedy N l), sortedEvent T l

include law hm in
theorem finite_mass (x : V) (s : Finset V) :
    μ.real (finiteAccept N T x s) = (rootProb N x s : ℝ) := by
  unfold finiteAccept rootProb probability
  rw [order_mass T μ law hm s _ (filter_subset ..)]
  push_cast
  rfl

include law hm in
theorem clock_limit {d : ℕ} (deg : ∀ x, (N x).card ≤ d)
    (sym : ∀ x y, x ∈ N y → y ∈ N x) (x : V)
    (S : ℕ → Finset V) (large : ∀ r, ∀ᶠ i in atTop, region N x r ⊆ S i) :
    Tendsto (fun i => (rootProb N x (S i) : ℝ)) atTop
      (𝓝 (μ.real {w | accepts N T w x})) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have ht := (Real.summable_pow_div_factorial ((d-1 : ℕ) : ℝ)).tendsto_atTop_zero.const_mul (d : ℝ)
  rw [mul_zero] at ht
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds he)).exists
  let B := {w | falls N T w (n+1) x}
  have hb : μ.real B < ε := by
    have hr := ENNReal.toReal_mono (by finiteness) (falls_bound N T μ law deg sym n x)
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_pow, ← div_eq_mul_inv] at hr
    refine lt_of_le_of_lt hr (lt_of_le_of_lt ?_ hn)
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast Nat.factorial_le (Nat.le_add_right n 2))
  filter_upwards [large (n+1)] with i sub
  let U := ⋃ l ∈ orders (S i), sortedEvent T l
  have null : μ.real Uᶜ = 0 := by
    have m : MeasurableSet U := MeasurableSet.biUnion (orders (S i)).countable_toSet
      fun l _ => sorted_meas T hm l
    rw [probReal_compl_eq_one_sub m]
    unfold U
    rw [order_mass T μ law hm (S i) _ le_rfl, orderCount, div_self (by positivity), sub_self]
  let A := {w | accepts N T w x}
  let F := finiteAccept N T x (S i)
  have eq (w) (b : w ∉ B) (u : w ∈ U) : w ∈ F ↔ w ∈ A := by
    constructor
    · intro f
      obtain ⟨l,h,o⟩ := Set.mem_iUnion₂.mp f
      obtain ⟨hl,g⟩ := mem_filter.mp h
      exact (agrees N T sym w _ l hl o _ x b sub).mpr g
    · intro a
      obtain ⟨l,h,o⟩ := Set.mem_iUnion₂.mp u
      exact Set.mem_iUnion₂.mpr ⟨l,mem_filter.mpr
        ⟨h,(agrees N T sym w _ l h o _ x b sub).mp a⟩,o⟩
  have bound (P Q : Set Ω) (h : ∀ w, w ∉ B → w ∈ U → w ∈ P → w ∈ Q) :
      μ.real P - μ.real Q < ε := by
    have inc : P ⊆ (Q ∪ B) ∪ Uᶜ := by
      intro w p
      by_cases b : w ∈ B
      · exact Or.inl (Or.inr b)
      by_cases u : w ∈ U
      · exact Or.inl (Or.inl (h w b u p))
      exact Or.inr u
    have r := (measureReal_mono (μ := μ) inc).trans (measureReal_union_le _ _)
    rw [null,add_zero] at r
    linarith [r.trans (measureReal_union_le Q B)]
  rw [← finite_mass N T μ law hm, Real.dist_eq, abs_lt]
  exact ⟨by linarith [bound A F fun w b u => (eq w b u).mpr],
    bound F A fun w b u => (eq w b u).mp⟩

theorem clock_error_zero (d : ℕ) :
    Tendsto (fun n : ℕ => (d : ℝ) * ((d-1 : ℕ) : ℝ)^n / (n+2).factorial)
      atTop (𝓝 0) := by
  have ht := (Real.summable_pow_div_factorial ((d-1 : ℕ) : ℝ)).tendsto_atTop_zero.const_mul (d : ℝ)
  rw [mul_zero] at ht
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) ht
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by exact_mod_cast Nat.factorial_le (Nat.le_add_right n 2))

include law in
theorem ae_stops_after_deletions [Countable V] {d : ℕ} (deg : ∀ x, (N x).card ≤ d)
    (sym : ∀ x y, x ∈ N y → y ∈ N x) :
    ∀ᵐ w ∂μ, ∀ x, ∃ n, ∀ M : V → Finset V, (∀ y, M y ⊆ N y) → ¬ falls M T w n x := by
  filter_upwards [ae_stops N T μ law deg sym] with w h
  intro x
  obtain ⟨n,k⟩ := h x
  exact ⟨n,fun M sub p => k (falls_sub N T M sub w n x p)⟩

include hm in
theorem measurable_finiteAccept (x : V) (s : Finset V) :
    MeasurableSet (finiteAccept N T x s) :=
  MeasurableSet.biUnion ((orders s).filter (fun l => x ∈ greedy N l)).countable_toSet fun l _ => sorted_meas T hm l

end RsaMoments
