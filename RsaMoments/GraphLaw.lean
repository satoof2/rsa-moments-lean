module

public import RsaMoments.Law
import all RsaMoments.Law
public import RsaMoments.Moments
import all RsaMoments.Deletion
import all RsaMoments.Greedy
public import RsaMoments.InfiniteClocks
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Constructions

public section
namespace RsaMoments.GraphLaw

open Finset Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section

variable {V : Type*} [DecidableEq V]

/-! ### Boundary growth and product upper bound on history counts -/

theorem boundary_insert_le (N : V → Finset V) {d : ℕ}
    (deg : ∀ v, (N v).card ≤ d) (sym : ∀ u v, u ∈ N v → v ∈ N u)
    (hd : 2 ≤ d) {s : Finset V} {v : V} (hv : v ∈ boundary N s) :
    (boundary N (insert v s)).card ≤ (boundary N s).card + (d - 2) := by
  obtain ⟨⟨u, hu, huv⟩, hvnot⟩ := mem_boundary.mp hv
  have hsub : boundary N (insert v s) ⊆ (boundary N s).erase v ∪ (N v \ s) := by
    intro w hw
    obtain ⟨⟨z, hz, hwz⟩, hwnot⟩ := mem_boundary.mp hw
    simp only [mem_insert, not_or] at hz hwnot
    rcases hz with rfl | hzs
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hwz, hwnot.2⟩)
    · exact mem_union_left _ (mem_erase.mpr ⟨hwnot.1, mem_boundary.mpr ⟨⟨z, hzs, hwz⟩, hwnot.2⟩⟩)
  have hNv : N v \ s ⊆ (N v).erase u := by
    intro w hw
    obtain ⟨hwv, hws⟩ := mem_sdiff.mp hw
    exact mem_erase.mpr ⟨fun heq => hws (heq ▸ hu), hwv⟩
  have h1 : ((boundary N s).erase v).card = (boundary N s).card - 1 := card_erase_of_mem hv
  have h2 : (N v \ s).card ≤ d - 1 := by
    calc (N v \ s).card ≤ ((N v).erase u).card := card_le_card hNv
      _ = (N v).card - 1 := card_erase_of_mem (sym v u huv)
      _ ≤ d - 1 := Nat.sub_le_sub_right (deg v) 1
  have hpos : 1 ≤ (boundary N s).card := card_pos.mpr ⟨v, hv⟩
  have hcard : (boundary N (insert v s)).card ≤
      ((boundary N s).erase v).card + (N v \ s).card :=
    (card_le_card hsub).trans (card_union_le _ _)
  omega

theorem historyCount_le_prod (N : V → Finset V) {d : ℕ}
    (deg : ∀ v, (N v).card ≤ d) (sym : ∀ u v, u ∈ N v → v ∈ N u)
    (hd : 2 ≤ d) (s : Finset V) (b : ℕ) (hb : (boundary N s).card ≤ b) (i : ℕ) :
    historyCount N s i ≤ ∏ h ∈ range i, (b + h * (d - 2)) := by
  induction i generalizing s b with
  | zero => simp [historyCount]
  | succ i ih =>
    rw [historyCount, prod_range_succ']
    simp only [zero_mul, add_zero]
    calc ∑ v ∈ boundary N s, historyCount N (insert v s) i
        ≤ ∑ _v ∈ boundary N s, ∏ h ∈ range i, (b + (h + 1) * (d - 2)) := by
          refine sum_le_sum fun v hv => ?_
          have hbv : (boundary N (insert v s)).card ≤ b + (d - 2) :=
            (boundary_insert_le N deg sym hd hv).trans (Nat.add_le_add_right hb _)
          refine (ih (insert v s) (b + (d - 2)) hbv).trans_eq ?_
          refine prod_congr rfl fun h _ => ?_
          ring
      _ = (boundary N s).card * ∏ h ∈ range i, (b + (h + 1) * (d - 2)) := by
          rw [sum_const, smul_eq_mul]
      _ ≤ (∏ h ∈ range i, (b + (h + 1) * (d - 2))) * b := by
          rw [mul_comm]
          exact Nat.mul_le_mul_left _ hb

theorem historyCount_le_cap (N : V → Finset V) {d : ℕ}
    (deg : ∀ v, (N v).card ≤ d) (sym : ∀ u v, u ∈ N v → v ∈ N u)
    (hd : 2 ≤ d) (x : V) (i : ℕ) :
    ((historyCount N {x} i : ℕ) : ℝ) ≤ Law.cap d i := by
  have hb : (boundary N {x}).card ≤ d := by
    calc (boundary N {x}).card = (N x \ {x}).card := by simp [boundary]
      _ ≤ (N x).card := card_le_card sdiff_subset
      _ ≤ d := deg x
  have hnat := historyCount_le_prod N deg sym hd {x} d hb i
  have hcast : (((∏ h ∈ range i, (d + h * (d - 2)) : ℕ) : ℝ)) = Law.cap d i := by
    unfold Law.cap
    push_cast
    refine prod_congr rfl fun h _ => ?_
    rw [Nat.cast_sub hd]
    norm_num
  rw [← hcast]
  exact_mod_cast hnat

theorem historyCount_mono {M N : V → Finset V} (hsub : ∀ v, M v ⊆ N v)
    (s : Finset V) (i : ℕ) :
    historyCount M s i ≤ historyCount N s i := by
  induction i generalizing s with
  | zero => simp [historyCount]
  | succ i ih =>
    rw [historyCount, historyCount]
    have hbd : boundary M s ⊆ boundary N s := by
      intro w hw
      obtain ⟨⟨v, hv, hvw⟩, hwnot⟩ := mem_boundary.mp hw
      exact mem_boundary.mpr ⟨⟨v, hv, hsub v hvw⟩, hwnot⟩
    exact (sum_le_sum fun v _ => ih (insert v s)).trans (sum_le_sum_of_subset hbd)

theorem factorialMoment_le_historyCount (N : V → Finset V)
    (sym : ∀ u v, u ∈ N v → v ∈ N u) (D : Finset V) (x : V) (i : ℕ) :
    (factorialMoment N D x i : ℝ) ≤ (historyCount N {x} i : ℝ) := by
  rw [factorialMoment_finite N sym]
  exact_mod_cast historyCount_mono (fun v => inter_subset_left) {x} i

theorem factorialMoment_le_cap (N : V → Finset V) {d : ℕ}
    (deg : ∀ v, (N v).card ≤ d) (sym : ∀ u v, u ∈ N v → v ∈ N u)
    (hd : 2 ≤ d) (D : Finset V) (x : V) (i : ℕ) :
    (factorialMoment N D x i : ℝ) ≤ Law.cap d i :=
  (factorialMoment_le_historyCount N sym D x i).trans (historyCount_le_cap N deg sym hd x i)

/-! ### Finite domain deletion distribution -/

@[expose] def domainMass (N : V → Finset V) (D : Finset V) (x : V) : Law.Mass :=
  fun j => (((orders (D.erase x)).filter fun l => J N x l = j).card : ℝ) /
    ((orders (D.erase x)).card : ℝ)

private theorem scan_snd_length_le (N : V → Finset V) (l : List V) (B S : Finset V) :
    (scan N B S l).2.length ≤ l.length := by
  induction l generalizing B S with
  | nil => simp [scan]
  | cons a l ih =>
    rw [scan]
    split_ifs
    · exact (ih B S).trans (Nat.le_succ _)
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (ih B (S ∪ N a))
    · exact (ih (B ∪ N a) S).trans (Nat.le_succ _)

private theorem J_le_card (N : V → Finset V) {D : Finset V} {x : V} {l : List V}
    (hl : l ∈ orders (D.erase x)) :
    J N x l ≤ (D.erase x).card := by
  unfold J deletions
  have hlen : l.length = (D.erase x).card := by
    obtain ⟨hd, hm⟩ := mem_orders.mp hl
    rw [← List.toFinset_card_of_nodup hd, show l.toFinset = D.erase x by ext; simp [hm]]
  exact (scan_snd_length_le N l ∅ (N x)).trans_eq hlen

private theorem orders_card_pos (s : Finset V) : 0 < (orders s).card :=
  card_pos.mpr ⟨s.toList, mem_orders.mpr ⟨nodup_toList _, fun _ => mem_toList⟩⟩

theorem domainMass_nonneg (N : V → Finset V) (D : Finset V) (x : V) (j : ℕ) :
    0 ≤ domainMass N D x j := by
  unfold domainMass
  positivity

theorem domainMass_le_one (N : V → Finset V) (D : Finset V) (x : V) (j : ℕ) :
    domainMass N D x j ≤ 1 := by
  unfold domainMass
  rw [div_le_one (by exact_mod_cast orders_card_pos (D.erase x))]
  exact_mod_cast card_filter_le _ _

theorem domainMass_eq_zero_of_gt (N : V → Finset V) (D : Finset V) (x : V) {j : ℕ}
    (hj : (D.erase x).card < j) :
    domainMass N D x j = 0 := by
  unfold domainMass
  have hempty : ((orders (D.erase x)).filter fun l => J N x l = j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨ho, he⟩ := mem_filter.mp hl
    have hle := J_le_card N ho
    omega
  simp [hempty]

private theorem domainMass_sum_eq (N : V → Finset V) (D : Finset V) (x : V) (f : ℕ → ℝ) :
    ∑ j ∈ range ((D.erase x).card + 1), domainMass N D x j * f j =
    (∑ l ∈ orders (D.erase x), f (J N x l)) / ((orders (D.erase x)).card : ℝ) := by
  rw [sum_div]
  have hfib := sum_fiberwise_of_maps_to (s := orders (D.erase x))
    (t := range ((D.erase x).card + 1)) (g := J N x)
    (fun l hl => mem_range.mpr (Nat.lt_succ_of_le (J_le_card N hl)))
    (fun l => f (J N x l) / ((orders (D.erase x)).card : ℝ))
  rw [← hfib]
  refine sum_congr rfl fun j _ => ?_
  unfold domainMass
  have hconst : ∑ l ∈ (orders (D.erase x)).filter (fun l => J N x l = j),
      f (J N x l) / ((orders (D.erase x)).card : ℝ) =
      ∑ _l ∈ (orders (D.erase x)).filter (fun l => J N x l = j),
      f j / ((orders (D.erase x)).card : ℝ) :=
    sum_congr rfl fun l hl => by rw [(mem_filter.mp hl).2]
  rw [hconst, sum_const, nsmul_eq_mul]
  ring

private theorem domainMass_hasSum_eq (N : V → Finset V) (D : Finset V) (x : V) (f : ℕ → ℝ) :
    HasSum (fun j => domainMass N D x j * f j)
      ((∑ l ∈ orders (D.erase x), f (J N x l)) / ((orders (D.erase x)).card : ℝ)) := by
  rw [← domainMass_sum_eq N D x f]
  refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
  rw [mem_range, not_lt] at hj
  have hgt : (D.erase x).card < j := by omega
  simp [domainMass_eq_zero_of_gt N D x hgt]

theorem domainMass_prob (N : V → Finset V) (D : Finset V) (x : V) :
    Law.Probability (domainMass N D x) := by
  refine ⟨domainMass_nonneg N D x, ?_⟩
  have h := domainMass_hasSum_eq N D x (fun _ => (1 : ℝ))
  simp only [mul_one, sum_const, nsmul_eq_mul] at h
  rwa [div_self (by exact_mod_cast (orders_card_pos (D.erase x)).ne')] at h

theorem domainMass_hasSum_moment (N : V → Finset V) (D : Finset V) (x : V) (i : ℕ) :
    HasSum (fun j => domainMass N D x j * (j.descFactorial i : ℝ))
      (factorialMoment N D x i : ℝ) := by
  have h := domainMass_hasSum_eq N D x (fun j => (j.descFactorial i : ℝ))
  unfold factorialMoment
  push_cast
  exact h

theorem domainMass_allOrders (N : V → Finset V) {d : ℕ}
    (deg : ∀ v, (N v).card ≤ d) (sym : ∀ u v, u ∈ N v → v ∈ N u)
    (hd : 2 ≤ d) (D : Finset V) (x : V) :
    Law.AllOrders d (domainMass N D x) (fun i => (factorialMoment N D x i : ℝ)) :=
  ⟨domainMass_prob N D x, domainMass_hasSum_moment N D x,
    factorialMoment_le_cap N deg sym hd D x⟩

theorem domainMass_rho (N : V → Finset V) (sym : ∀ u v, u ∈ N v → v ∈ N u)
    {D : Finset V} {x : V} (hx : x ∈ D) :
    Law.rho (domainMass N D x) = (rootProb N x D : ℝ) := by
  have hsum := domainMass_hasSum_eq N D x (fun j => (1 : ℝ) / ((j : ℝ) + 1))
  have hrho := (domainMass_prob N D x).hasSum_rho
  have hsum' : HasSum (fun j => domainMass N D x j / ((j : ℝ) + 1))
      ((∑ l ∈ orders (D.erase x), (1 : ℝ) / ((J N x l : ℝ) + 1)) /
        ((orders (D.erase x)).card : ℝ)) := by
    refine hsum.congr_fun fun j => ?_
    ring
  rw [hrho.unique hsum']
  have hrep := root_representation N sym hx
  unfold rootProb probability
  have hrepR : ((((orders D).filter fun l => x ∈ greedy N l).card : ℚ) / (orders D).card : ℝ) =
      (((∑ l ∈ orders (D.erase x), (1 : ℚ) / (J N x l + 1 : ℚ)) / (orders (D.erase x)).card : ℚ) : ℝ) := by
    exact_mod_cast hrep
  push_cast at hrepR ⊢
  exact hrepR.symm

/-! ### Subsequence extraction and moment/rho/floor transfer -/

private theorem exists_pointwise_subseq (ws : ℕ → Law.Mass)
    (h0 : ∀ n j, 0 ≤ ws n j) (h1 : ∀ n j, ws n j ≤ 1) :
    ∃ (w : Law.Mass) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ j, Tendsto (fun n => ws (φ n) j) atTop (𝓝 (w j)) := by
  let f : ℕ → (ℕ → Set.Icc (0 : ℝ) 1) := fun n j => ⟨ws n j, h0 n j, h1 n j⟩
  have hcomp : IsCompact (Set.univ : Set (ℕ → Set.Icc (0 : ℝ) 1)) := isCompact_univ
  obtain ⟨g, _, φ, hφ, hlim⟩ := hcomp.isSeqCompact (x := f) (fun _ => Set.mem_univ _)
  refine ⟨fun j => (g j : ℝ), φ, hφ, fun j => ?_⟩
  have hj := (tendsto_pi_nhds.mp hlim) j
  exact (continuous_subtype_val.tendsto (g j)).comp hj

private theorem tendsto_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n => ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    simp only [sum_insert hx]
    exact (hf x (mem_insert_self x s)).add
      (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem hasSum_moment_of_tendsto {ws : ℕ → Law.Mass} {w : Law.Mass}
    {As : ℕ → ℕ → ℝ} {a C : ℝ} {i : ℕ}
    (hnonneg : ∀ n j, 0 ≤ ws n j)
    (htend : ∀ j, Tendsto (fun n => ws n j) atTop (𝓝 (w j)))
    (hsum_i : ∀ n, HasSum (fun j => ws n j * (j.descFactorial i : ℝ)) (As n i))
    (hsum_succ : ∀ n, HasSum (fun j => ws n j * (j.descFactorial (i + 1) : ℝ)) (As n (i + 1)))
    (hlim_i : Tendsto (fun n => As n i) atTop (𝓝 a))
    (hbdd : ∀ n, As n (i + 1) ≤ C) :
    HasSum (fun j => w j * (j.descFactorial i : ℝ)) a := by
  have hw_nonneg : ∀ j, 0 ≤ w j := fun j =>
    ge_of_tendsto' (htend j) (fun n => hnonneg n j)
  have hpartial_le : ∀ M, ∑ j ∈ range M, w j * (j.descFactorial i : ℝ) ≤ a := by
    intro M
    have hlim_sum : Tendsto (fun n => ∑ j ∈ range M, ws n j * (j.descFactorial i : ℝ))
        atTop (𝓝 (∑ j ∈ range M, w j * (j.descFactorial i : ℝ))) :=
      tendsto_sum_finset _ fun j _ => (htend j).mul_const _
    refine le_of_tendsto_of_tendsto' hlim_sum hlim_i fun n => ?_
    exact sum_le_hasSum (range M) (fun j _ => mul_nonneg (hnonneg n j) (Nat.cast_nonneg _)) (hsum_i n)
  have hpartial_ge : ∀ M, i < M →
      a - C / ((M : ℝ) - i) ≤ ∑ j ∈ range M, w j * (j.descFactorial i : ℝ) := by
    intro M hM
    have hMpos : (0 : ℝ) < (M : ℝ) - i := by
      have : (i : ℝ) < M := by exact_mod_cast hM
      linarith
    have hlim_sum : Tendsto (fun n => ∑ j ∈ range M, ws n j * (j.descFactorial i : ℝ))
        atTop (𝓝 (∑ j ∈ range M, w j * (j.descFactorial i : ℝ))) :=
      tendsto_sum_finset _ fun j _ => (htend j).mul_const _
    have hlim_lhs : Tendsto (fun n => As n i - C / ((M : ℝ) - i))
        atTop (𝓝 (a - C / ((M : ℝ) - i))) :=
      hlim_i.sub tendsto_const_nhds
    refine le_of_tendsto_of_tendsto' hlim_lhs hlim_sum fun n => ?_
    let f : ℕ → ℝ := fun j => ws n j * (j.descFactorial i : ℝ)
    let f' : ℕ → ℝ := fun j => if j ∈ range M then 0 else f j
    have hf_fin : HasSum (fun j => if j ∈ range M then f j else 0) (∑ j ∈ range M, f j) := by
      have hcongr : ∑ j ∈ range M, f j = ∑ j ∈ range M, (if j ∈ range M then f j else 0) :=
        sum_congr rfl fun j hj => by simp [hj]
      rw [hcongr]
      exact hasSum_sum_of_ne_finset_zero fun j hj => by simp [hj]
    have hf' : HasSum f' (As n i - ∑ j ∈ range M, f j) := by
      have hsub := (hsum_i n).sub hf_fin
      refine hsub.congr_fun fun j => ?_
      by_cases hj : j ∈ range M <;> simp only [f', f, hj, ↓reduceIte, sub_self, sub_zero]
    have htail : ((M : ℝ) - i) * (As n i - ∑ j ∈ range M, f j) ≤ As n (i + 1) := by
      refine hasSum_le (fun j => ?_) (hf'.mul_left ((M : ℝ) - i)) (hsum_succ n)
      by_cases hj : j ∈ range M
      · simp only [f', hj, ↓reduceIte, mul_zero]
        exact mul_nonneg (hnonneg n j) (Nat.cast_nonneg _)
      · simp only [f', hj, ↓reduceIte, f]
        rw [mem_range, not_lt] at hj
        have hdesc : (j.descFactorial (i + 1) : ℝ) =
            ((j - i : ℕ) : ℝ) * (j.descFactorial i : ℝ) := by
          rw [Nat.descFactorial_succ]
          push_cast
          rfl
        rw [hdesc, mul_left_comm ((M : ℝ) - i) (ws n j)]
        have hle_diff : (M : ℝ) - i ≤ ((j - i : ℕ) : ℝ) := by
          rw [Nat.cast_sub (le_trans (le_of_lt hM) hj)]
          have : (M : ℝ) ≤ j := by exact_mod_cast hj
          linarith
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hle_diff (Nat.cast_nonneg _)) (hnonneg n j)
    have htailC : As n i - ∑ j ∈ range M, f j ≤ C / ((M : ℝ) - i) := by
      rw [le_div_iff₀ hMpos, mul_comm]
      exact htail.trans (hbdd n)
    linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => mul_nonneg (hw_nonneg j) (Nat.cast_nonneg _))]
  have hlower_lim : Tendsto (fun M : ℕ => a - C / ((M : ℝ) - i)) atTop (𝓝 a) := by
    have hdiv : Tendsto (fun M : ℕ => C / ((M : ℝ) - i)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun M : ℕ => (M : ℝ) - i) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hsub
    simpa using tendsto_const_nhds.sub hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim tendsto_const_nhds ?_
    (Eventually.of_forall hpartial_le)
  filter_upwards [eventually_gt_atTop i] with M hM
  exact hpartial_ge M hM

theorem rho_eq_of_tendsto {ws : ℕ → Law.Mass} {w : Law.Mass} {L : ℝ}
    (hprob_n : ∀ n, Law.Probability (ws n))
    (hprob : Law.Probability w)
    (htend : ∀ j, Tendsto (fun n => ws n j) atTop (𝓝 (w j)))
    (hL : Tendsto (fun n => Law.rho (ws n)) atTop (𝓝 L)) :
    Law.rho w = L := by
  have hle : ∀ M, ∑ j ∈ range M, w j / ((j : ℝ) + 1) ≤ L := by
    intro M
    have hlim_sum : Tendsto (fun n => ∑ j ∈ range M, ws n j / ((j : ℝ) + 1))
        atTop (𝓝 (∑ j ∈ range M, w j / ((j : ℝ) + 1))) :=
      tendsto_sum_finset _ fun j _ => (htend j).div_const _
    refine le_of_tendsto_of_tendsto' hlim_sum hL fun n => ?_
    exact sum_le_hasSum (range M)
      (fun j _ => div_nonneg ((hprob_n n).nonneg j) (by positivity))
      (hprob_n n).hasSum_rho
  have hge : ∀ M, L ≤ (∑ j ∈ range M, w j / ((j : ℝ) + 1)) + 1 / ((M : ℝ) + 1) := by
    intro M
    have hlim_rhs : Tendsto
        (fun n => (∑ j ∈ range M, ws n j / ((j : ℝ) + 1)) + 1 / ((M : ℝ) + 1))
        atTop (𝓝 ((∑ j ∈ range M, w j / ((j : ℝ) + 1)) + 1 / ((M : ℝ) + 1))) :=
      (tendsto_sum_finset _ fun j _ => (htend j).div_const _).add tendsto_const_nhds
    refine le_of_tendsto_of_tendsto' hL hlim_rhs fun n => ?_
    let r : ℕ → ℝ := fun j => ws n j / ((j : ℝ) + 1)
    let r' : ℕ → ℝ := fun j => if j ∈ range M then 0 else r j
    have hr_fin : HasSum (fun j => if j ∈ range M then r j else 0) (∑ j ∈ range M, r j) := by
      have hcongr : ∑ j ∈ range M, r j = ∑ j ∈ range M, (if j ∈ range M then r j else 0) :=
        sum_congr rfl fun j hj => by simp [hj]
      rw [hcongr]
      exact hasSum_sum_of_ne_finset_zero fun j hj => by simp [hj]
    have hr' : HasSum r' (Law.rho (ws n) - ∑ j ∈ range M, r j) := by
      have hsub := (hprob_n n).hasSum_rho.sub hr_fin
      refine hsub.congr_fun fun j => ?_
      by_cases hj : j ∈ range M <;> simp only [r', r, hj, ↓reduceIte, sub_self, sub_zero]
    have htail : Law.rho (ws n) - ∑ j ∈ range M, r j ≤ 1 / ((M : ℝ) + 1) := by
      refine hasSum_le (fun j => ?_) hr' ((hprob_n n).total.div_const ((M : ℝ) + 1))
      by_cases hj : j ∈ range M
      · simp only [r', hj, ↓reduceIte]
        exact div_nonneg ((hprob_n n).nonneg j) (by positivity)
      · simp only [r', hj, ↓reduceIte, r]
        rw [mem_range, not_lt] at hj
        have hMle : (M : ℝ) + 1 ≤ (j : ℝ) + 1 := by
          have : (M : ℝ) ≤ j := by exact_mod_cast hj
          linarith
        exact div_le_div_of_nonneg_left ((hprob_n n).nonneg j) (by positivity) hMle
    linarith
  have hrho_lim : Tendsto (fun M => ∑ j ∈ range M, w j / ((j : ℝ) + 1))
      atTop (𝓝 (Law.rho w)) :=
    (hasSum_iff_tendsto_nat_of_nonneg (f := fun j => w j / ((j : ℝ) + 1))
      (fun j => div_nonneg (hprob.nonneg j) (by positivity)) (Law.rho w)).mp hprob.hasSum_rho
  have h1 : Law.rho w ≤ L := le_of_tendsto' hrho_lim hle
  have h2 : L ≤ Law.rho w := by
    have hrhs_lim : Tendsto (fun M => (∑ j ∈ range M, w j / ((j : ℝ) + 1)) + 1 / ((M : ℝ) + 1))
        atTop (𝓝 (Law.rho w)) := by
      have hdiv : Tendsto (fun M : ℕ => (1 : ℝ) / ((M : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using hrho_lim.add hdiv
    exact ge_of_tendsto' hrhs_lim hge
  exact le_antisymm h1 h2

/-! ### Main graph-to-AllOrders connection theorems -/

theorem floor_of_eventually_domain (N : V → Finset V) (x : V) (j : ℕ) (b : ℝ) (r : ℕ)
    (h : ∀ D, region N x r ⊆ D → b ≤ domainMass N D x j) :
    ∀ᶠ n in atTop, b ≤ domainMass N (region N x n) x j :=
  (eventually_ge_atTop r).mono fun _ hn => h _ (region_mono N x hn)

theorem graph_law_of_tendsto (N : V → Finset V) {d : ℕ}
    (deg : ∀ v, (N v).card ≤ d) (sym : ∀ u v, u ∈ N v → v ∈ N u)
    (hd : 2 ≤ d) (x : V) {L : ℝ}
    (hL : Tendsto (fun n => (rootProb N x (region N x n) : ℝ)) atTop (𝓝 L)) :
    ∃ w : Law.Mass,
      Law.AllOrders d w (fun i => (historyCount N {x} i : ℝ)) ∧
      Law.rho w = L ∧
      (∀ j b, (∀ᶠ n in atTop, b ≤ domainMass N (region N x n) x j) → b ≤ w j) := by
  let ws : ℕ → Law.Mass := fun n => domainMass N (region N x n) x
  obtain ⟨w, φ, hφ, htend⟩ := exists_pointwise_subseq ws
    (fun n j => domainMass_nonneg N (region N x n) x j)
    (fun n j => domainMass_le_one N (region N x n) x j)
  have hA_lim : ∀ i, Tendsto
      (fun n => (factorialMoment N (region N x (φ n)) x i : ℝ))
      atTop (𝓝 ((historyCount N {x} i : ℕ) : ℝ)) := by
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop i)] with n hn
    exact_mod_cast (factorialMoment_stable N sym (region_mono N x hn)).symm
  have hmoments : ∀ i, HasSum (fun j => w j * (j.descFactorial i : ℝ))
      ((historyCount N {x} i : ℕ) : ℝ) := by
    intro i
    exact hasSum_moment_of_tendsto
      (ws := fun n => ws (φ n))
      (As := fun n k => (factorialMoment N (region N x (φ n)) x k : ℝ))
      (C := (historyCount N {x} (i + 1) : ℝ))
      (fun n j => domainMass_nonneg N (region N x (φ n)) x j)
      htend
      (fun n => domainMass_hasSum_moment N (region N x (φ n)) x i)
      (fun n => domainMass_hasSum_moment N (region N x (φ n)) x (i + 1))
      (hA_lim i)
      (fun n => factorialMoment_le_historyCount N sym (region N x (φ n)) x (i + 1))
  have hprob : Law.Probability w := by
    refine ⟨fun j => ge_of_tendsto' (htend j) (fun n => domainMass_nonneg N _ x j), ?_⟩
    simpa [historyCount] using hmoments 0
  have hall : Law.AllOrders d w (fun i => (historyCount N {x} i : ℝ)) :=
    ⟨hprob, hmoments, fun i => historyCount_le_cap N deg sym hd x i⟩
  have hrho_sub : Tendsto (fun n => Law.rho (ws (φ n))) atTop (𝓝 L) := by
    have hcomp := hL.comp hφ.tendsto_atTop
    refine hcomp.congr fun n => ?_
    have hx : x ∈ region N x (φ n) :=
      region_mono N x (Nat.zero_le (φ n)) (by simp [region])
    exact (domainMass_rho N sym hx).symm
  have hrho : Law.rho w = L :=
    rho_eq_of_tendsto (fun n => domainMass_prob N (region N x (φ n)) x) hprob htend hrho_sub
  refine ⟨w, hall, hrho, fun j b hfloor => ?_⟩
  exact ge_of_tendsto (htend j) (hφ.tendsto_atTop.eventually hfloor)

theorem exists_graph_law (N : V → Finset V) {d : ℕ}
    (deg : ∀ v, (N v).card ≤ d) (sym : ∀ u v, u ∈ N v → v ∈ N u)
    (hd : 2 ≤ d) (x : V) :
    ∃ (L : ℝ) (w : Law.Mass),
      Tendsto (fun n => (rootProb N x (region N x n) : ℝ)) atTop (𝓝 L) ∧
      Law.AllOrders d w (fun i => (historyCount N {x} i : ℝ)) ∧
      Law.rho w = L ∧
      (∀ j b, (∀ᶠ n in atTop, b ≤ domainMass N (region N x n) x j) → b ≤ w j) := by
  obtain ⟨L, hL⟩ := region_tendsto N deg sym x
  obtain ⟨w, hall, hrho, hfloors⟩ := graph_law_of_tendsto N deg sym hd x hL
  exact ⟨L, w, hL, hall, hrho, hfloors⟩

theorem graph_law_clock {Ω : Type*} [MeasurableSpace Ω]
    (N : V → Finset V) (T : V → Ω → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (law : ∀ l : List V, l.Nodup →
      μ {ω | l.Pairwise (fun a b => T a ω < T b ω)} =
        (↑(Nat.factorial l.length) : ℝ≥0∞)⁻¹)
    (hm : ∀ v, Measurable (T v))
    {d : ℕ} (deg : ∀ v, (N v).card ≤ d) (sym : ∀ u v, u ∈ N v → v ∈ N u)
    (hd : 2 ≤ d) (x : V) :
    ∃ w : Law.Mass,
      Law.AllOrders d w (fun i => (historyCount N {x} i : ℝ)) ∧
      Law.rho w = μ.real {ω | accepts N T ω x} ∧
      (∀ j b, (∀ᶠ n in atTop, b ≤ domainMass N (region N x n) x j) → b ≤ w j) :=
  graph_law_of_tendsto N deg sym hd x
    (clock_limit N T μ law hm deg sym x (region N x)
      fun r => (eventually_ge_atTop r).mono fun _ hi => region_mono N x hi)

end
end RsaMoments.GraphLaw
