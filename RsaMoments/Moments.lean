module
public import RsaMoments.Deletion
import all RsaMoments.Deletion
public import RsaMoments.Enumeration
public import RsaMoments.Limit

public section
namespace RsaMoments
open Finset
variable {V : Type*} [DecidableEq V] (N : V → Finset V)
variable (sym : ∀ x y, x ∈ N y → y ∈ N x)

include sym in
private theorem weighted_gap (s S : Finset V) (f : List V → ℚ) :
    ∑ l ∈ orders s, ((scan N ∅ S l).1 + 1 : ℚ) *
        (((deletions N S l).length + 1 : ℚ) * f (deletions N S l)) =
    (s.card + 1 : ℚ) * ∑ l ∈ orders s, f (deletions N S l) := by
  let fiber := fun g : List V → ℚ =>
    sum_fiberwise_of_maps_to (s := orders s) (t := (orders s).image (deletions N S))
      (g := deletions N S) (fun _ h => mem_image_of_mem _ h) g
  rw [← fiber, ← fiber (fun l => f (deletions N S l)), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have e := mass_formula N sym a s S 1
  simp only [mass,W_one] at e
  calc
    _ = (∑ l ∈ orders s with deletions N S l = a, ((scan N ∅ S l).1 + 1 : ℚ)) *
        ((a.length + 1 : ℚ) * f a) := by
          rw [sum_mul]
          exact sum_congr rfl fun l hl => by rw [(mem_filter.mp hl).2]
    _ = _ := by
      rw [e, sum_mul, sum_div, sum_mul, mul_sum]
      refine sum_congr rfl fun l hl => ?_
      rw [(mem_filter.mp hl).2,W]
      field_simp


private def falling (j : ℕ) (a : List V) : ℚ := a.length.descFactorial j

include sym in
private theorem first_moment_sum {x : V} {s S : Finset V}
    (hx : x ∈ s) (hs : x ∈ S) (j : ℕ) :
    ∑ l ∈ orders s with (deletions N S l).head? = some x,
      falling (j+1) (deletions N S l) =
    ((s.erase x).card + 1 : ℚ) *
      ∑ l ∈ orders (s.erase x), falling j (deletions N (S ∪ N x) l) := by
  have e := sum_first N sym hx hs (fun _ a => falling (j+1) a)
  rw [e, ← weighted_gap N sym]
  refine sum_congr rfl fun l _ => ?_
  simp only [falling,List.length_cons,Nat.succ_descFactorial_succ,sum_const,
    nsmul_eq_mul,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one]

private theorem split_moment (s S : Finset V) (j : ℕ) :
    ∑ l ∈ orders s, falling (j+1) (deletions N S l) =
    ∑ x ∈ s ∩ S, ∑ l ∈ orders s with (deletions N S l).head? = some x,
      falling (j+1) (deletions N S l) := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun l hl => ?_
  cases e : deletions N S l with
  | nil => simp [falling,Nat.descFactorial_succ]
  | cons x xs =>
    have h := scan_head N (l := l) (B := ∅) (S := S) (x := x)
      (by change (deletions N S l).head? = _; rw [e]; rfl)
    have m : x ∈ s := ((mem_orders.mp hl).2 x).mp h.2
    simp [m,h.1]

private theorem order_card_step {s : Finset V} {x : V} (hx : x ∈ s) :
    ((orders s).card : ℚ) = ((s.erase x).card + 1 : ℚ) * (orders (s.erase x)).card := by
  have e := sum_slots hx (fun _ => (1 : ℚ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_range,Nat.cast_add,Nat.cast_one] at e
  rw [e,mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun l hl => by rw [order_length hl]

@[expose] def inducedNeighbors (D : Finset V) (x : V) := N x ∩ D

private theorem induced_boundary (D A : Finset V) :
    boundary (inducedNeighbors N D) A = (D \ A) ∩ A.biUnion N := by
  ext x
  simp only [mem_boundary,inducedNeighbors,mem_inter,mem_sdiff,mem_biUnion]
  grind

include sym in
private theorem moment_count (D A : Finset V) (j : ℕ) :
    ∑ l ∈ orders (D \ A), falling j (deletions N (A.biUnion N) l) =
    ((orders (D \ A)).card : ℚ) * historyCount (inducedNeighbors N D) A j := by
  induction j generalizing A with
  | zero => simp [falling,historyCount]
  | succ j ih =>
    rw [split_moment,historyCount,induced_boundary,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun x hx => ?_
    obtain ⟨hm,hs⟩ := mem_inter.mp hx
    have r : D \ insert x A = (D \ A).erase x := by ext; simp; tauto
    have b : (insert x A).biUnion N = A.biUnion N ∪ N x := by
      ext; simp only [mem_biUnion,mem_insert,mem_union]; grind
    have e := ih (insert x A)
    rw [r,b] at e
    rw [first_moment_sum N sym hm hs,e,order_card_step hm,mul_assoc]


/-- Equal weights over all orders of the domain with the root removed. -/
@[expose] noncomputable def factorialMoment (D : Finset V) (x : V) (j : ℕ) : ℚ :=
  (∑ l ∈ orders (D.erase x), ((J N x l).descFactorial j : ℚ)) /
    (orders (D.erase x)).card

include sym in
theorem factorialMoment_finite (D : Finset V) (x : V) (j : ℕ) :
    factorialMoment N D x j = historyCount (inducedNeighbors N D) {x} j := by
  have h := moment_count N sym D {x} j
  rw [sdiff_singleton_eq_erase,singleton_biUnion] at h
  have ne : (orders (D.erase x)).Nonempty :=
    ⟨(D.erase x).toList,mem_orders.mpr ⟨nodup_toList _,fun _ => mem_toList⟩⟩
  unfold factorialMoment J
  unfold falling at h
  rw [h,mul_comm,mul_div_cancel_right₀ _ (by exact_mod_cast (card_pos.mpr ne).ne')]

theorem historyCount_region (D A : Finset V) (j : ℕ)
    (cover : ∀ y ∈ A, region N y j ⊆ D) :
    historyCount (inducedNeighbors N D) A j = historyCount N A j := by
  induction j generalizing A with
  | zero => rfl
  | succ j ih =>
    have reach : ∀ x ∈ boundary N A, region N x j ⊆ D := by
      intro x hx
      obtain ⟨⟨y,hy,hxy⟩,_⟩ := mem_boundary.mp hx
      intro z hz
      apply cover y hy
      rw [region]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨x,hxy,hz⟩)
    have eq : boundary (inducedNeighbors N D) A = boundary N A := by
      rw [induced_boundary]
      ext x
      rw [mem_inter,mem_sdiff,mem_biUnion]
      constructor
      · exact fun h => mem_boundary.mpr ⟨h.2,h.1.2⟩
      · intro h
        have mx : x ∈ region N x j := region_mono N x (Nat.zero_le j) (by simp [region])
        exact ⟨⟨reach x h mx,(mem_boundary.mp h).2⟩,(mem_boundary.mp h).1⟩
    rw [historyCount,historyCount,eq]
    refine sum_congr rfl fun x hx => ih _ ?_
    intro y hy
    rcases mem_insert.mp hy with rfl | m
    · exact reach _ hx
    · exact (region_mono N y (Nat.le_succ j)).trans (cover y m)

include sym in
theorem factorialMoment_stable {D : Finset V} {x : V} {j : ℕ}
    (cover : region N x j ⊆ D) :
    factorialMoment N D x j = historyCount N {x} j := by
  rw [factorialMoment_finite N sym,historyCount_region N D {x} j (by simpa using cover)]

include sym in
theorem factorialMoment_layer {D : Finset V} {x : V} {j : ℕ}
    (cover : region N x j ⊆ D) :
    factorialMoment N D x j = ((∑ A ∈ layer N x j, weight N x j A : ℕ) : ℚ) := by
  rw [factorialMoment_stable N sym cover,sum_weight]

include sym in
theorem factorialMoment_zero (D : Finset V) (x : V) :
    factorialMoment N D x 0 = 1 := by
  rw [factorialMoment_finite N sym,historyCount,Nat.cast_one]

end RsaMoments
