module
public import RsaMoments.Graph
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section
namespace RsaMoments

variable {α : Type*} [DecidableEq α] (neighbors : α → Finset α)

/-- Number of ordered continuations, branching on the first added vertex. -/
@[expose] def historyCount (s : Finset α) : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ v ∈ boundary neighbors s, historyCount (insert v s) n

variable (root : α)

/-- Distinct endpoints after exactly n additions. -/
@[expose] def layer : ℕ → Finset (Finset α)
  | 0 => {{root}}
  | n + 1 => (layer n).biUnion fun s =>
      (boundary neighbors s).image fun v => insert v s

/-- Each incoming transition contributes the full weight of its source. -/
@[expose] def weight : ℕ → Finset α → ℕ
  | 0, t => if t = {root} then 1 else 0
  | n + 1, t => ∑ s ∈ layer neighbors root n,
      ∑ v ∈ boundary neighbors s, if insert v s = t then weight n s else 0

theorem sum_weight_succ (n : ℕ) (f : Finset α → ℕ) :
    (∑ t ∈ layer neighbors root (n + 1), weight neighbors root (n + 1) t * f t) =
      ∑ s ∈ layer neighbors root n, weight neighbors root n s *
        ∑ v ∈ boundary neighbors s, f (insert v s) := by
  simp only [weight, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have h : insert v s ∈ layer neighbors root (n + 1) := by
    rw [layer]
    exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩
  simp [ite_mul, h]

/-- Splitting a history after n steps preserves all ordered prefixes. -/
theorem sum_weight_historyCount (n k : ℕ) :
    (∑ s ∈ layer neighbors root n, weight neighbors root n s * historyCount neighbors s k) =
      historyCount neighbors {root} (n + k) := by
  induction n generalizing k with
  | zero => simp [layer, weight]
  | succ n ih =>
    rw [sum_weight_succ, Nat.succ_add]
    have h := ih (k + 1)
    rw [Nat.add_succ] at h
    exact h

theorem sum_weight (n : ℕ) :
    (∑ s ∈ layer neighbors root n, weight neighbors root n s) =
      historyCount neighbors {root} n := by
  simpa [historyCount] using sum_weight_historyCount neighbors root n 0

end RsaMoments
