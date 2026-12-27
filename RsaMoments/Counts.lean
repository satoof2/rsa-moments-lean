module
public import RsaMoments.Enumeration

public section
namespace RsaMoments

set_option Elab.async false
set_option maxHeartbeats 4000000

/-- Carry the frontier forward. The last step needs only its cardinality. -/
@[expose] def extendCount (g : Vertex → Finset Vertex) (s b : Finset Vertex) : ℕ → ℕ
  | 0 => 1
  | 1 => b.card
  | n + 2 => ∑ v ∈ b, extendCount g (insert v s)
      ((b.erase v) ∪ (g v \ insert v s)) (n + 1)

theorem frontier_step (g : Vertex → Finset Vertex) (s : Finset Vertex) (v : Vertex) :
    boundary g (insert v s) =
      ((boundary g s).erase v) ∪ (g v \ insert v s) := by
  ext w
  simp only [mem_boundary, Finset.mem_insert, Finset.mem_union, Finset.mem_erase,
    Finset.mem_sdiff, exists_eq_or_imp]
  grind

theorem extendCount_eq (g : Vertex → Finset Vertex) (s : Finset Vertex) (n : ℕ) :
    extendCount g s (boundary g s) n = historyCount g s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [extendCount, historyCount]
    | succ k =>
      rw [extendCount, historyCount]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← frontier_step, ih]

theorem count_split (g : Vertex → Finset Vertex) (n k : ℕ) :
    historyCount g {origin} (n + k) =
      ∑ s ∈ layer g origin n, weight g origin n s * extendCount g s (boundary g s) k := by
  simp only [extendCount_eq, sum_weight_historyCount]

theorem square_count_0 : historyCount square {origin} 0 = 1 := by
  rfl

theorem square_count_1 : historyCount square {origin} 1 = 4 := by
  rw [show (1 : ℕ) = 1 + 0 from rfl, count_split]
  decide +kernel

theorem square_count_2 : historyCount square {origin} 2 = 24 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, count_split]
  decide +kernel

theorem square_count_3 : historyCount square {origin} 3 = 176 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, count_split]
  decide +kernel

theorem square_count_4 : historyCount square {origin} 4 = 1504 := by
  rw [show (4 : ℕ) = 1 + 3 from rfl, count_split]
  decide +kernel

theorem square_count_5 : historyCount square {origin} 5 = 14560 := by
  rw [show (5 : ℕ) = 1 + 4 from rfl, count_split]
  decide +kernel

theorem honeycomb_count_0 : historyCount honeycomb {origin} 0 = 1 := by
  rfl

theorem honeycomb_count_1 : historyCount honeycomb {origin} 1 = 3 := by
  rw [show (1 : ℕ) = 1 + 0 from rfl, count_split]
  decide +kernel

theorem honeycomb_count_2 : historyCount honeycomb {origin} 2 = 12 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, count_split]
  decide +kernel

theorem honeycomb_count_3 : historyCount honeycomb {origin} 3 = 60 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, count_split]
  decide +kernel

theorem honeycomb_count_4 : historyCount honeycomb {origin} 4 = 360 := by
  rw [show (4 : ℕ) = 1 + 3 from rfl, count_split]
  decide +kernel

theorem honeycomb_count_5 : historyCount honeycomb {origin} 5 = 2472 := by
  rw [show (5 : ℕ) = 1 + 4 from rfl, count_split]
  decide +kernel

/-- Check every outgoing edge, allowing different parents to share a child. -/
def ValidRows (g : Vertex → Finset Vertex)
    (rows : ℕ → Finset (Finset Vertex × ℕ)) : ℕ → Prop
  | 0 => ∀ p ∈ rows 0, p.2 = 1
  | n + 1 => ValidRows g rows n ∧ ∀ p ∈ rows (n + 1),
      ∃ f : Vertex → ℕ, p.2 = ∑ v ∈ boundary g p.1, f v ∧
        ∀ v ∈ boundary g p.1, (insert v p.1, f v) ∈ rows n

theorem validRows_sound (g : Vertex → Finset Vertex)
    (rows : ℕ → Finset (Finset Vertex × ℕ)) (n : ℕ) (h : ValidRows g rows n) :
    ∀ p ∈ rows n, historyCount g p.1 n = p.2 := by
  induction n with
  | zero =>
    rw [ValidRows] at h
    intro p hp
    exact (h p hp).symm
  | succ n ih =>
    rw [ValidRows] at h
    intro p hp
    obtain ⟨f, he, hall⟩ := h.2 p hp
    rw [historyCount, he]
    exact Finset.sum_congr rfl fun v hv => ih h.1 _ (hall v hv)

theorem honeycomb_count_6 : historyCount honeycomb {origin} 6 = 18912 := by
  rw [show (6 : ℕ) = 1 + 5 from rfl, count_split]
  decide +kernel

end RsaMoments
