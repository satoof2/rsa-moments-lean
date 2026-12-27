module
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card

public section
namespace RsaMoments

abbrev Vertex := ℤ × ℤ

@[expose] def origin : Vertex := (0, 0)

@[expose] def square (v : Vertex) : Finset Vertex :=
  {(v.1 + 1, v.2), (v.1 - 1, v.2), (v.1, v.2 + 1), (v.1, v.2 - 1)}

@[expose] def honeycomb (v : Vertex) : Finset Vertex :=
  {(v.1 + 1, v.2), (v.1 - 1, v.2),
    (v.1, if (v.1 + v.2) % 2 = 0 then v.2 + 1 else v.2 - 1)}

theorem square_symm {v w : Vertex} (h : w ∈ square v) : v ∈ square w := by
  simp only [square, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl | rfl <;> simp [Prod.ext_iff]

theorem honeycomb_symm {v w : Vertex} (h : w ∈ honeycomb v) : v ∈ honeycomb w := by
  simp only [honeycomb, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl
  · simp [Prod.ext_iff]
  · simp [Prod.ext_iff]
  · right; right
    apply Prod.ext
    · rfl
    · dsimp
      split_ifs <;> omega

theorem square_irrefl (v : Vertex) : v ∉ square v := by
  simp [square, Prod.ext_iff]; omega

theorem honeycomb_irrefl (v : Vertex) : v ∉ honeycomb v := by
  simp [honeycomb, Prod.ext_iff]; split_ifs <;> omega

theorem square_card (v : Vertex) : (square v).card = 4 := by
  unfold square
  repeat rw [Finset.card_insert_of_notMem]
  all_goals simp [Prod.ext_iff]
  all_goals omega

theorem honeycomb_card (v : Vertex) : (honeycomb v).card = 3 := by
  unfold honeycomb
  repeat rw [Finset.card_insert_of_notMem]
  all_goals simp [Prod.ext_iff]
  omega

variable {α : Type*} [DecidableEq α]

@[expose] def boundary (neighbors : α → Finset α) (s : Finset α) : Finset α :=
  s.biUnion neighbors \ s

theorem boundary_eq (neighbors : α → Finset α) (s : Finset α) :
    boundary neighbors s = s.biUnion neighbors \ s := rfl

theorem mem_boundary {neighbors : α → Finset α} {s : Finset α} {w : α} :
    w ∈ boundary neighbors s ↔ (∃ v ∈ s, w ∈ neighbors v) ∧ w ∉ s := by
  simp only [boundary, Finset.mem_sdiff, Finset.mem_biUnion]

end RsaMoments
