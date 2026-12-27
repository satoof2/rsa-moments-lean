module
public import RsaMoments.Enumeration

public section
namespace RsaMoments

section EquivInvariance

variable {α : Type*} [DecidableEq α]

theorem boundary_image_equiv (g : α → Finset α) (e : α ≃ α)
    (he : ∀ v, (g v).image e = g (e v)) (s : Finset α) :
    (boundary g s).image e = boundary g (s.image e) := by
  ext w
  simp only [Finset.mem_image, mem_boundary]
  constructor
  · rintro ⟨u, ⟨⟨v, hv, huv⟩, hu⟩, rfl⟩
    refine ⟨⟨e v, ⟨v, hv, rfl⟩, ?_⟩, ?_⟩
    · rw [← he v]
      exact Finset.mem_image_of_mem e huv
    · rintro ⟨x, hx, hxe⟩
      exact hu (e.injective hxe ▸ hx)
  · rintro ⟨⟨v', ⟨v, hv, rfl⟩, hv'w⟩, hw⟩
    rw [← he v] at hv'w
    obtain ⟨u, huv, rfl⟩ := Finset.mem_image.mp hv'w
    refine ⟨u, ⟨⟨v, hv, huv⟩, ?_⟩, rfl⟩
    intro hu
    exact hw ⟨u, hu, rfl⟩

theorem historyCount_image_equiv (g : α → Finset α) (e : α ≃ α)
    (he : ∀ v, (g v).image e = g (e v)) (s : Finset α) (n : ℕ) :
    historyCount g (s.image e) n = historyCount g s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [historyCount]
    rw [← boundary_image_equiv g e he s]
    refine Finset.sum_bij (fun w _ => e.symm w) ?_ ?_ ?_ ?_
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      simpa using hv
    · intro w₁ _ w₂ _ h
      exact e.symm.injective h
    · intro v hv
      exact ⟨e v, Finset.mem_image_of_mem e hv, by simp⟩
    · intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      simpa [Finset.image_insert] using ih (insert v s)

end EquivInvariance

@[expose] def shiftPoint (a : Vertex) (flip : Bool) (v : Vertex) : Vertex :=
  (v.1 - a.1, if flip then -(v.2 - a.2) else v.2 - a.2)

@[expose] def shiftShape (a : Vertex) (flip : Bool) (s : Finset Vertex) : Finset Vertex :=
  s.image (shiftPoint a flip)

@[expose] def shiftEquiv (a : Vertex) (flip : Bool) : Vertex ≃ Vertex where
  toFun := shiftPoint a flip
  invFun w := (w.1 + a.1, if flip then -w.2 + a.2 else w.2 + a.2)
  left_inv v := by
    cases flip <;> simp [shiftPoint]
  right_inv w := by
    cases flip <;> simp [shiftPoint]

theorem shiftShape_eq_image_equiv (a : Vertex) (flip : Bool) (s : Finset Vertex) :
    shiftShape a flip s = s.image (shiftEquiv a flip) := rfl

theorem square_image_shiftEquiv (a : Vertex) (v : Vertex) :
    (square v).image (shiftEquiv a false) = square (shiftEquiv a false v) := by
  ext w
  simp only [square, shiftEquiv, shiftPoint, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte,
    Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff]
  omega

theorem honeycomb_image_shiftEquiv (a : Vertex) (v : Vertex) :
    (honeycomb v).image (shiftEquiv a (decide ((a.1 + a.2) % 2 = 1))) =
      honeycomb (shiftEquiv a (decide ((a.1 + a.2) % 2 = 1)) v) := by
  ext w
  simp only [honeycomb, shiftEquiv, shiftPoint, Equiv.coe_fn_mk,
    Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton,
    Prod.ext_iff]
  by_cases ha : (a.1 + a.2) % 2 = 1 <;>
    by_cases hv : (v.1 + v.2) % 2 = 0 <;>
    simp [ha, hv] <;>
    split_ifs <;>
    omega

theorem square_shift (a : Vertex) (s : Finset Vertex) (n : ℕ) :
    historyCount square (shiftShape a false s) n = historyCount square s n :=
  historyCount_image_equiv square (shiftEquiv a false) (square_image_shiftEquiv a) s n

theorem honeycomb_shift (a : Vertex) (s : Finset Vertex) (n : ℕ) :
    historyCount honeycomb (shiftShape a (decide ((a.1 + a.2) % 2 = 1)) s) n =
      historyCount honeycomb s n :=
  historyCount_image_equiv honeycomb
    (shiftEquiv a (decide ((a.1 + a.2) % 2 = 1)))
    (honeycomb_image_shiftEquiv a) s n

end RsaMoments
