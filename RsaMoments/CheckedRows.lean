module
public import RsaMoments.Enumeration

public section
namespace RsaMoments.Checked

abbrev Shape := Finset Vertex
variable {g : Vertex → Shape} {s b t : Shape} {xs ys zs : List ℕ}

/-- The list is indexed by the number of remaining additions. -/
@[expose] def Row (g : Vertex → Shape) (s : Shape) (xs : List ℕ) : Prop :=
  ∀ k x, xs[k]? = some x → historyCount g s k = x

/-- Check a common prefix of two vectors, ignoring unused child coefficients. -/
@[expose] def adds : List ℕ → List ℕ → List ℕ → Bool
  | _, _, [] => true
  | x :: us, y :: vs, z :: ws => (x + y == z) && adds us vs ws
  | _, _, _ => false

theorem adds_sound (h : adds xs ys zs = true) (k z : ℕ) (hz : zs[k]? = some z) :
    ∃ x y, xs[k]? = some x ∧ ys[k]? = some y ∧ x + y = z := by
  induction k generalizing xs ys zs with
  | zero =>
    cases zs <;> cases xs <;> cases ys <;> simp_all [adds]
  | succ k ih =>
    cases zs <;> cases xs <;> cases ys <;> simp [adds] at h hz ⊢
    obtain ⟨x, y, hx, hy, he⟩ := ih h.2 hz
    exact ⟨x, hx, y, hy, he⟩

/-- A partial sum over distinct boundary vertices, independent of child IDs. -/
def Partial (g : Vertex → Shape) (s b : Shape) (xs : List ℕ) : Prop :=
  ∀ k x, xs[k]? = some x →
    (∑ v ∈ b, historyCount g (insert v s) k) = x

theorem start (n : ℕ) : Partial g s ∅ (List.replicate n 0) := by
  intro k x hx
  simp [List.getElem?_replicate] at hx
  simp [hx]

theorem push {shift : Vertex → Shape → Shape}
    (inv : ∀ a u k, historyCount g (shift a u) k = historyCount g u k)
    (v a : Vertex) (child : Row g t xs) (rest : Partial g s b ys)
    (shape : shift a (insert v s) = t) (fresh : v ∉ b)
    (total : adds xs ys zs = true) : Partial g s (insert v b) zs := by
  intro k z hz
  obtain ⟨x, y, hx, hy, rfl⟩ := adds_sound total k z hz
  rw [Finset.sum_insert fresh, rest k y hy, ← inv a, shape, child k x hx]

theorem finish (p : Partial g s b xs) (cover : b = boundary g s) :
    Row g s (1 :: xs) := by
  subst b
  intro k x hx
  cases k with
  | zero => simpa [historyCount, eq_comm] using hx
  | succ k => rw [historyCount]; exact p k x hx

theorem leaf (n : ℕ) (h : (boundary g s).card = n) : Row g s [1, n] := by
  intro k x hx
  match k with
  | 0 => simpa [historyCount, eq_comm] using hx
  | 1 => simp [historyCount, h]; simpa using hx
  | k + 2 => simp at hx

end RsaMoments.Checked
