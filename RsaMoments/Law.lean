module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Tactic.Positivity

public section
namespace RsaMoments.Law
open Finset
noncomputable section

abbrev Mass := ℕ → ℝ

structure Probability (w : Mass) : Prop where
  nonneg : ∀ j, 0 ≤ w j
  total : HasSum w 1

def Moments (w A : Mass) (N : ℕ) : Prop :=
  ∀ i < N, HasSum (fun j => w j * (j.descFactorial i : ℝ)) (A i)

def cap (d i : ℕ) : ℝ :=
  ∏ h ∈ range i, ((d : ℝ) + h * ((d : ℝ) - 2))

structure AllOrders (d : ℕ) (w A : Mass) : Prop where
  prob : Probability w
  moments : ∀ i : ℕ, HasSum (fun j => w j * (j.descFactorial i : ℝ)) (A i)
  bound : ∀ i, A i ≤ cap d i

def rho (w : Mass) : ℝ := ∑' j : ℕ, w j / ((j : ℝ) + 1)
def q (d : ℕ) : ℝ := ((d : ℝ) - 2) / ((d : ℝ) - 1)
def gamma (d : ℕ) : ℝ := (d : ℝ) / ((d : ℝ) - 2)

def gaps (d N : ℕ) : Set ℝ :=
  {x | ∃ w v A B, AllOrders d w A ∧ AllOrders d v B ∧
    (∀ i < N, A i = B i) ∧ x = rho w - rho v}

def W (d N : ℕ) : ℝ := sSup (gaps d N)

variable {w A : Mass} {d N : ℕ}

theorem AllOrders.prefix (h : AllOrders d w A) (n : ℕ) : Moments w A n :=
  fun i _ => h.moments i

theorem Moments.zero (h : Moments w A N) (hw : Probability w) (hn : 0 < N) :
    A 0 = 1 := by
  apply HasSum.unique _ hw.total
  simpa using h 0 hn

theorem Moments.linear (h : Moments w A N) (c : Mass) :
    HasSum (fun j : ℕ => w j * ∑ i ∈ range N, c i * (j.descFactorial i : ℝ))
      (∑ i ∈ range N, c i * A i) := by
  refine (hasSum_sum (f := fun i j : ℕ => c i * (w j * (j.descFactorial i : ℝ)))
    (a := fun i => c i * A i) (L := .unconditional ℕ) (fun i hi => (h i (mem_range.mp hi)).mul_left _)).congr_fun ?_
  intro j
  rw [Finset.mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- Add signed corrections to the weights on a finite set. -/
theorem correct (f b : Mass) (s : Finset ℕ) {a : ℝ}
    (h : HasSum (fun j => w j * f j) a) :
    HasSum (fun j => (w j + if j ∈ s then b j else 0) * f j)
      (a + ∑ j ∈ s, b j * f j) := by
  simp_rw [add_mul]
  apply h.add
  have he : (∑ j ∈ s, b j * f j) =
      ∑ j ∈ s, (if j ∈ s then b j else 0) * f j :=
    sum_congr rfl fun j hj => by simp [hj]
  rw [he]
  exact hasSum_sum_of_ne_finset_zero (by intro j hj; simp [hj])

theorem Moments.corrected (h : Moments w A N) (c b : Mass) (s : Finset ℕ) :
    HasSum (fun j : ℕ => w j * ((∑ i ∈ range N, c i * (j.descFactorial i : ℝ)) +
      if j ∈ s then b j else 0))
      ((∑ i ∈ range N, c i * A i) + ∑ j ∈ s, w j * b j) := by
  simp_rw [mul_add]
  apply (h.linear c).add
  have he : (∑ j ∈ s, w j * b j) =
      ∑ j ∈ s, w j * (if j ∈ s then b j else 0) :=
    sum_congr rfl fun j hj => by simp [hj]
  rw [he]
  exact hasSum_sum_of_ne_finset_zero (by intro j hj; simp [hj])

private theorem term_le (h : Probability w) (j : ℕ) :
    w j / ((j : ℝ) + 1) ≤ w j :=
  div_le_self (h.nonneg j) (le_add_of_nonneg_left (Nat.cast_nonneg j))

theorem Probability.hasSum_rho (h : Probability w) :
    HasSum (fun j : ℕ => w j / ((j : ℝ) + 1)) (rho w) :=
  (Summable.of_nonneg_of_le (fun j => div_nonneg (h.nonneg j) (by positivity))
    (term_le h) h.total.summable).hasSum

theorem Probability.rho_nonneg (h : Probability w) : 0 ≤ rho w :=
  tsum_nonneg fun j => div_nonneg (h.nonneg j) (by positivity)

theorem Probability.rho_le_one (h : Probability w) : rho w ≤ 1 :=
  hasSum_le (term_le h) h.hasSum_rho h.total

def atom : Mass := fun j => if j = 0 then 1 else 0

theorem atom_all (hd : 3 ≤ d) : AllOrders d atom atom := by
  refine ⟨⟨fun j => by unfold atom; split <;> simp, hasSum_ite_eq 0 1⟩, ?_, ?_⟩
  · intro i
    have e : ((0 : ℕ).descFactorial i : ℝ) = atom i := by
      cases i <;> simp [atom]
    rw [← e]
    apply (hasSum_ite_eq 0 ((0 : ℕ).descFactorial i : ℝ)).congr_fun
    intro j
    by_cases hj : j = 0 <;> simp [atom, hj]
  · intro i
    cases i with
    | zero => simp [atom, cap]
    | succ i =>
      simp only [atom, Nat.succ_ne_zero, ↓reduceIte, cap]
      have hd' : (2 : ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d from le_trans (by decide) hd)
      exact prod_nonneg fun j _ => add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hd'))

theorem zero_mem_gaps (hd : 3 ≤ d) (n : ℕ) : 0 ∈ gaps d n :=
  ⟨atom, atom, atom, atom, atom_all hd, atom_all hd, fun _ _ => rfl, (sub_self _).symm⟩

theorem gaps_nonempty (hd : 3 ≤ d) (n : ℕ) : (gaps d n).Nonempty :=
  ⟨0, zero_mem_gaps hd n⟩

theorem gap_le_one {x : ℝ} (hx : x ∈ gaps d N) : x ≤ 1 := by
  obtain ⟨w, v, A, B, hw, hv, _, rfl⟩ := hx
  exact (sub_le_self _ hv.prob.rho_nonneg).trans hw.prob.rho_le_one

theorem gaps_bdd (d N : ℕ) : BddAbove (gaps d N) :=
  ⟨1, fun _ hx => gap_le_one hx⟩

theorem W_nonneg (hd : 3 ≤ d) (n : ℕ) : 0 ≤ W d n :=
  le_csSup (gaps_bdd d n) (zero_mem_gaps hd n)

theorem W_le_one (hd : 3 ≤ d) (n : ℕ) : W d n ≤ 1 :=
  csSup_le (gaps_nonempty hd n) fun _ hx => gap_le_one hx

end
end RsaMoments.Law
