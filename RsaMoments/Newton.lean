module
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Data.Rat.Cast.Order

public section
namespace RsaMoments
open Finset

def newtonCoeff (H : Polynomial ℚ) (i : ℕ) : ℚ :=
  (fwdDiff (1 : ℚ))^[i] H.eval 1 / i.factorial

theorem newton_eval (H : Polynomial ℚ) (j d : ℕ) (hd : H.natDegree ≤ d) :
    H.eval (j + 1 : ℚ) = ∑ i ∈ range (d + 1), newtonCoeff H i * j.descFactorial i := by
  have h := shift_eq_sum_fwdDiff_iter (1 : ℚ) H.eval j 1
  rw [nsmul_eq_mul, mul_one, add_comm] at h
  rw [h]
  trans ∑ i ∈ range (d + 1), j.choose i • (fwdDiff (1 : ℚ))^[i] H.eval 1
  · rcases le_total j d with hj | hj
    · apply sum_subset (range_mono (Nat.succ_le_succ hj))
      intro i _ hi
      simp only [mem_range, not_lt] at hi
      rw [Nat.choose_eq_zero_of_lt hi, zero_smul]
    · symm
      apply sum_subset (range_mono (Nat.succ_le_succ hj))
      intro i _ hi
      simp only [mem_range, not_lt] at hi
      rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (lt_of_le_of_lt hd hi)]
      simp
  · apply sum_congr rfl
    intro i _
    have hn : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    rw [newtonCoeff, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      ← mul_assoc, div_mul_cancel₀ _ hn, nsmul_eq_mul, mul_comm]

theorem newton_weighted_sum (H : Polynomial ℚ) (d : ℕ) (hd : H.natDegree ≤ d)
    (s : Finset ℕ) (w : ℕ → ℚ) :
    ∑ j ∈ s, w j * H.eval (j + 1 : ℚ) =
      ∑ i ∈ range (d + 1), newtonCoeff H i * ∑ j ∈ s, w j * j.descFactorial i := by
  simp only [fun j => newton_eval H j d hd, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end RsaMoments
