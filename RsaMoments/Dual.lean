module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Linarith

public section
open Polynomial
namespace RsaMoments.Dual

noncomputable section

def paired (s : Finset ℕ) : Polynomial ℚ :=
  ∏ r ∈ s, (X - C (r : ℚ)) * (X - C ((r : ℚ) + 1))

def upperP (s : Finset ℕ) : Polynomial ℚ := (X - 1) * paired s

theorem paired_nonneg (s : Finset ℕ) (n : ℕ) : 0 ≤ (paired s).eval (n : ℚ) := by
  rw [paired, eval_prod]
  apply Finset.prod_nonneg
  intro r _
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  rcases le_or_gt n r with h | h
  · have hn : (n : ℚ) ≤ r := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have hn : (r : ℚ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
    exact mul_nonneg (by linarith) (by linarith)

variable {s : Finset ℕ}

theorem paired_pos (hs : ∀ r ∈ s, 0 < r) : 0 < (paired s).eval 0 := by
  rw [paired, eval_prod]
  apply Finset.prod_pos
  intro r hr
  have h : (0 : ℚ) < r := by exact_mod_cast hs r hr
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

variable {P : Polynomial ℚ}

theorem numerator_dvd (hp : P.eval 0 ≠ 0) :
    X ∣ 1 - P * C (P.eval 0)⁻¹ := by
  rw [X_dvd_iff, coeff_zero_eq_eval_zero]
  simp [hp]

def H (P : Polynomial ℚ) (hp : P.eval 0 ≠ 0) : Polynomial ℚ :=
  Classical.choose (numerator_dvd hp)

theorem H_eval (hp : P.eval 0 ≠ 0) (x : ℚ) :
    x * (H P hp).eval x = 1 - P.eval x / P.eval 0 := by
  have h := congrArg (eval x) (Classical.choose_spec (numerator_dvd hp)).symm
  simpa only [H, eval_mul, eval_X, eval_sub, eval_one, eval_C, div_eq_mul_inv] using h

theorem lower_bound (hs : ∀ r ∈ s, 0 < r) {n : ℕ} (hn : 0 < n) :
    (H (paired s) (paired_pos hs).ne').eval (n : ℚ) ≤ 1 / (n : ℚ) := by
  apply (le_div_iff₀ (show (0 : ℚ) < n by exact_mod_cast hn)).2
  rw [mul_comm, H_eval]
  exact sub_le_self _ (div_nonneg (paired_nonneg s n) (paired_pos hs).le)

theorem paired_pos_one (hs : ∀ r ∈ s, 2 ≤ r) : 0 < (paired s).eval 1 := by
  rw [paired, eval_prod]
  apply Finset.prod_pos
  intro r hr
  have h : (2 : ℚ) ≤ r := by exact_mod_cast hs r hr
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

theorem upper_neg (hs : ∀ r ∈ s, 2 ≤ r) : (upperP s).eval 0 < 0 := by
  have h := paired_pos (s := s) fun r hr => lt_of_lt_of_le (by decide : 0 < 2) (hs r hr)
  simp [upperP, h]

theorem upper_bound (hs : ∀ r ∈ s, 2 ≤ r) {n : ℕ} (hn : 0 < n) :
    1 / (n : ℚ) ≤ (H (upperP s) (upper_neg hs).ne).eval (n : ℚ) := by
  apply (div_le_iff₀ (show (0 : ℚ) < n by exact_mod_cast hn)).2
  rw [mul_comm, H_eval]
  have h : 0 ≤ (upperP s).eval (n : ℚ) := by
    rw [upperP, eval_mul, eval_sub, eval_X, eval_one]
    exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast Nat.succ_le_of_lt hn)) (paired_nonneg s n)
  have hd := div_nonpos_of_nonneg_of_nonpos h (upper_neg hs).le
  linarith only [hd]

end
end RsaMoments.Dual
