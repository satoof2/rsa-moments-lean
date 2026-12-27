module
public import RsaMoments.Dual
-- The concrete certificates unfold the product defining Dual.paired.
import all RsaMoments.Dual
public import RsaMoments.Newton
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section
namespace RsaMoments.Certificate
open Finset Dual Polynomial
noncomputable section

-- All indices are J = K - 1, including the correction points.
def reciprocal (j : ℕ) : ℚ := 1 / ((j : ℚ) + 1)
def value (p : Polynomial ℚ) (j : ℕ) := p.eval (j + 1 : ℚ)
def moment (s : Finset ℕ) (w : ℕ → ℚ) (i : ℕ) :=
  ∑ j ∈ s, w j * j.descFactorial i
def estimate (p : Polynomial ℚ) (d : ℕ) (a : ℕ → ℚ) :=
  ∑ i ∈ range (d + 1), newtonCoeff p i * a i

variable {s t roots : Finset ℕ} {w b a : ℕ → ℚ} {d : ℕ}

theorem corrected (hw : ∀ j ∈ s, 0 ≤ w j) (ht : t ⊆ s)
    (hb : ∀ j ∈ t, b j ≤ w j) {f g : ℕ → ℚ} (h : ∀ j, f j ≤ g j) :
    (∑ j ∈ t, b j * (g j - f j)) ≤
      (∑ j ∈ s, w j * g j) - ∑ j ∈ s, w j * f j := by
  rw [← sum_sub_distrib]
  simp only [← mul_sub]
  exact (sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hb j hj)
    (sub_nonneg.mpr (h j))).trans (sum_le_sum_of_subset_of_nonneg ht fun j hj _ =>
      mul_nonneg (hw j hj) (sub_nonneg.mpr (h j)))

theorem expectation (p : Polynomial ℚ) (hd : p.natDegree ≤ d)
    (ha : ∀ i ≤ d, moment s w i = a i) :
    ∑ j ∈ s, w j * value p j = estimate p d a := by
  unfold value estimate
  rw [newton_weighted_sum p d hd]
  exact sum_congr rfl fun i hi => congrArg (newtonCoeff p i * ·)
    (ha i (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem lower (hr : ∀ r ∈ roots, 0 < r)
    (hw : ∀ j ∈ s, 0 ≤ w j) (ht : t ⊆ s) (hb : ∀ j ∈ t, b j ≤ w j)
    (ha : ∀ i ≤ d, moment s w i = a i)
    (hd : (H (paired roots) (paired_pos hr).ne').natDegree ≤ d) :
    let p := H (paired roots) (paired_pos hr).ne'
    estimate p d a + (∑ j ∈ t, b j * (reciprocal j - value p j)) ≤
      ∑ j ∈ s, w j * reciprocal j := by
  intro p
  rw [← expectation p hd ha, add_comm, ← le_sub_iff_add_le]
  apply corrected hw ht hb
  intro j
  simpa [value, reciprocal, p] using lower_bound hr (Nat.succ_pos j)

theorem upper (hr : ∀ r ∈ roots, 2 ≤ r)
    (hw : ∀ j ∈ s, 0 ≤ w j) (ht : t ⊆ s) (hb : ∀ j ∈ t, b j ≤ w j)
    (ha : ∀ i ≤ d, moment s w i = a i)
    (hd : (H (upperP roots) (upper_neg hr).ne).natDegree ≤ d) :
    let p := H (upperP roots) (upper_neg hr).ne
    (∑ j ∈ s, w j * reciprocal j) ≤
      estimate p d a - ∑ j ∈ t, b j * (value p j - reciprocal j) := by
  intro p
  rw [← expectation p hd ha, le_sub_comm]
  apply corrected hw ht hb
  intro j
  simpa [value, reciprocal, p] using upper_bound hr (Nat.succ_pos j)

private theorem falling (j i : ℕ) :
    (j.descFactorial (i+1) : ℚ) = (j - (i : ℚ)) * j.descFactorial i := by
  rw [Nat.descFactorial_succ, Nat.cast_mul]
  by_cases h : i ≤ j
  · rw [Nat.cast_sub h]
  · rw [Nat.descFactorial_of_lt (lt_of_not_ge h)]
    simp

set_option maxHeartbeats 1000000 in
theorem square (hw : ∀ j ∈ s, 0 ≤ w j)
    (h0 : moment s w 0 = 1)
    (h1 : moment s w 1 = 4)
    (h2 : moment s w 2 = 24)
    (h3 : moment s w 3 = 176)
    (h4 : moment s w 4 = 1504)
    (h5 : moment s w 5 = 14560)
    (h6 : moment s w 6 = 156768)
    (h7 : moment s w 7 = 1852512)
    (h8 : moment s w 8 = 23783264)
    (h9 : moment s w 9 = 329070176)
    : (17132383 : ℚ) / 47713050 ≤ ∑ j ∈ s, w j * reciprocal j := by
  have hr : ∀ r ∈ ({1, 5, 10, 17, 27} : Finset ℕ), 0 < r := by decide
  let p := H (paired {1, 5, 10, 17, 27}) (paired_pos hr).ne'
  have he : ∀ j : ℕ, value p j =
      (1 / 1 : ℚ) * j.descFactorial 0 +
      (-1 / 2 : ℚ) * j.descFactorial 1 +
      (4769 / 30294 : ℚ) * j.descFactorial 2 +
      (-3793 / 112200 : ℚ) * j.descFactorial 3 +
      (15431 / 3029400 : ℚ) * j.descFactorial 4 +
      (-9803 / 18176400 : ℚ) * j.descFactorial 5 +
      (4997 / 127234800 : ℚ) * j.descFactorial 6 +
      (-1 / 534600 : ℚ) * j.descFactorial 7 +
      (1 / 19085220 : ℚ) * j.descFactorial 8 +
      (-1 / 1526817600 : ℚ) * j.descFactorial 9 := by
    intro j
    unfold value
    apply mul_left_cancel₀ (show (j : ℚ) + 1 ≠ 0 from ne_of_gt
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one))
    unfold p
    rw [H_eval]
    rw [Dual.paired, eval_prod, eval_prod]
    simp only [falling j 8, falling j 7, falling j 6, falling j 5, falling j 4, falling j 3, falling j 2, falling j 1, falling j 0]
    norm_num [prod_insert, eval_mul, eval_sub, eval_X, eval_C]
    ring
  calc
    _ = (1 / 1 : ℚ) * moment s w 0 +
      (-1 / 2 : ℚ) * moment s w 1 +
      (4769 / 30294 : ℚ) * moment s w 2 +
      (-3793 / 112200 : ℚ) * moment s w 3 +
      (15431 / 3029400 : ℚ) * moment s w 4 +
      (-9803 / 18176400 : ℚ) * moment s w 5 +
      (4997 / 127234800 : ℚ) * moment s w 6 +
      (-1 / 534600 : ℚ) * moment s w 7 +
      (1 / 19085220 : ℚ) * moment s w 8 +
      (-1 / 1526817600 : ℚ) * moment s w 9 := by
      rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
      norm_num
    _ = ∑ j ∈ s, w j * value p j := by
      simp only [moment, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [he]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (hw j hj)
      simpa [value, reciprocal, p] using lower_bound hr (Nat.succ_pos j)

set_option maxHeartbeats 1000000 in
theorem honeycomb (hw : ∀ j ∈ s, 0 ≤ w j)
    (h0 : moment s w 0 = 1)
    (h1 : moment s w 1 = 3)
    (h2 : moment s w 2 = 12)
    (h3 : moment s w 3 = 60)
    (h4 : moment s w 4 = 360)
    (h5 : moment s w 5 = 2472)
    (h6 : moment s w 6 = 18912)
    (h7 : moment s w 7 = 158544)
    (h8 : moment s w 8 = 1437552)
    (h9 : moment s w 9 = 13969680)
    : (57677 : ℚ) / 152880 ≤ ∑ j ∈ s, w j * reciprocal j := by
  have hr : ∀ r ∈ ({1, 4, 8, 13, 21} : Finset ℕ), 0 < r := by decide
  let p := H (paired {1, 4, 8, 13, 21}) (paired_pos hr).ne'
  have he : ∀ j : ℕ, value p j =
      (1 / 1 : ℚ) * j.descFactorial 0 +
      (-1 / 2 : ℚ) * j.descFactorial 1 +
      (1667 / 10192 : ℚ) * j.descFactorial 2 +
      (-393 / 10192 : ℚ) * j.descFactorial 3 +
      (691 / 101920 : ℚ) * j.descFactorial 4 +
      (-26927 / 30270240 : ℚ) * j.descFactorial 5 +
      (467 / 5503680 : ℚ) * j.descFactorial 6 +
      (-673 / 121080960 : ℚ) * j.descFactorial 7 +
      (1 / 4484480 : ℚ) * j.descFactorial 8 +
      (-1 / 242161920 : ℚ) * j.descFactorial 9 := by
    intro j
    unfold value
    apply mul_left_cancel₀ (show (j : ℚ) + 1 ≠ 0 from ne_of_gt
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one))
    unfold p
    rw [H_eval]
    rw [Dual.paired, eval_prod, eval_prod]
    simp only [falling j 8, falling j 7, falling j 6, falling j 5, falling j 4, falling j 3, falling j 2, falling j 1, falling j 0]
    norm_num [prod_insert, eval_mul, eval_sub, eval_X, eval_C]
    ring
  calc
    _ = (1 / 1 : ℚ) * moment s w 0 +
      (-1 / 2 : ℚ) * moment s w 1 +
      (1667 / 10192 : ℚ) * moment s w 2 +
      (-393 / 10192 : ℚ) * moment s w 3 +
      (691 / 101920 : ℚ) * moment s w 4 +
      (-26927 / 30270240 : ℚ) * moment s w 5 +
      (467 / 5503680 : ℚ) * moment s w 6 +
      (-673 / 121080960 : ℚ) * moment s w 7 +
      (1 / 4484480 : ℚ) * moment s w 8 +
      (-1 / 242161920 : ℚ) * moment s w 9 := by
      rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
      norm_num
    _ = ∑ j ∈ s, w j * value p j := by
      simp only [moment, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      rw [he]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (hw j hj)
      simpa [value, reciprocal, p] using lower_bound hr (Nat.succ_pos j)

end
end RsaMoments.Certificate
