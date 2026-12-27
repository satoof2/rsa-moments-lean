module

public import RsaMoments.V2Data
public import RsaMoments.Law
import all RsaMoments.Law
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

public section
namespace RsaMoments.Obstruction
open Finset

/-!
# §9 Face-Cap Recurrence and Finite-Data Obstruction

This module formalizes the §9 face-cap sequence `U_i = i! [t^i] (B(t) C(t))`
for the square (`g = 4`) and honeycomb (`g = 6`) lattices, proves `0 ≤ U_i`
for all orders `i : ℕ`, and reconstructs the three pairs of feasible witness
distributions from `precision_round3.txt` and `check.py` to establish the
finite-data obstruction and uniform non-estimability over the relaxed families.
-/

/-- The two face types in §9: square (`g = 4`) and honeycomb (`g = 6`). -/
inductive FaceKind where
  | square
  | honey
  deriving DecidableEq, Repr

@[expose] def FaceKind.g : FaceKind → ℕ
  | .square => 4
  | .honey => 6

/-- Coefficient `2^{min(j, g - 2)}` in `P_g(h) = ∑_{j=0}^{g-1} 2^{min(j, g - 2)} h^j / j!`. -/
@[expose] def polyCoeff (kind : FaceKind) (j : ℕ) : ℕ :=
  2 ^ min j (kind.g - 2)

/-! ### §9 Recurrence in `ℚ` -/

mutual
  /-- Ordinary power-series coefficient `[t^i] (H(t)^j / j!)` in `ℚ`,
  defined via `(H(t)^{j+1}/(j+1)!)' = C(t) · H(t)^j / j!`. -/
  @[expose] def pQ (kind : FaceKind) (j : ℕ) : ℕ → ℚ
    | 0 => if j = 0 then 1 else 0
    | m + 1 =>
      match j with
      | 0 => 0
      | r + 1 =>
        (∑ k ∈ range (m + 1),
          if _h : k ≤ m then cQ kind k * pQ kind r (m - k) else 0) / ((m + 1 : ℕ) : ℚ)
  termination_by i => (i, 0)
  decreasing_by
    · exact Prod.Lex.left _ _ (Nat.lt_succ_of_le _h)
    · exact Prod.Lex.left _ _ (Nat.lt_succ_of_le (Nat.sub_le m k))

  /-- Ordinary power-series coefficient `[t^i] B(t)` in `ℚ`. -/
  @[expose] def bQ (kind : FaceKind) (i : ℕ) : ℚ :=
    (∑ j ∈ range kind.g, (polyCoeff kind j : ℚ) * pQ kind j i) -
      if i = kind.g - 1 then (2 : ℚ) / (((kind.g - 1).factorial : ℕ) : ℚ) else 0
  termination_by (i, 1)
  decreasing_by
    exact Prod.Lex.right _ (by decide)

  /-- Ordinary power-series coefficient `[t^i] C(t)` in `ℚ`. -/
  @[expose] def cQ (kind : FaceKind) (i : ℕ) : ℚ :=
    match kind with
    | .square => bQ .square i
    | .honey =>
      match i with
      | 0 => 1
      | m + 1 => bQ .honey m / ((m + 1 : ℕ) : ℚ)
  termination_by (i, 2)
  decreasing_by
    · exact Prod.Lex.right _ (by decide)
    · exact Prod.Lex.left _ _ (Nat.lt_succ_self m)
end

/-- Ordinary power-series coefficient `[t^i] H(t)` in `ℚ`. -/
@[expose] def hQ (kind : FaceKind) (i : ℕ) : ℚ :=
  pQ kind 1 i

/-- The §9 face cap `U_i = i! [t^i] (B(t) C(t))` in `ℚ`. -/
@[expose] def UQ (kind : FaceKind) (i : ℕ) : ℚ :=
  (i.factorial : ℚ) * ∑ k ∈ range (i + 1), bQ kind k * cQ kind (i - k)

theorem pQ_zero_zero (kind : FaceKind) : pQ kind 0 0 = 1 := by
  rw [pQ]; simp

theorem pQ_succ_zero (kind : FaceKind) (r : ℕ) : pQ kind (r + 1) 0 = 0 := by
  rw [pQ]; simp

theorem pQ_zero_succ (kind : FaceKind) (m : ℕ) : pQ kind 0 (m + 1) = 0 := by
  rw [pQ]

theorem pQ_succ_succ (kind : FaceKind) (r m : ℕ) :
    pQ kind (r + 1) (m + 1) =
      (∑ k ∈ range (m + 1), cQ kind k * pQ kind r (m - k)) / ((m + 1 : ℕ) : ℚ) := by
  rw [pQ]
  congr 1
  exact sum_congr rfl fun k hk => by
    simp [Nat.lt_succ_iff.mp (mem_range.mp hk)]

theorem bQ_eq (kind : FaceKind) (i : ℕ) :
    bQ kind i = (∑ j ∈ range kind.g, (polyCoeff kind j : ℚ) * pQ kind j i) -
      if i = kind.g - 1 then (2 : ℚ) / (((kind.g - 1).factorial : ℕ) : ℚ) else 0 := by
  rw [bQ]

theorem cQ_square (i : ℕ) : cQ .square i = bQ .square i := by
  rw [cQ]

theorem cQ_honey_zero : cQ .honey 0 = 1 := by
  rw [cQ]

theorem cQ_honey_succ (m : ℕ) : cQ .honey (m + 1) = bQ .honey m / ((m + 1 : ℕ) : ℚ) := by
  rw [cQ]

theorem hQ_zero (kind : FaceKind) : hQ kind 0 = 0 :=
  pQ_succ_zero kind 0

theorem hQ_succ (kind : FaceKind) (m : ℕ) : hQ kind (m + 1) = cQ kind m / ((m + 1 : ℕ) : ℚ) := by
  unfold hQ
  rw [pQ_succ_succ]
  congr 1
  rw [sum_eq_single m]
  · simp [pQ_zero_zero]
  · intro k hk hne
    have hlt : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hk)) hne
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    have hsub : m - k = d + 1 := by omega
    rw [hsub, pQ_zero_succ, mul_zero]
  · intro hm; exact absurd (mem_range.mpr (Nat.lt_succ_self m)) hm

/-! ### Exponential integer coefficients in `ℕ` -/

mutual
  /-- Exponential coefficient `i! [t^i] (H(t)^j / j!)` in `ℕ`. -/
  @[expose] def pNat (kind : FaceKind) (j : ℕ) : ℕ → ℕ
    | 0 => if j = 0 then 1 else 0
    | m + 1 =>
      match j with
      | 0 => 0
      | r + 1 =>
        ∑ k ∈ range (m + 1),
          if _h : k ≤ m then m.choose k * cNat kind k * pNat kind r (m - k) else 0
  termination_by i => (i, 0)
  decreasing_by
    · exact Prod.Lex.left _ _ (Nat.lt_succ_of_le _h)
    · exact Prod.Lex.left _ _ (Nat.lt_succ_of_le (Nat.sub_le m k))

  /-- Exponential coefficient `i! [t^i] B(t)` in `ℕ`. -/
  @[expose] def bNat (kind : FaceKind) (i : ℕ) : ℕ :=
    (∑ j ∈ range kind.g, polyCoeff kind j * pNat kind j i) -
      if i = kind.g - 1 then 2 else 0
  termination_by (i, 1)
  decreasing_by
    exact Prod.Lex.right _ (by decide)

  /-- Exponential coefficient `i! [t^i] C(t)` in `ℕ`. -/
  @[expose] def cNat (kind : FaceKind) (i : ℕ) : ℕ :=
    match kind with
    | .square => bNat .square i
    | .honey =>
      match i with
      | 0 => 1
      | m + 1 => bNat .honey m
  termination_by (i, 2)
  decreasing_by
    · exact Prod.Lex.right _ (by decide)
    · exact Prod.Lex.left _ _ (Nat.lt_succ_self m)
end

/-- Exponential cap `U_i` in `ℕ`. -/
@[expose] def UNat (kind : FaceKind) (i : ℕ) : ℕ :=
  ∑ k ∈ range (i + 1), i.choose k * bNat kind k * cNat kind (i - k)

theorem pNat_zero_zero (kind : FaceKind) : pNat kind 0 0 = 1 := by
  rw [pNat]; simp

theorem pNat_succ_zero (kind : FaceKind) (r : ℕ) : pNat kind (r + 1) 0 = 0 := by
  rw [pNat]; simp

theorem pNat_zero_succ (kind : FaceKind) (m : ℕ) : pNat kind 0 (m + 1) = 0 := by
  rw [pNat]

theorem pNat_succ_succ (kind : FaceKind) (r m : ℕ) :
    pNat kind (r + 1) (m + 1) =
      ∑ k ∈ range (m + 1), m.choose k * cNat kind k * pNat kind r (m - k) := by
  rw [pNat]
  exact sum_congr rfl fun k hk => by
    simp [Nat.lt_succ_iff.mp (mem_range.mp hk)]

theorem bNat_eq (kind : FaceKind) (i : ℕ) :
    bNat kind i = (∑ j ∈ range kind.g, polyCoeff kind j * pNat kind j i) -
      if i = kind.g - 1 then 2 else 0 := by
  rw [bNat]

theorem cNat_square (i : ℕ) : cNat .square i = bNat .square i := by
  rw [cNat]

theorem cNat_honey_zero : cNat .honey 0 = 1 := by
  rw [cNat]

theorem cNat_honey_succ (m : ℕ) : cNat .honey (m + 1) = bNat .honey m := by
  rw [cNat]

/-! ### Subtraction-order checks and all-order nonnegativity -/

private theorem pNat_one_succ (kind : FaceKind) (m : ℕ) :
    pNat kind 1 (m + 1) = cNat kind m := by
  rw [pNat_succ_succ, sum_eq_single m]
  · simp [pNat_zero_zero]
  · intro k hk hne
    have hlt : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_range.mp hk)) hne
    have hsub : m - k = (m - k - 1) + 1 := by omega
    rw [hsub, pNat_zero_succ, mul_zero]
  · intro hm; exact absurd (mem_range.mpr (Nat.lt_succ_self m)) hm

private theorem poly_term_le_sum (kind : FaceKind) (j i : ℕ) (hj : j < kind.g) :
    polyCoeff kind j * pNat kind j i ≤ ∑ r ∈ range kind.g, polyCoeff kind r * pNat kind r i :=
  single_le_sum (f := fun r => polyCoeff kind r * pNat kind r i)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)

private theorem poly_term_le_bNat (kind : FaceKind) (j i : ℕ) (hj : j < kind.g)
    (hi : i ≠ kind.g - 1) :
    polyCoeff kind j * pNat kind j i ≤ bNat kind i := by
  rw [bNat_eq]
  simp only [hi, ↓reduceIte, Nat.sub_zero]
  exact poly_term_le_sum kind j i hj

private theorem square_sub_order :
    2 ≤ ∑ j ∈ range FaceKind.square.g, polyCoeff .square j * pNat .square j 3 := by
  have hp : polyCoeff .square 1 = 2 := by decide
  have hb0 : 1 ≤ bNat .square 0 := by
    have h := poly_term_le_bNat .square 0 0 (by decide) (by decide)
    simpa [polyCoeff, FaceKind.g, pNat_zero_zero] using h
  have hp1 : 1 ≤ pNat .square 1 1 := by
    rw [pNat_one_succ, cNat_square]; exact hb0
  have hb1 : 2 ≤ bNat .square 1 := by
    have h := poly_term_le_bNat .square 1 1 (by decide) (by decide)
    rw [hp] at h; omega
  have hp2 : 2 ≤ pNat .square 1 2 := by
    rw [pNat_one_succ, cNat_square]; exact hb1
  have hb2 : 4 ≤ bNat .square 2 := by
    have h := poly_term_le_bNat .square 1 2 (by decide) (by decide)
    rw [hp] at h; omega
  have hp3 : 4 ≤ pNat .square 1 3 := by
    rw [pNat_one_succ, cNat_square]; exact hb2
  have hsum := poly_term_le_sum .square 1 3 (by decide)
  rw [hp] at hsum; omega

private theorem honey_sub_order :
    2 ≤ ∑ j ∈ range FaceKind.honey.g, polyCoeff .honey j * pNat .honey j 5 := by
  have hp : polyCoeff .honey 1 = 2 := by decide
  have hp1 : 1 ≤ pNat .honey 1 1 := by
    rw [pNat_one_succ, cNat_honey_zero]
  have hb1 : 2 ≤ bNat .honey 1 := by
    have h := poly_term_le_bNat .honey 1 1 (by decide) (by decide)
    rw [hp] at h; omega
  have hp3 : 2 ≤ pNat .honey 1 3 := by
    rw [pNat_one_succ, cNat_honey_succ]; exact hb1
  have hb3 : 4 ≤ bNat .honey 3 := by
    have h := poly_term_le_bNat .honey 1 3 (by decide) (by decide)
    rw [hp] at h; omega
  have hp5 : 4 ≤ pNat .honey 1 5 := by
    rw [pNat_one_succ, cNat_honey_succ]; exact hb3
  have hsum := poly_term_le_sum .honey 1 5 (by decide)
  rw [hp] at hsum; omega

private theorem finset_sum_div {ι : Type*} (s : Finset ι) (f : ι → ℚ) (c : ℚ) :
    (∑ x ∈ s, f x) / c = ∑ x ∈ s, f x / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem sub_order_ge_two (kind : FaceKind) :
    2 ≤ ∑ j ∈ range kind.g, polyCoeff kind j * pNat kind j (kind.g - 1) := by
  cases kind
  · exact square_sub_order
  · exact honey_sub_order

private theorem choose_div_factorial_q {n k : ℕ} (hk : k ≤ n) :
    (1 : ℚ) / (k.factorial : ℚ) * (1 / ((n - k).factorial : ℚ)) =
      (n.choose k : ℚ) / (n.factorial : ℚ) := by
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk0 : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcm : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  field_simp
  linarith

/-- Equivalence between the rational power-series coefficients and the natural exponential
coefficients, proved by strong induction on `i` (only the subtraction orders `i = g - 1`
are checked concretely). -/
theorem coeff_Q_eq_Nat (kind : FaceKind) (i : ℕ) :
    (∀ j, pQ kind j i = (pNat kind j i : ℚ) / (i.factorial : ℚ)) ∧
    bQ kind i = (bNat kind i : ℚ) / (i.factorial : ℚ) ∧
    cQ kind i = (cNat kind i : ℚ) / (i.factorial : ℚ) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hp : ∀ j, pQ kind j i = (pNat kind j i : ℚ) / (i.factorial : ℚ) := by
      intro j
      cases i with
      | zero =>
        cases j with
        | zero => simp [pQ_zero_zero, pNat_zero_zero]
        | succ r => simp [pQ_succ_zero, pNat_succ_zero]
      | succ m =>
        cases j with
        | zero => simp [pQ_zero_succ, pNat_zero_succ]
        | succ r =>
          rw [pQ_succ_succ, pNat_succ_succ]
          have hsum :
              ∑ k ∈ range (m + 1), cQ kind k * pQ kind r (m - k) =
                ((∑ k ∈ range (m + 1), m.choose k * cNat kind k * pNat kind r (m - k) : ℕ) : ℚ) /
                  (m.factorial : ℚ) := by
            rw [Nat.cast_sum, finset_sum_div]
            refine sum_congr rfl fun k hk => ?_
            have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
            have hc := (ih k (Nat.lt_succ_of_le hkm)).2.2
            have hp' := (ih (m - k) (Nat.lt_succ_of_le (Nat.sub_le m k))).1 r
            rw [hc, hp']
            have hch := choose_div_factorial_q hkm
            push_cast
            calc
              (cNat kind k : ℚ) / (k.factorial : ℚ) *
                  ((pNat kind r (m - k) : ℚ) / ((m - k).factorial : ℚ))
                  = (cNat kind k : ℚ) * (pNat kind r (m - k) : ℚ) *
                      (1 / (k.factorial : ℚ) * (1 / ((m - k).factorial : ℚ))) := by ring
              _ = (cNat kind k : ℚ) * (pNat kind r (m - k) : ℚ) *
                      ((m.choose k : ℚ) / (m.factorial : ℚ)) := by rw [hch]
              _ = (m.choose k : ℚ) * (cNat kind k : ℚ) * (pNat kind r (m - k) : ℚ) /
                      (m.factorial : ℚ) := by ring
          rw [hsum, div_div, Nat.factorial_succ]
          push_cast
          ring
    have hb : bQ kind i = (bNat kind i : ℚ) / (i.factorial : ℚ) := by
      rw [bQ_eq, bNat_eq]
      have hsum :
          ∑ j ∈ range kind.g, (polyCoeff kind j : ℚ) * pQ kind j i =
            ((∑ j ∈ range kind.g, polyCoeff kind j * pNat kind j i : ℕ) : ℚ) / (i.factorial : ℚ) := by
        rw [Nat.cast_sum, finset_sum_div]
        refine sum_congr rfl fun j _ => ?_
        rw [hp j]
        push_cast
        ring
      rw [hsum]
      by_cases hi : i = kind.g - 1
      · subst hi
        simp only [↓reduceIte]
        have hge := sub_order_ge_two kind
        rw [Nat.cast_sub hge, Nat.cast_ofNat, sub_div]
      · simp [hi]
    have hc : cQ kind i = (cNat kind i : ℚ) / (i.factorial : ℚ) := by
      cases kind with
      | square => rw [cQ_square, cNat_square, hb]
      | honey =>
        cases i with
        | zero => simp [cQ_honey_zero, cNat_honey_zero]
        | succ m =>
          rw [cQ_honey_succ, cNat_honey_succ, (ih m (Nat.lt_succ_self m)).2.1,
            div_div, Nat.factorial_succ]
          push_cast
          ring
    exact ⟨hp, hb, hc⟩

theorem pQ_eq_pNat (kind : FaceKind) (j i : ℕ) :
    pQ kind j i = (pNat kind j i : ℚ) / (i.factorial : ℚ) :=
  (coeff_Q_eq_Nat kind i).1 j

theorem bQ_eq_bNat (kind : FaceKind) (i : ℕ) :
    bQ kind i = (bNat kind i : ℚ) / (i.factorial : ℚ) :=
  (coeff_Q_eq_Nat kind i).2.1

theorem cQ_eq_cNat (kind : FaceKind) (i : ℕ) :
    cQ kind i = (cNat kind i : ℚ) / (i.factorial : ℚ) :=
  (coeff_Q_eq_Nat kind i).2.2

theorem UQ_eq_UNat (kind : FaceKind) (i : ℕ) :
    UQ kind i = (UNat kind i : ℚ) := by
  unfold UQ UNat
  rw [Nat.cast_sum, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hki : k ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [bQ_eq_bNat, cQ_eq_cNat]
  have hch := choose_div_factorial_q hki
  have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  push_cast
  calc
    (i.factorial : ℚ) *
        ((bNat kind k : ℚ) / (k.factorial : ℚ) *
          ((cNat kind (i - k) : ℚ) / ((i - k).factorial : ℚ)))
        = (i.factorial : ℚ) * ((bNat kind k : ℚ) * (cNat kind (i - k) : ℚ)) *
            (1 / (k.factorial : ℚ) * (1 / ((i - k).factorial : ℚ))) := by ring
    _ = (i.factorial : ℚ) * ((bNat kind k : ℚ) * (cNat kind (i - k) : ℚ)) *
            ((i.choose k : ℚ) / (i.factorial : ℚ)) := by rw [hch]
    _ = (i.choose k : ℚ) * (bNat kind k : ℚ) * (cNat kind (i - k) : ℚ) := by
            field_simp

theorem pQ_nonneg (kind : FaceKind) (j i : ℕ) : 0 ≤ pQ kind j i := by
  rw [pQ_eq_pNat]; positivity

theorem hQ_nonneg (kind : FaceKind) (i : ℕ) : 0 ≤ hQ kind i :=
  pQ_nonneg kind 1 i

theorem bQ_nonneg (kind : FaceKind) (i : ℕ) : 0 ≤ bQ kind i := by
  rw [bQ_eq_bNat]; positivity

theorem cQ_nonneg (kind : FaceKind) (i : ℕ) : 0 ≤ cQ kind i := by
  rw [cQ_eq_cNat]; positivity

/-- All-order nonnegativity of the §9 face caps `U_i`. -/
theorem UQ_nonneg (kind : FaceKind) (i : ℕ) : 0 ≤ UQ kind i := by
  rw [UQ_eq_UNat]; positivity

/-! ### Fast `O(n^2)` DP evaluator for `UNat` -/

@[expose] def nextPascal (row : List ℕ) : List ℕ :=
  1 :: row.zipWith (· + ·) row.tail ++ [1]

@[expose] def pascalRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => nextPascal (pascalRow n)

private theorem pascalRow_eq (n : ℕ) :
    pascalRow n = (List.range (n + 1)).map (fun k => n.choose k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pascalRow, ih]
    apply List.ext_getElem
    · simp [nextPascal]
    · intro k hk1 hk2
      have hk : k < n + 2 := by simp at hk2; omega
      rw [List.getElem_map, List.getElem_range]
      cases k with
      | zero => simp [nextPascal]
      | succ k =>
        by_cases hkn : k < n
        · have h1 : k < (((List.range (n + 1)).map (n.choose ·)).zipWith (· + ·)
              ((List.range (n + 1)).map (n.choose ·)).tail).length := by
            simp; omega
          simp only [nextPascal, List.cons_append, List.getElem_cons_succ]
          rw [List.getElem_append_left h1, List.getElem_zipWith]
          simp [Nat.choose_succ_succ]
        · have hkeq : k = n := by omega
          subst k
          have h1 : (((List.range (n + 1)).map (n.choose ·)).zipWith (· + ·)
              ((List.range (n + 1)).map (n.choose ·)).tail).length = n := by
            simp
          simp only [nextPascal, List.cons_append, List.getElem_cons_succ]
          rw [List.getElem_append_right (by omega)]
          simp [h1]

@[expose] def convRow : List ℕ → List ℕ → List ℕ → ℕ
  | p :: ps, x :: xs, y :: ys => p * x * y + convRow ps xs ys
  | _, _, _ => 0

private theorem convRow_eq_sum_aux :
    ∀ (m : ℕ) (ps xs ys : List ℕ),
      ps.length = m → xs.length = m → ys.length = m →
      convRow ps xs ys =
        ∑ k ∈ range m, ps.getD k 0 * xs.getD k 0 * ys.getD k 0
  | 0, [], [], [], _, _, _ => by simp [convRow]
  | m + 1, p :: ps, x :: xs, y :: ys, h1, h2, h3 => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1 h2 h3
    rw [convRow, convRow_eq_sum_aux m ps xs ys h1 h2 h3, Finset.sum_range_succ']
    simp [add_comm]

private theorem convRow_eq_sum (i : ℕ) (f g : ℕ → ℕ) :
    convRow (pascalRow i) ((List.range (i + 1)).map f) (((List.range (i + 1)).map g).reverse) =
      ∑ k ∈ range (i + 1), i.choose k * f k * g (i - k) := by
  rw [pascalRow_eq, convRow_eq_sum_aux (i + 1) _ _ _ (by simp) (by simp) (by simp)]
  refine sum_congr rfl fun k hk => ?_
  have hki : k < i + 1 := mem_range.mp hk
  have hki' : k ≤ i := Nat.lt_succ_iff.mp hki
  have hrev : (((List.range (i + 1)).map g).reverse).getD k 0 = g (i - k) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega),
      Option.getD_some, List.getElem_reverse]
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    congr 1
  rw [hrev]
  simp [List.getD_eq_getElem?_getD, hki]

structure CapState where
  idx : ℕ
  pascal : List ℕ
  cFwd : List ℕ
  bRev : List ℕ
  pRevs : List (List ℕ)
  uRev : List ℕ

@[expose] def CapState.init (kind : FaceKind) : CapState :=
  { idx := 0
    pascal := [1]
    cFwd := []
    bRev := []
    pRevs := [1] :: List.replicate (kind.g - 1) [0]
    uRev := [] }

@[expose] def nextC (kind : FaceKind) (idx bi : ℕ) (bRev : List ℕ) : ℕ :=
  match kind with
  | .square => bi
  | .honey => match idx with
    | 0 => 1
    | _ + 1 => bRev.headD 0

@[expose] def CapState.step (kind : FaceKind) (st : CapState) : CapState :=
  let i := st.idx
  let bSum := (List.range kind.g).foldl
    (fun acc j => acc + polyCoeff kind j * (st.pRevs.getD j []).headD 0) 0
  let bi := bSum - if i = kind.g - 1 then 2 else 0
  let ci := nextC kind i bi st.bRev
  let cFwd' := st.cFwd ++ [ci]
  let bRev' := bi :: st.bRev
  let ui := convRow st.pascal cFwd' bRev'
  let pRevs' := (List.range kind.g).map fun j =>
    match j with
    | 0 => 0 :: st.pRevs.getD 0 []
    | r + 1 => convRow st.pascal cFwd' (st.pRevs.getD r []) :: st.pRevs.getD (r + 1) []
  { idx := i + 1
    pascal := nextPascal st.pascal
    cFwd := cFwd'
    bRev := bRev'
    pRevs := pRevs'
    uRev := ui :: st.uRev }

@[expose] def CapState.run (kind : FaceKind) : ℕ → CapState
  | 0 => CapState.init kind
  | n + 1 => (CapState.run kind n).step kind

/-- Fast `O(n^2)` DP computation of `[UNat kind 0, ..., UNat kind (n - 1)]`. -/
@[expose] def capsDP (kind : FaceKind) (n : ℕ) : List ℕ :=
  (CapState.run kind n).uRev.reverse

private def CapState.Inv (kind : FaceKind) (st : CapState) : Prop :=
  st.pascal = pascalRow st.idx ∧
  st.cFwd = (List.range st.idx).map (cNat kind) ∧
  st.bRev = ((List.range st.idx).map (bNat kind)).reverse ∧
  st.pRevs = (List.range kind.g).map
    (fun j => ((List.range (st.idx + 1)).map (pNat kind j)).reverse) ∧
  st.uRev = ((List.range st.idx).map (UNat kind)).reverse

private theorem foldl_add_range (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun acc j => acc + f j) 0 = ∑ j ∈ range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.sum_range_succ]

private theorem UNat_comm (kind : FaceKind) (i : ℕ) :
    ∑ k ∈ range (i + 1), i.choose k * cNat kind k * bNat kind (i - k) = UNat kind i := by
  unfold UNat
  rw [← Finset.sum_range_reflect (fun k => i.choose k * bNat kind k * cNat kind (i - k)) (i + 1)]
  refine sum_congr rfl fun k hk => ?_
  have hki : k ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have h1 : i + 1 - 1 - k = i - k := by omega
  have h2 : i - (i - k) = k := Nat.sub_sub_self hki
  rw [h1, h2, Nat.choose_symm hki]
  ring

private theorem CapState.init_inv (kind : FaceKind) : (CapState.init kind).Inv kind := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  cases kind <;>
    simp [CapState.init, FaceKind.g, List.range_succ, pNat_zero_zero, pNat_succ_zero]

private theorem nextC_eq (kind : FaceKind) (idx : ℕ) (bRev : List ℕ)
    (hbRev : bRev = ((List.range idx).map (bNat kind)).reverse) :
    nextC kind idx (bNat kind idx) bRev = cNat kind idx := by
  cases kind with
  | square => simp [nextC, cNat_square]
  | honey =>
    cases idx with
    | zero => simp [nextC, cNat_honey_zero]
    | succ m =>
      simp only [nextC]
      rw [cNat_honey_succ, hbRev, List.range_succ, List.map_append, List.map_singleton,
        List.reverse_append]
      simp

private theorem CapState.step_inv (kind : FaceKind) {st : CapState} (h : st.Inv kind) :
    (st.step kind).Inv kind := by
  rcases h with ⟨hpas, hcFwd, hbRev, hpRevs, huRev⟩
  have hpGet : ∀ j < kind.g,
      st.pRevs.getD j [] = ((List.range (st.idx + 1)).map (pNat kind j)).reverse := by
    intro j hj
    rw [hpRevs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
    simp
  have hpHead : ∀ j < kind.g, (st.pRevs.getD j []).headD 0 = pNat kind j st.idx := by
    intro j hj
    rw [hpGet j hj, List.range_succ, List.map_append, List.map_singleton, List.reverse_append]
    simp
  have hbSum :
      (List.range kind.g).foldl
        (fun acc j => acc + polyCoeff kind j * (st.pRevs.getD j []).headD 0) 0 =
      ∑ j ∈ range kind.g, polyCoeff kind j * pNat kind j st.idx := by
    rw [foldl_add_range]
    exact sum_congr rfl fun j hj => by rw [hpHead j (mem_range.mp hj)]
  have hbi :
      ((List.range kind.g).foldl
        (fun acc j => acc + polyCoeff kind j * (st.pRevs.getD j []).headD 0) 0 -
        if st.idx = kind.g - 1 then 2 else 0) = bNat kind st.idx := by
    rw [hbSum, bNat_eq]
  have hci := nextC_eq kind st.idx st.bRev hbRev
  have hcFwd' : st.cFwd ++ [cNat kind st.idx] = (List.range (st.idx + 1)).map (cNat kind) := by
    rw [hcFwd, List.range_succ, List.map_append, List.map_singleton]
  have hbRev' : bNat kind st.idx :: st.bRev =
      ((List.range (st.idx + 1)).map (bNat kind)).reverse := by
    rw [hbRev, List.range_succ, List.map_append, List.map_singleton, List.reverse_append]
    simp
  have hui : convRow st.pascal (st.cFwd ++ [cNat kind st.idx]) (bNat kind st.idx :: st.bRev) =
      UNat kind st.idx := by
    rw [hpas, hcFwd', hbRev', convRow_eq_sum, UNat_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [CapState.step, hpas, pascalRow]
  · simp only [CapState.step]
    rw [hbi, hci, hcFwd']
  · simp only [CapState.step]
    rw [hbi, hbRev']
  · simp only [CapState.step]
    rw [hbi, hci]
    apply List.ext_getElem (by simp)
    intro j hj1 hj2
    have hj : j < kind.g := by simpa using hj1
    simp only [List.getElem_map, List.getElem_range]
    cases j with
    | zero =>
      dsimp only
      rw [hpGet 0 hj, @List.range_succ (st.idx + 1), List.map_append, List.map_singleton,
        List.reverse_append]
      simp [pNat_zero_succ]
    | succ r =>
      dsimp only
      have hr : r < kind.g := Nat.lt_of_succ_lt hj
      rw [hpas, hcFwd', hpGet r hr, hpGet (r + 1) hj, convRow_eq_sum]
      rw [← pNat_succ_succ, @List.range_succ (st.idx + 1), List.map_append, List.map_singleton,
        List.reverse_append]
      simp
  · simp only [CapState.step]
    rw [hbi, hci, hui, huRev, List.range_succ, List.map_append, List.map_singleton,
      List.reverse_append]
    simp

private theorem run_inv (kind : FaceKind) (n : ℕ) :
    (CapState.run kind n).Inv kind ∧ (CapState.run kind n).idx = n := by
  induction n with
  | zero => exact ⟨CapState.init_inv kind, rfl⟩
  | succ n ih =>
    exact ⟨CapState.step_inv kind ih.1, by simp [CapState.run, CapState.step, ih.2]⟩

theorem capsDP_eq (kind : FaceKind) (n : ℕ) :
    capsDP kind n = (List.range n).map (UNat kind) := by
  unfold capsDP
  have ⟨hinv, hidx⟩ := run_inv kind n
  rw [hinv.2.2.2.2, hidx, List.reverse_reverse]

/-! ### Relaxed feasible family and uniform non-estimability -/

/-- A probability law `w` on `J = K - 1 ∈ ℕ` is feasible for the §9 relaxation if it
matches all supplied moments `A`, satisfies all terminal mass floors `floors` (indexed by `K`),
and obeys all face caps `U_i` for every order `i : ℕ`. -/
structure Feasible (kind : FaceKind) (A : List ℕ) (floors : List (ℕ × ℚ)) (w : Law.Mass) : Prop where
  prob : Law.Probability w
  moments : Law.Moments w (fun i => (A.getD i 0 : ℝ)) A.length
  floors : ∀ x ∈ floors, (x.2 : ℝ) ≤ w (x.1 - 1)
  caps : ∀ i : ℕ, ∃ M : ℝ, HasSum (fun j => w j * (j.descFactorial i : ℝ)) M ∧ M ≤ (UQ kind i : ℝ)

/-- If two feasible laws differ in `ρ` by more than `2ε`, no single real estimate can achieve
error at most `ε` uniformly over the relaxed family. -/
theorem no_uniform_estimator {kind : FaceKind} {A : List ℕ} {floors : List (ℕ × ℚ)}
    {w₁ w₂ : Law.Mass} {ε : ℝ}
    (h₁ : Feasible kind A floors w₁) (h₂ : Feasible kind A floors w₂)
    (hgap : 2 * ε < Law.rho w₂ - Law.rho w₁) :
    ¬ ∃ est : ℝ, ∀ w, Feasible kind A floors w → |Law.rho w - est| ≤ ε := by
  rintro ⟨est, hest⟩
  have e1 := abs_le.mp (hest w₁ h₁)
  have e2 := abs_le.mp (hest w₂ h₂)
  linarith

/-! ### Common-denominator rational witness verification -/

/-- A finitely supported rational probability distribution on `K ≥ 1` (`J = K - 1`) stored with
a common denominator `den` and nonnegative integer numerators `weights : List (ℕ × ℕ)`. -/
structure Witness where
  den : ℕ
  den_pos : 0 < den
  weights : List (ℕ × ℕ)
  rhoLcm : ℕ
  rhoLcm_pos : 0 < rhoLcm

/-- The real mass function `w : ℕ → ℝ` (on `J = K - 1`) induced by a `Witness`. -/
@[expose] noncomputable def Witness.toMass (W : Witness) : Law.Mass :=
  fun j => (((W.weights.filter (fun p => p.1 == j + 1)).map Prod.snd).sum : ℝ) / (W.den : ℝ)

private theorem hasSum_witness_mul (W : Witness) (hpos : ∀ p ∈ W.weights, 0 < p.1) (f : ℕ → ℝ) :
    HasSum (fun j => W.toMass j * f j)
      (((W.weights.map fun p => (p.2 : ℝ) * f (p.1 - 1)).sum) / (W.den : ℝ)) := by
  have haux : ∀ (l : List (ℕ × ℕ)), (∀ p ∈ l, 0 < p.1) →
      HasSum (fun j : ℕ =>
        ((((l.filter (fun p => p.1 == j + 1)).map Prod.snd).sum : ℕ) : ℝ) / (W.den : ℝ) * f j)
        (((l.map fun p => (p.2 : ℝ) * f (p.1 - 1)).sum) / (W.den : ℝ)) := by
    intro l
    induction l with
    | nil =>
      intro _
      simp [hasSum_zero]
    | cons p ps ih =>
      intro hp
      have hp0 : 0 < p.1 := hp p (List.mem_cons_self ..)
      have hps : ∀ q ∈ ps, 0 < q.1 := fun q hq => hp q (List.mem_cons_of_mem _ hq)
      have hsingle : HasSum (fun j : ℕ =>
          if j = p.1 - 1 then (p.2 : ℝ) / (W.den : ℝ) * f j else 0)
          ((p.2 : ℝ) * f (p.1 - 1) / (W.den : ℝ)) := by
        have h := hasSum_ite_eq (p.1 - 1) ((p.2 : ℝ) / (W.den : ℝ) * f (p.1 - 1))
        have h' : HasSum (fun j : ℕ => if j = p.1 - 1 then (p.2 : ℝ) / (W.den : ℝ) * f j else 0)
            ((p.2 : ℝ) / (W.den : ℝ) * f (p.1 - 1)) :=
          h.congr_fun fun j => by by_cases hj : j = p.1 - 1 <;> simp [hj]
        convert h' using 1
        ring
      have hsum := hsingle.add (ih hps)
      have hfun :
          (fun j : ℕ =>
            (if j = p.1 - 1 then (p.2 : ℝ) / (W.den : ℝ) * f j else 0) +
              (((ps.filter (fun q => q.1 == j + 1)).map Prod.snd).sum : ℝ) / (W.den : ℝ) * f j) =
          (fun j : ℕ =>
            ((((p :: ps).filter (fun q => q.1 == j + 1)).map Prod.snd).sum : ℝ) / (W.den : ℝ) * f j) := by
        ext j
        by_cases hj : p.1 = j + 1
        · have hj' : j = p.1 - 1 := by omega
          have hbeq : (p.1 == j + 1) = true := beq_iff_eq.mpr hj
          rw [List.filter_cons, hbeq]
          simp only [↓reduceIte, List.map_cons, List.sum_cons, Nat.cast_add, add_div, add_mul, hj']
        · have hj' : j ≠ p.1 - 1 := by omega
          have hbeq : (p.1 == j + 1) = false := beq_false_of_ne hj
          simp [hbeq, hj']
      rw [hfun] at hsum
      simpa only [List.map_cons, List.sum_cons, add_div] using hsum
  simpa [Witness.toMass] using haux W.weights hpos

/-- Iterative falling-factorial checker for moments `i < A.length` and caps `i < caps.length`. -/
@[expose] def checkMomentsAux (den : ℕ) (A : List ℕ) :
    ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | _, [], _ => true
  | i, u :: us, cur =>
    let s := (cur.map Prod.snd).sum
    let okMom := if i < A.length then s == A.getD i 0 * den else true
    let okCap := decide (s ≤ u * den)
    okMom && okCap && checkMomentsAux den A (i + 1) us (cur.map fun p => (p.1, p.2 * (p.1 - i)))

/-- Pure `Nat` boolean certificate checker for a `Witness`. -/
@[expose] def checkWitness (W : Witness) (A : List ℕ) (floors : List (ℕ × ℚ))
    (caps : List ℕ) (maxK valNum valDen : ℕ) : Bool :=
  decide (0 < valDen) &&
  decide (caps.length = maxK) &&
  decide (A.length ≤ maxK) &&
  W.weights.all (fun p => decide (0 < p.1) && decide (p.1 ≤ maxK) && (W.rhoLcm % p.1 == 0)) &&
  ((W.weights.map Prod.snd).sum == W.den) &&
  floors.all (fun x =>
    decide (0 < x.1) && decide (0 ≤ x.2.num) &&
    decide (x.2.num.toNat * W.den ≤
      x.2.den * ((W.weights.filter (fun p => p.1 == x.1)).map Prod.snd).sum)) &&
  checkMomentsAux W.den A 0 caps (W.weights.map fun p => (p.1 - 1, p.2)) &&
  ((W.weights.map fun p => p.2 * (W.rhoLcm / p.1)).sum * valDen ==
    valNum * (W.den * W.rhoLcm))

private theorem checkMomentsAux_sound (den : ℕ) (A : List ℕ) (weights : List (ℕ × ℕ)) :
    ∀ (i : ℕ) (us : List ℕ),
      checkMomentsAux den A i us
        (weights.map fun p => (p.1 - 1, p.2 * (p.1 - 1).descFactorial i)) = true →
      ∀ k < us.length,
        (i + k < A.length →
          (weights.map fun p => p.2 * (p.1 - 1).descFactorial (i + k)).sum =
            A.getD (i + k) 0 * den) ∧
        (weights.map fun p => p.2 * (p.1 - 1).descFactorial (i + k)).sum ≤
          us.getD k 0 * den
  | _, [], _, k, hk => by simp at hk
  | i, u :: us, h, k, hk => by
    simp only [checkMomentsAux, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hMom, hCap⟩, hRest⟩
    have hmap :
        (weights.map fun p => (p.1 - 1, p.2 * (p.1 - 1).descFactorial i)).map
          (fun p => (p.1, p.2 * (p.1 - i))) =
        weights.map fun p => (p.1 - 1, p.2 * (p.1 - 1).descFactorial (i + 1)) := by
      rw [List.map_map]
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, Prod.mk.injEq, true_and]
      rw [Nat.descFactorial_succ]
      ring
    rw [hmap] at hRest
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getD_cons_zero]
      have hsum_eq :
          ((weights.map fun p => (p.1 - 1, p.2 * (p.1 - 1).descFactorial i)).map Prod.snd).sum =
            (weights.map fun p => p.2 * (p.1 - 1).descFactorial i).sum := by
        rw [List.map_map]; rfl
      rw [hsum_eq] at hMom hCap
      refine ⟨fun hi => ?_, hCap⟩
      simp only [hi, ↓reduceIte, beq_iff_eq] at hMom
      exact hMom
    | succ k =>
      have hk' : k < us.length := by simpa using hk
      have ih := checkMomentsAux_sound den A weights (i + 1) us hRest k hk'
      have hadd : i + (k + 1) = i + 1 + k := by omega
      rw [hadd]
      simpa using ih

private theorem list_sum_div (l : List ℝ) (c : ℝ) :
    (l.map (· / c)).sum = l.sum / c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, add_div]

/-- Soundness of the pure `Nat` certificate checker `checkWitness`: any witness passing
`checkWitness` is feasible for the §9 relaxation (including all higher caps `i ≥ maxK`
where falling factorials vanish) and has the certified exact `Law.rho` value. -/
theorem checkWitness_sound (kind : FaceKind) (W : Witness) (A : List ℕ)
    (floors : List (ℕ × ℚ)) (maxK valNum valDen : ℕ)
    (h : checkWitness W A floors (capsDP kind maxK) maxK valNum valDen = true) :
    Feasible kind A floors W.toMass ∧
      Law.rho W.toMass = (valNum : ℝ) / (valDen : ℝ) := by
  unfold checkWitness at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hvalDen, hcapsLen⟩, hALen⟩, hWAll⟩, hMassSum⟩, hFloors⟩, hMomCaps⟩, hRhoEq⟩
  have hpos : ∀ p ∈ W.weights, 0 < p.1 := fun p hp => (hWAll p hp).1.1
  have hleMax : ∀ p ∈ W.weights, p.1 ≤ maxK := fun p hp => (hWAll p hp).1.2
  have hdvd : ∀ p ∈ W.weights, p.1 ∣ W.rhoLcm := fun p hp =>
    Nat.dvd_of_mod_eq_zero (hWAll p hp).2
  have hdenR : (W.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr W.den_pos.ne'
  have hProb : Law.Probability W.toMass := by
    refine ⟨fun j => by unfold Witness.toMass; positivity, ?_⟩
    have hs := hasSum_witness_mul W hpos (fun _ => (1 : ℝ))
    have hsum1 : ((W.weights.map fun p => (p.2 : ℝ) * 1).sum) / (W.den : ℝ) = 1 := by
      have : (W.weights.map fun p => (p.2 : ℝ) * 1).sum = ((W.weights.map Prod.snd).sum : ℝ) := by
        rw [Nat.cast_list_sum, List.map_map]
        congr 1
        refine List.map_congr_left fun p _ => by simp
      rw [this, hMassSum, div_self hdenR]
    rw [hsum1] at hs
    exact hs.congr_fun fun j => (mul_one (W.toMass j)).symm
  have hMomCaps' := checkMomentsAux_sound W.den A W.weights 0 (capsDP kind maxK) (by
    simpa [Nat.descFactorial_zero] using hMomCaps)
  have hMomentSum : ∀ i : ℕ,
      HasSum (fun j => W.toMass j * (j.descFactorial i : ℝ))
        ((((W.weights.map fun p => p.2 * (p.1 - 1).descFactorial i).sum : ℕ) : ℝ) / (W.den : ℝ)) := by
    intro i
    have hs := hasSum_witness_mul W hpos (fun j => (j.descFactorial i : ℝ))
    have heq : (W.weights.map fun p => (p.2 : ℝ) * ((p.1 - 1).descFactorial i : ℝ)).sum =
        ((W.weights.map fun p => p.2 * (p.1 - 1).descFactorial i).sum : ℕ) := by
      rw [Nat.cast_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun p _ => by simp
    simpa [heq] using hs
  have hMoments : Law.Moments W.toMass (fun i => (A.getD i 0 : ℝ)) A.length := by
    intro i hi
    have hiMax : i < (capsDP kind maxK).length := by omega
    have hEq : (W.weights.map fun p => p.2 * (p.1 - 1).descFactorial i).sum =
        A.getD i 0 * W.den := by
      simpa only [Nat.zero_add] using (hMomCaps' i hiMax).1 (by omega)
    have hs := hMomentSum i
    rw [hEq] at hs
    have hdiv : ((A.getD i 0 * W.den : ℕ) : ℝ) / (W.den : ℝ) = (A.getD i 0 : ℝ) := by
      push_cast; field_simp
    rw [hdiv] at hs
    exact hs
  have hFloorProp : ∀ x ∈ floors, (x.2 : ℝ) ≤ W.toMass (x.1 - 1) := by
    intro x hx
    rcases hFloors x hx with ⟨⟨hxpos, hnumNN⟩, hineq⟩
    have hxsub : x.1 - 1 + 1 = x.1 := Nat.sub_add_cancel hxpos
    unfold Witness.toMass
    rw [hxsub]
    have hq : (x.2 : ℝ) = (x.2.num : ℝ) / (x.2.den : ℝ) := by
      rw [Rat.cast_def]
    rw [hq]
    have hnumEq : (x.2.num : ℝ) = (x.2.num.toNat : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hnumNN).symm
    rw [hnumEq]
    have hqden : (0 : ℝ) < (x.2.den : ℝ) := Nat.cast_pos.mpr x.2.den_pos
    have hdenPos : (0 : ℝ) < (W.den : ℝ) := Nat.cast_pos.mpr W.den_pos
    rw [div_le_div_iff₀ hqden hdenPos]
    have hineq' : x.2.num.toNat * W.den ≤
        ((W.weights.filter (fun p => p.1 == x.1)).map Prod.snd).sum * x.2.den := by
      simpa [Nat.mul_comm] using hineq
    exact_mod_cast hineq'
  have hCapsProp : ∀ i : ℕ, ∃ M : ℝ,
      HasSum (fun j => W.toMass j * (j.descFactorial i : ℝ)) M ∧ M ≤ (UQ kind i : ℝ) := by
    intro i
    refine ⟨(((W.weights.map fun p => p.2 * (p.1 - 1).descFactorial i).sum : ℕ) : ℝ) / (W.den : ℝ),
      hMomentSum i, ?_⟩
    by_cases hi : i < maxK
    · have hi' : i < (capsDP kind maxK).length := by omega
      have hle : (W.weights.map fun p => p.2 * (p.1 - 1).descFactorial i).sum ≤
          (capsDP kind maxK).getD i 0 * W.den := by
        simpa only [Nat.zero_add] using (hMomCaps' i hi').2
      have hcapEq : (capsDP kind maxK).getD i 0 = UNat kind i := by
        rw [capsDP_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]
        simp
      rw [hcapEq] at hle
      have hdenPos : (0 : ℝ) < (W.den : ℝ) := Nat.cast_pos.mpr W.den_pos
      rw [UQ_eq_UNat, Rat.cast_natCast, div_le_iff₀ hdenPos]
      exact_mod_cast hle
    · have hzero : (W.weights.map fun p => p.2 * (p.1 - 1).descFactorial i).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        rcases List.mem_map.mp hz with ⟨p, hp, rfl⟩
        have hp1 : p.1 - 1 < i := by
          have := hpos p hp
          have := hleMax p hp
          omega
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hp1, mul_zero]
      rw [hzero, Nat.cast_zero, zero_div]
      exact_mod_cast UQ_nonneg kind i
  have hRho : Law.rho W.toMass = (valNum : ℝ) / (valDen : ℝ) := by
    have hs1 := hProb.hasSum_rho
    have hs2 := hasSum_witness_mul W hpos (fun j => (1 : ℝ) / ((j : ℝ) + 1))
    have heqFun : (fun j : ℕ => W.toMass j * (1 / ((j : ℝ) + 1))) =
        (fun j : ℕ => W.toMass j / ((j : ℝ) + 1)) := by
      ext j; ring
    rw [heqFun] at hs2
    have huniq := hs1.unique hs2
    rw [huniq]
    have hLcmPos : (0 : ℝ) < (W.rhoLcm : ℝ) := Nat.cast_pos.mpr W.rhoLcm_pos
    have hLcmNe : (W.rhoLcm : ℝ) ≠ 0 := hLcmPos.ne'
    have hValDenNe : (valDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hvalDen.ne'
    have hsumRho :
        (W.weights.map fun p => (p.2 : ℝ) * (1 / (((p.1 - 1 : ℕ) : ℝ) + 1))).sum =
          ((W.weights.map fun p => p.2 * (W.rhoLcm / p.1)).sum : ℝ) / (W.rhoLcm : ℝ) := by
      rw [Nat.cast_list_sum, ← list_sum_div, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun p hp => ?_
      have hp1 : 0 < p.1 := hpos p hp
      have hp1R : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp1.ne'
      have hcast : ((p.1 - 1 : ℕ) : ℝ) + 1 = (p.1 : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel hp1
      have hmul : (W.rhoLcm / p.1 : ℕ) * p.1 = W.rhoLcm := Nat.div_mul_cancel (hdvd p hp)
      have hmulR : ((W.rhoLcm / p.1 : ℕ) : ℝ) * (p.1 : ℝ) = (W.rhoLcm : ℝ) := by
        exact_mod_cast hmul
      simp only [Function.comp_apply, Nat.cast_mul, hcast]
      field_simp
      rw [← hmulR]
      ring
    rw [hsumRho, div_div]
    have hEqR :
        ((W.weights.map fun p => p.2 * (W.rhoLcm / p.1)).sum : ℝ) * (valDen : ℝ) =
          (valNum : ℝ) * ((W.den : ℝ) * (W.rhoLcm : ℝ)) := by
      exact_mod_cast hRhoEq
    rw [div_eq_div_iff (mul_ne_zero hLcmNe hdenR) hValDenNe]
    linarith
  exact ⟨⟨hProb, hMoments, hFloorProp, hCapsProp⟩, hRho⟩


/-! ### Three pairs of witness distributions (`precision_round3.txt` / `check.py`) -/

@[expose] def sq22Lower : Witness where
  den := 127767206197676341852244735798429229901094635774781905853644800000000000000
  den_pos := by decide
  weights := [
    (1, 22362224647956874323898271815279524338144448887369827106548559733207164500),
    (2, 12527038794497271954676206618728360960887433344268614870567644934005220560),
    (3, 15863452696473108132397703485768166416526392717979295221735809646314360320),
    (4, 18297299957475007810420165291171206766703028604090944388211404614158520000),
    (5, 3711231021981572401779791794281505282612488931138202626711332157440000000),
    (6, 24470128160694033228103320352356996741878541821593769491173437782902996000),
    (7, 3811069504026290786565736567701512910246108654130699548408526169019570432),
    (8, 1169227587692787532730691042164311986573099598397678949356860043397120000),
    (9, 15413191212503638974250706677870819723069913967126347333065002784887787500),
    (10, 2015621097679262847825960293639452767183717472366500789758526769273250000),
    (11, 199746233353190036196656496361123785472128942952536480256184254715097600),
    (12, 1554189771379963080442194420600610180881493641115940704371998249495062656),
    (13, 4971269847054587350222459558503791965830645779023676068432810304464968075),
    (17, 970314750602456836047603399063749594103341139301424949476932842999638460),
    (18, 301857392194876664997183219523901680407536694652249437343316813151802800),
    (22, 54744390654820183236038969105298683689810728599245910437685190930604320),
    (23, 68979237398671460425538090027566054788475818754076271212423296890873600),
    (28, 428783996629246482889230332110127281802024591682422468511938563959680),
    (29, 5084932132256995251603478518892854341254794209601697972420874477598750),
    (36, 71265500140664446819375235273399516513040491745893122257328908590400),
    (37, 34373295669073614493448347982347430309337421356797591806215723054424),
    (45, 228341211501181610143820914939444904478344385176992071119705109375),
    (46, 310452772898568571825077743402028832370327284029595488286441464000),
    (57, 36496389793710746996952278607764019530691124717988181849974148),
    (58, 302751478688809457951460713444648967004128564115800467076212400)]
  rhoLcm := 2872543794120
  rhoLcm_pos := by decide
@[expose] def sq22LowerNum : ℕ := 1725718429013002643765027764079099375253856747223494057
@[expose] def sq22LowerDen : ℕ := 4739398672558582085118196892125069600590030336000000000

@[expose] def sq22Upper : Witness where
  den := 309240245063849390546150370886505098239506596940364638576827674336721920000000000000
  den_pos := by decide
  weights := [
    (1, 54229002551850307750410428617407406687477588270281519887231738814286631211286936356),
    (2, 28963856614308094343609187587147560704245696633871169550543812002969828052586470560),
    (3, 46115428072502588522905507102776068705240957311344080083964207479965494527960041000),
    (4, 19317478189095483789402636989700277292992885935894150149486104740215865809168928000),
    (5, 57616336657148491352538245092116098904824998930615507356166408164436730218893927840),
    (6, 6365518866526407385445035803324865669784409098578304191628699756370701482972800000),
    (7, 25110749799069188742200987434944741686068573150334058123265582272435780658046607400),
    (8, 35601297293720941931503663193256709057189823329716547696031496948185590323919795200),
    (9, 2018053318679314625503375312103630011110946489073363676617287401230390162530773000),
    (10, 764521818647063413656143647063224016409308138136578898843828641131806362875193200),
    (11, 21141149898357061193202190171127083664845866189273345777918321468012536607065256255),
    (12, 4635112799440589577543777904387885747241469545599010611800083490578923195830412800),
    (15, 4260264467181741827632233707205698497589505740420348921680106584863688225127408400),
    (16, 2249737764375933449283496993001975585598118800512641055338996723357209245025018880),
    (20, 469200002852398085135517371497372654566183836273093389849487177286145191782380800),
    (21, 334707206610021141819808458375081188379822872807103685235738934728693117346268512),
    (26, 25259647319047457985335800442516839292110902080880016034980440353380639343164704),
    (27, 21476432110190858393863599630325656411448915626175375611320716087551966264579390),
    (33, 299486880026756777778974202565745792596192291189956068522764614438219967590300),
    (34, 786457263806844851694190459551832162181077388301550794846223797097953853772000),
    (42, 3176862419949275648860239688677546759355360806149615565052146308340559023600),
    (43, 4535781235122421926305029987632846613399797577931518278455252247372520182875),
    (54, 4443138538715694352533711101737941659771161787013403607337934009249152000),
    (55, 2823897885868379372959569944315202298938260941915028028529887622295714760),
    (121, 67814045571500735835588866379461812653828448547059483528602168)]
  rhoLcm := 17385928560
  rhoLcm_pos := by decide
@[expose] def sq22UpperNum : ℕ := 951792327841393995761258740108516442341937734098847
@[expose] def sq22UpperDen : ℕ := 2613770415609900121707466591880819147952000000000000

@[expose] def h25Lower : Witness where
  den := 3613640677933156560140204877499029215793050967976060957128494337358799266650000961245806592000000000000
  den_pos := by decide
  weights := [
    (1, 506638756841292781299758883764899753991798403897182621176845912531652163437529765380195847723196457110),
    (2, 563303517849748954436499354787323790143255520399416415028954570606508114770755452282723250308776071464),
    (3, 640165916207698056294144722445804923830618206953219568161566915624069825047765687802086929094822422400),
    (4, 766044560147986770685280129092190065606969983142499752992951501831175404178888472850023719446568320000),
    (5, 329533169375166059892331796576804395408240092580940434978720050350787321997641232288884239957113900000),
    (6, 300079773680099933395998054591174287113738358657451584990104667961882271631051486066189714535360713100),
    (7, 146148598038487982063667489151711427684456663020979956406795890407874507528871779399833247246881797856),
    (8, 191615928963943946339432902790915384759123998371716874145647228304202728543153589900131587765693696480),
    (9, 32091483686965394296709733234029859762336902762536876687800629279633936875076141940947460701552640000),
    (10, 66038339682899676884989979999674725055419787115205679604916178162514428497749356550928972246347325000),
    (11, 37544457554432230436686341170740596698731258197867121422156706835467065116672277084160244777827479360),
    (12, 7048034714885595884167677876855001557163179577378797659210796020917494517676527897744759836125429760),
    (13, 11219622302651978602048991242357894236893362260959706310815716567166522788613636215353435521349377600),
    (14, 11685279680657434673156168884584963891741454411038628232937443447953555256007418892182884734304402000),
    (15, 739262399440586150958204079548536641680253029198174120796216220712430230374708913094832216250000000),
    (16, 400022268113502108276871363901005390023009519652954092613308904244872229758859791666746528000000000),
    (17, 2310816997209775846836516372292496860091504881178298443502311594779416248836027011720930306505206870),
    (18, 766500062175068684297017237250218806829494619304902531192401027139938742977739962693605889337783800),
    (21, 170031106453948373970878424267894289437422619275230141749461025750939196833116451039221451580869600),
    (22, 87037582279889243311431180319504244019300618328280314408974316071078437342034009746466675758440935),
    (26, 7114314931736841231972799033882029295254452000982582079275353087924310555358028197061793638034840),
    (27, 2315446871646069255876487348476921915941763848959270017862562124728801513730278590900999193860416),
    (32, 125637853097281516909117699178993878374750622508040546018158788977992467900004599837207888645824),
    (33, 12748507880020286608162191134621884106357918078577224338014387055291698565726839197867052874770),
    (39, 577453766111866967052733295074223811327750546008784278390308487229260305282444503234426468000),
    (40, 64543567864727646548050811028676858237191940559909128453080088252440276970538972477886900000),
    (48, 300653290870125486643124323446245955648059185843533889802418986017281916287171028700251200),
    (49, 104647067859053420437587164984282889970722281962879671014549872314641897276850925887701250),
    (86, 66574158244999662177935605777303178440141845701020640157590449683999501972930365)]
  rhoLcm := 22127545440
  rhoLcm_pos := by decide
@[expose] def h25LowerNum : ℕ := 86169053802881138550654391352162517481452802105989074795300341525449968524673
@[expose] def h25LowerDen : ℕ := 227275390551923676664501153602632970992877219729999180370505591527833600000000

@[expose] def h25Upper : Witness where
  den := 3617940553912386675844615849491957764831067184716883746446788494424748851200000000000
  den_pos := by decide
  weights := [
    (1, 507248058416526966688169405987434370199083310509377143474364639416189195038535211200),
    (2, 563855446574719684622467135843237924204674069419306410839825756998925155518904846400),
    (3, 641934970883627195357248014182295387934808875781431086774879182185937466229826584275),
    (4, 761699493154554085210596673004690685908955368087917709292534788838192149272066308864),
    (5, 348619849603869219919497538478711389899728936256403893870298058215164087898457280000),
    (6, 252907844905315108936447697143009278585837027362299056639600996220443653114255616000),
    (7, 234061375557007682599018140640994865278315001182601314307507976314931505324969292000),
    (8, 75952052844224501913505480512138206746299259015629624377740658724403020525143424000),
    (9, 134434790433427773444195367822607261232951792727735559373929063808898341818024312736),
    (10, 20149156596029518440477566603278221005433841350179843829166320282872848211509248000),
    (11, 25476908037782562097892945432405312475681349257221666491965116913835725842075502000),
    (12, 36163231836703634191895006242059035258593417686042232179646915756631844239615904000),
    (13, 2492320562466542690573077606030527995750173484994582922977884685370214070000000000),
    (14, 983684263512246513048425860993957187634931885471184451808019503804361430334863360),
    (15, 9949119171134804392180108407027300091182914616644682506791069433023867646130520000),
    (16, 400498255156796680515537947766007381371873788290589264047574994394485580800000000),
    (17, 198498299371860116813233510172265232614920559161158531533283284868177609725000000),
    (18, 403778284059241902997215396339000613792423407172126284330160067187616067700432000),
    (19, 924747522654850779672736952364599223197125694365500813526210461438077000793720045),
    (23, 74500101184463307571712877734560560077676310110409622516267994129845080349628000),
    (24, 7768709657575947941152465654996227317755533703839777029615761242570621750133760),
    (28, 2064735425920662046182024015266822315843587091608945959314866596829644607353600),
    (29, 367057035537801771833718825965045509455759516571144256688551700307754637436416),
    (34, 23338355041904024252123410822902989050277209477056033634042952176719435802944),
    (35, 4675555388719420475551271993487244076694630754092054994773649800743666155125),
    (41, 51408389421766192176356540072047683142022948811252275871724667979391164000),
    (42, 41584810038920653931402513932235619859962352274052909333617261348833088000),
    (51, 29496694871639616701832895064157805308242599076707518652855000511803675),
    (52, 5774849070447433027676430359253675082175898082409603970743867949369600)]
  rhoLcm := 6366178138320
  rhoLcm_pos := by decide
@[expose] def h25UpperNum : ℕ := 94674676477988929413060107152787065657015053859918906822789288157
@[expose] def h25UpperDen : ℕ := 249709355812789586405734577887069483141369643807768208998400000000

@[expose] def h26Lower : Witness where
  den := 1173729322967551792205229474228617487676271988010807864749477743173660996525206263562240000000000000
  den_pos := by decide
  weights := [
    (1, 164559626965923024440486525583222091137260894727586790383620688193904685689989413715262037242934560),
    (2, 182951474592350935748247466836116577919507746317946230904975791660085626564071888836562180964736000),
    (3, 208027992069249877614892075392353449940875784803925831193267244099135572089892642397219981611820800),
    (4, 248342884303623221183538239866173001165374769936404551889395182576921485254629158510891079393825200),
    (5, 108533765215988545105936406742459698739080175329826977307173258324200198410759240687000332931465075),
    (6, 94211486975917196568560917934046016364827248183810240356395212775527584745386217491140198184724864),
    (7, 52173130649331277579974919426282500726303938469859635937889539881773223829887353486479684514784000),
    (8, 58401039426321776039400426849662631441121993963650682366403148689293393151053717275620041402224000),
    (9, 10423481131076327333534306745503832044217661129244108169916626093172932208867269609270332620800000),
    (10, 25389180783327421319428473843218719620069037141658623224088504831726933826374064682035229174912000),
    (11, 8283783395177750245393764214336236781136399982877622047516338636626248576604244709643662492606656),
    (12, 2289238402885693040150787836591807185286218032171271450899071022976314322666585417943002329907200),
    (13, 6748770920768979698611903815326147163638963967591948293498485760780839861376518201109240089638000),
    (14, 1432609498371024628739760128723231800361710146259182389648598862887532242388634013379050186576000),
    (15, 240116279653750682024460296100528036491460477491387322020273725799665288906734600329606250000000),
    (16, 884301521663315349444829281159090366817994095032196000845067422193002910020286336131830038524160),
    (17, 670061300075595325332205394455762229122603093482029955722108387182754971027383156460090613652000),
    (20, 112657010642662776231400157808003945399706321938682361286200102081995576116439651375469090796000),
    (21, 45539140100141170079535245590026950163721228503659395501298907975950362190668431140495912883045),
    (24, 1636150472090732833534702832875891960346433809957581190779788964380031722106198387020321264000),
    (25, 6344004384712113753110999862005917009595730464991883910147111047022770885693909419029507544000),
    (30, 198146632947985819624384838032100672710559017569157332997403377463636028418964608242790204800),
    (31, 2963972964343200992039283334880604061627696493590736891409020913084286145634442515073689216),
    (36, 2003362866918476040162364587424713797588788358845024665141586534019506396487953979937840624),
    (37, 109947188673914962811687786320762680590203487909888862495647910953355661711894428128873925),
    (43, 4163948821468276103544072468651940007611034680920828824098491662266665545826071111336000),
    (44, 2164545496542424084949564398050739498975768183590881882747152205969315946477096806928000),
    (53, 1671075043074581839841354647979108252093832014467127232996336990513071590534536153075),
    (54, 340194169028768286033362140109516726458134804582035692191941986884882647536739356800)]
  rhoLcm := 480412719586800
  rhoLcm_pos := by decide
@[expose] def h26LowerNum : ℕ := 15399852033034672333170257532371762813722075582004985506480873035655431635272207
@[expose] def h26LowerDen : ℕ := 40617912445672832403033526054598831331333144907731822331730778390528000000000000

@[expose] def h26Upper : Witness where
  den := 492358925252028109206213847107264246466574514606116681702670215971152916685531381760000000000
  den_pos := by decide
  weights := [
    (1, 69030328206998609454027854207977392682688403599414479839125107366987940319346505894030045400),
    (2, 76736453926339809797631194098513374785636905813016607498205275835014471925677338258004302475),
    (3, 87339982941496023908758640801927136937525956670232874911531514429586306459413542268270300870),
    (4, 103757780537079575930023548961970088161878526337296159779200089595623686901373763981931328000),
    (5, 47104873119938260540119621352890866180808198515903501003862455391240871334505428865942854400),
    (6, 35228484270044301661207527327369995361539410499071603061994693848160941760629174344404492000),
    (7, 30474678087549058889514714144048644280895430692793645602825316880711834732115146286256718000),
    (8, 11931051559341358709384046695119739024101240033131664325133994606334698805198044654579242240),
    (9, 17238139595796646619446913558853080001254767178149020512235705989199787435267863901566539200),
    (10, 2742061937869017835729509283649184650845340685878629940497234712404053319715966733936230400),
    (11, 4194767228152963118223641657015886722804250078310683133913327759522241294956252158985251500),
    (12, 4332406613908408478645053019451734469289628624901012966156857963227809940778592879930912000),
    (13, 339175355491281360301077393824954107905584092274055606014896780551642240185309698500000000),
    (14, 427438757715706807776962109637903605890162775948829767403476859131782264841226775513976000),
    (15, 1190504068656460215206520955816281005213578299634352014543464914670513953065422901133212896),
    (16, 54503076414861440465545827658070533808830961189986545619614991491590974233416451840000000),
    (17, 27013271193026654666645170335706091281111265420968542831906623917362189676329372648750000),
    (18, 91801073453347784395955796774561104309952924180047264142906565904461560420794386708170825),
    (19, 104333348879300862666163260006374049168013574008286881406207605366099920320474606458878375),
    (22, 1753393217043948382750914215815308129094758006027297185506028798712821575171668110364000),
    (23, 10961576175984522844783574149872369834403060705221446920782693093582429936771267052105200),
    (27, 97744038370503358825755413429899663542161614173396964570277020564461234124454335437900),
    (28, 329838288255111587393098969965547181504640247802249874254324654022760244858780929870080),
    (33, 2216165178612896431865141280555880476591244236241013298641703419318292986970439295160),
    (34, 3486814609373136921918000088184258927291933061147531124352270409870768231598545215925),
    (40, 3002566060436206765204282563454508498588961842263999217190991661807346499595256576),
    (41, 17996950106100516379920747323810810314523499303253206580889538777511528591232928000),
    (50, 9368272335711051764292149925232433218878432590304381008898330213467825570425575),
    (51, 1762626942581354737916167944841977856771745720487146765452642306964753184392475),
    (90, 588806905582639645880257421639402708633608709226279919334930363504528)]
  rhoLcm := 3292850761200
  rhoLcm_pos := by decide
@[expose] def h26UpperNum : ℕ := 498343105571423950971699768852845925887679637644227443770740094503
@[expose] def h26UpperDen : ℕ := 1314405764597957355906025702068428231616734441044149534720000000000

/-! ### Certified feasibility, separation ratios, and uniform non-estimability -/

private theorem ratio_ge_of_nat {uN uD lN lD epsDen thrNum thrDen : ℕ}
    {rU rL : ℝ}
    (hu : rU = (uN : ℝ) / (uD : ℝ)) (hl : rL = (lN : ℝ) / (lD : ℝ))
    (huD : 0 < uD) (hlD : 0 < lD) (heps : 0 < epsDen) (hthr : 0 < thrDen)
    (hineq : 2 * thrNum * uD * lD + lN * uD * epsDen * thrDen ≤
      uN * lD * epsDen * thrDen) :
    (thrNum : ℝ) / (thrDen : ℝ) ≤ (rU - rL) / (2 * ((1 : ℝ) / (epsDen : ℝ))) := by
  rw [hu, hl]
  have huDR : (0 : ℝ) < (uD : ℝ) := Nat.cast_pos.mpr huD
  have hlDR : (0 : ℝ) < (lD : ℝ) := Nat.cast_pos.mpr hlD
  have hepsR : (0 : ℝ) < (epsDen : ℝ) := Nat.cast_pos.mpr heps
  have hthrR : (0 : ℝ) < (thrDen : ℝ) := Nat.cast_pos.mpr hthr
  have h2eps : (0 : ℝ) < 2 * ((1 : ℝ) / (epsDen : ℝ)) := by positivity
  rw [le_div_iff₀ h2eps]
  have hsub : (uN : ℝ) / (uD : ℝ) - (lN : ℝ) / (lD : ℝ) =
      ((uN : ℝ) * (lD : ℝ) - (lN : ℝ) * (uD : ℝ)) / ((uD : ℝ) * (lD : ℝ)) := by
    field_simp
  rw [hsub]
  have hmul : (thrNum : ℝ) / (thrDen : ℝ) * (2 * ((1 : ℝ) / (epsDen : ℝ))) =
      (2 * (thrNum : ℝ)) / ((thrDen : ℝ) * (epsDen : ℝ)) := by
    field_simp
  rw [hmul, div_le_div_iff₀ (mul_pos hthrR hepsR) (mul_pos huDR hlDR)]
  have hineqR :
      (2 : ℝ) * (thrNum : ℝ) * (uD : ℝ) * (lD : ℝ) +
        (lN : ℝ) * (uD : ℝ) * (epsDen : ℝ) * (thrDen : ℝ) ≤
      (uN : ℝ) * (lD : ℝ) * (epsDen : ℝ) * (thrDen : ℝ) := by
    exact_mod_cast hineq
  linarith

set_option maxHeartbeats 4000000 in
theorem sq22Lower_feasible :
    Feasible .square V2Data.square22.A V2Data.square22.floors sq22Lower.toMass ∧
      Law.rho sq22Lower.toMass = (sq22LowerNum : ℝ) / (sq22LowerDen : ℝ) :=
  checkWitness_sound .square sq22Lower V2Data.square22.A V2Data.square22.floors
    58 sq22LowerNum sq22LowerDen (by decide +kernel)

set_option maxHeartbeats 8000000 in
theorem sq22Upper_feasible :
    Feasible .square V2Data.square22.A V2Data.square22.floors sq22Upper.toMass ∧
      Law.rho sq22Upper.toMass = (sq22UpperNum : ℝ) / (sq22UpperDen : ℝ) :=
  checkWitness_sound .square sq22Upper V2Data.square22.A V2Data.square22.floors
    121 sq22UpperNum sq22UpperDen (by decide +kernel)

set_option maxHeartbeats 8000000 in
theorem h25Lower_feasible :
    Feasible .honey V2Data.honey25.A V2Data.honey25.floors h25Lower.toMass ∧
      Law.rho h25Lower.toMass = (h25LowerNum : ℝ) / (h25LowerDen : ℝ) :=
  checkWitness_sound .honey h25Lower V2Data.honey25.A V2Data.honey25.floors
    86 h25LowerNum h25LowerDen (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem h25Upper_feasible :
    Feasible .honey V2Data.honey25.A V2Data.honey25.floors h25Upper.toMass ∧
      Law.rho h25Upper.toMass = (h25UpperNum : ℝ) / (h25UpperDen : ℝ) :=
  checkWitness_sound .honey h25Upper V2Data.honey25.A V2Data.honey25.floors
    52 h25UpperNum h25UpperDen (by decide +kernel)

set_option maxHeartbeats 4000000 in
theorem h26Lower_feasible :
    Feasible .honey V2Data.honey26.A V2Data.honey26.floors h26Lower.toMass ∧
      Law.rho h26Lower.toMass = (h26LowerNum : ℝ) / (h26LowerDen : ℝ) :=
  checkWitness_sound .honey h26Lower V2Data.honey26.A V2Data.honey26.floors
    54 h26LowerNum h26LowerDen (by decide +kernel)

set_option maxHeartbeats 8000000 in
theorem h26Upper_feasible :
    Feasible .honey V2Data.honey26.A V2Data.honey26.floors h26Upper.toMass ∧
      Law.rho h26Upper.toMass = (h26UpperNum : ℝ) / (h26UpperDen : ℝ) :=
  checkWitness_sound .honey h26Upper V2Data.honey26.A V2Data.honey26.floors
    90 h26UpperNum h26UpperDen (by decide +kernel)

/-- Square `N = 22`, `ε = 10⁻⁷`: objective separation divided by `2ε` is at least `117.664`. -/
theorem square22_ratio :
    (117664 : ℝ) / 1000 ≤
      (Law.rho sq22Upper.toMass - Law.rho sq22Lower.toMass) / (2 * ((1 : ℝ) / ((10 ^ 7 : ℕ) : ℝ))) :=
  ratio_ge_of_nat sq22Upper_feasible.2 sq22Lower_feasible.2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

/-- Honeycomb `N = 25`, `ε = 10⁻⁸`: objective separation divided by `2ε` is at least `4.542`. -/
theorem honey25_ratio :
    (4542 : ℝ) / 1000 ≤
      (Law.rho h25Upper.toMass - Law.rho h25Lower.toMass) / (2 * ((1 : ℝ) / ((10 ^ 8 : ℕ) : ℝ))) :=
  ratio_ge_of_nat h25Upper_feasible.2 h25Lower_feasible.2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

/-- Honeycomb `N = 26`, `ε = 10⁻⁸`: objective separation divided by `2ε` is at least `2.195`. -/
theorem honey26_ratio :
    (2195 : ℝ) / 1000 ≤
      (Law.rho h26Upper.toMass - Law.rho h26Lower.toMass) / (2 * ((1 : ℝ) / ((10 ^ 8 : ℕ) : ℝ))) :=
  ratio_ge_of_nat h26Upper_feasible.2 h26Lower_feasible.2
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)

/-- No single estimate achieves error `≤ 10⁻⁷` uniformly over the square `N = 22` §9 relaxation. -/
theorem square22_obstruction :
    ¬ ∃ est : ℝ, ∀ w, Feasible .square V2Data.square22.A V2Data.square22.floors w →
      |Law.rho w - est| ≤ (1 : ℝ) / ((10 ^ 7 : ℕ) : ℝ) := by
  refine no_uniform_estimator sq22Lower_feasible.1 sq22Upper_feasible.1 ?_
  have h := square22_ratio
  have h2eps : (0 : ℝ) < 2 * ((1 : ℝ) / ((10 ^ 7 : ℕ) : ℝ)) := by positivity
  have h1 : (1 : ℝ) < (Law.rho sq22Upper.toMass - Law.rho sq22Lower.toMass) /
      (2 * ((1 : ℝ) / ((10 ^ 7 : ℕ) : ℝ))) := by linarith
  simpa using (lt_div_iff₀ h2eps).mp h1

/-- No single estimate achieves error `≤ 10⁻⁸` uniformly over the honeycomb `N = 25` §9 relaxation. -/
theorem honey25_obstruction :
    ¬ ∃ est : ℝ, ∀ w, Feasible .honey V2Data.honey25.A V2Data.honey25.floors w →
      |Law.rho w - est| ≤ (1 : ℝ) / ((10 ^ 8 : ℕ) : ℝ) := by
  refine no_uniform_estimator h25Lower_feasible.1 h25Upper_feasible.1 ?_
  have h := honey25_ratio
  have h2eps : (0 : ℝ) < 2 * ((1 : ℝ) / ((10 ^ 8 : ℕ) : ℝ)) := by positivity
  have h1 : (1 : ℝ) < (Law.rho h25Upper.toMass - Law.rho h25Lower.toMass) /
      (2 * ((1 : ℝ) / ((10 ^ 8 : ℕ) : ℝ))) := by linarith
  simpa using (lt_div_iff₀ h2eps).mp h1

/-- No single estimate achieves error `≤ 10⁻⁸` uniformly over the honeycomb `N = 26` §9 relaxation. -/
theorem honey26_obstruction :
    ¬ ∃ est : ℝ, ∀ w, Feasible .honey V2Data.honey26.A V2Data.honey26.floors w →
      |Law.rho w - est| ≤ (1 : ℝ) / ((10 ^ 8 : ℕ) : ℝ) := by
  refine no_uniform_estimator h26Lower_feasible.1 h26Upper_feasible.1 ?_
  have h := honey26_ratio
  have h2eps : (0 : ℝ) < 2 * ((1 : ℝ) / ((10 ^ 8 : ℕ) : ℝ)) := by positivity
  have h1 : (1 : ℝ) < (Law.rho h26Upper.toMass - Law.rho h26Lower.toMass) /
      (2 * ((1 : ℝ) / ((10 ^ 8 : ℕ) : ℝ))) := by linarith
  simpa using (lt_div_iff₀ h2eps).mp h1

end RsaMoments.Obstruction
