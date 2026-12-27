module
public import RsaMoments.GeneralCost
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import all RsaMoments.GeneralCost
import all RsaMoments.RateUpper
import all RsaMoments.Law

public section
namespace RsaMoments.RationalApprox
open Finset MeasureTheory RsaMoments.Law RsaMoments.GeneralCost

/-! ### Rational parameters and approximation -/

def qQ (d : ℕ) : ℚ := ((d : ℚ) - 2) / ((d : ℚ) - 1)

def cQ (d N : ℕ) : ℚ := qQ d * (1 + 1 / (N : ℚ))

def BhatQ (d : ℕ) (c : ℚ) : ℚ :=
  ((1 - qQ d) / (1 - qQ d / c)) ^ 3

def rateCoeffQ (c : ℚ) (n i : ℕ) : ℚ :=
  match n, i with
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, k + 1 => (c ^ 2 - 1) ^ (k + 1) * (m.choose k : ℚ) * (c ^ 2) ^ (m - k)

def rateGQ (c : ℚ) (A : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ range (n + 1), rateCoeffQ c n i / (i.factorial : ℚ) * A i

def approxQ (c : ℚ) (N : ℕ) (A : ℕ → ℚ) : ℚ :=
  ∑ n ∈ range N, rateGQ c A n * integralQ c N n

def radiusQ (d : ℕ) (c : ℚ) (N : ℕ) : ℚ :=
  BhatQ d c * c ^ N / ((1 - c) * (1 - c ^ 2) * ((N : ℚ) + 1)) +
    BhatQ d c * c ^ (2 * N) / (1 - c)

def centerQ (d N : ℕ) (A : ℕ → ℚ) : ℚ :=
  approxQ (cQ d N) N A

def errorRadiusQ (d N : ℕ) : ℚ :=
  radiusQ d (cQ d N) N

/-! ### Casting helpers -/

private lemma qQ_cast (d : ℕ) : (qQ d : ℝ) = q d := by
  unfold qQ q
  push_cast
  rfl

private lemma rateCoeffQ_cast (c : ℚ) (n i : ℕ) :
    (rateCoeffQ c n i : ℝ) = rateCoeff (c : ℝ) n i := by
  cases n <;> cases i <;> simp [rateCoeffQ, rateCoeff]

private lemma rateGQ_cast (c : ℚ) (A : ℕ → ℚ) (A_real : Mass) (N : ℕ)
    (hA : ∀ i < N, (A i : ℝ) = A_real i) {n : ℕ} (hn : n < N) :
    (rateGQ c A n : ℝ) = rateG (c : ℝ) A_real n := by
  unfold rateGQ rateG
  push_cast
  apply sum_congr rfl
  intro i hi
  have hiN : i < N := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hi)) hn
  rw [rateCoeffQ_cast, hA i hiN]

private lemma integralQ_cast (c : ℚ) (N j : ℕ) :
    (integralQ c N j : ℝ) =
      (1 - (c : ℝ) ^ 2) * ∑ k ∈ range N, ((k : ℝ) + 1) * ((c : ℝ) ^ 2) ^ k / ((j : ℝ) + k + 1) := by
  unfold integralQ
  push_cast
  congr 1
  apply sum_congr rfl
  intro k _
  rw [pow_mul]

/-! ### Integral weight truncation -/

private lemma geom_deriv_rem (u : ℝ) (M : ℕ) :
    (1 - u) ^ 2 * (∑ k ∈ range M, ((k : ℝ) + 1) * u ^ k) =
      1 - ((M : ℝ) + 1) * u ^ M + (M : ℝ) * u ^ (M + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma inv_sq_sub_sum {u : ℝ} (hu : u ≠ 1) (M : ℕ) :
    1 / (1 - u) ^ 2 - ∑ k ∈ range M, ((k : ℝ) + 1) * u ^ k =
      (((M : ℝ) + 1) * u ^ M - (M : ℝ) * u ^ (M + 1)) / (1 - u) ^ 2 := by
  have h1 : (1 - u) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hu.symm)
  rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1, mul_comm _ ((1 - u) ^ 2), geom_deriv_rem]
  ring

private lemma inv_sq_sub_sum_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (M : ℕ) :
    0 ≤ 1 / (1 - u) ^ 2 - ∑ k ∈ range M, ((k : ℝ) + 1) * u ^ k := by
  rw [inv_sq_sub_sum hu1.ne M]
  apply div_nonneg _ (sq_nonneg _)
  have : ((M : ℝ) + 1) * u ^ M - (M : ℝ) * u ^ (M + 1) =
      u ^ M * ((M : ℝ) * (1 - u) + 1) := by rw [pow_succ]; ring
  rw [this]
  have h1u : 0 ≤ 1 - u := by linarith
  positivity

private lemma inv_sq_sub_sum_le {u r : ℝ} (hu0 : 0 ≤ u) (hur : u ≤ r) (hr1 : r < 1) (M : ℕ) :
    1 / (1 - u) ^ 2 - ∑ k ∈ range M, ((k : ℝ) + 1) * u ^ k ≤
      ((M : ℝ) + 1) * r ^ M / (1 - r) ^ 2 := by
  have hu1 : u < 1 := lt_of_le_of_lt hur hr1
  rw [inv_sq_sub_sum hu1.ne M]
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1u : 1 - r ≤ 1 - u := by linarith
  have hnum : ((M : ℝ) + 1) * u ^ M - (M : ℝ) * u ^ (M + 1) ≤ ((M : ℝ) + 1) * r ^ M := by
    have hpow : u ^ M ≤ r ^ M := pow_le_pow_left₀ hu0 hur M
    have hnn : 0 ≤ (M : ℝ) * u ^ (M + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ (M : ℝ) + 1 by positivity)]
  have hnum0 : 0 ≤ ((M : ℝ) + 1) * u ^ M - (M : ℝ) * u ^ (M + 1) := by
    have : ((M : ℝ) + 1) * u ^ M - (M : ℝ) * u ^ (M + 1) =
        u ^ M * ((M : ℝ) * (1 - u) + 1) := by rw [pow_succ]; ring
    rw [this]
    have : 0 ≤ 1 - u := by linarith
    positivity
  have hr0 : 0 ≤ r := le_trans hu0 hur
  exact div_le_div₀ (by positivity) hnum (sq_pos_of_pos h1r) (pow_le_pow_left₀ h1r.le h1u 2)

private lemma integral_partial_eq {r : ℝ} (j M : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ j * ((1 - r) * ∑ k ∈ range M, ((k : ℝ) + 1) * (r * x) ^ k)) =
      (1 - r) * ∑ k ∈ range M, ((k : ℝ) + 1) * r ^ k / ((j : ℝ) + k + 1) := by
  have he : (fun x : ℝ => x ^ j * ((1 - r) * ∑ k ∈ range M, ((k : ℝ) + 1) * (r * x) ^ k)) =
      fun x => ∑ k ∈ range M, ((1 - r) * (((k : ℝ) + 1) * r ^ k)) * x ^ (j + k) := by
    funext x
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro k _
    rw [mul_pow, pow_add]
    ring
  rw [he, intervalIntegral.integral_finsetSum (fun k _ => (by fun_prop : Continuous _).intervalIntegrable 0 1)]
  simp_rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero]
  rw [mul_sum]
  apply sum_congr rfl
  intro k _
  push_cast
  ring

private lemma rateIntegral_sub_partial_nonneg {c : ℝ} (hc : 0 < c) (hl : c < 1) (j M : ℕ) :
    0 ≤ rateIntegral c j -
      (1 - c ^ 2) * ∑ k ∈ range M, ((k : ℝ) + 1) * (c ^ 2) ^ k / ((j : ℝ) + k + 1) := by
  have hr0 : 0 ≤ c ^ 2 := sq_nonneg c
  have hr1 : c ^ 2 < 1 := by nlinarith
  have h1r : 0 < 1 - c ^ 2 := sub_pos.mpr hr1
  rw [← integral_partial_eq (r := c ^ 2) j M]
  unfold rateIntegral
  have hi1 : IntervalIntegrable (fun x : ℝ => x ^ j * ((1 - c ^ 2) / (1 - c ^ 2 * x) ^ 2)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hd : 0 < 1 - c ^ 2 * x := by nlinarith [mul_le_mul_of_nonneg_left hx.2 hr0]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hi2 : IntervalIntegrable
      (fun x : ℝ => x ^ j * ((1 - c ^ 2) * ∑ k ∈ range M, ((k : ℝ) + 1) * (c ^ 2 * x) ^ k)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hi1 hi2]
  apply intervalIntegral.integral_nonneg zero_le_one
  intro x hx
  have hx0 : 0 ≤ x := hx.1
  have hux : c ^ 2 * x < 1 := by nlinarith [mul_le_mul_of_nonneg_left hx.2 hr0]
  have hsub := inv_sq_sub_sum_nonneg (mul_nonneg hr0 hx0) hux M
  have hrew : x ^ j * ((1 - c ^ 2) / (1 - c ^ 2 * x) ^ 2) -
      x ^ j * ((1 - c ^ 2) * ∑ k ∈ range M, ((k : ℝ) + 1) * (c ^ 2 * x) ^ k) =
      x ^ j * (1 - c ^ 2) * (1 / (1 - c ^ 2 * x) ^ 2 - ∑ k ∈ range M, ((k : ℝ) + 1) * (c ^ 2 * x) ^ k) := by
    ring
  rw [hrew]
  positivity

private lemma rateIntegral_sub_partial_le {c : ℝ} (hc : 0 < c) (hl : c < 1) (j M : ℕ) :
    rateIntegral c j -
      (1 - c ^ 2) * ∑ k ∈ range M, ((k : ℝ) + 1) * (c ^ 2) ^ k / ((j : ℝ) + k + 1) ≤
      ((M : ℝ) + 1) * (c ^ 2) ^ M / (1 - c ^ 2) := by
  have hr0 : 0 ≤ c ^ 2 := sq_nonneg c
  have hr1 : c ^ 2 < 1 := by nlinarith
  have h1r : 0 < 1 - c ^ 2 := sub_pos.mpr hr1
  rw [← integral_partial_eq (r := c ^ 2) j M]
  unfold rateIntegral
  have hi1 : IntervalIntegrable (fun x : ℝ => x ^ j * ((1 - c ^ 2) / (1 - c ^ 2 * x) ^ 2)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hd : 0 < 1 - c ^ 2 * x := by nlinarith [mul_le_mul_of_nonneg_left hx.2 hr0]
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have hi2 : IntervalIntegrable
      (fun x : ℝ => x ^ j * ((1 - c ^ 2) * ∑ k ∈ range M, ((k : ℝ) + 1) * (c ^ 2 * x) ^ k)) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hi1 hi2]
  have hconst : (∫ _ in (0 : ℝ)..1, ((M : ℝ) + 1) * (c ^ 2) ^ M / (1 - c ^ 2)) =
      ((M : ℝ) + 1) * (c ^ 2) ^ M / (1 - c ^ 2) := by simp
  rw [← hconst]
  apply intervalIntegral.integral_mono_on zero_le_one (hi1.sub hi2) intervalIntegrable_const
  intro x hx
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have hur : c ^ 2 * x ≤ c ^ 2 := by nlinarith
  have hle := inv_sq_sub_sum_le (mul_nonneg hr0 hx0) hur hr1 M
  have hrew : x ^ j * ((1 - c ^ 2) / (1 - c ^ 2 * x) ^ 2) -
      x ^ j * ((1 - c ^ 2) * ∑ k ∈ range M, ((k : ℝ) + 1) * (c ^ 2 * x) ^ k) =
      x ^ j * (1 - c ^ 2) * (1 / (1 - c ^ 2 * x) ^ 2 - ∑ k ∈ range M, ((k : ℝ) + 1) * (c ^ 2 * x) ^ k) := by
    ring
  rw [hrew]
  calc
    x ^ j * (1 - c ^ 2) * (1 / (1 - c ^ 2 * x) ^ 2 - ∑ k ∈ range M, ((k : ℝ) + 1) * (c ^ 2 * x) ^ k)
        ≤ 1 * (1 - c ^ 2) * (((M : ℝ) + 1) * (c ^ 2) ^ M / (1 - c ^ 2) ^ 2) := by
          have hxj : x ^ j ≤ 1 := pow_le_one₀ hx0 hx1
          have hnn : 0 ≤ 1 / (1 - c ^ 2 * x) ^ 2 - ∑ k ∈ range M, ((k : ℝ) + 1) * (c ^ 2 * x) ^ k :=
            inv_sq_sub_sum_nonneg (mul_nonneg hr0 hx0) (lt_of_le_of_lt hur hr1) M
          gcongr
    _ = ((M : ℝ) + 1) * (c ^ 2) ^ M / (1 - c ^ 2) := by
          field_simp

theorem hasSum_rateIntegral {c : ℝ} (hc : 0 < c) (hl : c < 1) (j : ℕ) :
    HasSum (fun k : ℕ => (1 - c ^ 2) * (((k : ℝ) + 1) * (c ^ 2) ^ k / ((j : ℝ) + k + 1)))
      (rateIntegral c j) := by
  have hr0 : 0 ≤ c ^ 2 := sq_nonneg c
  have hr1 : c ^ 2 < 1 := by nlinarith
  have h1r : 0 < 1 - c ^ 2 := sub_pos.mpr hr1
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have hsub : Filter.Tendsto (fun M : ℕ => rateIntegral c j -
      ∑ k ∈ range M, (1 - c ^ 2) * (((k : ℝ) + 1) * (c ^ 2) ^ k / ((j : ℝ) + k + 1)))
      Filter.atTop (nhds 0) := by
    have hupper : Filter.Tendsto (fun M : ℕ => ((M : ℝ) + 1) * (c ^ 2) ^ M / (1 - c ^ 2))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun M : ℕ => (M : ℝ) * (c ^ 2) ^ M) Filter.atTop (nhds 0) := by
        simpa using tendsto_self_mul_const_pow_of_lt_one hr0 hr1
      have h2 : Filter.Tendsto (fun M : ℕ => (c ^ 2) ^ M) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
      have h3 : Filter.Tendsto (fun M : ℕ => ((M : ℝ) * (c ^ 2) ^ M + (c ^ 2) ^ M) / (1 - c ^ 2))
          Filter.atTop (nhds ((0 + 0) / (1 - c ^ 2))) := (h1.add h2).div_const _
      simpa [add_mul, one_mul, zero_add, zero_div] using h3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
    · intro M
      dsimp only
      rw [← mul_sum]
      exact rateIntegral_sub_partial_nonneg hc hl j M
    · intro M
      dsimp only
      rw [← mul_sum]
      exact rateIntegral_sub_partial_le hc hl j M
  have h := (tendsto_const_nhds (x := rateIntegral c j)).sub hsub
  simpa using h

theorem rateIntegral_sub_integralQ_nonneg {c : ℚ} (hc : 0 < (c : ℝ)) (hl : (c : ℝ) < 1)
    (N j : ℕ) :
    0 ≤ rateIntegral (c : ℝ) j - (integralQ c N j : ℝ) := by
  rw [integralQ_cast]
  exact rateIntegral_sub_partial_nonneg hc hl j N

theorem rateIntegral_sub_integralQ_le {c : ℚ} (hc : 0 < (c : ℝ)) (hl : (c : ℝ) < 1)
    (N j : ℕ) :
    |rateIntegral (c : ℝ) j - (integralQ c N j : ℝ)| ≤ (c : ℝ) ^ (2 * N) := by
  have hr0 : 0 ≤ (c : ℝ) ^ 2 := sq_nonneg _
  have hr1 : (c : ℝ) ^ 2 ≤ 1 := by nlinarith
  have hnn := rateIntegral_sub_integralQ_nonneg hc hl N j
  rw [abs_of_nonneg hnn, integralQ_cast]
  have hs := hasSum_rateIntegral hc hl j
  have ht : Filter.Tendsto (fun m : ℕ =>
      (1 - (c : ℝ) ^ 2) * ∑ k ∈ Ico N (N + m), ((k : ℝ) + 1) * ((c : ℝ) ^ 2) ^ k / ((j : ℝ) + k + 1))
      Filter.atTop
      (nhds (rateIntegral (c : ℝ) j -
        (1 - (c : ℝ) ^ 2) * ∑ k ∈ range N, ((k : ℝ) + 1) * ((c : ℝ) ^ 2) ^ k / ((j : ℝ) + k + 1))) := by
    have h1 := hs.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat N)
    have h2 := h1.sub (tendsto_const_nhds (x :=
      (1 - (c : ℝ) ^ 2) * ∑ k ∈ range N, ((k : ℝ) + 1) * ((c : ℝ) ^ 2) ^ k / ((j : ℝ) + k + 1)))
    refine h2.congr fun m => ?_
    simp only [Function.comp_apply, ← mul_sum, ← mul_sub]
    congr 1
    rw [add_comm m N, ← sum_range_add_sum_Ico _ (Nat.le_add_right N m), add_sub_cancel_left]
  have hle : rateIntegral (c : ℝ) j -
      (1 - (c : ℝ) ^ 2) * ∑ k ∈ range N, ((k : ℝ) + 1) * ((c : ℝ) ^ 2) ^ k / ((j : ℝ) + k + 1) ≤
      ((c : ℝ) ^ 2) ^ N :=
    le_of_tendsto ht (Filter.Eventually.of_forall fun m => tail_block hr0 hr1 j N m)
  rwa [← pow_mul] at hle

/-! ### Rational approximation accuracy -/

private lemma q_pos_lt_one {d : ℕ} (hd : 3 ≤ d) : 0 < q d ∧ q d < 1 := by
  have hd' : (2 : ℝ) < d := by exact_mod_cast (show 2 < d from hd)
  unfold q
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma gamma_le_three {d : ℕ} (hd : 3 ≤ d) : gamma d ≤ 3 := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold gamma
  rw [div_le_iff₀ (by linarith)]
  linarith

private lemma rpow_gamma_le_BhatQ {d : ℕ} (hd : 3 ≤ d) {c : ℚ}
    (hq : q d < (c : ℝ)) (hl : (c : ℝ) < 1) :
    ((1 - q d) / (1 - q d / (c : ℝ))) ^ gamma d ≤ (BhatQ d c : ℝ) := by
  obtain ⟨hq0, hq1⟩ := q_pos_lt_one hd
  have hc0 : 0 < (c : ℝ) := hq0.trans hq
  have hqc : q d / (c : ℝ) < 1 := (div_lt_one hc0).mpr hq
  have hden : 0 < 1 - q d / (c : ℝ) := sub_pos.mpr hqc
  have hbase : 1 ≤ (1 - q d) / (1 - q d / (c : ℝ)) := by
    rw [one_le_div hden]
    have : q d < q d / (c : ℝ) := lt_div_iff₀ hc0 |>.mpr (by nlinarith)
    linarith
  have hcast : (BhatQ d c : ℝ) = ((1 - q d) / (1 - q d / (c : ℝ))) ^ (3 : ℝ) := by
    unfold BhatQ
    rw [← qQ_cast]
    push_cast
    norm_cast
  rw [hcast]
  exact Real.rpow_le_rpow_of_exponent_le hbase (gamma_le_three hd)

theorem approxQ_error {d : ℕ} {w A_real : Mass} (hw : AllOrders d w A_real) (hd : 3 ≤ d)
    {c : ℚ} (hq : q d < (c : ℝ)) (hl : (c : ℝ) < 1) (N : ℕ)
    (A : ℕ → ℚ) (hA : ∀ i < N, (A i : ℝ) = A_real i) :
    |rho w - (approxQ c N A : ℝ)| ≤ (radiusQ d c N : ℝ) := by
  obtain ⟨hq0, hq1⟩ := q_pos_lt_one hd
  have hc0 : 0 < (c : ℝ) := hq0.trans hq
  have h1c : 0 < 1 - (c : ℝ) := sub_pos.mpr hl
  have h1c2 : 0 < 1 - (c : ℝ) ^ 2 := by nlinarith
  have h1q : 0 < 1 - q d := sub_pos.mpr hq1
  have h1qc : 0 < 1 - q d / (c : ℝ) := sub_pos.mpr ((div_lt_one hc0).mpr hq)
  have hB := rpow_gamma_le_BhatQ hd hq hl
  have hB0 : 0 ≤ (BhatQ d c : ℝ) := le_trans (Real.rpow_nonneg (by positivity) _) hB
  have h1 := hw.rate_error_g hd hq hl N
  have h1' : |rho w - ∑ n ∈ range N, rateG (c : ℝ) A_real n * rateIntegral (c : ℝ) n| ≤
      (BhatQ d c : ℝ) * (c : ℝ) ^ N / ((1 - (c : ℝ)) * (1 - (c : ℝ) ^ 2) * ((N : ℝ) + 1)) :=
    h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB (by positivity)) (by positivity))
  have happrox : (approxQ c N A : ℝ) =
      ∑ n ∈ range N, rateG (c : ℝ) A_real n * (integralQ c N n : ℝ) := by
    unfold approxQ
    push_cast
    apply sum_congr rfl
    intro n hn
    rw [rateGQ_cast c A A_real N hA (mem_range.mp hn)]
  have h2 : |∑ n ∈ range N, rateG (c : ℝ) A_real n * rateIntegral (c : ℝ) n -
      (approxQ c N A : ℝ)| ≤ (BhatQ d c : ℝ) * (c : ℝ) ^ (2 * N) / (1 - (c : ℝ)) := by
    have hdiff : ∑ n ∈ range N, rateG (c : ℝ) A_real n * rateIntegral (c : ℝ) n -
        (approxQ c N A : ℝ) =
        ∑ n ∈ range N, rateG (c : ℝ) A_real n * (rateIntegral (c : ℝ) n - (integralQ c N n : ℝ)) := by
      rw [happrox, ← sum_sub_distrib]
      exact sum_congr rfl fun n _ => (mul_sub _ _ _).symm
    rw [hdiff]
    calc
      |∑ n ∈ range N, rateG (c : ℝ) A_real n * (rateIntegral (c : ℝ) n - (integralQ c N n : ℝ))|
          ≤ ∑ n ∈ range N, |rateG (c : ℝ) A_real n *
              (rateIntegral (c : ℝ) n - (integralQ c N n : ℝ))| :=
            abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ range N, ((BhatQ d c : ℝ) * (c : ℝ) ^ n) * (c : ℝ) ^ (2 * N) := by
            apply sum_le_sum
            intro n _
            rw [abs_mul]
            have hg := (hw.rateG_le hd hq hl n).trans
              (mul_le_mul_of_nonneg_right hB (pow_nonneg hc0.le n))
            have hi := rateIntegral_sub_integralQ_le hc0 hl N n
            exact mul_le_mul hg hi (abs_nonneg _) (by positivity)
      _ = (BhatQ d c : ℝ) * (c : ℝ) ^ (2 * N) * ∑ n ∈ range N, (c : ℝ) ^ n := by
            rw [mul_sum]
            apply sum_congr rfl
            intro n _
            ring
      _ ≤ (BhatQ d c : ℝ) * (c : ℝ) ^ (2 * N) * (1 / (1 - (c : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [geom_sum_eq hl.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
            exact div_le_div_of_nonneg_right (sub_le_self 1 (by positivity)) h1c.le
      _ = (BhatQ d c : ℝ) * (c : ℝ) ^ (2 * N) / (1 - (c : ℝ)) := by ring
  have htri : |rho w - (approxQ c N A : ℝ)| ≤
      |rho w - ∑ n ∈ range N, rateG (c : ℝ) A_real n * rateIntegral (c : ℝ) n| +
      |∑ n ∈ range N, rateG (c : ℝ) A_real n * rateIntegral (c : ℝ) n - (approxQ c N A : ℝ)| := by
    have := abs_add_le (rho w - ∑ n ∈ range N, rateG (c : ℝ) A_real n * rateIntegral (c : ℝ) n)
      (∑ n ∈ range N, rateG (c : ℝ) A_real n * rateIntegral (c : ℝ) n - (approxQ c N A : ℝ))
    simpa [sub_add_sub_cancel] using this
  have hrad : (radiusQ d c N : ℝ) =
      (BhatQ d c : ℝ) * (c : ℝ) ^ N / ((1 - (c : ℝ)) * (1 - (c : ℝ) ^ 2) * ((N : ℝ) + 1)) +
      (BhatQ d c : ℝ) * (c : ℝ) ^ (2 * N) / (1 - (c : ℝ)) := by
    unfold radiusQ
    push_cast
    rfl
  rw [hrad]
  linarith

/-! ### Specialized parameter c = q (1 + 1 / N) -/

theorem cQ_bounds {d N : ℕ} (hd : 3 ≤ d) (hN : 2 * (d - 2) ≤ N) :
    q d < (cQ d N : ℝ) ∧ (cQ d N : ℝ) ≤ (1 + q d) / 2 ∧ (cQ d N : ℝ) < 1 := by
  obtain ⟨hq0, hq1⟩ := q_pos_lt_one hd
  have hd2 : (1 : ℝ) ≤ (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 2 ≤ N := by omega
    exact_mod_cast (show 0 < N by omega)
  have hNge : 2 * ((d : ℝ) - 2) ≤ (N : ℝ) := by
    have h' : ((2 * (d - 2) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hd' : 2 ≤ d := by omega
    rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hd', Nat.cast_ofNat] at h'
  have hcast : (cQ d N : ℝ) = q d * (1 + 1 / (N : ℝ)) := by
    unfold cQ
    rw [← qQ_cast]
    push_cast
    rfl
  rw [hcast]
  have hlt : q d < q d * (1 + 1 / (N : ℝ)) :=
    lt_mul_of_one_lt_right hq0 (lt_add_of_pos_right 1 (by positivity))
  have hmid : q d * (1 + 1 / (N : ℝ)) ≤ (1 + q d) / 2 := by
    unfold q
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have h1 : 1 + ((d : ℝ) - 2) / ((d : ℝ) - 1) = (2 * (d : ℝ) - 3) / ((d : ℝ) - 1) := by
      field_simp; ring
    rw [h1]
    have h2 : ((d : ℝ) - 2) * (1 + 1 / (N : ℝ)) * 2 / ((d : ℝ) - 1) ≤ (2 * (d : ℝ) - 3) / ((d : ℝ) - 1) := by
      apply div_le_div_of_nonneg_right _ hd1.le
      have : ((d : ℝ) - 2) / (N : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
        linarith
      linarith [show ((d : ℝ) - 2) * (1 + 1 / (N : ℝ)) * 2 =
        2 * ((d : ℝ) - 2) + 2 * (((d : ℝ) - 2) / (N : ℝ)) by ring]
    convert h2 using 1
    ring
  exact ⟨hlt, hmid, lt_of_le_of_lt hmid (by linarith)⟩

theorem errorRadiusQ_nonneg {d N : ℕ} (hd : 3 ≤ d) (hN : 2 * (d - 2) ≤ N) :
    0 ≤ errorRadiusQ d N := by
  have ⟨hq, _, hl⟩ := cQ_bounds hd hN
  have ⟨hq0, hq1⟩ := q_pos_lt_one hd
  have hc0 : 0 < (cQ d N : ℝ) := hq0.trans hq
  have h1c : 0 < 1 - (cQ d N : ℝ) := sub_pos.mpr hl
  have h1c2 : 0 < 1 - (cQ d N : ℝ) ^ 2 := by nlinarith
  have h1q : 0 < 1 - q d := sub_pos.mpr hq1
  have h1qc : 0 < 1 - q d / (cQ d N : ℝ) := sub_pos.mpr ((div_lt_one hc0).mpr hq)
  have hB0 : 0 ≤ (BhatQ d (cQ d N) : ℝ) :=
    le_trans (Real.rpow_nonneg (by positivity) _) (rpow_gamma_le_BhatQ hd hq hl)
  have hr : 0 ≤ (errorRadiusQ d N : ℝ) := by
    unfold errorRadiusQ radiusQ
    push_cast
    positivity
  exact_mod_cast hr

theorem centerQ_error {d : ℕ} {w A_real : Mass} (hw : AllOrders d w A_real) (hd : 3 ≤ d)
    {N : ℕ} (hN : 2 * (d - 2) ≤ N) (A : ℕ → ℚ) (hA : ∀ i < N, (A i : ℝ) = A_real i) :
    |rho w - (centerQ d N A : ℝ)| ≤ (errorRadiusQ d N : ℝ) := by
  have ⟨hq, _, hl⟩ := cQ_bounds hd hN
  exact approxQ_error hw hd hq hl N A hA

/-! ### Stopping order and asymptotic upper bound -/

private lemma BhatQ_cQ_eq {d N : ℕ} (hd : 3 ≤ d) (hN : 2 * (d - 2) ≤ N) :
    (BhatQ d (cQ d N) : ℝ) = (((N : ℝ) + 1) / ((d : ℝ) - 1)) ^ 3 := by
  have hd2 : (1 : ℝ) ≤ (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  unfold BhatQ cQ
  push_cast
  rw [qQ_cast]
  congr 1
  unfold q
  field_simp
  ring

private lemma diam_bound {d N : ℕ} (hd : 3 ≤ d) (hN : 2 * (d - 2) ≤ N) :
    2 * (errorRadiusQ d N : ℝ) ≤ (8 * Real.exp 1 + 4 * Real.exp 1 ^ 2) * ((N : ℝ) + 1) ^ 2 * q d ^ N := by
  obtain ⟨hq0, hq1⟩ := q_pos_lt_one hd
  obtain ⟨hq, hmid, hl⟩ := cQ_bounds hd hN
  have hc0 : 0 < (cQ d N : ℝ) := hq0.trans hq
  have hd2 : (1 : ℝ) ≤ (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd1 : (2 : ℝ) ≤ (d : ℝ) - 1 := by linarith
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h1q : 1 - q d = 1 / ((d : ℝ) - 1) := by
    unfold q; field_simp; ring
  have h1c : 1 / (2 * ((d : ℝ) - 1)) ≤ 1 - (cQ d N : ℝ) := by
    have hdiv : (1 - q d) / 2 = 1 / (2 * ((d : ℝ) - 1)) := by rw [h1q]; field_simp
    linarith
  have h1c_pos : 0 < 1 - (cQ d N : ℝ) := lt_of_lt_of_le (by positivity) h1c
  have h1c2 : 1 / (2 * ((d : ℝ) - 1)) ≤ 1 - (cQ d N : ℝ) ^ 2 := by
    have : 1 - (cQ d N : ℝ) ≤ 1 - (cQ d N : ℝ) ^ 2 := by nlinarith
    exact h1c.trans this
  have hcN : (cQ d N : ℝ) ^ N ≤ Real.exp 1 * q d ^ N := by
    have hcast : (cQ d N : ℝ) = q d * (1 + 1 / (N : ℝ)) := by
      unfold cQ; rw [← qQ_cast]; push_cast; rfl
    rw [hcast, mul_pow, mul_comm (Real.exp 1)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / (N : ℝ))) N
    rw [← Real.exp_nat_mul, mul_one_div_cancel hN0.ne', add_comm] at h1
    exact h1
  have hNq : ((N : ℝ) + 1) * q d ^ N ≤ (d : ℝ) - 2 := by
    have hinv : (q d)⁻¹ = 1 + 1 / ((d : ℝ) - 2) := by
      unfold q; field_simp; ring
    have hbern : 1 + (N : ℝ) * (1 / ((d : ℝ) - 2)) ≤ (1 + 1 / ((d : ℝ) - 2)) ^ N :=
      one_add_mul_le_pow (by linarith [show (0 : ℝ) ≤ 1 / ((d : ℝ) - 2) by positivity]) N
    rw [← hinv, inv_pow] at hbern
    have hmul := mul_le_mul_of_nonneg_right hbern (pow_nonneg hq0.le N)
    rw [inv_mul_cancel₀ (pow_ne_zero N hq0.ne')] at hmul
    have hle : ((N : ℝ) + 1) / ((d : ℝ) - 2) ≤ 1 + (N : ℝ) * (1 / ((d : ℝ) - 2)) := by
      rw [div_le_iff₀ (by linarith)]
      have : (1 + (N : ℝ) * (1 / ((d : ℝ) - 2))) * ((d : ℝ) - 2) = (d : ℝ) - 2 + (N : ℝ) := by
        field_simp
      rw [this]
      linarith
    have hmul2 := (mul_le_mul_of_nonneg_right hle (pow_nonneg hq0.le N)).trans hmul
    rwa [div_mul_eq_mul_div, div_le_one (by linarith)] at hmul2
  have hB := BhatQ_cQ_eq hd hN
  have hrad : (errorRadiusQ d N : ℝ) =
      (BhatQ d (cQ d N) : ℝ) * (cQ d N : ℝ) ^ N /
        ((1 - (cQ d N : ℝ)) * (1 - (cQ d N : ℝ) ^ 2) * ((N : ℝ) + 1)) +
      (BhatQ d (cQ d N) : ℝ) * (cQ d N : ℝ) ^ (2 * N) / (1 - (cQ d N : ℝ)) := by
    unfold errorRadiusQ radiusQ
    push_cast
    rfl
  rw [hrad, hB]
  have ht1 : (((N : ℝ) + 1) / ((d : ℝ) - 1)) ^ 3 * (cQ d N : ℝ) ^ N /
      ((1 - (cQ d N : ℝ)) * (1 - (cQ d N : ℝ) ^ 2) * ((N : ℝ) + 1)) ≤
      4 * Real.exp 1 / ((d : ℝ) - 1) * ((N : ℝ) + 1) ^ 2 * q d ^ N := by
    calc
      (((N : ℝ) + 1) / ((d : ℝ) - 1)) ^ 3 * (cQ d N : ℝ) ^ N /
          ((1 - (cQ d N : ℝ)) * (1 - (cQ d N : ℝ) ^ 2) * ((N : ℝ) + 1))
          ≤ (((N : ℝ) + 1) / ((d : ℝ) - 1)) ^ 3 * (Real.exp 1 * q d ^ N) /
            ((1 / (2 * ((d : ℝ) - 1))) * (1 / (2 * ((d : ℝ) - 1))) * ((N : ℝ) + 1)) := by
              gcongr
      _ = 4 * Real.exp 1 / ((d : ℝ) - 1) * ((N : ℝ) + 1) ^ 2 * q d ^ N := by
            field_simp
            ring
  have ht2 : (((N : ℝ) + 1) / ((d : ℝ) - 1)) ^ 3 * (cQ d N : ℝ) ^ (2 * N) /
      (1 - (cQ d N : ℝ)) ≤
      2 * Real.exp 1 ^ 2 / ((d : ℝ) - 1) * ((N : ℝ) + 1) ^ 2 * q d ^ N := by
    have hc2N : (cQ d N : ℝ) ^ (2 * N) ≤ Real.exp 1 ^ 2 * (q d ^ N) ^ 2 := by
      rw [mul_comm 2 N, pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hcN 2
    calc
      (((N : ℝ) + 1) / ((d : ℝ) - 1)) ^ 3 * (cQ d N : ℝ) ^ (2 * N) / (1 - (cQ d N : ℝ))
          ≤ (((N : ℝ) + 1) / ((d : ℝ) - 1)) ^ 3 * (Real.exp 1 ^ 2 * (q d ^ N) ^ 2) /
            (1 / (2 * ((d : ℝ) - 1))) := by
              gcongr
      _ = 2 * Real.exp 1 ^ 2 / ((d : ℝ) - 1) ^ 2 * ((N : ℝ) + 1) ^ 2 * q d ^ N *
            (((N : ℝ) + 1) * q d ^ N) := by
              field_simp
      _ ≤ 2 * Real.exp 1 ^ 2 / ((d : ℝ) - 1) ^ 2 * ((N : ℝ) + 1) ^ 2 * q d ^ N *
            ((d : ℝ) - 1) := by
              have hle : ((N : ℝ) + 1) * q d ^ N ≤ (d : ℝ) - 1 := hNq.trans (by linarith)
              gcongr
      _ = 2 * Real.exp 1 ^ 2 / ((d : ℝ) - 1) * ((N : ℝ) + 1) ^ 2 * q d ^ N := by
              field_simp
  have hsum : 2 * (4 * Real.exp 1 / ((d : ℝ) - 1) * ((N : ℝ) + 1) ^ 2 * q d ^ N +
      2 * Real.exp 1 ^ 2 / ((d : ℝ) - 1) * ((N : ℝ) + 1) ^ 2 * q d ^ N) =
      (8 * Real.exp 1 + 4 * Real.exp 1 ^ 2) / ((d : ℝ) - 1) * ((N : ℝ) + 1) ^ 2 * q d ^ N := by
    ring
  have hdiv : (8 * Real.exp 1 + 4 * Real.exp 1 ^ 2) / ((d : ℝ) - 1) ≤
      8 * Real.exp 1 + 4 * Real.exp 1 ^ 2 :=
    div_le_self (by positivity) (by linarith)
  calc
    2 * ((((N : ℝ) + 1) / ((d : ℝ) - 1)) ^ 3 * (cQ d N : ℝ) ^ N /
          ((1 - (cQ d N : ℝ)) * (1 - (cQ d N : ℝ) ^ 2) * ((N : ℝ) + 1)) +
        (((N : ℝ) + 1) / ((d : ℝ) - 1)) ^ 3 * (cQ d N : ℝ) ^ (2 * N) / (1 - (cQ d N : ℝ)))
        ≤ 2 * (4 * Real.exp 1 / ((d : ℝ) - 1) * ((N : ℝ) + 1) ^ 2 * q d ^ N +
          2 * Real.exp 1 ^ 2 / ((d : ℝ) - 1) * ((N : ℝ) + 1) ^ 2 * q d ^ N) := by linarith
    _ = (8 * Real.exp 1 + 4 * Real.exp 1 ^ 2) / ((d : ℝ) - 1) * ((N : ℝ) + 1) ^ 2 * q d ^ N := hsum
    _ ≤ (8 * Real.exp 1 + 4 * Real.exp 1 ^ 2) * ((N : ℝ) + 1) ^ 2 * q d ^ N := by gcongr

private noncomputable def asympConst (d : ℕ) : ℝ :=
  let logR := Real.log (1 / q d)
  let log2 := Real.log 2
  let K := 8 * Real.exp 1 + 4 * Real.exp 1 ^ 2
  let α := logR * log2 / 4
  max (2 * ((d : ℝ) - 2) + 2 / logR) (2 + (3 * log2 - 4 * Real.log α + 2 * Real.log K) / logR)

private lemma exists_good_N {d : ℕ} (hd : 3 ≤ d) {b : ℕ} (hb : 1 ≤ b) :
    ∃ N : ℕ, 2 * (d - 2) ≤ N ∧
      2 * errorRadiusQ d N ≤ (1 / 2 : ℚ) ^ b ∧
      (N : ℝ) ≤ (Real.log (1 / (2 : ℝ) ^ (-(b : ℤ))) +
        2 * Real.log (Real.log (1 / (2 : ℝ) ^ (-(b : ℤ))))) / Real.log (1 / q d) +
        (asympConst d + 1) := by
  obtain ⟨hq0, hq1⟩ := q_pos_lt_one hd
  have hR1 : 1 < 1 / q d := (one_lt_div hq0).mpr hq1
  have hlogR : 0 < Real.log (1 / q d) := Real.log_pos hR1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
    have h1 : (1 : ℝ) / 2 < Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_lt_exp (show (-(1 / 2 : ℝ)) ≠ 0 by norm_num)
      linarith
    have h2 : Real.exp (1 / 2 : ℝ) < 2 := by
      rw [Real.exp_neg] at h1
      rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
      simpa using h1
    have h3 := Real.log_lt_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h3
  have hlog2_lt : Real.log 2 < 1 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
      linarith
    have h2 := Real.log_lt_log (by norm_num) h1
    rwa [Real.log_exp] at h2
  set logR := Real.log (1 / q d)
  set log2 := Real.log 2
  set K := 8 * Real.exp 1 + 4 * Real.exp 1 ^ 2
  have hK : 0 < K := by positivity
  set α := logR * log2 / 4
  have hα : 0 < α := by positivity
  set M := asympConst d
  set L := Real.log (1 / (2 : ℝ) ^ (-(b : ℤ)))
  have hL_eq : L = (b : ℝ) * log2 := by
    unfold L
    rw [one_div, zpow_neg, inv_inv, zpow_natCast, Real.log_pow]
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hL_ge : log2 ≤ L := by rw [hL_eq]; nlinarith
  have hL_pos : 0 < L := lt_of_lt_of_le hlog2 hL_ge
  have hL_comb : -2 < L + 2 * Real.log L := by
    have hlogL : -log2 < Real.log L := by
      have h1 : (1 : ℝ) / 2 < L := lt_of_lt_of_le hlog2_gt hL_ge
      have h2 := Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 2) h1
      rw [one_div, Real.log_inv] at h2
      exact h2
    linarith
  set x := (L + 2 * Real.log L) / logR + M
  have hM1 : 2 * ((d : ℝ) - 2) + 2 / logR ≤ M := le_max_left _ _
  have hM2 : 2 + (3 * log2 - 4 * Real.log α + 2 * Real.log K) / logR ≤ M := le_max_right _ _
  have hx_ge : 2 * ((d : ℝ) - 2) < x := by
    have h1 : -(2 / logR) < (L + 2 * Real.log L) / logR := by
      rw [← neg_div]
      exact div_lt_div_of_pos_right hL_comb hlogR
    linarith
  have hx_pos : 0 < x := by
    have : (1 : ℝ) ≤ (d : ℝ) - 2 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    linarith
  set N : ℕ := ⌈x⌉₊
  have hx_le_N : x ≤ (N : ℝ) := Nat.le_ceil x
  have hN_lt : (N : ℝ) < x + 1 := Nat.ceil_lt_add_one hx_pos.le
  have hN_ge : 2 * (d - 2) ≤ N := by
    have h1 : ((2 * (d - 2) : ℕ) : ℝ) < (N : ℝ) := by
      have hd' : 2 ≤ d := by omega
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hd', Nat.cast_ofNat]
      exact lt_of_lt_of_le hx_ge hx_le_N
    exact le_of_lt (by exact_mod_cast h1)
  refine ⟨N, hN_ge, ?_, by linarith⟩
  have hN1_le : (N : ℝ) + 1 ≤ (3 / logR + (M + 2) / log2) * L := by
    have hlogL_le : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL_pos).trans (by linarith)
    have hM2_pos : 0 ≤ M + 2 := by
      have : (1 : ℝ) ≤ (d : ℝ) - 2 := by
        have : (3 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      have : 0 ≤ 2 / logR := by positivity
      linarith
    have h1 : (L + 2 * Real.log L) / logR ≤ (3 * L) / logR := by
      exact div_le_div_of_nonneg_right (by linarith) hlogR.le
    have h2 : M + 2 ≤ ((M + 2) / log2) * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hL_ge hM2_pos
    calc
      (N : ℝ) + 1 ≤ x + 2 := by linarith
      _ = (L + 2 * Real.log L) / logR + (M + 2) := by unfold x; ring
      _ ≤ (3 * L) / logR + ((M + 2) / log2) * L := by linarith
      _ = (3 / logR + (M + 2) / log2) * L := by ring
  set u := 3 / logR + (M + 2) / log2
  have hu_pos : 0 < u := by
    have : (1 : ℝ) ≤ (d : ℝ) - 2 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    have hMpos : 0 < M := by
      have : 0 < 2 / logR := by positivity
      linarith
    positivity
  have hlogN1 : 2 * Real.log ((N : ℝ) + 1) ≤ 2 * Real.log L + 2 * Real.log u := by
    have h := Real.log_le_log (by positivity) hN1_le
    rw [Real.log_mul hu_pos.ne' hL_pos.ne'] at h
    linarith
  have hlogu : Real.log u ≤ α * u - Real.log α := by
    have h := (Real.log_le_sub_one_of_pos (mul_pos hα hu_pos)).trans (by linarith : α * u - 1 ≤ α * u)
    rw [Real.log_mul hα.ne' hu_pos.ne'] at h
    linarith
  have h2αu : 2 * α * u = M * logR / 2 + logR + 3 * log2 / 2 := by
    unfold α u
    field_simp
    ring
  have hMlogR : 2 * Real.log u + Real.log K ≤ M * logR := by
    have hmul : 2 * logR + (3 * log2 - 4 * Real.log α + 2 * Real.log K) ≤ M * logR := by
      have h := mul_le_mul_of_nonneg_right hM2 hlogR.le
      rw [add_mul, div_mul_cancel₀ _ hlogR.ne'] at h
      exact h
    linarith
  have hlog_ineq : Real.log K + 2 * Real.log ((N : ℝ) + 1) - (N : ℝ) * logR ≤ -L := by
    have hxlogR : L + 2 * Real.log L + M * logR = x * logR := by
      unfold x; field_simp
    have hNlogR : x * logR ≤ (N : ℝ) * logR := mul_le_mul_of_nonneg_right hx_le_N hlogR.le
    linarith
  have hexp : K * ((N : ℝ) + 1) ^ 2 * q d ^ N ≤ (2 : ℝ) ^ (-(b : ℤ)) := by
    have h1 := Real.exp_le_exp.mpr hlog_ineq
    have hlhs : Real.exp (Real.log K + 2 * Real.log ((N : ℝ) + 1) - (N : ℝ) * logR) =
        K * ((N : ℝ) + 1) ^ 2 * q d ^ N := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hK]
      have hsq : Real.exp (2 * Real.log ((N : ℝ) + 1)) = ((N : ℝ) + 1) ^ 2 := by
        rw [show (2 : ℝ) * Real.log ((N : ℝ) + 1) = ((2 : ℕ) : ℝ) * Real.log ((N : ℝ) + 1) by norm_num,
          Real.exp_nat_mul, Real.exp_log (by positivity)]
      have hqpow : Real.exp (-((N : ℝ) * logR)) = q d ^ N := by
        rw [show -((N : ℝ) * logR) = (N : ℝ) * (-logR) by ring, Real.exp_nat_mul,
          show -logR = Real.log (q d) by unfold logR; rw [one_div, Real.log_inv, neg_neg],
          Real.exp_log hq0]
      rw [hsq, hqpow]
    have hrhs : Real.exp (-L) = (2 : ℝ) ^ (-(b : ℤ)) := by
      rw [hL_eq, show -((b : ℝ) * log2) = ((b : ℝ) * (-log2)) by ring,
        Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2),
        zpow_neg, zpow_natCast, inv_pow]
    rwa [hlhs, hrhs] at h1
  have hreal : 2 * (errorRadiusQ d N : ℝ) ≤ ((1 / 2 : ℚ) ^ b : ℝ) := by
    have h2 : (2 : ℝ) ^ (-(b : ℤ)) = ((1 / 2 : ℚ) ^ b : ℝ) := by
      rw [zpow_neg, zpow_natCast]
      push_cast
      rw [one_div, inv_pow]
    rw [← h2]
    exact (diam_bound hd hN_ge).trans hexp
  exact_mod_cast hreal

theorem stopN_exists {d : ℕ} (hd : 3 ≤ d) (b : ℕ) :
    ∃ N : ℕ, 2 * (d - 2) ≤ N ∧ 2 * errorRadiusQ d N ≤ (1 / 2 : ℚ) ^ b := by
  by_cases hb : 1 ≤ b
  · obtain ⟨N, h1, h2, _⟩ := exists_good_N hd hb
    exact ⟨N, h1, h2⟩
  · have hb0 : b = 0 := by omega
    subst hb0
    obtain ⟨N, h1, h2, _⟩ := exists_good_N hd (b := 1) le_rfl
    exact ⟨N, h1, h2.trans (by norm_num)⟩

def stopN (d b : ℕ) (hd : 3 ≤ d) : ℕ :=
  Nat.find (stopN_exists hd b)

theorem stopN_ge {d : ℕ} (hd : 3 ≤ d) (b : ℕ) :
    2 * (d - 2) ≤ stopN d b hd :=
  (Nat.find_spec (stopN_exists hd b)).1

theorem stopN_diam_le {d : ℕ} (hd : 3 ≤ d) (b : ℕ) :
    2 * errorRadiusQ d (stopN d b hd) ≤ (1 / 2 : ℚ) ^ b :=
  (Nat.find_spec (stopN_exists hd b)).2

theorem stopN_accuracy {d : ℕ} {w A_real : Mass} (hw : AllOrders d w A_real)
    (hd : 3 ≤ d) (b : ℕ) (A : ℕ → ℚ)
    (hA : ∀ i < stopN d b hd, (A i : ℝ) = A_real i) :
    |rho w - (centerQ d (stopN d b hd) A : ℝ)| ≤ (errorRadiusQ d (stopN d b hd) : ℝ) ∧
      2 * (errorRadiusQ d (stopN d b hd) : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ)) := by
  refine ⟨centerQ_error hw hd (stopN_ge hd b) A hA, ?_⟩
  have h : (2 * errorRadiusQ d (stopN d b hd) : ℝ) ≤ ((1 / 2 : ℚ) ^ b : ℝ) := by
    exact_mod_cast stopN_diam_le hd b
  have h2 : ((1 / 2 : ℚ) ^ b : ℝ) = (2 : ℝ) ^ (-(b : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    push_cast
    rw [one_div, inv_pow]
  simpa [h2] using h

theorem stopN_le_asymp {d : ℕ} (hd : 3 ≤ d) :
    ∃ C : ℝ, ∀ b : ℕ, 1 ≤ b →
      (stopN d b hd : ℝ) ≤
        (Real.log (1 / (2 : ℝ) ^ (-(b : ℤ))) +
          2 * Real.log (Real.log (1 / (2 : ℝ) ^ (-(b : ℤ))))) / Real.log (1 / q d) + C := by
  refine ⟨asympConst d + 1, fun b hb => ?_⟩
  obtain ⟨N, h1, h2, h3⟩ := exists_good_N hd hb
  have hmin : stopN d b hd ≤ N := Nat.find_min' (stopN_exists hd b) ⟨h1, h2⟩
  exact le_trans (by exact_mod_cast hmin) h3

end RsaMoments.RationalApprox
