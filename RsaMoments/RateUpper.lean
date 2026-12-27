module
public import RsaMoments.Law
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import all RsaMoments.Law
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp

public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

public import Mathlib.Analysis.Complex.LocallyUniformLimit

public section
namespace RsaMoments.Law
open Finset
noncomputable section

variable {d : ℕ}

private def a (d i : ℕ) := cap d i / (i.factorial : ℝ)
private def P (d n : ℕ) (x : ℝ) := ∑ i ∈ range (n+1), a d i * x^i

private lemma pd (d n : ℕ) (x : ℝ) :
    ∃ y, HasDerivAt (P d n) y x ∧
      (1 - (d - 2 : ℝ)*x)*y = d * P d n x -
        (d + (n : ℝ)*(d - 2 : ℝ))*a d n*x^n := by
  induction n with
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · unfold P
      simpa using hasDerivAt_const x (a d 0)
    · simp [P]
  | succ n ih =>
    obtain ⟨y, hy, e⟩ := ih
    have step : P d (n+1) = fun t => P d n t + a d (n+1)*t^(n+1) := by
      funext t
      simp [P, sum_range_succ]
    have recu : a d (n+1)*((n:ℝ)+1) = (d + (n:ℝ)*(d-2:ℝ))*a d n := by
      simp [a, cap, prod_range_succ, Nat.factorial_succ]
      field_simp
      simp [mul_comm]
    rw [step]
    refine ⟨_, hy.add (((hasDerivAt_id' x).fun_pow (n+1)).const_mul _), ?_⟩
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    linear_combination e + x^n*recu

private lemma p_bound (hd : 3 ≤ d) (n : ℕ) {s : ℝ} (hs : 0 ≤ s)
    (ht : 0 < 1 - (d - 2 : ℝ)*s) :
    P d n s ≤ (1 - (d - 2 : ℝ)*s)^(-gamma d) := by
  have hd' : (2:ℝ) < d := by exact_mod_cast (show 2 < d from hd)
  have ha : 0 ≤ a d n := by
    unfold a cap
    exact div_nonneg (prod_nonneg fun i _ => by positivity) (by positivity)
  let f := fun x : ℝ => P d n x * (1 - (d - 2 : ℝ)*x)^gamma d
  have aux (x : ℝ) (hx : x ∈ Set.Icc 0 s) :
      ∃ y, HasDerivAt f y x ∧ y ≤ 0 := by
    obtain ⟨y, hy, he⟩ := pd d n x
    have h : 0 < 1 - (d - 2 : ℝ)*x :=
      ht.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_left hx.2 (by linarith)) _)
    have h' : HasDerivAt (fun t : ℝ => 1 - (d - 2 : ℝ)*t) (-((d-2:ℝ)*1)) x :=
      ((hasDerivAt_id' x).const_mul _).const_sub _
    refine ⟨_, hy.mul (h'.rpow_const (p := gamma d) (.inl h.ne')), ?_⟩
    have hg : ((d:ℝ)-2)*gamma d = d := by unfold gamma; field_simp
    have hx0 := hx.1
    have hn : 0 ≤ (d + (n : ℝ)*(d - 2 : ℝ))*a d n*x^n := by positivity
    change y * (1 - (d - 2 : ℝ)*x)^gamma d + _ ≤ _
    rw [show (1 - (d - 2 : ℝ)*x)^gamma d =
      (1 - (d - 2 : ℝ)*x)^(gamma d - 1)*(1 - (d - 2 : ℝ)*x) by
        rw [← Real.rpow_add_one h.ne', sub_add_cancel]]
    have ee : (1 - (d - 2 : ℝ)*x)*y - P d n x*((d:ℝ)-2)*gamma d ≤ 0 := by
      rw [mul_assoc, hg, he]
      linarith
    convert mul_nonpos_of_nonpos_of_nonneg ee (Real.rpow_nonneg h.le (gamma d - 1)) using 1
    ring
  have diff : DifferentiableOn ℝ f (Set.Icc 0 s) := fun x hx =>
    (aux x hx).choose_spec.1.differentiableAt.differentiableWithinAt
  have anti := antitoneOn_of_deriv_nonpos (convex_Icc 0 s) diff.continuousOn
    (diff.mono interior_subset) (fun x hx => by
      obtain ⟨_, h, e⟩ := aux x (interior_subset hx)
      rwa [h.deriv])
  have h := anti (Set.left_mem_Icc.mpr hs) (Set.right_mem_Icc.mpr hs) hs
  have hz : P d n 0 = 1 := by
    unfold P
    rw [sum_eq_single_of_mem 0 (by simp) (fun i _ hi => by simp [zero_pow hi])]
    simp [a, cap]
  rw [Real.rpow_neg ht.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos ht _)]
  simpa [f, hz] using h

theorem AllOrders.mgf {w A : Mass} (hw : AllOrders d w A) (hd : 3 ≤ d)
    {s : ℝ} (hs : 0 ≤ s) (ht : 0 < 1 - (d - 2 : ℝ)*s) :
    Summable (fun j => w j * (1+s)^j) ∧
    ∑' j, w j * (1+s)^j ≤ (1 - (d - 2 : ℝ)*s)^(-gamma d) := by
  let b := fun i : ℕ => s^i / (i.factorial : ℝ)
  have pos (j : ℕ) : 0 ≤ w j * (1+s)^j := mul_nonneg (hw.prob.nonneg j) (by positivity)
  have bound (n : ℕ) : ∑ j ∈ range n, w j * (1+s)^j ≤
      (1 - (d - 2 : ℝ)*s)^(-gamma d) := by
    have H := (hw.prefix (n+1)).linear b
    refine le_trans ?_ (p_bound hd n hs ht)
    refine le_trans ?_ (show ∑ i ∈ range (n+1), b i * A i ≤ P d n s from ?_)
    · rw [← H.tsum_eq]
      refine le_trans ?_ (H.summable.sum_le_tsum (range n) (fun j _ =>
        mul_nonneg (hw.prob.nonneg j) (sum_nonneg fun i _ => by unfold b; positivity)))
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (hw.prob.nonneg j)
      rw [add_comm, add_pow]
      refine sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (mem_range.mp hj).le))
        (fun i _ _ => by positivity) |>.trans ?_
      apply sum_le_sum
      intro i _
      simp [b, Nat.descFactorial_eq_factorial_mul_choose]
      field_simp
      exact le_rfl
    · apply sum_le_sum
      intro i _
      calc
        _ ≤ b i * cap d i := mul_le_mul_of_nonneg_left (hw.bound i) (by unfold b; positivity)
        _ = _ := by unfold b a; ring
  have h := summable_of_sum_range_le pos bound
  exact ⟨h, le_of_tendsto h.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall bound)⟩

open MeasureTheory

theorem weighted_error {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (hc1 : c < 1)
    (N : ℕ) {r : ℝ → ℝ}
    (hr : ∀ x ∈ Set.Icc (0:ℝ) 1, |r x| ≤ B*c^N*x^N/(1-c)) :
    |∫ x in (0:ℝ)..1, r x * ((1-c^2)/(1-c^2*x)^2)| ≤
      B*c^N/((1-c)*(1-c^2)*(N+1)) := by
  let K := B*c^N/((1-c)*(1-c^2))
  have h1 : 0 < 1-c := by linarith
  have h2 : 0 < 1-c^2 := by nlinarith
  have maj (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      |r x * ((1-c^2)/(1-c^2*x)^2)| ≤ K*x^N := by
    have hx0 := hx.1
    have hx1 := hx.2
    have h : 1-c^2 ≤ 1-c^2*x := by nlinarith [mul_le_mul_of_nonneg_left hx1 (sq_nonneg c)]
    have h' := h2.trans_le h
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (1-c^2)/(1-c^2*x)^2 by positivity)]
    refine (mul_le_mul (hr x hx) (div_le_div_of_nonneg_left h2.le
      (sq_pos_of_pos h2) (pow_le_pow_left₀ h2.le h 2)) (by positivity) (by positivity)).trans ?_
    unfold K
    apply le_of_eq
    field_simp
  let f := fun x : ℝ => r x * ((1-c^2)/(1-c^2*x)^2)
  by_cases hf : IntervalIntegrable f volume 0 1
  · change |∫ x in (0:ℝ)..1, f x| ≤ _
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    refine (intervalIntegral.integral_mono_on zero_le_one hf.abs
      ((continuous_const.mul (continuous_id.pow N)).intervalIntegrable 0 1) maj).trans ?_
    change (∫ x in (0:ℝ)..1, K * x^N) ≤ _
    simp only [intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero N), sub_zero]
    unfold K
    exact le_of_eq (by field_simp)
  · change |∫ x in (0:ℝ)..1, f x| ≤ _
    rw [intervalIntegral.integral_undef hf, abs_zero]
    positivity

private def D (c : ℝ) (z : ℂ) := ((c:ℂ)^2-1)/(1-(c:ℂ)^2*z)
private def Z (c : ℝ) (z : ℂ) := z*D c z + 1
private def basis (c : ℝ) (i : ℕ) (z : ℂ) := z^i * D c z ^ i

private theorem da (c : ℝ) (i : ℕ) : AnalyticAt ℂ (fun z => D c z ^ i) 0 := by
  unfold D
  fun_prop (disch := simp)

private theorem vanish (c : ℝ) {i n : ℕ} (h : n < i) :
    iteratedDeriv n (basis c i) 0 = 0 := by
  change iteratedDeriv n ((fun z : ℂ => z^i) * (fun z => D c z ^ i)) 0 = _
  rw [iteratedDeriv_mul (by fun_prop) (da c i).contDiffAt]
  apply sum_eq_zero
  intro k hk
  have hk' : k ≠ i := ne_of_lt (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hk)) h)
  simp only [iteratedDeriv_fun_pow_zero, ite_eq_right hk', Nat.cast_zero, mul_zero, zero_mul]

private theorem coeff (c : ℝ) (j n : ℕ) :
    iteratedDeriv n (fun z => Z c z ^ j) 0 =
      ∑ i ∈ range (n+1), (j.choose i : ℂ) * iteratedDeriv n (basis c i) 0 := by
  have e : (fun z => Z c z ^ j) =
      fun z => ∑ i ∈ range (j+1), (j.choose i : ℂ) * basis c i z := by
    funext z
    unfold Z
    rw [add_pow]
    simp [basis, mul_pow, mul_comm]
  have db (i : ℕ) : AnalyticAt ℂ (basis c i) 0 :=
    (analyticAt_id.pow _).mul (da c i)
  rw [e, iteratedDeriv_fun_sum
    (f := fun i z => (j.choose i : ℂ) * basis c i z)
    (fun i _ => (analyticAt_const.mul (db i)).contDiffAt)]
  simp only [iteratedDeriv_const_mul_field]
  rcases le_total j n with h | h
  · apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro i _ hi
    simp [Nat.choose_eq_zero_of_lt (show j < i by simpa using hi)]
  · symm
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro i _ hi
    simp [vanish c (show n < i by simpa using hi)]

private theorem den {c : ℝ} (hc : 0 < c) (hl : c < 1) {z : ℂ} (hz : ‖z‖ ≤ c⁻¹) :
    1-(c:ℂ)^2*z ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have e := congrArg norm h
  simp [norm_pow, abs_of_pos hc] at e
  have := mul_le_mul_of_nonneg_left hz (sq_nonneg c)
  rw [show c^2*c⁻¹ = c by field_simp] at this
  linarith

private theorem z_eq {c : ℝ} (hc : 0 < c) (hl : c < 1) {z : ℂ} (hz : ‖z‖ ≤ c⁻¹) :
    Z c z = (1-z)/(1-(c:ℂ)^2*z) := by
  unfold Z D
  rw [eq_div_iff (den hc hl hz), add_mul, mul_assoc, div_mul_cancel₀ _ (den hc hl hz)]
  ring

private lemma circle {c : ℝ} (hc : 0 < c) (hl : c < 1) {z : ℂ} (hz : ‖z‖ = c⁻¹) :
    ‖Z c z‖ = c⁻¹ := by
  rw [z_eq hc hl hz.le, norm_div, div_eq_iff (norm_ne_zero_iff.mpr (den hc hl hz.le)),
      ← div_eq_inv_mul, eq_div_iff hc.ne']
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_sub]
  have e := Complex.sq_norm z
  rw [hz] at e
  simp [← e, Complex.mul_re, sq]
  field_simp
  ring

private lemma disk {c : ℝ} (hc : 0 < c) (hl : c < 1) (j : ℕ) :
    DiffContOnCl ℂ (fun z => Z c z ^ j) (Metric.ball 0 c⁻¹) := by
  apply DifferentiableOn.diffContOnCl
  rw [closure_ball 0 (inv_pos.mpr hc).ne']
  intro z hz
  have h := den hc hl (show ‖z‖ ≤ c⁻¹ by simpa using hz)
  apply DifferentiableAt.differentiableWithinAt
  unfold Z D
  fun_prop (disch := exact h)

private def term (c : ℝ) (j : ℕ) (x : ℝ) (n : ℕ) :=
  (n.factorial : ℂ)⁻¹ * ((x:ℂ)^n * iteratedDeriv n (fun z => Z c z ^ j) 0)

private theorem term_le {c : ℝ} (hc : 0 < c) (hl : c < 1) (j n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    ‖term c j x n‖ ≤ (c⁻¹)^j * (c*x)^n := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    n (inv_pos.mpr hc) (disk hc hl j) (C := (c⁻¹)^j) (fun z hz => by
      rw [norm_pow, circle hc hl (by simpa using hz)])
  simp only [term, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hx, Complex.norm_natCast]
  have hp : 0 < (n.factorial : ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (pow_nonneg hx n)) (by positivity)).trans ?_
  rw [mul_pow, inv_pow c n]
  exact le_of_eq (by field_simp)

private def T (c : ℝ) (N i : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ range N, ((n.factorial : ℂ)⁻¹ * ((x:ℂ)^n *
    iteratedDeriv n (basis c i) 0)).re / (i.factorial : ℝ)

private theorem partial_eq (c : ℝ) (N j : ℕ) (x : ℝ) :
    (∑ n ∈ range N, term c j x n).re =
      ∑ i ∈ range N, T c N i x * (j.descFactorial i : ℝ) := by
  simp only [T, sum_mul, Complex.re_sum]
  rw [sum_comm (s := range N) (t := range N)
    (f := fun i n => _ / (i.factorial : ℝ) * (j.descFactorial i : ℝ))]
  apply sum_congr rfl
  intro n hn
  have e : iteratedDeriv n (fun z => Z c z ^ j) 0 =
      ∑ i ∈ range N, (j.choose i : ℂ) * iteratedDeriv n (basis c i) 0 := by
    rw [coeff]
    apply sum_subset (range_mono (Nat.succ_le_of_lt (mem_range.mp hn)))
    intro i _ hi
    simp [vanish c (show n < i by simpa using hi)]
  simp only [term, e, mul_sum, Complex.re_sum]
  apply sum_congr rfl
  intro i _
  rw [show ∀ a b d : ℂ, a*(b*((j.choose i : ℂ)*d)) = (j.choose i : ℂ)*(a*(b*d))
      from fun a b d => by ring]
  simp [Complex.mul_re, Nat.descFactorial_eq_factorial_mul_choose]
  field_simp

private def zReal (c x : ℝ) := (1-x)/(1-c^2*x)
private def wt (c x : ℝ) := (1-c^2)/(1-c^2*x)^2

private theorem point_error {c : ℝ} (hc : 0 < c) (hl : c < 1) (N j : ℕ)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |zReal c x ^ j - ∑ i ∈ range N, T c N i x * (j.descFactorial i : ℝ)| ≤
      (c⁻¹)^j*c^N*x^N/(1-c) := by
  have hx0 := hx.1
  have h : ‖(x:ℂ)‖ < c⁻¹ := by
    simpa [abs_of_nonneg hx0] using hx.2.trans_lt (one_lt_inv₀ hc |>.mpr hl)
  have ht : HasSum (term c j x) (Z c x ^ j) := by
    simpa [term, smul_eq_mul] using! Complex.hasSum_taylorSeries_on_ball
      (disk hc hl j).differentiableOn (z := (x:ℂ)) (by simpa using h)
  have he := ((hasSum_nat_add_iff' N).mpr ht).norm_le_of_bounded
    ((hasSum_geometric_of_lt_one hc.le hl).mul_left ((c⁻¹)^j*c^N*x^N)) (fun n => by
      refine (term_le hc hl j (n+N) hx0).trans ?_
      rw [pow_add, mul_pow, mul_pow]
      calc
        _ ≤ (c⁻¹)^j * (c^n * 1 * (c^N*x^N)) := by
          gcongr
          exact pow_le_one₀ hx0 hx.2
        _ = _ := by ring)
  have zz : Z c x = (zReal c x : ℂ) := by
    rw [z_eq hc hl h.le]
    simp [zReal]
  rw [← partial_eq, div_eq_mul_inv]
  have hh := (Complex.abs_re_le_norm _).trans he
  rw [Complex.sub_re, zz, ← Complex.ofReal_pow, Complex.ofReal_re] at hh
  exact hh

private lemma real_den {c x : ℝ} (hc : 0 < c) (hl : c < 1)
    (hx : x ∈ Set.uIcc (0:ℝ) 1) : 0 < 1-c^2*x := by
  rw [Set.uIcc_of_le zero_le_one] at hx
  nlinarith [mul_le_mul_of_nonneg_left hx.2 (sq_nonneg c)]

private lemma wt_cont {c : ℝ} (hc : 0 < c) (hl : c < 1) :
    ContinuousOn (wt c) (Set.uIcc 0 1) := by
  intro x hx
  have h := real_den hc hl hx
  apply ContinuousAt.continuousWithinAt
  unfold wt
  fun_prop (disch := positivity)

private lemma moment_integral {c : ℝ} (hc : 0 < c) (hl : c < 1) (j : ℕ) :
    (∫ x in (0:ℝ)..1, zReal c x ^ j * wt c x) = 1/((j:ℝ)+1) := by
  have h : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (zReal c) (-wt c x) x := by
    intro x hx
    have hp := real_den hc hl hx
    have H := ((hasDerivAt_id' x).const_sub 1).div
      (((hasDerivAt_id' x).const_mul (c^2)).const_sub 1) hp.ne'
    convert H using 1
    · rfl
    unfold wt
    ring
  have e := intervalIntegral.integral_comp_mul_deriv (f' := fun x => -wt c x)
    (g := fun t => t^j) h (wt_cont hc hl).neg (by fun_prop)
  simp only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg] at e
  rw [show zReal c 0 = 1 by simp [zReal], show zReal c 1 = 0 by simp [zReal],
    integral_pow, one_pow, zero_pow (Nat.succ_ne_zero j),
    zero_sub, neg_div] at e
  exact neg_injective e

def rateWeight (c : ℝ) (N i : ℕ) :=
  ∫ x in (0:ℝ)..1, T c N i x * wt c x

theorem monomial_error {c : ℝ} (hc : 0 < c) (hl : c < 1) (N j : ℕ) :
    |1/((j:ℝ)+1) - ∑ i ∈ range N, rateWeight c N i * (j.descFactorial i : ℝ)| ≤
      (c⁻¹)^j*c^N/((1-c)*(1-c^2)*(N+1)) := by
  have h := weighted_error (by positivity : 0 ≤ (c⁻¹)^j) hc hl N
    (r := fun x => zReal c x ^ j - ∑ i ∈ range N, T c N i x * (j.descFactorial i : ℝ))
    (point_error hc hl N j)
  have hj : IntervalIntegrable (fun x => zReal c x ^ j * wt c x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul _ (wt_cont hc hl)
    intro x hx
    have hp := real_den hc hl hx
    apply ContinuousAt.continuousWithinAt
    unfold zReal
    fun_prop (disch := positivity)
  have hi (i : ℕ) (_ : i ∈ range N) : IntervalIntegrable
      (fun x => T c N i x * (j.descFactorial i : ℝ) * wt c x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul _ (wt_cont hc hl)
    unfold T
    fun_prop
  change |∫ x in (0:ℝ)..1, (zReal c x ^ j - ∑ i ∈ range N, T c N i x * (j.descFactorial i : ℝ)) * wt c x| ≤ _ at h
  simp only [sub_mul (_ ^ j) _ (wt c _), sum_mul] at h
  have hs : IntervalIntegrable (fun x => ∑ i ∈ range N, T c N i x * (j.descFactorial i : ℝ) * wt c x) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_finsetSum
    intro i _
    apply ContinuousOn.mul _ (wt_cont hc hl)
    unfold T
    fun_prop
  rw [intervalIntegral.integral_sub hj hs,
    moment_integral hc hl, intervalIntegral.integral_finsetSum hi] at h
  simp_rw [mul_right_comm (T c N _ _) _ (wt c _), intervalIntegral.integral_mul_const] at h
  exact h

private lemma q_range (hd : 3 ≤ d) : 0 < q d ∧ q d < 1 := by
  have h : (2:ℝ) < d := by exact_mod_cast (show 2 < d from hd)
  unfold q
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem AllOrders.mgf_inv {w A : Mass} (hw : AllOrders d w A) (hd : 3 ≤ d)
    {c : ℝ} (hq : q d < c) (hl : c < 1) :
    Summable (fun j => w j * (c⁻¹)^j) ∧
    ∑' j, w j * (c⁻¹)^j ≤ ((1-q d)/(1-q d/c))^gamma d := by
  have hc := (q_range hd).1.trans hq
  have hd' : (2:ℝ) < d := by exact_mod_cast (show 2 < d from hd)
  have hq1 : 0 < 1-q d := sub_pos.mpr (q_range hd).2
  have hq2 : 0 < 1-q d/c := sub_pos.mpr ((div_lt_one hc).mpr hq)
  have he : 1-((d:ℝ)-2)*(c⁻¹-1) = (1-q d/c)/(1-q d) := by
    rw [eq_div_iff hq1.ne']
    unfold q
    have : 0 < (d:ℝ)-1 := by linarith
    field_simp
    ring
  obtain ⟨hs, hu⟩ := hw.mgf hd (s := c⁻¹-1) (by linarith [(one_lt_inv₀ hc).mpr hl])
    (by rw [he]; positivity)
  rw [he, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div] at hu
  simp only [show 1+(c⁻¹-1) = c⁻¹ by ring] at hs hu
  exact ⟨hs, hu⟩

theorem AllOrders.analytic_pgf {w A : Mass} (hw : AllOrders d w A) (hd : 3 ≤ d) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑' j, (w j : ℂ)*z^j) (Metric.ball 0 (q d)⁻¹) ∧
    ∀ z : ℂ, ‖z‖ < (q d)⁻¹ → Summable (fun j => (w j : ℂ)*z^j) := by
  have aux (z : ℂ) (hz : ‖z‖ < (q d)⁻¹) :
      AnalyticAt ℂ (fun t : ℂ => ∑' j, (w j : ℂ)*t^j) z ∧
        Summable (fun j => (w j : ℂ)*z^j) := by
    obtain ⟨hq,hl⟩ := q_range hd
    obtain ⟨r,hr,hrq⟩ := exists_between (max_lt hz ((one_lt_inv₀ hq).mpr hl))
    obtain ⟨hzr,hr1⟩ := max_lt_iff.mp hr
    have hr0 : 0 < r := by linarith
    have hqr : q d < r⁻¹ := by
      rw [lt_inv_comm₀ hq hr0]
      exact hrq
    have hs := (hw.mgf_inv hd hqr ((inv_lt_one₀ hr0).mpr hr1)).1
    rw [inv_inv] at hs
    have bound (j : ℕ) (t : ℂ) (ht : t ∈ Metric.ball (0:ℂ) r) :
        ‖(w j : ℂ)*t^j‖ ≤ w j*r^j := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw.prob.nonneg j)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by simpa using
        (show dist t 0 ≤ r from (Metric.mem_ball.mp ht).le)) _) (hw.prob.nonneg j)
    have hz' : z ∈ Metric.ball (0:ℂ) r := by simpa using hzr
    have diff := Complex.differentiableOn_tsum_of_summable_norm
      (F := fun j t => (w j : ℂ)*t^j) hs (fun _ => by fun_prop) Metric.isOpen_ball bound
    exact ⟨diff.analyticOnNhd Metric.isOpen_ball z hz',
      hs.of_norm_bounded (fun j => bound j z hz')⟩
  exact ⟨fun z hz => (aux z (by simpa using hz)).1, fun z hz => (aux z hz).2⟩

theorem AllOrders.rate_error {w A : Mass} (hw : AllOrders d w A) (hd : 3 ≤ d)
    {c : ℝ} (hq : q d < c) (hl : c < 1) (N : ℕ) :
    |rho w - ∑ i ∈ range N, rateWeight c N i * A i| ≤
      ((1-q d)/(1-q d/c))^gamma d*c^N/((1-c)*(1-c^2)*(N+1)) := by
  have hc := (q_range hd).1.trans hq
  obtain ⟨hs,hu⟩ := hw.mgf_inv hd hq hl
  have h1 : 0 < 1-c := by linarith
  have h2 : 0 < 1-c^2 := by nlinarith
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (pow_nonneg hc.le N)) (by positivity))
  rw [← Real.norm_eq_abs]
  refine (hw.prob.hasSum_rho.sub ((hw.prefix N).linear (rateWeight c N))).norm_le_of_bounded
    ((hs.hasSum.mul_right (c^N)).div_const _) ?_
  intro j
  have hj := hw.prob.nonneg j
  simp only [Real.norm_eq_abs]
  convert mul_le_mul_of_nonneg_left (monomial_error hc hl N j) hj using 1
  · rw [← abs_of_nonneg hj, ← abs_mul, abs_of_nonneg hj]
    congr 1
    ring
  · ring

theorem W_upper_c (hd : 3 ≤ d) {c : ℝ} (hq : q d < c) (hl : c < 1) (N : ℕ) :
    W d N ≤ 2 * (((1-q d)/(1-q d/c))^gamma d*c^N/((1-c)*(1-c^2)*(N+1))) := by
  apply csSup_le (gaps_nonempty hd N)
  rintro _ ⟨w,v,A,B,hw,hv,eq,rfl⟩
  have e : ∑ i ∈ range N, rateWeight c N i * A i =
      ∑ i ∈ range N, rateWeight c N i * B i :=
    sum_congr rfl fun i hi => by rw [eq i (mem_range.mp hi)]
  have h := (abs_le.mp (hw.rate_error hd hq hl N)).2
  rw [e] at h
  linarith only [h, (abs_le.mp (hv.rate_error hd hq hl N)).1]

theorem W_upper (hd : 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      W d N ≤ C * (N : ℝ) ^ (gamma d - 1) * q d ^ N := by
  obtain ⟨hq, hq1⟩ := q_range hd
  let b := (1-q d)/2
  have hb : 0 < b := by unfold b; linarith
  have hb1 : b < 1 := by unfold b; linarith
  have hg : 0 < gamma d := by
    have h : (2:ℝ) < d := by exact_mod_cast (show 2 < d from hd)
    unfold gamma
    positivity
  refine ⟨2 * (4:ℝ)^gamma d * Real.exp b / (b*b), by positivity, ?_⟩
  intro N hn
  have hn1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : 0 < (N:ℝ) := by linarith
  let c := q d * (1+b/N)
  have hqc : q d < c := by
    unfold c
    exact lt_mul_of_one_lt_right hq (lt_add_of_pos_right _ (by positivity))
  have hc := hq.trans hqc
  have hc1 : b ≤ 1-c := by
    have e : b/N ≤ b := div_le_self hb.le hn1
    unfold c
    nlinarith [show 2*b = 1-q d by unfold b; ring, mul_lt_mul_of_pos_right hq1 hb]
  have hl : c < 1 := by linarith
  have hc2 : b ≤ 1-c^2 := by nlinarith
  have hp : 0 < 1-q d/c := sub_pos.mpr ((div_lt_one hc).mpr hqc)
  have hr : (1-q d)/(1-q d/c) ≤ 4*N := by
    have eq : (1-q d)/(1-q d/c) = 2*((N:ℝ)+b) := by
      rw [div_eq_iff hp.ne']
      have e : 1-q d = 2*b := by unfold b; ring
      rw [e]
      unfold c
      field_simp
      ring
    rw [eq]
    linarith
  have hpow : c^N ≤ q d ^ N * Real.exp b := by
    unfold c
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (b/N)) N
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn0.ne', add_comm] at h
    exact h
  refine (W_upper_c hd hqc hl N).trans ?_
  calc
    _ ≤ 2 * (((4:ℝ)*N)^gamma d * (q d ^ N * Real.exp b) / (b*b*N)) := by
      have : 0 < 1-q d := by linarith
      have h1 := hb.trans_le hc1
      have h2 := hb.trans_le hc2
      gcongr
      linarith
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) hn0.le, Real.rpow_sub_one hn0.ne']
      field_simp

private lemma shift_zero (n : ℕ) {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) :
    iteratedDeriv (n+1) (fun z => z * f z) 0 =
      ((n:ℂ)+1) * iteratedDeriv n f 0 := by
  have he : (fun z => z * f z) = (fun z => z^1 * f z) := by simp
  rw [he, iteratedDeriv_fun_mul (by fun_prop) h.contDiffAt,
    sum_eq_single_of_mem 1 (by simp)]
  · simp only [iteratedDeriv_fun_pow_zero]
    simp
  · intro i _ hi
    simp only [iteratedDeriv_fun_pow_zero, ite_eq_right hi, Nat.cast_zero, mul_zero, zero_mul]

private def Bcoef (c : ℝ) (n i : ℕ) :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n (basis c i) 0

private lemma bstep (c : ℝ) (n i : ℕ) :
    Bcoef c (n+1) (i+1) = (c:ℂ)^2 * Bcoef c n (i+1) +
      ((c:ℂ)^2-1) * Bcoef c n i := by
  have db (k : ℕ) : AnalyticAt ℂ (basis c k) 0 :=
    (analyticAt_id.pow _).mul (da c k)
  have e : basis c (i+1) =ᶠ[nhds (0:ℂ)]
      fun z => (c:ℂ)^2 * (z * basis c (i+1) z) + ((c:ℂ)^2-1) * (z * basis c i z) := by
    have hn : ContinuousAt (fun z : ℂ => 1-(c:ℂ)^2*z) 0 := by fun_prop
    filter_upwards [hn.eventually_ne (show 1-(c:ℂ)^2*0 ≠ 0 by simp)] with z hz
    dsimp at hz
    have he : (1-(c:ℂ)^2*z)*D c z = (c:ℂ)^2-1 := by
      unfold D
      exact mul_div_cancel₀ _ hz
    unfold basis
    rw [pow_succ, pow_succ]
    linear_combination z^i*z*D c z^i*he
  unfold Bcoef
  rw [e.iteratedDeriv_eq (n+1), iteratedDeriv_fun_add
    (f := fun z => (c:ℂ)^2 * (z * basis c (i+1) z))
    (g := fun z => ((c:ℂ)^2-1) * (z * basis c i z))
    (analyticAt_const.mul (analyticAt_id.mul (db (i+1)))).contDiffAt
    (analyticAt_const.mul (analyticAt_id.mul (db i))).contDiffAt,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    shift_zero n (db (i+1)), shift_zero n (db i), Nat.factorial_succ]
  push_cast
  have h : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp

/-- Coefficient of order n contributed by the i-th binomial moment. -/
def rateCoeff (c : ℝ) (n i : ℕ) : ℝ :=
  match n, i with
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | m+1, k+1 => (c^2-1)^(k+1) * m.choose k * (c^2)^(m-k)

private lemma bclosed (c : ℝ) (n i : ℕ) :
    Bcoef c n i = (rateCoeff c n i : ℂ) := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp [Bcoef, rateCoeff, basis]
    | succ k => simp [Bcoef, vanish c (Nat.zero_lt_succ k), rateCoeff]
  | succ n ih =>
    cases i with
    | zero =>
      have e : basis c 0 = fun _ => 1 := by funext z; simp [basis]
      simp [Bcoef, e, iteratedDeriv_const, rateCoeff]
    | succ k =>
      rw [bstep, ih, ih]
      cases n with
      | zero =>
        cases k <;> simp [rateCoeff]
      | succ m =>
        cases k with
        | zero => simp [rateCoeff, pow_succ]; ring
        | succ l =>
          simp only [rateCoeff, Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub]
          push_cast
          by_cases h : l < m
          · rw [show m-l = m-(l+1)+1 by omega]
            ring
          · rw [Nat.choose_eq_zero_of_lt (show m < l+1 by omega)]
            push_cast
            ring

def rateIntegral (c : ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..1, x^n * ((1-c^2)/(1-c^2*x)^2)

theorem rateWeight_eq {c : ℝ} (hc : 0 < c) (hl : c < 1) (N i : ℕ) :
    rateWeight c N i = ∑ n ∈ range N,
      rateCoeff c n i / (i.factorial : ℝ) * rateIntegral c n := by
  have e (x : ℝ) : T c N i x * wt c x = ∑ n ∈ range N,
      rateCoeff c n i / (i.factorial : ℝ) * (x^n * wt c x) := by
    unfold T
    rw [sum_mul]
    apply sum_congr rfl
    intro n _
    rw [mul_left_comm, ← Bcoef, bclosed]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have h (n : ℕ) (_ : n ∈ range N) : IntervalIntegrable
      (fun x => rateCoeff c n i / (i.factorial : ℝ) * (x^n * wt c x)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul ((continuousOn_id.pow _).mul (wt_cont hc hl))
  unfold rateWeight
  simp_rw [e]
  rw [intervalIntegral.integral_finsetSum h]
  simp_rw [intervalIntegral.integral_const_mul]
  rfl

/-- The n-th Taylor coefficient in the transformed variable. -/
def rateG (c : ℝ) (A : Mass) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), rateCoeff c n i / (i.factorial : ℝ) * A i

theorem rateApprox_eq {c : ℝ} (hc : 0 < c) (hl : c < 1) (N : ℕ) (A : Mass) :
    ∑ i ∈ range N, rateWeight c N i * A i =
      ∑ n ∈ range N, rateG c A n * rateIntegral c n := by
  simp only [rateWeight_eq hc hl, sum_mul, rateG]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  symm
  simp_rw [mul_right_comm _ (A _) (rateIntegral c n)]
  apply sum_subset (range_mono (Nat.succ_le_of_lt (mem_range.mp hn)))
  intro i _ hi
  have e : (rateCoeff c n i : ℂ) = 0 := by
    rw [← bclosed, Bcoef, vanish c (show n < i by simpa using hi), mul_zero]
  simp [Complex.ofReal_eq_zero.mp e]

theorem AllOrders.rateG_le {w A : Mass} (hw : AllOrders d w A) (hd : 3 ≤ d)
    {c : ℝ} (hq : q d < c) (hl : c < 1) (n : ℕ) :
    |rateG c A n| ≤ ((1-q d)/(1-q d/c))^gamma d * c^n := by
  have hc := (q_range hd).1.trans hq
  obtain ⟨hs, hu⟩ := hw.mgf_inv hd hq hl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu (pow_nonneg hc.le n))
  rw [← Real.norm_eq_abs]
  refine ((hw.prefix (n+1)).linear (fun i => rateCoeff c n i / (i.factorial : ℝ))).norm_le_of_bounded
    (hs.hasSum.mul_right (c^n)) ?_
  intro j
  have e : term c j 1 n = ((∑ i ∈ range (n+1),
      rateCoeff c n i / (i.factorial : ℝ) * (j.descFactorial i : ℝ) : ℝ) : ℂ) := by
    simp only [term, Complex.ofReal_one, one_pow, one_mul, coeff, mul_sum, Complex.ofReal_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm, ← Bcoef, bclosed]
    simp [Nat.descFactorial_eq_factorial_mul_choose]
    have h : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    field_simp
  have ht := term_le hc hl j n (x := 1) zero_le_one
  rw [e, Complex.norm_real, mul_one] at ht
  rw [norm_mul, Real.norm_eq_abs (w j), abs_of_nonneg (hw.prob.nonneg j), mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (hw.prob.nonneg j)

theorem AllOrders.rate_error_g {w A : Mass} (hw : AllOrders d w A) (hd : 3 ≤ d)
    {c : ℝ} (hq : q d < c) (hl : c < 1) (N : ℕ) :
    |rho w - ∑ n ∈ range N, rateG c A n * rateIntegral c n| ≤
      ((1-q d)/(1-q d/c))^gamma d*c^N/((1-c)*(1-c^2)*(N+1)) := by
  rw [← rateApprox_eq ((q_range hd).1.trans hq) hl]
  exact hw.rate_error hd hq hl N

end
end RsaMoments.Law
