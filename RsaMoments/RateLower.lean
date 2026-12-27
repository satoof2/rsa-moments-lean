module

public import RsaMoments.Law
import all RsaMoments.Law
import RsaMoments.RateUpper
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

public section
namespace RsaMoments.RateLower
open Law Filter Topology

theorem lower_of_pair {d N : ℕ} {w v A B : Mass} {b : ℝ}
    (hw : AllOrders d w A) (hv : AllOrders d v B)
    (he : ∀ i < N, A i = B i) (hb : b ≤ rho w - rho v) : b ≤ W d N := by
  unfold W
  apply hb.trans
  apply le_csSup (gaps_bdd d N)
  unfold gaps
  exact ⟨w, v, A, B, hw, hv, he, rfl⟩

theorem lower_of_perturbation {d N : ℕ} {g f G F : Mass} {b : ℝ}
    (hg : Probability g) (hf : HasSum f 0)
    (hp : ∀ j, |f j| ≤ g j)
    (gm : ∀ i, HasSum (fun j : ℕ => g j * (j.descFactorial i : ℝ)) (G i))
    (fm : ∀ i, HasSum (fun j : ℕ => f j * (j.descFactorial i : ℝ)) (F i))
    (capBound : ∀ i, G i + |F i| ≤ cap d i)
    (vanish : ∀ i < N, F i = 0)
    (gain : b ≤ 2 * rho f) : b ≤ W d N := by
  have plus : AllOrders d (g + f) (G + F) := by
    constructor
    · constructor
      · intro j
        exact neg_le_iff_add_nonneg.mp ((neg_le_abs (f j)).trans (hp j))
      · simpa [Pi.add_def] using hg.total.add hf
    · intro i
      simpa [add_mul] using (gm i).add (fm i)
    · exact fun i => (add_le_add_right (le_abs_self (F i)) _).trans (capBound i)
  have minus : AllOrders d (g - f) (G - F) := by
    constructor
    · constructor
      · exact fun j => sub_nonneg.mpr ((le_abs_self _).trans (hp j))
      · simpa [Pi.sub_def] using hg.total.sub hf
    · intro i
      simpa [sub_mul] using (gm i).sub (fm i)
    · intro i
      simp only [Pi.sub_apply, sub_eq_add_neg]
      exact (add_le_add_right (neg_le_abs (F i)) _).trans (capBound i)
  apply lower_of_pair plus minus
  · intro i hi
    simp [vanish i hi]
  · have hs := plus.prob.hasSum_rho.sub hg.hasSum_rho
    have ht := hg.hasSum_rho.sub minus.prob.hasSum_rho
    have e : rho f = rho (g + f) - rho g := by
      apply HasSum.tsum_eq
      convert hs using 1
      funext j
      simp [add_div]
    have e' : rho f = rho g - rho (g - f) := by
      apply HasSum.tsum_eq
      convert ht using 1
      funext j
      simp [sub_div]
    linarith

theorem root_model {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (a : ℝ) :
    Tendsto (fun n : ℕ => (c * (n : ℝ) ^ a * r ^ n) ^ (1 / (n : ℝ))) atTop (𝓝 r) := by
  have hl : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hk : Tendsto (fun n : ℕ => Real.log c / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((hk.add (hl.const_mul a)).add (tendsto_const_nhds (x := Real.log r))).rexp
  simp only [mul_zero, add_zero, zero_add, Real.exp_log hr] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [Real.rpow_def_of_pos (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul hc.ne' (by positivity), Real.log_rpow hn', Real.log_pow]
  congr 1
  field_simp

theorem limit_of_bounds {d : ℕ} (hd : 3 ≤ d) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (lo : ∀ n : ℕ, 0 < n → c * q d ^ n / (n + 1 : ℝ) ≤ W d n)
    (hi : ∀ n : ℕ, 0 < n → W d n ≤ C * (n : ℝ) ^ (gamma d - 1) * q d ^ n) :
    Tendsto (fun n : ℕ => W d n ^ (1 / (n : ℝ))) atTop (𝓝 (q d)) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 < q d := by unfold q; apply div_pos <;> linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (root_model (half_pos hc) hq (-1)) (root_model hC hq (gamma d - 1)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    refine le_trans ?_ (lo n hn)
    rw [Real.rpow_neg_one]
    field_simp
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.rpow_le_rpow (W_nonneg hd n) (hi n hn) (by positivity)

noncomputable section
variable {d : ℕ}

def geom (d : ℕ) : Mass := fun j => (1 - q d) * q d ^ j
def gm (d : ℕ) : Mass := fun i => i.factorial * ((d : ℝ) - 2) ^ i

theorem q_range (hd : 3 ≤ d) : 0 < q d ∧ q d < 1 := by
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold q
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

theorem geom_sum (hd : 3 ≤ d) (i : ℕ) :
    HasSum (fun j : ℕ => geom d j * (j.descFactorial i : ℝ)) (gm d i) := by
  obtain ⟨h,h'⟩ := q_range hd
  have hn : ‖q d‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos h]
  have he : q d = ((d : ℝ) - 2) * (1 - q d) := by
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hh : (d : ℝ) - 1 ≠ 0 := by linarith
    unfold q
    field_simp
    ring
  convert (hasSum_descFactorial_mul_geometric_of_norm_lt_one i hn).mul_left (1 - q d) using 1
  · funext j
    unfold geom
    ring
  · unfold gm
    have hh := sub_pos.mpr h'
    rw [pow_succ, ← mul_div_assoc, eq_div_iff (by positivity)]
    nth_rw 1 [show q d ^ i = _ from congrArg (fun x : ℝ => x ^ i) he]
    simp only [mul_pow]
    ring

theorem gm_cap (hd : 3 ≤ d) {l : ℝ} (hl : 0 ≤ l) (hu : l ≤ gamma d - 1)
    (i : ℕ) : (1 + l) * gm d (i+1) ≤ cap d (i+1) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 0 < (d : ℝ) - 2 := by linarith
  induction i with
  | zero =>
    simp [gm, cap]
    exact (le_div_iff₀ ha).mp (show 1 + l ≤ gamma d by linarith)
  | succ i ih =>
    rw [show gm d (i+1+1) = gm d (i+1) * ((↑(i+1 : ℕ) + 1) * ((d : ℝ)-2)) by
          unfold gm
          rw [Nat.factorial_succ, pow_succ]
          push_cast
          ring, ← mul_assoc]
    unfold cap
    rw [Finset.prod_range_succ]
    apply mul_le_mul ih _ (by positivity) ((by unfold gm; positivity : 0 ≤ (1+l)*gm d (i+1)).trans ih)
    linarith
end

theorem lower_of_geom {d N : ℕ} (hd : 3 ≤ d) (hn : 0 < N)
    {l b : ℝ} (hl : 0 ≤ l) (hl1 : l ≤ 1) (hu : l ≤ gamma d - 1)
    {f : Mass} (hp : ∀ j, |f j| ≤ l * geom d j)
    (hz : ∀ i < N, HasSum (fun j : ℕ => f j * (j.descFactorial i : ℝ)) 0)
    (gain : b ≤ 2 * rho f) : b ≤ W d N := by
  obtain ⟨hq,hq'⟩ := q_range hd
  have hg : Probability (geom d) := by
    constructor
    · intro j
      exact mul_nonneg (sub_nonneg.mpr hq'.le) (by positivity)
    · simpa [gm] using geom_sum hd 0
  let F : Mass := fun i => ∑' j : ℕ, f j * (j.descFactorial i : ℝ)
  have major (i j : ℕ) : ‖f j * (j.descFactorial i : ℝ)‖ ≤
      l * (geom d j * (j.descFactorial i : ℝ)) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg (j.descFactorial i) : (0 : ℝ) ≤ _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hp j) (by positivity)
  have fm (i : ℕ) : HasSum (fun j : ℕ => f j * (j.descFactorial i : ℝ)) (F i) :=
    (Summable.of_norm_bounded ((geom_sum hd i).mul_left l).summable (major i)).hasSum
  have van : ∀ i < N, F i = 0 := fun i hi => (hz i hi).tsum_eq
  refine lower_of_perturbation (F := F) hg (by simpa using hz 0 hn)
    (fun j => (hp j).trans (mul_le_of_le_one_left (hg.nonneg j) hl1))
    (geom_sum hd) fm ?_ van gain
  intro i
  cases i with
  | zero => simp [van 0 hn, gm, cap]
  | succ i =>
    have bound : |F (i+1)| ≤ l * gm d (i+1) := by
      have h j := major (i+1) j
      simp only [Real.norm_eq_abs] at h
      rw [abs_le]
      exact ⟨neg_le.mp (hasSum_le (fun j => (neg_le_abs _).trans (h j))
        (fm (i+1)).neg ((geom_sum hd (i+1)).mul_left l)),
        hasSum_le (fun j => (le_abs_self _).trans (h j)) (fm (i+1))
          ((geom_sum hd (i+1)).mul_left l)⟩
    linarith [gm_cap hd hl hu i]

noncomputable section
/- The state stores the previous inputs with geometric weights. The energy
identity bounds each normalized coefficient before the substitution z ↦ r*z. -/
def state (r : ℝ) (x : Mass) : Mass
  | 0 => 0
  | j+1 => x j + r * state r x j

def step (r : ℝ) (x : Mass) : Mass :=
  fun j => r * x j - (1-r^2) * state r x j

def coeff (r : ℝ) : ℕ → Mass
  | 0 => fun j => if j = 0 then 1 else 0
  | n+1 => step r (coeff r n)

theorem energy (r : ℝ) (x : Mass) (m : ℕ) :
    (∑ j ∈ Finset.range m, (step r x j)^2) + (1-r^2) * (state r x m)^2 =
      ∑ j ∈ Finset.range m, (x j)^2 := by
  induction m with
  | zero => simp [state]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih, state]
    unfold step
    ring

theorem coeff_energy {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n m : ℕ) :
    ∑ j ∈ Finset.range m, (coeff r n j)^2 ≤ 1 := by
  induction n with
  | zero =>
    simp [coeff, ite_pow]
    split <;> norm_num
  | succ n ih =>
    rw [coeff]
    apply le_trans _ ih
    rw [← energy r (coeff r n) m]
    exact le_add_of_nonneg_right (mul_nonneg (by nlinarith) (sq_nonneg _))

theorem coeff_le {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n j : ℕ) :
    |coeff r n j| ≤ 1 := by
  have h := coeff_energy hr hr' n (j+1)
  rw [Finset.sum_range_succ] at h
  have h' : 0 ≤ ∑ k ∈ Finset.range j, (coeff r n k)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [abs_le]
  constructor <;> nlinarith
end

noncomputable section
def a (r : ℝ) (n : ℕ) : Mass := fun j => coeff r n j * r ^ j
def lag (x : Mass) : Mass
  | 0 => 0
  | j+1 => x j

/-- Coefficient form of (1-r²z) Aₙ₊₁(z) = r(1-z) Aₙ(z). -/
theorem recurrence (r : ℝ) (n j : ℕ) :
    a r (n+1) j - r^2 * lag (a r (n+1)) j =
    r * (a r n j - lag (a r n) j) := by
  cases j <;> simp only [lag, a, coeff, step, state, pow_succ] <;> ring

theorem lag_sum {x w : Mass} {s : ℝ}
    (h : HasSum (fun j => x j * w (j+1)) s) :
    HasSum (fun j => lag x j * w j) s := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [lag] using h

theorem transfer {r : ℝ} (n : ℕ) (w : Mass)
    {u v s t : ℝ}
    (hx : HasSum (fun j => a r n j * w j) u)
    (hxl : HasSum (fun j => a r n j * w (j+1)) v)
    (hy : HasSum (fun j => a r (n+1) j * w j) s)
    (hyl : HasSum (fun j => a r (n+1) j * w (j+1)) t) :
    s - r^2 * t = r * (u - v) := by
  apply (hy.sub ((lag_sum hyl).mul_left (r^2))).unique
  refine ((hx.sub (lag_sum hxl)).mul_left r).congr_fun ?_
  intro j
  linear_combination w j * recurrence r n j

theorem moment_exists {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n i : ℕ) :
    Summable (fun j : ℕ => a r n j * (j.descFactorial i : ℝ)) := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hr]
  apply Summable.of_norm_bounded (hasSum_descFactorial_mul_geometric_of_norm_lt_one i hn).summable
  intro j
  rw [Real.norm_eq_abs, a, abs_mul, abs_mul, abs_of_pos (pow_pos hr j),
    abs_of_nonneg (Nat.cast_nonneg (j.descFactorial i) : (0 : ℝ) ≤ _), mul_comm (↑(j.descFactorial i) : ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) (coeff_le hr hr' n j))
    (by positivity)

def D (i : ℕ) : Mass := fun j => j.descFactorial i

theorem shift_D {x : Mass} {i : ℕ} {s t : ℝ}
    (h : HasSum (fun j => x j * D (i+1) j) s)
    (h' : HasSum (fun j => x j * D i j) t) :
    HasSum (fun j => x j * D (i+1) (j+1)) (s + (i+1 : ℝ)*t) := by
  refine (h.add (h'.mul_left (i+1 : ℝ))).congr_fun ?_
  intro j
  simp only [D, Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_succ_succ,
    Nat.factorial_succ]
  push_cast
  ring
end

/-- The shift of a falling factorial differs by a lower-order term. -/
theorem vanish {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n i : ℕ) (hi : i < n) :
    HasSum (fun j => a r n j * D i j) 0 := by
  have hne : 1-r^2 ≠ 0 := by nlinarith
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have hx := (moment_exists hr hr' n 0).hasSum
      have hy := (moment_exists hr hr' (n+1) 0).hasSum
      have e := transfer n (D 0) hx (by simpa [D] using hx : HasSum _ (∑' j, a r n j * D 0 j))
        hy (by simpa [D] using hy : HasSum _ (∑' j, a r (n+1) j * D 0 j))
      unfold D
      convert hy using 1
      apply mul_left_cancel₀ hne
      unfold D at e
      linarith
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hx := (moment_exists hr hr' n (i+1)).hasSum
      have hy := (moment_exists hr hr' (n+1) (i+1)).hasSum
      have e := transfer n (D (i+1)) hx (shift_D hx (ih n (by omega)))
        hy (shift_D hy (ih (n+1) (by omega)))
      unfold D
      convert hy using 1
      apply mul_left_cancel₀ hne
      linarith

open MeasureTheory
noncomputable section
def kernel (r z : ℝ) := r * (1-z) / (1-r^2*z)

variable {r z : ℝ}

theorem denom (hr : 0 < r) (hr' : r < 1) (hz : z ≤ 1) : 0 < 1-r^2*z := by
  nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg r)]

theorem series_bound (hr : 0 < r) (hr' : r < 1) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (n j : ℕ) : ‖a r n j * z^j‖ ≤ r^j := by
  rw [Real.norm_eq_abs, a, abs_mul, abs_mul, abs_of_pos (pow_pos hr j),
    abs_of_nonneg (pow_nonneg hz.1 j)]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hz.1 hz.2)).trans
    (mul_le_of_le_one_left (by positivity) (coeff_le hr hr' n j))

theorem series (hr : 0 < r) (hr' : r < 1) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (n : ℕ) : HasSum (fun j => a r n j * z^j) (kernel r z ^ n) := by
  have shift {x : Mass} {s : ℝ} (h : HasSum (fun j => x j * z^j) s) :
      HasSum (fun j => x j * z^(j+1)) (s*z) := by
    simpa only [pow_succ, mul_assoc] using h.mul_right z
  induction n with
  | zero =>
    rw [pow_zero]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun ?_
    intro j
    by_cases hj : j = 0 <;> simp [a, coeff, hj]
  | succ n ih =>
    have hy := (Summable.of_norm_bounded (summable_geometric_of_lt_one hr.le hr')
      (series_bound hr hr' hz (n+1))).hasSum
    have e := transfer n (fun j => z^j) ih (shift ih) hy (shift hy)
    convert hy using 1
    rw [pow_succ, kernel, ← mul_div_assoc, div_eq_iff (denom hr hr' hz.2).ne']
    unfold kernel at e
    linear_combination -e

theorem rho_integral (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    rho (a r n) = ∫ z in (0 : ℝ)..1, kernel r z ^ n := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := 0) (b := 1) (F := fun j z => a r n j * z^j)
    (f := fun z => kernel r z ^ n) (fun j _ => r^j)
    (fun j => (by fun_prop : Continuous (fun z : ℝ => a r n j * z^j)).aestronglyMeasurable)
    (fun j => Eventually.of_forall fun z hz => series_bound hr hr'
      (Set.Ioc_subset_Icc_self (by simpa using hz)) n j)
    (Eventually.of_forall fun _ _ => summable_geometric_of_lt_one hr.le hr')
    intervalIntegrable_const
    (Eventually.of_forall fun z hz => series hr hr'
      (Set.Ioc_subset_Icc_self (by simpa using hz)) n)
  simpa [rho, intervalIntegral.integral_const_mul, integral_pow, div_eq_mul_inv] using h.tsum_eq
end

theorem gain {r : ℝ} (hr : 0 < r) (hr' : r < 1) (n : ℕ) :
    r^n / (n+1 : ℝ) ≤ rho (a r n) := by
  have he : (∫ z in (0 : ℝ)..1, r^n * (1-z)^n) = r^n / (n+1 : ℝ) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun z : ℝ => z^n) 1]
    simp [integral_pow, div_eq_mul_inv]
  rw [← he, rho_integral hr hr']
  have hc : ContinuousOn (fun z => kernel r z ^ n) (Set.Icc 0 1) := by
    unfold kernel
    apply ContinuousOn.pow
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun z hz => (denom hr hr' hz.2).ne'
  apply intervalIntegral.integral_mono_on zero_le_one
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (hc.intervalIntegrable_of_Icc zero_le_one)
  intro z hz
  rw [← mul_pow]
  have hp := sub_nonneg.mpr hz.2
  apply pow_le_pow_left₀ (by positivity)
  unfold kernel
  apply (le_div_iff₀ (denom hr hr' hz.2)).mpr
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (mul_nonneg (sq_nonneg _) hz.1))

noncomputable def amplitude (d : ℕ) := min 1 (gamma d - 1)
noncomputable def lowerConstant (d : ℕ) := 2 * (amplitude d * (1 - q d))

theorem amplitude_pos {d : ℕ} (hd : 3 ≤ d) : 0 < amplitude d := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  unfold amplitude gamma
  exact lt_min zero_lt_one (sub_pos.mpr ((lt_div_iff₀ (by linarith)).mpr (by linarith)))

theorem lowerConstant_pos {d : ℕ} (hd : 3 ≤ d) : 0 < lowerConstant d :=
  mul_pos (by norm_num) (mul_pos (amplitude_pos hd) (sub_pos.mpr (q_range hd).2))

theorem lower {d : ℕ} (hd : 3 ≤ d) (n : ℕ) (hn : 0 < n) :
    lowerConstant d * q d ^ n / (n + 1 : ℝ) ≤ W d n := by
  obtain ⟨hr,hr'⟩ := q_range hd
  let k := amplitude d * (1 - q d)
  have hk : 0 < k := mul_pos (amplitude_pos hd) (sub_pos.mpr hr')
  refine lower_of_geom hd hn (amplitude_pos hd).le (min_le_left _ _) (min_le_right _ _)
    (f := fun j => k * a (q d) n j) ?_ ?_ ?_
  · intro j
    rw [abs_mul, abs_of_pos hk, a, abs_mul, abs_of_pos (pow_pos hr j), geom, ← mul_assoc (amplitude d)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (pow_pos hr j).le (coeff_le hr hr' n j)) hk.le
  · intro i hi
    simpa [D, mul_assoc] using (vanish hr hr' n i hi).mul_left k
  · have e : rho (fun j => k * a (q d) n j) = k * rho (a (q d) n) := by
      simp only [rho, mul_div_assoc, tsum_mul_left]
    rw [e, lowerConstant, mul_div_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (gain hr hr' n) hk.le) (by norm_num)

theorem limit_of_upper {d : ℕ} (hd : 3 ≤ d) {C : ℝ} (hC : 0 < C)
    (hi : ∀ n : ℕ, 0 < n → W d n ≤ C * (n : ℝ) ^ (gamma d - 1) * q d ^ n) :
    Tendsto (fun n : ℕ => W d n ^ (1 / (n : ℝ))) atTop (𝓝 (q d)) :=
  limit_of_bounds hd (lowerConstant_pos hd) hC (lower hd) hi

theorem W_root_limit {d : ℕ} (hd : 3 ≤ d) :
    Tendsto (fun n : ℕ => W d n ^ (1 / (n : ℝ))) atTop (𝓝 (q d)) := by
  obtain ⟨C, hC, hi⟩ := Law.W_upper hd
  exact limit_of_upper hd hC hi

/-- Theorem 4 of the revised paper. -/
theorem optimal_rate {d : ℕ} (hd : 3 ≤ d) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      (∀ n : ℕ, 1 ≤ n →
        c * q d ^ n / (n + 1 : ℝ) ≤ W d n ∧
        W d n ≤ C * (n : ℝ) ^ (gamma d - 1) * q d ^ n) ∧
      Tendsto (fun n : ℕ => W d n ^ (1 / (n : ℝ))) atTop (𝓝 (q d)) := by
  obtain ⟨C, hC, hi⟩ := Law.W_upper hd
  exact ⟨lowerConstant d, C, lowerConstant_pos hd, hC,
    fun n hn => ⟨lower hd n hn, hi n hn⟩, W_root_limit hd⟩

end RsaMoments.RateLower
