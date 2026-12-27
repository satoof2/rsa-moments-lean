module

public import RsaMoments.V2Data
public import RsaMoments.Law
import all RsaMoments.Law
public import RsaMoments.Dual
import all RsaMoments.Dual
public import RsaMoments.Newton
import all RsaMoments.Newton

public section
namespace RsaMoments.V2Bounds
open Finset Polynomial

@[expose] def HasMoments (w : Law.Mass) (A : List ℕ) : Prop :=
  Law.Moments w (fun i => (A.getD i 0 : ℝ)) A.length

@[expose] def HasFloors (w : Law.Mass) (floors : List (ℕ × ℚ)) : Prop :=
  ∀ x ∈ floors, (x.2 : ℝ) ≤ w (x.1 - 1)

@[expose] def evalPoly (roots : List ℕ) (x : ℚ) : ℚ :=
  (roots.map fun (r : ℕ) => x - (r : ℚ)).prod

@[expose] def evalH (roots : List ℕ) (k : ℕ) : ℚ :=
  (1 - evalPoly roots (k : ℚ) / evalPoly roots 0) / (k : ℚ)

@[expose] def diffStep (xs : List ℚ) : List ℚ :=
  xs.zipWith (fun a b => b - a) xs.tail

@[expose] def fwdDiffsAux : ℕ → List ℚ → List ℚ
  | 0, _ => []
  | n + 1, xs => xs.headD 0 :: fwdDiffsAux n (diffStep xs)

@[expose] def newtonCoeffs (roots : List ℕ) : List ℚ :=
  let n := roots.length
  let vals := (List.range n).map fun j => evalH roots (j + 1)
  (fwdDiffsAux n vals).zipIdx.map fun (v, i) => v / (i.factorial : ℚ)

@[expose] def endpoint (A : List ℕ) (floors : List (ℕ × ℚ)) (roots : List ℕ) : ℚ :=
  let coeffs := newtonCoeffs roots
  let main := (coeffs.zipWith (fun (c : ℚ) (a : ℕ) => c * (a : ℚ)) A).sum
  let corr := (floors.map fun x => x.2 * (1 / (x.1 : ℚ) - evalH roots x.1)).sum
  main + corr

section Helpers

private noncomputable def prodPoly (roots : List ℕ) : Polynomial ℚ :=
  (roots.map fun (r : ℕ) => X - C (r : ℚ)).prod

private theorem eval_prodPoly (roots : List ℕ) (x : ℚ) :
    (prodPoly roots).eval x = evalPoly roots x := by
  induction roots with
  | nil => simp [prodPoly, evalPoly]
  | cons r rs ih =>
    simp only [prodPoly, evalPoly, List.map_cons, List.prod_cons, eval_mul, eval_sub, eval_X,
      eval_C] at ih ⊢
    rw [ih]

private theorem natDegree_prodPoly_le (roots : List ℕ) :
    (prodPoly roots).natDegree ≤ roots.length := by
  induction roots with
  | nil => simp [prodPoly]
  | cons r rs ih =>
    simp only [prodPoly, List.map_cons, List.prod_cons, List.length_cons] at ih ⊢
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_X_sub_C]
    omega

private theorem evalPoly_pairs_nonneg (starts : List ℕ) (n : ℕ) :
    0 ≤ evalPoly (V2Data.pairs starts) (n : ℚ) := by
  induction starts with
  | nil => simp [V2Data.pairs, evalPoly]
  | cons r rs ih =>
    simp only [V2Data.pairs, List.flatMap_cons, List.cons_append, List.nil_append, evalPoly,
      List.map_cons, List.prod_cons, ← mul_assoc] at ih ⊢
    refine mul_nonneg ?_ ih
    rcases le_or_gt n r with h | h
    · have hn : (n : ℚ) ≤ r := by exact_mod_cast h
      have h1 : (n : ℚ) - r ≤ 0 := by linarith
      have h2 : (n : ℚ) - ((r + 1 : ℕ) : ℚ) ≤ 0 := by push_cast; linarith
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    · have hn : ((r + 1 : ℕ) : ℚ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
      have h1 : 0 ≤ (n : ℚ) - r := by push_cast at hn; linarith
      have h2 : 0 ≤ (n : ℚ) - ((r + 1 : ℕ) : ℚ) := by linarith
      exact mul_nonneg h1 h2

private theorem evalPoly_pairs_zero_pos (starts : List ℕ) (hs : ∀ r ∈ starts, 0 < r) :
    0 < evalPoly (V2Data.pairs starts) 0 := by
  induction starts with
  | nil => simp [V2Data.pairs, evalPoly]
  | cons r rs ih =>
    simp only [V2Data.pairs, List.flatMap_cons, List.cons_append, List.nil_append, evalPoly,
      List.map_cons, List.prod_cons, ← mul_assoc] at ih ⊢
    have hr : (0 : ℚ) < r := by exact_mod_cast hs r (List.mem_cons_self ..)
    have h1 : (0 : ℚ) - r < 0 := by linarith
    have h2 : (0 : ℚ) - ((r + 1 : ℕ) : ℚ) < 0 := by push_cast; linarith
    exact mul_pos (mul_pos_of_neg_of_neg h1 h2)
      (ih fun s hsm => hs s (List.mem_cons_of_mem _ hsm))

private theorem evalPoly_upper_nonneg (starts : List ℕ) {n : ℕ} (hn : 0 < n) :
    0 ≤ evalPoly (1 :: V2Data.pairs starts) (n : ℚ) := by
  simp only [evalPoly, List.map_cons, List.prod_cons, Nat.cast_one]
  have h1 : (0 : ℚ) ≤ (n : ℚ) - 1 := by
    have : (1 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  exact mul_nonneg h1 (evalPoly_pairs_nonneg starts n)

private theorem evalPoly_upper_zero_neg (starts : List ℕ) (hs : ∀ r ∈ starts, 0 < r) :
    evalPoly (1 :: V2Data.pairs starts) 0 < 0 := by
  simp only [evalPoly, List.map_cons, List.prod_cons, Nat.cast_one]
  have hpos := evalPoly_pairs_zero_pos starts hs
  rw [evalPoly] at hpos
  linarith

private theorem H_eval_eq_evalH (roots : List ℕ) (hp : (prodPoly roots).eval 0 ≠ 0)
    {k : ℕ} (hk : 0 < k) :
    (Dual.H (prodPoly roots) hp).eval (k : ℚ) = evalH roots k := by
  have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h := Dual.H_eval hp (k : ℚ)
  rw [eval_prodPoly, eval_prodPoly] at h
  rw [evalH, eq_div_iff hk', mul_comm]
  exact h

private theorem natDegree_H_le (roots : List ℕ) (hp : (prodPoly roots).eval 0 ≠ 0) :
    (Dual.H (prodPoly roots) hp).natDegree ≤ roots.length - 1 := by
  set H := Dual.H (prodPoly roots) hp
  have hpoly : X * H = 1 - prodPoly roots * C ((prodPoly roots).eval 0)⁻¹ :=
    (Classical.choose_spec (Dual.numerator_dvd hp)).symm
  by_cases hH : H = 0
  · simp [hH]
  · have hdeg : (X * H).natDegree = H.natDegree + 1 := by
      rw [natDegree_mul X_ne_zero hH, natDegree_X, add_comm]
    have hle : (1 - prodPoly roots * C ((prodPoly roots).eval 0)⁻¹).natDegree ≤ roots.length := by
      refine (natDegree_sub_le _ _).trans ?_
      rw [natDegree_one, max_le_iff]
      refine ⟨Nat.zero_le _, ?_⟩
      refine natDegree_mul_le.trans ?_
      rw [natDegree_C, add_zero]
      exact natDegree_prodPoly_le roots
    rw [hpoly] at hdeg
    omega

private theorem diffStep_length (xs : List ℚ) : (diffStep xs).length = xs.length - 1 := by
  simp [diffStep]

private theorem diffStep_getElem (xs : List ℚ) (j : ℕ) (hj : j < xs.length - 1) :
    (diffStep xs)[j]'(by rw [diffStep_length]; exact hj) =
      xs[j + 1]'(by omega) - xs[j]'(by omega) := by
  simp only [diffStep, List.getElem_zipWith, List.getElem_tail]

private theorem fwdDiffsAux_length (n : ℕ) (xs : List ℚ) :
    (fwdDiffsAux n xs).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp [fwdDiffsAux, ih]

private theorem fwdDiffsAux_getElem (f : ℚ → ℚ) (x : ℚ) (n : ℕ) (xs : List ℚ)
    (hxs : n ≤ xs.length) (hval : ∀ j (hj : j < xs.length), xs[j] = f (x + (j : ℚ)))
    (i : ℕ) (hi : i < n) :
    (fwdDiffsAux n xs)[i]'(by rw [fwdDiffsAux_length]; exact hi) =
      (fwdDiff (1 : ℚ))^[i] f x := by
  induction n generalizing f x xs i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [fwdDiffsAux, List.getElem_cons_zero, Function.iterate_zero, id_eq]
      have h0 : 0 < xs.length := by omega
      cases xs with
      | nil => simp at h0
      | cons a as =>
        simpa using hval 0 h0
    | succ i =>
      simp only [fwdDiffsAux, List.getElem_cons_succ]
      have hlen : n ≤ (diffStep xs).length := by rw [diffStep_length]; omega
      have hstep : ∀ j (hj : j < (diffStep xs).length),
          (diffStep xs)[j] = fwdDiff (1 : ℚ) f (x + (j : ℚ)) := by
        intro j hj
        have hj' : j < xs.length - 1 := by rwa [diffStep_length] at hj
        rw [diffStep_getElem xs j hj', hval (j + 1) (by omega), hval j (by omega)]
        simp only [fwdDiff, Nat.cast_add, Nat.cast_one]
        ring_nf
      rw [ih (fwdDiff (1 : ℚ) f) x (diffStep xs) hlen hstep i (by omega)]
      rw [Function.iterate_succ_apply]

private theorem newtonCoeffs_length (roots : List ℕ) :
    (newtonCoeffs roots).length = roots.length := by
  simp [newtonCoeffs, fwdDiffsAux_length]

private theorem newtonCoeffs_getElem (roots : List ℕ) (hp : (prodPoly roots).eval 0 ≠ 0)
    (i : ℕ) (hi : i < roots.length) :
    (newtonCoeffs roots)[i]'(by rw [newtonCoeffs_length]; exact hi) =
      newtonCoeff (Dual.H (prodPoly roots) hp) i := by
  unfold newtonCoeffs newtonCoeff
  simp only [List.getElem_map, List.getElem_zipIdx, zero_add]
  congr 1
  set vals := (List.range roots.length).map fun j => evalH roots (j + 1)
  have hlen : roots.length ≤ vals.length := by simp [vals]
  have hval : ∀ j (hj : j < vals.length),
      vals[j] = (Dual.H (prodPoly roots) hp).eval (1 + (j : ℚ)) := by
    intro j hj
    simp only [vals, List.getElem_map, List.getElem_range]
    have h := H_eval_eq_evalH roots hp (Nat.succ_pos j)
    rw [← h]
    push_cast
    rw [add_comm]
  exact fwdDiffsAux_getElem (Dual.H (prodPoly roots) hp).eval 1 roots.length vals hlen hval i hi

private theorem sum_zipWith_eq_finset_sum (cs : List ℚ) (A : List ℕ)
    (hle : cs.length ≤ A.length) :
    (cs.zipWith (fun (c : ℚ) (a : ℕ) => c * (a : ℚ)) A).sum =
      ∑ i ∈ range cs.length, cs.getD i 0 * (A.getD i 0 : ℚ) := by
  induction cs generalizing A with
  | nil => simp
  | cons c cs ih =>
    cases A with
    | nil => simp at hle
    | cons a as =>
      simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons] at hle ⊢
      rw [Finset.sum_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, add_comm]
      congr 1
      exact ih as (by omega)

private theorem main_eq_sum (roots : List ℕ) (hp : (prodPoly roots).eval 0 ≠ 0)
    (A : List ℕ) (hle : roots.length ≤ A.length) :
    ((newtonCoeffs roots).zipWith (fun (c : ℚ) (a : ℕ) => c * (a : ℚ)) A).sum =
      ∑ i ∈ range roots.length, newtonCoeff (Dual.H (prodPoly roots) hp) i * (A.getD i 0 : ℚ) := by
  rw [sum_zipWith_eq_finset_sum _ _ (by rw [newtonCoeffs_length]; exact hle)]
  rw [newtonCoeffs_length]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < roots.length := mem_range.mp hi
  have hget : (newtonCoeffs roots).getD i 0 =
      (newtonCoeffs roots)[i]'(by rw [newtonCoeffs_length]; exact hi') := by
    simp [List.getD_eq_getElem?_getD, hi', newtonCoeffs_length]
  rw [hget, newtonCoeffs_getElem roots hp i hi']

private theorem neg_list_sum_map {α : Type*} (xs : List α) (f : α → ℝ) :
    -((xs.map f).sum) = (xs.map fun x => -(f x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_comm]

private noncomputable def floorTerm (floors : List (ℕ × ℚ)) (g : ℕ → ℝ) (j : ℕ) : ℝ :=
  (floors.map fun x => if x.1 - 1 = j then (x.2 : ℝ) * g j else 0).sum

private theorem hasSum_floorTerm (floors : List (ℕ × ℚ)) (g : ℕ → ℝ) :
    HasSum (floorTerm floors g) ((floors.map fun x => (x.2 : ℝ) * g (x.1 - 1)).sum) := by
  induction floors with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact hasSum_zero
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : HasSum (fun j => if x.1 - 1 = j then (x.2 : ℝ) * g j else 0)
        ((x.2 : ℝ) * g (x.1 - 1)) := by
      refine (hasSum_ite_eq (x.1 - 1) ((x.2 : ℝ) * g (x.1 - 1))).congr_fun ?_
      intro j
      by_cases hj : x.1 - 1 = j
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    exact h1.add ih

private theorem floorTerm_eq_zero_of_not_mem (floors : List (ℕ × ℚ)) (g : ℕ → ℝ) (j : ℕ)
    (h : ∀ x ∈ floors, x.1 - 1 ≠ j) :
    floorTerm floors g j = 0 := by
  induction floors with
  | nil => rfl
  | cons x xs ih =>
    change (if x.1 - 1 = j then (x.2 : ℝ) * g j else 0) + floorTerm xs g j = 0
    have hx : x.1 - 1 ≠ j := h x (List.mem_cons_self ..)
    simp [hx, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem floorTerm_le (floors : List (ℕ × ℚ)) (w g : ℕ → ℝ)
    (hnodup : (floors.map Prod.fst).Nodup)
    (hpos : ∀ x ∈ floors, 0 < x.1)
    (hw : ∀ j, 0 ≤ w j) (hg : ∀ j, 0 ≤ g j)
    (hF : HasFloors w floors) (j : ℕ) :
    floorTerm floors g j ≤ w j * g j := by
  induction floors with
  | nil =>
    simp only [floorTerm, List.map_nil, List.sum_nil]
    exact mul_nonneg (hw j) (hg j)
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    change (if x.1 - 1 = j then (x.2 : ℝ) * g j else 0) + floorTerm xs g j ≤ w j * g j
    by_cases hj : x.1 - 1 = j
    · have hrest : floorTerm xs g j = 0 := by
        apply floorTerm_eq_zero_of_not_mem
        intro y hy heq
        have hxpos : 0 < x.1 := hpos x (List.mem_cons_self ..)
        have hypos : 0 < y.1 := hpos y (List.mem_cons_of_mem _ hy)
        have hxy : x.1 = y.1 := by omega
        exact hnodup.1 (List.mem_map.mpr ⟨y, hy, hxy.symm⟩)
      simp only [hj, ↓reduceIte, hrest, add_zero]
      have hle : (x.2 : ℝ) ≤ w j := by
        rw [← hj]
        exact hF x (List.mem_cons_self ..)
      exact mul_le_mul_of_nonneg_right hle (hg j)
    · simp only [hj, ↓reduceIte, zero_add]
      exact ih hnodup.2 (fun y hy => hpos y (List.mem_cons_of_mem _ hy))
        (fun y hy => hF y (List.mem_cons_of_mem _ hy))

private noncomputable def evalHR (H : Polynomial ℚ) (j : ℕ) : ℝ :=
  ((H.eval ((j : ℚ) + 1) : ℚ) : ℝ)

private theorem hasSum_H_eval {w : Law.Mass} {A : List ℕ}
    (hM : HasMoments w A) (roots : List ℕ) (hp : (prodPoly roots).eval 0 ≠ 0)
    (hne : 0 < roots.length) (hle : roots.length ≤ A.length) :
    HasSum (fun j : ℕ => w j * evalHR (Dual.H (prodPoly roots) hp) j)
      ((((newtonCoeffs roots).zipWith (fun (c : ℚ) (a : ℕ) => c * (a : ℚ)) A).sum : ℚ) : ℝ) := by
  set H := Dual.H (prodPoly roots) hp
  set d := roots.length - 1
  have hd : H.natDegree ≤ d := natDegree_H_le roots hp
  have hd1 : d + 1 = roots.length := Nat.sub_add_cancel hne
  have hM' : Law.Moments w (fun i => (A.getD i 0 : ℝ)) (d + 1) := by
    unfold HasMoments at hM
    exact fun i hi => hM i (lt_of_lt_of_le hi (by omega))
  have hlin := hM'.linear (fun i => (newtonCoeff H i : ℝ))
  have hsum_eq :
      (∑ i ∈ range (d + 1), (newtonCoeff H i : ℝ) * (A.getD i 0 : ℝ)) =
        ((((newtonCoeffs roots).zipWith (fun (c : ℚ) (a : ℕ) => c * (a : ℚ)) A).sum : ℚ) : ℝ) := by
    rw [main_eq_sum roots hp A hle, hd1]
    push_cast
    rfl
  rw [hsum_eq] at hlin
  refine hlin.congr_fun fun j => ?_
  congr 1
  have hev := newton_eval H j d hd
  have hevR : evalHR H j =
      ∑ i ∈ range (d + 1), (newtonCoeff H i : ℝ) * (j.descFactorial i : ℝ) := by
    unfold evalHR
    rw [hev]
    push_cast
    rfl
  exact hevR

end Helpers

theorem lower_bound_general {w : Law.Mass} {A : List ℕ} {floors : List (ℕ × ℚ)}
    {starts : List ℕ}
    (hw : Law.Probability w) (hM : HasMoments w A) (hF : HasFloors w floors)
    (hstarts : ∀ r ∈ starts, 0 < r)
    (hne : 0 < (V2Data.pairs starts).length)
    (hle : (V2Data.pairs starts).length ≤ A.length)
    (hfn : (floors.map Prod.fst).Nodup)
    (hfpos : ∀ x ∈ floors, 0 < x.1) :
    (endpoint A floors (V2Data.pairs starts) : ℝ) ≤ Law.rho w := by
  set roots := V2Data.pairs starts
  have hp0 : 0 < (prodPoly roots).eval 0 := by
    rw [eval_prodPoly]
    exact evalPoly_pairs_zero_pos starts hstarts
  have hp : (prodPoly roots).eval 0 ≠ 0 := hp0.ne'
  set H := Dual.H (prodPoly roots) hp
  have hHle : ∀ j : ℕ, evalHR H j ≤ 1 / ((j : ℝ) + 1) := by
    intro j
    have hq : H.eval ((j + 1 : ℕ) : ℚ) ≤ 1 / ((j + 1 : ℕ) : ℚ) := by
      have hk : (0 : ℚ) < ((j + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos j
      rw [le_div_iff₀ hk, mul_comm, Dual.H_eval hp]
      have hnn : 0 ≤ (prodPoly roots).eval ((j + 1 : ℕ) : ℚ) := by
        rw [eval_prodPoly]
        exact evalPoly_pairs_nonneg starts (j + 1)
      exact sub_le_self _ (div_nonneg hnn hp0.le)
    have hqR : ((H.eval ((j + 1 : ℕ) : ℚ) : ℚ) : ℝ) ≤ ((1 / ((j + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hq
    simpa only [evalHR, Nat.cast_add, Nat.cast_one, Rat.cast_div, Rat.cast_one, Rat.cast_add,
      Rat.cast_natCast] using hqR
  set g : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) - evalHR H j
  have hg : ∀ j, 0 ≤ g j := fun j => sub_nonneg.mpr (hHle j)
  have hmain := hasSum_H_eval hM roots hp hne hle
  have hcorr := hasSum_floorTerm floors g
  have hcorr_eq : (floors.map fun x => (x.2 : ℝ) * g (x.1 - 1)).sum =
      (((floors.map fun x => x.2 * (1 / (x.1 : ℚ) - evalH roots x.1)).sum : ℚ) : ℝ) := by
    rw [Rat.cast_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    have hxpos : 0 < x.1 := hfpos x hx
    have hsub : ((x.1 - 1 : ℕ) : ℚ) + 1 = (x.1 : ℚ) := by exact_mod_cast Nat.sub_add_cancel hxpos
    have hsubR : ((x.1 - 1 : ℕ) : ℝ) + 1 = (x.1 : ℝ) := by exact_mod_cast Nat.sub_add_cancel hxpos
    simp only [Function.comp_apply, g, evalHR, Rat.cast_mul, Rat.cast_sub, Rat.cast_div,
      Rat.cast_one, Rat.cast_natCast]
    rw [hsubR, hsub, H_eval_eq_evalH roots hp hxpos]
  rw [hcorr_eq] at hcorr
  have hlhs := hmain.add hcorr
  have hend :
      ((((newtonCoeffs roots).zipWith (fun (c : ℚ) (a : ℕ) => c * (a : ℚ)) A).sum : ℚ) : ℝ) +
        (((floors.map fun x => x.2 * (1 / (x.1 : ℚ) - evalH roots x.1)).sum : ℚ) : ℝ) =
      (endpoint A floors roots : ℝ) := by
    simp [endpoint]
  rw [hend] at hlhs
  refine hasSum_le (fun j => ?_) hlhs hw.hasSum_rho
  have hft := floorTerm_le floors w g hfn hfpos hw.nonneg hg hF j
  have hrew : w j / ((j : ℝ) + 1) = w j * evalHR H j + w j * g j := by
    simp only [g]
    ring
  rw [hrew]
  linarith

theorem upper_bound_general {w : Law.Mass} {A : List ℕ} {floors : List (ℕ × ℚ)}
    {starts : List ℕ}
    (hw : Law.Probability w) (hM : HasMoments w A) (hF : HasFloors w floors)
    (hstarts : ∀ r ∈ starts, 0 < r)
    (hle : (1 :: V2Data.pairs starts).length ≤ A.length)
    (hfn : (floors.map Prod.fst).Nodup)
    (hfpos : ∀ x ∈ floors, 0 < x.1) :
    Law.rho w ≤ (endpoint A floors (1 :: V2Data.pairs starts) : ℝ) := by
  set roots := 1 :: V2Data.pairs starts
  have hp0 : (prodPoly roots).eval 0 < 0 := by
    rw [eval_prodPoly]
    exact evalPoly_upper_zero_neg starts hstarts
  have hp : (prodPoly roots).eval 0 ≠ 0 := hp0.ne
  set H := Dual.H (prodPoly roots) hp
  have hHge : ∀ j : ℕ, 1 / ((j : ℝ) + 1) ≤ evalHR H j := by
    intro j
    have hq : 1 / ((j + 1 : ℕ) : ℚ) ≤ H.eval ((j + 1 : ℕ) : ℚ) := by
      have hk : (0 : ℚ) < ((j + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos j
      rw [div_le_iff₀ hk, mul_comm, Dual.H_eval hp]
      have hnn : 0 ≤ (prodPoly roots).eval ((j + 1 : ℕ) : ℚ) := by
        rw [eval_prodPoly]
        exact evalPoly_upper_nonneg starts (Nat.succ_pos j)
      have hd := div_nonpos_of_nonneg_of_nonpos hnn hp0.le
      linarith
    have hqR : ((1 / ((j + 1 : ℕ) : ℚ) : ℚ) : ℝ) ≤ ((H.eval ((j + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hq
    simpa only [evalHR, Nat.cast_add, Nat.cast_one, Rat.cast_div, Rat.cast_one, Rat.cast_add,
      Rat.cast_natCast] using hqR
  set g : ℕ → ℝ := fun j => evalHR H j - 1 / ((j : ℝ) + 1)
  have hg : ∀ j, 0 ≤ g j := fun j => sub_nonneg.mpr (hHge j)
  have hne : 0 < roots.length := by simp [roots]
  have hmain := hasSum_H_eval hM roots hp hne hle
  have hcorr := (hasSum_floorTerm floors g).neg
  have hcorr_eq : -((floors.map fun x => (x.2 : ℝ) * g (x.1 - 1)).sum) =
      (((floors.map fun x => x.2 * (1 / (x.1 : ℚ) - evalH roots x.1)).sum : ℚ) : ℝ) := by
    rw [Rat.cast_list_sum, List.map_map, neg_list_sum_map]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    have hxpos : 0 < x.1 := hfpos x hx
    have hsub : ((x.1 - 1 : ℕ) : ℚ) + 1 = (x.1 : ℚ) := by exact_mod_cast Nat.sub_add_cancel hxpos
    have hsubR : ((x.1 - 1 : ℕ) : ℝ) + 1 = (x.1 : ℝ) := by exact_mod_cast Nat.sub_add_cancel hxpos
    simp only [Function.comp_apply, g, evalHR, Rat.cast_mul, Rat.cast_sub, Rat.cast_div,
      Rat.cast_one, Rat.cast_natCast]
    rw [hsubR, hsub, H_eval_eq_evalH roots hp hxpos]
    ring
  rw [hcorr_eq] at hcorr
  have hrhs := hmain.add hcorr
  have hend :
      ((((newtonCoeffs roots).zipWith (fun (c : ℚ) (a : ℕ) => c * (a : ℚ)) A).sum : ℚ) : ℝ) +
        (((floors.map fun x => x.2 * (1 / (x.1 : ℚ) - evalH roots x.1)).sum : ℚ) : ℝ) =
      (endpoint A floors roots : ℝ) := by
    simp [endpoint]
  rw [hend] at hrhs
  refine hasSum_le (fun j => ?_) hw.hasSum_rho hrhs
  have hft := floorTerm_le floors w g hfn hfpos hw.nonneg hg hF j
  have hrew : w j / ((j : ℝ) + 1) = w j * evalHR H j - w j * g j := by
    simp only [g]
    ring
  rw [hrew]
  linarith

section Endpoints

set_option maxHeartbeats 4000000 in
theorem square22_lower_eq :
    endpoint V2Data.square22.A V2Data.square22.floors V2Data.square22.lowerRoots =
      V2Data.square22.lower := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem square22_upper_eq :
    endpoint V2Data.square22.A V2Data.square22.floors V2Data.square22.upperRoots =
      V2Data.square22.upper := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem honey25_lower_eq :
    endpoint V2Data.honey25.A V2Data.honey25.floors V2Data.honey25.lowerRoots =
      V2Data.honey25.lower := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem honey25_upper_eq :
    endpoint V2Data.honey25.A V2Data.honey25.floors V2Data.honey25.upperRoots =
      V2Data.honey25.upper := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem honey26_lower_eq :
    endpoint V2Data.honey26.A V2Data.honey26.floors V2Data.honey26.lowerRoots =
      V2Data.honey26.lower := by
  decide +kernel

theorem honey26_upper_eq :
    endpoint V2Data.honey26.A V2Data.honey26.floors V2Data.honey26.upperRoots =
      V2Data.honey26.upper := by
  have hlen : (newtonCoeffs V2Data.honey25.upperRoots).length = 25 := by
    rw [newtonCoeffs_length]; decide
  have hzip :
      (newtonCoeffs V2Data.honey26.upperRoots).zipWith (fun (c : ℚ) (a : ℕ) => c * (a : ℚ)) V2Data.honey26.A =
      (newtonCoeffs V2Data.honey25.upperRoots).zipWith (fun (c : ℚ) (a : ℕ) => c * (a : ℚ)) V2Data.honey25.A := by
    rw [← V2Data.honey_upper_roots, V2Data.honey_prefix]
    refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
    · simp [hlen, V2Data.honey26.indices.1]
    · simp only [List.getElem_zipWith, List.getElem_take]
  rw [endpoint, hzip, ← V2Data.honey_floors, ← V2Data.honey_upper_roots, ← V2Data.honey_upper]
  exact honey25_upper_eq

end Endpoints

section ConcreteBounds

private theorem rounded_of_bounds {r : ℝ} {lo hi : ℚ} {loD hiD : ℕ}
    (hlo : (lo : ℝ) ≤ r) (hhi : r ≤ (hi : ℝ))
    (hround : (loD : ℚ) ≤ lo * V2Data.scale ∧ lo * V2Data.scale < (loD : ℚ) + 1 ∧
      (hiD : ℚ) - 1 < hi * V2Data.scale ∧ hi * V2Data.scale ≤ (hiD : ℚ)) :
    (loD : ℝ) / (V2Data.scale : ℝ) ≤ r ∧ r ≤ (hiD : ℝ) / (V2Data.scale : ℝ) := by
  have hs : (0 : ℚ) < V2Data.scale := by decide
  have hloq : (loD : ℚ) / V2Data.scale ≤ lo := (div_le_iff₀ hs).mpr hround.1
  have hhiq : hi ≤ (hiD : ℚ) / V2Data.scale := (le_div_iff₀ hs).mpr hround.2.2.2
  have hloR : (loD : ℝ) / (V2Data.scale : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hloq
  have hhiR : (hi : ℝ) ≤ (hiD : ℝ) / (V2Data.scale : ℝ) := by exact_mod_cast hhiq
  exact ⟨hloR.trans hlo, hhi.trans hhiR⟩

theorem square22_bounds {w : Law.Mass}
    (hw : Law.Probability w)
    (hM : HasMoments w V2Data.square22.A)
    (hF : HasFloors w V2Data.square22.floors) :
    (V2Data.square22.lower : ℝ) ≤ Law.rho w ∧ Law.rho w ≤ (V2Data.square22.upper : ℝ) := by
  constructor
  · have h := lower_bound_general hw hM hF (starts := V2Data.square22.lowerStarts)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rwa [← V2Data.square22.lower_pairs.1, square22_lower_eq] at h
  · have h := upper_bound_general hw hM hF (starts := V2Data.square22.upperStarts)
      (by decide) (by decide) (by decide) (by decide)
    rwa [← V2Data.square22.upper_pairs.1, square22_upper_eq] at h

theorem square22_rounded {w : Law.Mass}
    (hw : Law.Probability w)
    (hM : HasMoments w V2Data.square22.A)
    (hF : HasFloors w V2Data.square22.floors) :
    (V2Data.square22.lowerDigits : ℝ) / (V2Data.scale : ℝ) ≤ Law.rho w ∧
      Law.rho w ≤ (V2Data.square22.upperDigits : ℝ) / (V2Data.scale : ℝ) :=
  let ⟨hlo, hhi⟩ := square22_bounds hw hM hF
  rounded_of_bounds hlo hhi V2Data.square22.rounding

theorem honey25_bounds {w : Law.Mass}
    (hw : Law.Probability w)
    (hM : HasMoments w V2Data.honey25.A)
    (hF : HasFloors w V2Data.honey25.floors) :
    (V2Data.honey25.lower : ℝ) ≤ Law.rho w ∧ Law.rho w ≤ (V2Data.honey25.upper : ℝ) := by
  constructor
  · have h := lower_bound_general hw hM hF (starts := V2Data.honey25.lowerStarts)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rwa [← V2Data.honey25.lower_pairs.1, honey25_lower_eq] at h
  · have h := upper_bound_general hw hM hF (starts := V2Data.honey25.upperStarts)
      (by decide) (by decide) (by decide) (by decide)
    rwa [← V2Data.honey25.upper_pairs.1, honey25_upper_eq] at h

theorem honey25_rounded {w : Law.Mass}
    (hw : Law.Probability w)
    (hM : HasMoments w V2Data.honey25.A)
    (hF : HasFloors w V2Data.honey25.floors) :
    (V2Data.honey25.lowerDigits : ℝ) / (V2Data.scale : ℝ) ≤ Law.rho w ∧
      Law.rho w ≤ (V2Data.honey25.upperDigits : ℝ) / (V2Data.scale : ℝ) :=
  let ⟨hlo, hhi⟩ := honey25_bounds hw hM hF
  rounded_of_bounds hlo hhi V2Data.honey25.rounding

theorem honey26_bounds {w : Law.Mass}
    (hw : Law.Probability w)
    (hM : HasMoments w V2Data.honey26.A)
    (hF : HasFloors w V2Data.honey26.floors) :
    (V2Data.honey26.lower : ℝ) ≤ Law.rho w ∧ Law.rho w ≤ (V2Data.honey26.upper : ℝ) := by
  constructor
  · have h := lower_bound_general hw hM hF (starts := V2Data.honey26.lowerStarts)
      (by decide) (by decide) (by decide) (by decide) (by decide)
    rwa [← V2Data.honey26.lower_pairs.1, honey26_lower_eq] at h
  · have h := upper_bound_general hw hM hF (starts := V2Data.honey26.upperStarts)
      (by decide) (by decide) (by decide) (by decide)
    rwa [← V2Data.honey26.upper_pairs.1, honey26_upper_eq] at h

theorem honey26_rounded {w : Law.Mass}
    (hw : Law.Probability w)
    (hM : HasMoments w V2Data.honey26.A)
    (hF : HasFloors w V2Data.honey26.floors) :
    (V2Data.honey26.lowerDigits : ℝ) / (V2Data.scale : ℝ) ≤ Law.rho w ∧
      Law.rho w ≤ (V2Data.honey26.upperDigits : ℝ) / (V2Data.scale : ℝ) :=
  let ⟨hlo, hhi⟩ := honey26_bounds hw hM hF
  rounded_of_bounds hlo hhi V2Data.honey26.rounding

end ConcreteBounds
end RsaMoments.V2Bounds
