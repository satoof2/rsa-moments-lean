module

public import RsaMoments.V2Bounds
public import RsaMoments.V2Data
public import RsaMoments.Law
import all RsaMoments.Law
public import RsaMoments.Dual
import all RsaMoments.Dual
public import RsaMoments.Newton
import all RsaMoments.Newton
import Mathlib.Algebra.Polynomial.Roots

public section
namespace RsaMoments.Sharpness
open Finset Polynomial

/-- Feasibility under the finite moment equations and mass floors alone (no face constraints). -/
@[expose] def Feasible (A : List ℕ) (floors : List (ℕ × ℚ)) (w : Law.Mass) : Prop :=
  Law.Probability w ∧ V2Bounds.HasMoments w A ∧ V2Bounds.HasFloors w floors

/-- Rational residual weight function from a list of contact points, integer numerators, and common denominator. -/
@[expose] def residualWeight (roots nums : List ℕ) (den : ℕ) (k : ℕ) : ℚ :=
  ((roots.zip nums).map fun p => if p.1 = k then (p.2 : ℚ) / (den : ℚ) else 0).sum

/-- Scaled floor contribution to the `i`-th falling factorial moment of `J = K - 1`. -/
@[expose] def scaledFloorMoment (floors : List (ℕ × ℚ)) (den i : ℕ) : ℕ :=
  (floors.map fun x => x.2.num.toNat * (den / x.2.den) * (x.1 - 1).descFactorial i).sum

/-- Scaled residual contribution to the `i`-th falling factorial moment of `J = K - 1`. -/
@[expose] def scaledResidualMoment (roots nums : List ℕ) (i : ℕ) : ℕ :=
  (roots.zipWith (fun r n => n * (r - 1).descFactorial i) nums).sum

/-- Check that every floor rational is nonnegative and its denominator divides `den`. -/
@[expose] def checkFloorsScaled (floors : List (ℕ × ℚ)) (den : ℕ) : Bool :=
  0 < den && floors.all fun x => decide (0 ≤ x.2.num ∧ x.2.den ∣ den)

/-- Check strictly positive numerators and exact matching of falling factorial moments `0 .. t - 1`. -/
@[expose] def checkWitness (roots nums : List ℕ) (den : ℕ)
    (floors : List (ℕ × ℚ)) (A : List ℕ) : Bool :=
  roots.length == nums.length &&
  checkFloorsScaled floors den &&
  nums.all (fun n => 0 < n) &&
  (List.range roots.length).all fun i =>
    scaledResidualMoment roots nums i + scaledFloorMoment floors den i == A.getD i 0 * den

/-- Check that the `t`-th falling factorial moment has a strictly positive deficit `D > 0`. -/
@[expose] def checkDeficitPos (roots nums : List ℕ) (den : ℕ)
    (floors : List (ℕ × ℚ)) (A : List ℕ) : Bool :=
  let t := roots.length
  scaledResidualMoment roots nums t + scaledFloorMoment floors den t < A.getD t 0 * den

section GeneralTheory

private noncomputable def prodPoly (roots : List ℕ) : Polynomial ℚ :=
  (roots.map fun (r : ℕ) => X - C (r : ℚ)).prod

private noncomputable def finsetProdPoly (T : Finset ℕ) : Polynomial ℚ :=
  ∏ r ∈ T, (X - C (r : ℚ))

private noncomputable def descPoly (i : ℕ) : Polynomial ℚ :=
  ∏ m ∈ range i, (X - C ((m + 1 : ℕ) : ℚ))

private noncomputable def polyDeriv (T : Finset ℕ) (r : ℕ) : ℚ :=
  ∏ s ∈ T.erase r, ((r : ℚ) - (s : ℚ))

private theorem eval_prodPoly (roots : List ℕ) (x : ℚ) :
    (prodPoly roots).eval x = V2Bounds.evalPoly roots x := by
  induction roots with
  | nil => simp [prodPoly, V2Bounds.evalPoly]
  | cons r rs ih =>
    simp only [prodPoly, V2Bounds.evalPoly, List.map_cons, List.prod_cons, eval_mul, eval_sub,
      eval_X, eval_C] at ih ⊢
    rw [ih]

private theorem prodPoly_eq_finsetProdPoly (roots : List ℕ) (hnd : roots.Nodup) :
    prodPoly roots = finsetProdPoly roots.toFinset := by
  induction roots with
  | nil => simp [prodPoly, finsetProdPoly]
  | cons r rs ih =>
    rw [List.nodup_cons] at hnd
    simp only [prodPoly, finsetProdPoly, List.map_cons, List.prod_cons, List.toFinset_cons]
    rw [Finset.prod_insert (by simpa using hnd.1)]
    congr 1
    exact ih hnd.2

private theorem finsetProdPoly_monic (T : Finset ℕ) : (finsetProdPoly T).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private theorem natDegree_finsetProdPoly (T : Finset ℕ) :
    (finsetProdPoly T).natDegree = T.card := by
  rw [finsetProdPoly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  rw [Finset.sum_congr rfl fun _ _ => natDegree_X_sub_C _]
  simp

private theorem eval_finsetProdPoly (T : Finset ℕ) (x : ℚ) :
    (finsetProdPoly T).eval x = ∏ r ∈ T, (x - (r : ℚ)) := by
  simp [finsetProdPoly, eval_prod]

private theorem eval_finsetProdPoly_eq_zero_iff (T : Finset ℕ) (k : ℕ) :
    (finsetProdPoly T).eval (k : ℚ) = 0 ↔ k ∈ T := by
  rw [eval_finsetProdPoly, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨r, hr, heq⟩
    have : (k : ℚ) = (r : ℚ) := sub_eq_zero.mp heq
    have : k = r := by exact_mod_cast this
    rwa [this]
  · intro hk
    exact ⟨k, hk, sub_self _⟩

private theorem prodPoly_monic (roots : List ℕ) : (prodPoly roots).Monic := by
  induction roots with
  | nil => simp [prodPoly]
  | cons r rs ih =>
    simp only [prodPoly, List.map_cons, List.prod_cons]
    exact (monic_X_sub_C _).mul ih

private theorem natDegree_prodPoly (roots : List ℕ) :
    (prodPoly roots).natDegree = roots.length := by
  induction roots with
  | nil => simp [prodPoly]
  | cons r rs ih =>
    have hcons : prodPoly (r :: rs) = (X - C (r : ℚ)) * prodPoly rs := by
      simp [prodPoly]
    rw [hcons, (monic_X_sub_C _).natDegree_mul (prodPoly_monic rs), natDegree_X_sub_C, ih,
      List.length_cons, add_comm]

private theorem descPoly_monic (i : ℕ) : (descPoly i).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private theorem natDegree_descPoly (i : ℕ) : (descPoly i).natDegree = i := by
  rw [descPoly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  rw [Finset.sum_congr rfl fun _ _ => natDegree_X_sub_C _]
  simp

private theorem eval_descPoly (i j : ℕ) :
    (descPoly i).eval ((j : ℚ) + 1) = (j.descFactorial i : ℚ) := by
  induction i with
  | zero => simp [descPoly]
  | succ i ih =>
    rw [descPoly, Finset.prod_range_succ, eval_mul, ← descPoly, ih, eval_sub, eval_X, eval_C]
    rw [Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
    rcases le_or_gt i j with h | h
    · congr 1
      rw [Nat.cast_sub h]
      push_cast
      ring
    · have hz : j.descFactorial i = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr h
      simp [hz]

private theorem eval_descPoly_pos (i : ℕ) {k : ℕ} (hk : 0 < k) :
    (descPoly i).eval (k : ℚ) = ((k - 1).descFactorial i : ℚ) := by
  have hk' : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by exact_mod_cast Nat.sub_add_cancel hk
  rw [← hk', eval_descPoly]

private theorem polyDeriv_ne_zero (T : Finset ℕ) (r : ℕ) : polyDeriv T r ≠ 0 := by
  rw [polyDeriv, Finset.prod_ne_zero_iff]
  intro s hs
  have hne : s ≠ r := (Finset.mem_erase.mp hs).1
  exact sub_ne_zero.mpr (by exact_mod_cast hne.symm)

private theorem eval_finsetProdPoly_pos_of_gt (T : Finset ℕ) {M : ℕ}
    (hM : ∀ r ∈ T, r < M) : 0 < (finsetProdPoly T).eval (M : ℚ) := by
  rw [eval_finsetProdPoly]
  refine Finset.prod_pos fun r hr => ?_
  have : (r : ℚ) < (M : ℚ) := by exact_mod_cast hM r hr
  linarith

private theorem natDegree_sub_le_pred_of_monic {P Q : Polynomial ℚ} {t : ℕ}
    (hP : P.Monic) (hQ : Q.Monic) (hdP : P.natDegree = t) (hdQ : Q.natDegree = t) :
    (P - Q).natDegree ≤ t - 1 := by
  by_cases h0 : P - Q = 0
  · simp [h0]
  · have hle : (P - Q).natDegree ≤ t := by
      refine (natDegree_sub_le P Q).trans ?_
      simp [hdP, hdQ]
    have hcoeff : (P - Q).coeff t = 0 := by
      rw [coeff_sub]
      have h1 : P.coeff t = 1 := by rw [← hdP]; exact hP.coeff_natDegree
      have h2 : Q.coeff t = 1 := by rw [← hdQ]; exact hQ.coeff_natDegree
      rw [h1, h2, sub_self]
    have hlt : (P - Q).natDegree < t := by
      by_contra hge
      have heq : (P - Q).natDegree = t := le_antisymm hle (not_lt.mp hge)
      have hne : (P - Q).coeff (P - Q).natDegree ≠ 0 := leadingCoeff_ne_zero.mpr h0
      rw [heq] at hne
      exact hne hcoeff
    omega

/-- Lagrange interpolation leading-coefficient identity for `S = insert M T` (`M ∉ T`). -/
private theorem lagrange_leading_coeff (T : Finset ℕ) {M : ℕ} (hM : M ∉ T)
    (Q : Polynomial ℚ) (hQ : Q.natDegree ≤ T.card) :
    Q.coeff T.card =
      Q.eval (M : ℚ) / (finsetProdPoly T).eval (M : ℚ) -
        ∑ r ∈ T, Q.eval (r : ℚ) / (((M : ℚ) - (r : ℚ)) * polyDeriv T r) := by
  set S : Finset ℕ := insert M T
  have hScard : S.card = T.card + 1 := Finset.card_insert_of_notMem hM
  let basisPoly : ℕ → Polynomial ℚ := fun a => ∏ b ∈ S.erase a, (X - C (b : ℚ))
  let basisDen : ℕ → ℚ := fun a => ∏ b ∈ S.erase a, ((a : ℚ) - (b : ℚ))
  have hden_ne : ∀ a ∈ S, basisDen a ≠ 0 := by
    intro a _
    rw [Finset.prod_ne_zero_iff]
    intro b hb
    exact sub_ne_zero.mpr (by exact_mod_cast (Finset.mem_erase.mp hb).1.symm)
  have hbasis_monic : ∀ a, (basisPoly a).Monic := fun a =>
    monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hbasis_deg : ∀ a ∈ S, (basisPoly a).natDegree = T.card := by
    intro a ha
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    rw [Finset.sum_congr rfl fun _ _ => natDegree_X_sub_C _]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.card_erase_of_mem ha, hScard]
    omega
  let L : Polynomial ℚ := ∑ a ∈ S, C (Q.eval (a : ℚ) / basisDen a) * basisPoly a
  have hL_deg : L.natDegree ≤ T.card := by
    refine (natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun a ha => ?_⟩
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add, hbasis_deg a ha]
  have hL_eval : ∀ c ∈ S, L.eval (c : ℚ) = Q.eval (c : ℚ) := by
    intro c hc
    have hsum_eval : L.eval (c : ℚ) =
        ∑ a ∈ S, (Q.eval (a : ℚ) / basisDen a) * (basisPoly a).eval (c : ℚ) := by
      simp only [L]
      rw [← coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [coe_evalRingHom, eval_mul, eval_C]
    rw [hsum_eval]
    rw [Finset.sum_eq_single c]
    · have hev : (basisPoly c).eval (c : ℚ) = basisDen c := by
        simp [basisPoly, basisDen, eval_prod]
      rw [hev, div_mul_cancel₀ _ (hden_ne c hc)]
    · intro a ha hne
      have hcmem : c ∈ S.erase a := Finset.mem_erase.mpr ⟨hne.symm, hc⟩
      have hzero : (basisPoly a).eval (c : ℚ) = 0 := by
        simp only [basisPoly, eval_prod]
        exact Finset.prod_eq_zero hcmem (by simp)
      rw [hzero, mul_zero]
    · intro hnc
      exact absurd hc hnc
  have hQL : Q = L := by
    by_contra hne
    have hsub_ne : Q - L ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (Q - L).natDegree ≤ T.card := (natDegree_sub_le Q L).trans (max_le hQ hL_deg)
    have himg_sub : S.image (Nat.cast : ℕ → ℚ) ⊆ (Q - L).roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨c, hc, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hsub_ne, IsRoot.def, eval_sub, hL_eval c hc, sub_self]
    have hcard_le : S.card ≤ (Q - L).natDegree := by
      calc
        S.card = (S.image (Nat.cast : ℕ → ℚ)).card :=
          (Finset.card_image_of_injective _ Nat.cast_injective).symm
        _ ≤ (Q - L).roots.toFinset.card := Finset.card_le_card himg_sub
        _ ≤ (Q - L).roots.card := Multiset.toFinset_card_le _
        _ ≤ (Q - L).natDegree := card_roots' _
    omega
  have hcoeff : Q.coeff T.card = ∑ a ∈ S, Q.eval (a : ℚ) / basisDen a := by
    have hLc : L.coeff T.card =
        ∑ a ∈ S, (Q.eval (a : ℚ) / basisDen a) * (basisPoly a).coeff T.card := by
      simp only [L]
      change (lcoeff ℚ T.card) (∑ a ∈ S, C (Q.eval (a : ℚ) / basisDen a) * basisPoly a) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [lcoeff_apply, coeff_C_mul]
    calc
      Q.coeff T.card = L.coeff T.card := by rw [hQL]
      _ = ∑ a ∈ S, (Q.eval (a : ℚ) / basisDen a) * (basisPoly a).coeff T.card := hLc
      _ = ∑ a ∈ S, Q.eval (a : ℚ) / basisDen a := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hmc : (basisPoly a).coeff T.card = 1 := by
          rw [← hbasis_deg a ha]
          exact (hbasis_monic a).coeff_natDegree
        rw [hmc, mul_one]
  rw [hcoeff, Finset.sum_insert hM]
  have hMden : basisDen M = (finsetProdPoly T).eval (M : ℚ) := by
    simp only [basisDen, S, Finset.erase_insert hM, eval_finsetProdPoly]
  rw [hMden, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrne : M ≠ r := fun h => hM (h ▸ hr)
  have herase : S.erase r = insert M (T.erase r) := by
    ext x
    simp only [S, Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hxr, rfl | hxT⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxr, hxT⟩
    · rintro (rfl | ⟨hxr, hxT⟩)
      · exact ⟨hrne, Or.inl rfl⟩
      · exact ⟨hxr, Or.inr hxT⟩
  have hMnot : M ∉ T.erase r := fun h => hM (Finset.mem_of_mem_erase h)
  have hrden : basisDen r = -(((M : ℚ) - (r : ℚ)) * polyDeriv T r) := by
    simp only [basisDen, herase, Finset.prod_insert hMnot, polyDeriv]
    ring
  rw [hrden, div_neg]

/-! ### Connecting `V2Bounds.endpoint` with `HasSum` -/

private theorem H_eval_eq_evalH (roots : List ℕ) (hp : (prodPoly roots).eval 0 ≠ 0)
    {k : ℕ} (hk : 0 < k) :
    (Dual.H (prodPoly roots) hp).eval (k : ℚ) = V2Bounds.evalH roots k := by
  have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have h := Dual.H_eval hp (k : ℚ)
  rw [eval_prodPoly, eval_prodPoly] at h
  rw [V2Bounds.evalH, eq_div_iff hk', mul_comm]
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
      rw [natDegree_C, add_zero, natDegree_prodPoly]
    rw [hpoly] at hdeg
    omega

private theorem diffStep_length (xs : List ℚ) : (V2Bounds.diffStep xs).length = xs.length - 1 := by
  simp [V2Bounds.diffStep]

private theorem diffStep_getElem (xs : List ℚ) (j : ℕ) (hj : j < xs.length - 1) :
    (V2Bounds.diffStep xs)[j]'(by rw [diffStep_length]; exact hj) =
      xs[j + 1]'(by omega) - xs[j]'(by omega) := by
  simp only [V2Bounds.diffStep, List.getElem_zipWith, List.getElem_tail]

private theorem fwdDiffsAux_length (n : ℕ) (xs : List ℚ) :
    (V2Bounds.fwdDiffsAux n xs).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => simp [V2Bounds.fwdDiffsAux, ih]

private theorem fwdDiffsAux_getElem (f : ℚ → ℚ) (x : ℚ) (n : ℕ) (xs : List ℚ)
    (hxs : n ≤ xs.length) (hval : ∀ j (hj : j < xs.length), xs[j] = f (x + (j : ℚ)))
    (i : ℕ) (hi : i < n) :
    (V2Bounds.fwdDiffsAux n xs)[i]'(by rw [fwdDiffsAux_length]; exact hi) =
      (fwdDiff (1 : ℚ))^[i] f x := by
  induction n generalizing f x xs i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [V2Bounds.fwdDiffsAux, List.getElem_cons_zero, Function.iterate_zero, id_eq]
      have h0 : 0 < xs.length := by omega
      cases xs with
      | nil => simp at h0
      | cons a as => simpa using hval 0 h0
    | succ i =>
      simp only [V2Bounds.fwdDiffsAux, List.getElem_cons_succ]
      have hlen : n ≤ (V2Bounds.diffStep xs).length := by rw [diffStep_length]; omega
      have hstep : ∀ j (hj : j < (V2Bounds.diffStep xs).length),
          (V2Bounds.diffStep xs)[j] = fwdDiff (1 : ℚ) f (x + (j : ℚ)) := by
        intro j hj
        have hj' : j < xs.length - 1 := by rwa [diffStep_length] at hj
        rw [diffStep_getElem xs j hj', hval (j + 1) (by omega), hval j (by omega)]
        simp only [fwdDiff, Nat.cast_add, Nat.cast_one]
        ring_nf
      rw [ih (fwdDiff (1 : ℚ) f) x (V2Bounds.diffStep xs) hlen hstep i (by omega)]
      rw [Function.iterate_succ_apply]

private theorem newtonCoeffs_length (roots : List ℕ) :
    (V2Bounds.newtonCoeffs roots).length = roots.length := by
  simp [V2Bounds.newtonCoeffs, fwdDiffsAux_length]

private theorem newtonCoeffs_getElem (roots : List ℕ) (hp : (prodPoly roots).eval 0 ≠ 0)
    (i : ℕ) (hi : i < roots.length) :
    (V2Bounds.newtonCoeffs roots)[i]'(by rw [newtonCoeffs_length]; exact hi) =
      newtonCoeff (Dual.H (prodPoly roots) hp) i := by
  unfold V2Bounds.newtonCoeffs newtonCoeff
  simp only [List.getElem_map, List.getElem_zipIdx, zero_add]
  congr 1
  set vals := (List.range roots.length).map fun j => V2Bounds.evalH roots (j + 1)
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
    ((V2Bounds.newtonCoeffs roots).zipWith (fun (c : ℚ) (a : ℕ) => c * (a : ℚ)) A).sum =
      ∑ i ∈ range roots.length, newtonCoeff (Dual.H (prodPoly roots) hp) i * (A.getD i 0 : ℚ) := by
  rw [sum_zipWith_eq_finset_sum _ _ (by rw [newtonCoeffs_length]; exact hle)]
  rw [newtonCoeffs_length]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i < roots.length := mem_range.mp hi
  have hget : (V2Bounds.newtonCoeffs roots).getD i 0 =
      (V2Bounds.newtonCoeffs roots)[i]'(by rw [newtonCoeffs_length]; exact hi') := by
    simp [List.getD_eq_getElem?_getD, hi', newtonCoeffs_length]
  rw [hget, newtonCoeffs_getElem roots hp i hi']

private noncomputable def floorMass (floors : List (ℕ × ℚ)) (j : ℕ) : ℝ :=
  (floors.map fun x => if x.1 - 1 = j then (x.2 : ℝ) else 0).sum

private theorem floorMass_nonneg (floors : List (ℕ × ℚ))
    (hfnn : ∀ x ∈ floors, (0 : ℚ) ≤ x.2) (j : ℕ) : 0 ≤ floorMass floors j := by
  induction floors with
  | nil => simp [floorMass]
  | cons x xs ih =>
    change 0 ≤ (if x.1 - 1 = j then (x.2 : ℝ) else 0) + floorMass xs j
    have hx : (0 : ℝ) ≤ (x.2 : ℝ) := by exact_mod_cast hfnn x (List.mem_cons_self ..)
    have hxs := ih fun y hy => hfnn y (List.mem_cons_of_mem _ hy)
    split_ifs <;> linarith

private theorem floorMass_eq_zero_of_not_mem (floors : List (ℕ × ℚ)) (j : ℕ)
    (h : ∀ x ∈ floors, x.1 - 1 ≠ j) : floorMass floors j = 0 := by
  induction floors with
  | nil => rfl
  | cons x xs ih =>
    change (if x.1 - 1 = j then (x.2 : ℝ) else 0) + floorMass xs j = 0
    have hx : x.1 - 1 ≠ j := h x (List.mem_cons_self ..)
    simp [hx, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

private theorem floorMass_eq_of_mem (floors : List (ℕ × ℚ))
    (hfn : (floors.map Prod.fst).Nodup) (hfpos : ∀ x ∈ floors, 0 < x.1)
    {x : ℕ × ℚ} (hx : x ∈ floors) :
    floorMass floors (x.1 - 1) = (x.2 : ℝ) := by
  induction floors with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.map_cons, List.nodup_cons] at hfn
    change (if y.1 - 1 = x.1 - 1 then (y.2 : ℝ) else 0) + floorMass ys (x.1 - 1) = (x.2 : ℝ)
    rcases List.mem_cons.mp hx with rfl | hxs
    · simp only [↓reduceIte]
      have hzero : floorMass ys (x.1 - 1) = 0 := by
        apply floorMass_eq_zero_of_not_mem
        intro z hz
        have hzpos : 0 < z.1 := hfpos z (List.mem_cons_of_mem _ hz)
        have hxpos : 0 < x.1 := hfpos x (List.mem_cons_self ..)
        have hne : z.1 ≠ x.1 := fun heq => hfn.1 (List.mem_map.mpr ⟨z, hz, heq⟩)
        omega
      rw [hzero, add_zero]
    · have hypos : 0 < y.1 := hfpos y (List.mem_cons_self ..)
      have hxpos : 0 < x.1 := hfpos x (List.mem_cons_of_mem _ hxs)
      have hne : y.1 ≠ x.1 := fun heq => hfn.1 (List.mem_map.mpr ⟨x, hxs, heq.symm⟩)
      have hsub : y.1 - 1 ≠ x.1 - 1 := by omega
      simp only [hsub, ↓reduceIte, zero_add]
      exact ih hfn.2 (fun z hz => hfpos z (List.mem_cons_of_mem _ hz)) hxs

private theorem floorMass_le_of_hasFloors (floors : List (ℕ × ℚ)) {w : Law.Mass}
    (hfn : (floors.map Prod.fst).Nodup) (hfpos : ∀ x ∈ floors, 0 < x.1)
    (hw : ∀ j, 0 ≤ w j) (hF : V2Bounds.HasFloors w floors) (j : ℕ) :
    floorMass floors j ≤ w j := by
  induction floors with
  | nil => simp [floorMass, hw j]
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hfn
    change (if x.1 - 1 = j then (x.2 : ℝ) else 0) + floorMass xs j ≤ w j
    by_cases hj : x.1 - 1 = j
    · subst hj
      have hrest : floorMass xs (x.1 - 1) = 0 := by
        apply floorMass_eq_zero_of_not_mem
        intro z hz
        have hzpos : 0 < z.1 := hfpos z (List.mem_cons_of_mem _ hz)
        have hxpos : 0 < x.1 := hfpos x (List.mem_cons_self ..)
        have hne : z.1 ≠ x.1 := fun heq => hfn.1 (List.mem_map.mpr ⟨z, hz, heq⟩)
        omega
      simp only [↓reduceIte, hrest, add_zero]
      exact hF x (List.mem_cons_self ..)
    · simp only [hj, ↓reduceIte, zero_add]
      exact ih hfn.2 (fun y hy => hfpos y (List.mem_cons_of_mem _ hy))
        (fun y hy => hF y (List.mem_cons_of_mem _ hy))

private theorem hasSum_floorMass_mul (floors : List (ℕ × ℚ)) (g : ℕ → ℝ) :
    HasSum (fun j => floorMass floors j * g j)
      ((floors.map fun x => (x.2 : ℝ) * g (x.1 - 1)).sum) := by
  induction floors with
  | nil =>
    simp only [floorMass, List.map_nil, List.sum_nil, zero_mul]
    exact hasSum_zero
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 : HasSum (fun j => (if x.1 - 1 = j then (x.2 : ℝ) else 0) * g j)
        ((x.2 : ℝ) * g (x.1 - 1)) := by
      refine (hasSum_ite_eq (x.1 - 1) ((x.2 : ℝ) * g (x.1 - 1))).congr_fun fun j => ?_
      by_cases hj : x.1 - 1 = j
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    refine (h1.add ih).congr_fun fun j => ?_
    change ((if x.1 - 1 = j then (x.2 : ℝ) else 0) + floorMass xs j) * g j = _
    ring

private theorem hasSum_finset_indicator (S : Finset ℕ) (hS : ∀ r ∈ S, 0 < r)
    (c : ℕ → ℝ) (g : ℕ → ℝ) :
    HasSum (fun j => (if j + 1 ∈ S then c (j + 1) else 0) * g j)
      (∑ r ∈ S, c r * g (r - 1)) := by
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, zero_mul, Finset.sum_empty]
    exact hasSum_zero
  | @insert a s has ih =>
    have ha : 0 < a := hS a (Finset.mem_insert_self a s)
    have hs : ∀ r ∈ s, 0 < r := fun r hr => hS r (Finset.mem_insert_of_mem hr)
    rw [Finset.sum_insert has]
    have h1 : HasSum (fun j => if j + 1 = a then c a * g j else 0) (c a * g (a - 1)) := by
      refine (hasSum_ite_eq (a - 1) (c a * g (a - 1))).congr_fun fun j => ?_
      by_cases hj : j = a - 1
      · subst hj
        have : a - 1 + 1 = a := Nat.sub_add_cancel ha
        simp [this]
      · have : j + 1 ≠ a := by omega
        simp [hj, this]
    refine (h1.add (ih hs)).congr_fun fun j => ?_
    by_cases hja : j + 1 = a
    · simp [hja, has]
    · simp [hja]

private noncomputable def evalHR (H : Polynomial ℚ) (j : ℕ) : ℝ :=
  ((H.eval ((j : ℚ) + 1) : ℚ) : ℝ)

private theorem hasSum_H_eval {w : Law.Mass} {A : List ℕ}
    (hM : V2Bounds.HasMoments w A) (roots : List ℕ) (hp : (prodPoly roots).eval 0 ≠ 0)
    (hne : 0 < roots.length) (hle : roots.length ≤ A.length) :
    HasSum (fun j : ℕ => w j * evalHR (Dual.H (prodPoly roots) hp) j)
      ((((V2Bounds.newtonCoeffs roots).zipWith (fun (c : ℚ) (a : ℕ) => c * (a : ℚ)) A).sum : ℚ) : ℝ) := by
  set H := Dual.H (prodPoly roots) hp
  set d := roots.length - 1
  have hd : H.natDegree ≤ d := natDegree_H_le roots hp
  have hd1 : d + 1 = roots.length := Nat.sub_add_cancel hne
  have hM' : Law.Moments w (fun i => (A.getD i 0 : ℝ)) (d + 1) := by
    unfold V2Bounds.HasMoments at hM
    exact fun i hi => hM i (lt_of_lt_of_le hi (by omega))
  have hlin := hM'.linear (fun i => (newtonCoeff H i : ℝ))
  have hsum_eq :
      (∑ i ∈ range (d + 1), (newtonCoeff H i : ℝ) * (A.getD i 0 : ℝ)) =
        ((((V2Bounds.newtonCoeffs roots).zipWith (fun (c : ℚ) (a : ℕ) => c * (a : ℚ)) A).sum : ℚ) : ℝ) := by
    rw [main_eq_sum roots hp A hle, hd1]
    push_cast
    rfl
  rw [hsum_eq] at hlin
  refine hlin.congr_fun fun j => ?_
  congr 1
  have hev := newton_eval H j d hd
  unfold evalHR
  rw [hev]
  push_cast
  rfl

/-- Master identity: for any law with matching first `t` moments,
    `rho w - endpoint = ∑_j (w j - floorMass j) * (1/(j+1) - H(j+1))`. -/
private theorem hasSum_rho_sub_endpoint {w : Law.Mass} {A : List ℕ} {floors : List (ℕ × ℚ)}
    (hw : Law.Probability w) (hM : V2Bounds.HasMoments w A)
    (roots : List ℕ) (hp : (prodPoly roots).eval 0 ≠ 0)
    (hne : 0 < roots.length) (hle : roots.length ≤ A.length)
    (hfpos : ∀ x ∈ floors, 0 < x.1) :
    HasSum (fun j => (w j - floorMass floors j) *
        (1 / ((j : ℝ) + 1) - evalHR (Dual.H (prodPoly roots) hp) j))
      (Law.rho w - (V2Bounds.endpoint A floors roots : ℝ)) := by
  set H := Dual.H (prodPoly roots) hp
  set g : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) - evalHR H j
  have hmain := hasSum_H_eval hM roots hp hne hle
  have hwg : HasSum (fun j => w j * g j)
      (Law.rho w -
        ((((V2Bounds.newtonCoeffs roots).zipWith (fun (c : ℚ) (a : ℕ) => c * (a : ℚ)) A).sum : ℚ) : ℝ)) := by
    refine (hw.hasSum_rho.sub hmain).congr_fun fun j => ?_
    simp only [g]
    ring
  have hfg : HasSum (fun j => floorMass floors j * g j)
      (((floors.map fun x => x.2 * (1 / (x.1 : ℚ) - V2Bounds.evalH roots x.1)).sum : ℚ) : ℝ) := by
    have h1 := hasSum_floorMass_mul floors g
    have heq : (floors.map fun x => (x.2 : ℝ) * g (x.1 - 1)).sum =
        (((floors.map fun x => x.2 * (1 / (x.1 : ℚ) - V2Bounds.evalH roots x.1)).sum : ℚ) : ℝ) := by
      rw [Rat.cast_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun x hx => ?_
      have hxpos : 0 < x.1 := hfpos x hx
      have hsubQ : ((x.1 - 1 : ℕ) : ℚ) + 1 = (x.1 : ℚ) := by exact_mod_cast Nat.sub_add_cancel hxpos
      have hsubR : ((x.1 - 1 : ℕ) : ℝ) + 1 = (x.1 : ℝ) := by exact_mod_cast Nat.sub_add_cancel hxpos
      simp only [Function.comp_apply, g, evalHR, Rat.cast_mul, Rat.cast_sub, Rat.cast_div,
        Rat.cast_one, Rat.cast_natCast]
      rw [hsubR, hsubQ, H_eval_eq_evalH roots hp hxpos]
    rwa [heq] at h1
  have hsub := hwg.sub hfg
  have hrhs :
      (Law.rho w -
        ((((V2Bounds.newtonCoeffs roots).zipWith (fun (c : ℚ) (a : ℕ) => c * (a : ℚ)) A).sum : ℚ) : ℝ)) -
        (((floors.map fun x => x.2 * (1 / (x.1 : ℚ) - V2Bounds.evalH roots x.1)).sum : ℚ) : ℝ) =
      Law.rho w - (V2Bounds.endpoint A floors roots : ℝ) := by
    simp only [V2Bounds.endpoint, Rat.cast_add]
    ring
  rw [hrhs] at hsub
  refine hsub.congr_fun fun j => ?_
  ring

private theorem gap_formula (roots : List ℕ) (hp : (prodPoly roots).eval 0 ≠ 0) (j : ℕ) :
    1 / ((j : ℝ) + 1) - evalHR (Dual.H (prodPoly roots) hp) j =
      (((prodPoly roots).eval ((j : ℚ) + 1) / (((j : ℚ) + 1) * (prodPoly roots).eval 0) : ℚ) : ℝ) := by
  have hj : ((j : ℚ) + 1) ≠ 0 := by positivity
  have hH : (Dual.H (prodPoly roots) hp).eval ((j : ℚ) + 1) =
      (1 - (prodPoly roots).eval ((j : ℚ) + 1) / (prodPoly roots).eval 0) / ((j : ℚ) + 1) := by
    have h := Dual.H_eval hp ((j : ℚ) + 1)
    exact (eq_div_iff hj).mpr (by rw [mul_comm]; exact h)
  have hq : 1 / ((j : ℚ) + 1) - (Dual.H (prodPoly roots) hp).eval ((j : ℚ) + 1) =
      (prodPoly roots).eval ((j : ℚ) + 1) / (((j : ℚ) + 1) * (prodPoly roots).eval 0) := by
    rw [hH]
    field_simp
    ring
  have hqR := congrArg (Rat.cast (K := ℝ)) hq
  simpa [evalHR] using hqR

/-! ### Linking `checkWitness` / `checkDeficitPos` to rational moment equations -/

private theorem scaledFloorMoment_cast (floors : List (ℕ × ℚ)) (den i : ℕ)
    (hfs : checkFloorsScaled floors den = true) :
    ((scaledFloorMoment floors den i : ℕ) : ℚ) =
      (den : ℚ) * (floors.map fun x => x.2 * ((x.1 - 1).descFactorial i : ℚ)).sum := by
  simp only [checkFloorsScaled, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hfs
  rcases hfs with ⟨_, hall⟩
  induction floors with
  | nil => simp [scaledFloorMoment]
  | cons x xs ih =>
    simp only [scaledFloorMoment, List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    congr 1
    · have hx := hall x (List.mem_cons_self ..)
      have hnum : (x.2.num.toNat : ℤ) = x.2.num := Int.toNat_of_nonneg hx.1
      have hnumQ : (x.2.num.toNat : ℚ) = (x.2.num : ℚ) := by exact_mod_cast hnum
      have hden_mul : (x.2.den : ℚ) * ((den / x.2.den : ℕ) : ℚ) = (den : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hx.2
      have hden_ne : (x.2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.2.den_nz
      have hx2 : x.2 = (x.2.num : ℚ) / (x.2.den : ℚ) := (Rat.num_div_den x.2).symm
      have hrat : (x.2.num.toNat : ℚ) * ((den / x.2.den : ℕ) : ℚ) = x.2 * (den : ℚ) := by
        calc
          (x.2.num.toNat : ℚ) * ((den / x.2.den : ℕ) : ℚ)
            = (x.2.num : ℚ) * ((den / x.2.den : ℕ) : ℚ) := by rw [hnumQ]
          _ = ((x.2.num : ℚ) / (x.2.den : ℚ)) * ((x.2.den : ℚ) * ((den / x.2.den : ℕ) : ℚ)) := by
            field_simp [hden_ne]
          _ = x.2 * (den : ℚ) := by rw [← hx2, hden_mul]
      push_cast
      rw [hrat]
      ring
    · exact ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))

private theorem residualWeight_eq_getElem (roots nums : List ℕ) (den : ℕ)
    (hnd : roots.Nodup) (hlen : roots.length = nums.length)
    (idx : ℕ) (hidx : idx < roots.length) :
    residualWeight roots nums den (roots[idx]'hidx) =
      (nums[idx]'(by omega) : ℚ) / (den : ℚ) := by
  induction roots generalizing nums idx with
  | nil => simp at hidx
  | cons r rs ih =>
    cases nums with
    | nil => simp at hlen
    | cons n ns =>
      rw [List.nodup_cons] at hnd
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero, residualWeight, List.zip_cons_cons, List.map_cons,
          List.sum_cons, ↓reduceIte]
        have hzero : ((rs.zip ns).map fun p => if p.1 = r then (p.2 : ℚ) / (den : ℚ) else 0).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
          have hp1 : p.1 ∈ rs := (List.of_mem_zip hp).1
          have hne : p.1 ≠ r := fun heq => hnd.1 (heq ▸ hp1)
          simp [hne]
        rw [hzero, add_zero]
      | succ idx =>
        simp only [List.getElem_cons_succ, residualWeight, List.zip_cons_cons, List.map_cons,
          List.sum_cons]
        have hmem : rs[idx]'(by simpa using hidx) ∈ rs := List.getElem_mem _
        have hne : r ≠ rs[idx]'(by simpa using hidx) := fun heq => hnd.1 (heq ▸ hmem)
        simp only [hne, ↓reduceIte, zero_add]
        exact ih ns hnd.2 hlen idx (by simpa using hidx)

private theorem sum_residualWeight_eq (roots nums : List ℕ) (den : ℕ)
    (hnd : roots.Nodup) (hlen : roots.length = nums.length) (f : ℕ → ℚ) :
    ∑ r ∈ roots.toFinset, residualWeight roots nums den r * f r =
      ((roots.zipWith (fun (r : ℕ) (n : ℕ) => (n : ℚ) * f r) nums).sum) / (den : ℚ) := by
  have h1 : ∑ r ∈ roots.toFinset, residualWeight roots nums den r * f r =
      (roots.map fun r => residualWeight roots nums den r * f r).sum := by
    rw [List.sum_toFinset _ hnd]
  rw [h1]
  have h2 : (roots.map fun r => residualWeight roots nums den r * f r) =
      roots.zipWith (fun (r : ℕ) (n : ℕ) => ((n : ℚ) / (den : ℚ)) * f r) nums := by
    refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
    · simp [hlen]
    · simp only [List.getElem_map, List.getElem_zipWith]
      rw [residualWeight_eq_getElem roots nums den hnd hlen i (by simpa using hi1)]
  rw [h2]
  clear h1 h2
  induction roots generalizing nums with
  | nil => simp
  | cons r rs ih =>
    cases nums with
    | nil => simp at hlen
    | cons n ns =>
      rw [List.nodup_cons] at hnd
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons, List.sum_cons]
      rw [ih ns hnd.2 hlen]
      ring

private theorem sum_residualWeight_desc (roots nums : List ℕ) (den : ℕ)
    (hnd : roots.Nodup) (hlen : roots.length = nums.length) (i : ℕ) :
    ∑ r ∈ roots.toFinset, residualWeight roots nums den r * ((r - 1).descFactorial i : ℚ) =
      (scaledResidualMoment roots nums i : ℚ) / (den : ℚ) := by
  rw [sum_residualWeight_eq roots nums den hnd hlen (fun r => ((r - 1).descFactorial i : ℚ))]
  congr 1
  unfold scaledResidualMoment
  clear hnd
  induction roots generalizing nums with
  | nil => simp
  | cons r rs ih =>
    cases nums with
    | nil => simp at hlen
    | cons n ns =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
      rw [ih ns hlen]

private theorem witness_pos_of_check {roots nums : List ℕ} {den : ℕ}
    {floors : List (ℕ × ℚ)} {A : List ℕ}
    (hnd : roots.Nodup) (hchk : checkWitness roots nums den floors A = true) :
    ∀ r ∈ roots.toFinset, (0 : ℚ) < residualWeight roots nums den r := by
  simp only [checkWitness, checkFloorsScaled, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hlen, ⟨hden, _⟩⟩, hpos⟩, _⟩
  intro r hr
  have hr' : r ∈ roots := List.mem_toFinset.mp hr
  rcases List.getElem_of_mem hr' with ⟨idx, hidx, rfl⟩
  rw [residualWeight_eq_getElem roots nums den hnd hlen idx hidx]
  have hn : 0 < nums[idx]'(by omega) := hpos _ (List.getElem_mem _)
  exact div_pos (by exact_mod_cast hn) (by exact_mod_cast hden)

private theorem witness_moments_of_check {roots nums : List ℕ} {den : ℕ}
    {floors : List (ℕ × ℚ)} {A : List ℕ}
    (hnd : roots.Nodup) (hchk : checkWitness roots nums den floors A = true) :
    ∀ i < roots.length,
      (∑ r ∈ roots.toFinset, residualWeight roots nums den r * ((r - 1).descFactorial i : ℚ)) +
        (floors.map fun x => x.2 * ((x.1 - 1).descFactorial i : ℚ)).sum =
      (A.getD i 0 : ℚ) := by
  have hchk' := hchk
  simp only [checkWitness, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  rcases hchk with ⟨⟨⟨hlen, hfs⟩, _⟩, hmom⟩
  have hden : 0 < den := by
    simp only [checkFloorsScaled, Bool.and_eq_true, decide_eq_true_eq] at hfs
    exact hfs.1
  have hdenQ : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
  intro i hi
  have heq : scaledResidualMoment roots nums i + scaledFloorMoment floors den i =
      A.getD i 0 * den := hmom i (List.mem_range.mpr hi)
  have heqQ : (scaledResidualMoment roots nums i : ℚ) + (scaledFloorMoment floors den i : ℚ) =
      (A.getD i 0 : ℚ) * (den : ℚ) := by exact_mod_cast heq
  rw [scaledFloorMoment_cast floors den i hfs] at heqQ
  rw [sum_residualWeight_desc roots nums den hnd hlen i]
  field_simp [hdenQ]
  linarith

private theorem witness_deficit_pos_of_check {roots nums : List ℕ} {den : ℕ}
    {floors : List (ℕ × ℚ)} {A : List ℕ}
    (hnd : roots.Nodup) (hchk : checkWitness roots nums den floors A = true)
    (hdef : checkDeficitPos roots nums den floors A = true) :
    0 < (A.getD roots.length 0 : ℚ) -
      ((∑ r ∈ roots.toFinset, residualWeight roots nums den r *
          ((r - 1).descFactorial roots.length : ℚ)) +
        (floors.map fun x => x.2 * ((x.1 - 1).descFactorial roots.length : ℚ)).sum) := by
  simp only [checkWitness, Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨hlen, hfs⟩, _⟩, _⟩
  have hden : 0 < den := by
    simp only [checkFloorsScaled, Bool.and_eq_true, decide_eq_true_eq] at hfs
    exact hfs.1
  have hdenQ : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  simp only [checkDeficitPos, decide_eq_true_eq] at hdef
  have hltQ : (scaledResidualMoment roots nums roots.length : ℚ) +
      (scaledFloorMoment floors den roots.length : ℚ) <
      (A.getD roots.length 0 : ℚ) * (den : ℚ) := by exact_mod_cast hdef
  rw [scaledFloorMoment_cast floors den roots.length hfs] at hltQ
  rw [sum_residualWeight_desc roots nums den hnd hlen roots.length]
  rw [sub_pos]
  have hlt' : (scaledResidualMoment roots nums roots.length : ℚ) / (den : ℚ) +
      (floors.map fun x => x.2 * ((x.1 - 1).descFactorial roots.length : ℚ)).sum <
      (A.getD roots.length 0 : ℚ) := by
    have := (div_lt_iff₀ hdenQ).mpr hltQ
    rw [add_div, mul_div_cancel_left₀ _ hdenQ.ne'] at this
    exact this
  exact hlt'

/-! ### General Attainment Theorem (`t = N`) -/

/-- When `t = N` and the witness residual weights on `roots` are positive and satisfy moments `0..N-1`,
    adding back the floors yields a feasible law attaining `V2Bounds.endpoint A floors roots`. -/
theorem attained_of_witness {A : List ℕ} {floors : List (ℕ × ℚ)} {roots nums : List ℕ} {den : ℕ}
    (hA0 : A.getD 0 0 = 1)
    (hlenN : roots.length = A.length)
    (hne : 0 < roots.length)
    (hnd : roots.Nodup)
    (hrpos : ∀ r ∈ roots, 0 < r)
    (hfn : (floors.map Prod.fst).Nodup)
    (hfpos : ∀ x ∈ floors, 0 < x.1)
    (hfnn : ∀ x ∈ floors, (0 : ℚ) ≤ x.2)
    (hchk : checkWitness roots nums den floors A = true) :
    ∃ w : Law.Mass, Feasible A floors w ∧
      Law.rho w = (V2Bounds.endpoint A floors roots : ℝ) := by
  set T : Finset ℕ := roots.toFinset
  have hTpos : ∀ r ∈ T, 0 < r := fun r hr => hrpos r (List.mem_toFinset.mp hr)
  have hpos := witness_pos_of_check hnd hchk
  have hmom := witness_moments_of_check hnd hchk
  let w : Law.Mass := fun j =>
    floorMass floors j + if j + 1 ∈ T then (residualWeight roots nums den (j + 1) : ℝ) else 0
  have hwnn : ∀ j, 0 ≤ w j := by
    intro j
    apply add_nonneg (floorMass_nonneg floors hfnn j)
    split_ifs with h
    · exact_mod_cast (hpos (j + 1) h).le
    · exact le_rfl
  have hwM : V2Bounds.HasMoments w A := by
    intro i hi
    have hi' : i < roots.length := by omega
    have hfl := hasSum_floorMass_mul floors (fun j => (j.descFactorial i : ℝ))
    have hres := hasSum_finset_indicator T hTpos
      (fun r => (residualWeight roots nums den r : ℝ)) (fun j => (j.descFactorial i : ℝ))
    have hsum := hfl.add hres
    have hval : (floors.map fun x => (x.2 : ℝ) * ((x.1 - 1).descFactorial i : ℝ)).sum +
        ∑ r ∈ T, (residualWeight roots nums den r : ℝ) * ((r - 1).descFactorial i : ℝ) =
        (A.getD i 0 : ℝ) := by
      have hmR := congrArg (Rat.cast (K := ℝ)) (hmom i hi')
      rw [add_comm]
      simpa [Rat.cast_list_sum, List.map_map, Function.comp_def, Rat.cast_mul, Rat.cast_natCast] using hmR
    rw [hval] at hsum
    refine hsum.congr_fun fun j => ?_
    simp only [w]
    ring
  have hwProb : Law.Probability w := by
    refine ⟨hwnn, ?_⟩
    have h0 := hwM 0 (by omega)
    dsimp only at h0
    rw [hA0] at h0
    simpa using h0
  have hwF : V2Bounds.HasFloors w floors := by
    intro x hx
    simp only [w]
    rw [floorMass_eq_of_mem floors hfn hfpos hx]
    have hnn : (0 : ℝ) ≤ if x.1 - 1 + 1 ∈ T then
        (residualWeight roots nums den (x.1 - 1 + 1) : ℝ) else 0 := by
      split_ifs with h
      · exact_mod_cast (hpos _ h).le
      · exact le_rfl
    linarith
  have hp0 : (prodPoly roots).eval 0 ≠ 0 := by
    rw [prodPoly_eq_finsetProdPoly roots hnd, eval_finsetProdPoly]
    rw [Finset.prod_ne_zero_iff]
    intro r hr
    have : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hTpos r hr
    linarith
  have hmaster := hasSum_rho_sub_endpoint hwProb hwM roots hp0 hne (by omega) hfpos
  have hzero : HasSum (fun j => (w j - floorMass floors j) *
      (1 / ((j : ℝ) + 1) - evalHR (Dual.H (prodPoly roots) hp0) j)) 0 := by
    refine hasSum_zero.congr_fun fun j => ?_
    symm
    have hdiff : w j - floorMass floors j =
        if j + 1 ∈ T then (residualWeight roots nums den (j + 1) : ℝ) else 0 := by
      simp [w]
    rw [hdiff]
    split_ifs with h
    · rw [gap_formula roots hp0 j]
      have hP0 : (prodPoly roots).eval ((j : ℚ) + 1) = 0 := by
        rw [prodPoly_eq_finsetProdPoly roots hnd]
        have : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by push_cast; rfl
        rw [← this, eval_finsetProdPoly_eq_zero_iff]
        exact h
      simp [hP0]
    · simp
  have hrho : Law.rho w = (V2Bounds.endpoint A floors roots : ℝ) :=
    sub_eq_zero.mp (hmaster.unique hzero)
  exact ⟨w, ⟨hwProb, hwM, hwF⟩, hrho⟩

/-! ### General Non-Attainment Theorem (`t = N - 1`, `D > 0`) -/

/-- When `t = N - 1`, `D > 0`, and `(1/k - H(k))` has constant sign on positive integers,
    no feasible law can attain `V2Bounds.endpoint A floors roots`. -/
theorem not_attained_of_deficit {A : List ℕ} {floors : List (ℕ × ℚ)} {roots nums : List ℕ} {den : ℕ}
    (hlen : roots.length + 1 = A.length)
    (hne : 0 < roots.length)
    (hnd : roots.Nodup)
    (hrpos : ∀ r ∈ roots, 0 < r)
    (hfn : (floors.map Prod.fst).Nodup)
    (hfpos : ∀ x ∈ floors, 0 < x.1)
    (hsign : (∀ k : ℕ, 0 < k → 0 ≤ 1 / (k : ℚ) - V2Bounds.evalH roots k) ∨
      (∀ k : ℕ, 0 < k → 1 / (k : ℚ) - V2Bounds.evalH roots k ≤ 0))
    (hchk : checkWitness roots nums den floors A = true)
    (hdef : checkDeficitPos roots nums den floors A = true)
    {w : Law.Mass} (hFeas : Feasible A floors w) :
    Law.rho w ≠ (V2Bounds.endpoint A floors roots : ℝ) := by
  intro heq
  rcases hFeas with ⟨hwProb, hwM, hwF⟩
  set T : Finset ℕ := roots.toFinset
  have hTpos : ∀ r ∈ T, 0 < r := fun r hr => hrpos r (List.mem_toFinset.mp hr)
  have hp0 : (prodPoly roots).eval 0 ≠ 0 := by
    rw [prodPoly_eq_finsetProdPoly roots hnd, eval_finsetProdPoly, Finset.prod_ne_zero_iff]
    intro r hr
    have : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hTpos r hr
    linarith
  have hmaster := hasSum_rho_sub_endpoint hwProb hwM roots hp0 hne (by omega) hfpos
  rw [heq, sub_self] at hmaster
  set g : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1) - evalHR (Dual.H (prodPoly roots) hp0) j
  have hg_eq : ∀ j : ℕ, g j = ((1 / ((j + 1 : ℕ) : ℚ) - V2Bounds.evalH roots (j + 1) : ℚ) : ℝ) := by
    intro j
    have hH := H_eval_eq_evalH roots hp0 (Nat.succ_pos j)
    have hjs : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by push_cast; rfl
    simp only [g, evalHR, ← hH, Nat.succ_eq_add_one, hjs]
    push_cast
    rfl
  have hterm_zero : ∀ j, (w j - floorMass floors j) * g j = 0 := by
    intro j
    rcases hsign with hpos | hneg
    · have hnn : ∀ k, 0 ≤ (w k - floorMass floors k) * g k := fun k => by
        refine mul_nonneg
          (sub_nonneg.mpr (floorMass_le_of_hasFloors floors hfn hfpos hwProb.nonneg hwF k)) ?_
        rw [hg_eq k]
        exact_mod_cast hpos (k + 1) (Nat.succ_pos k)
      exact le_antisymm (le_hasSum hmaster j fun k _ => hnn k) (hnn j)
    · have hmaster' := hmaster.neg
      rw [neg_zero] at hmaster'
      have hnn : ∀ k, 0 ≤ -((w k - floorMass floors k) * g k) := fun k => by
        have hgk : g k ≤ 0 := by
          rw [hg_eq k]
          exact_mod_cast hneg (k + 1) (Nat.succ_pos k)
        have := mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (floorMass_le_of_hasFloors floors hfn hfpos hwProb.nonneg hwF k)) hgk
        linarith
      have hz : -((w j - floorMass floors j) * g j) = 0 :=
        le_antisymm (le_hasSum hmaster' j fun k _ => hnn k) (hnn j)
      linarith
  have hsupp : ∀ j, j + 1 ∉ T → w j - floorMass floors j = 0 := by
    intro j hj
    have hgj : g j ≠ 0 := by
      simp only [g, gap_formula roots hp0 j]
      have hPne : (prodPoly roots).eval ((j : ℚ) + 1) ≠ 0 := by
        rw [prodPoly_eq_finsetProdPoly roots hnd]
        have : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by push_cast; rfl
        rw [← this, ne_eq, eval_finsetProdPoly_eq_zero_iff]
        exact hj
      have hqne : (prodPoly roots).eval ((j : ℚ) + 1) / (((j : ℚ) + 1) * (prodPoly roots).eval 0) ≠ 0 :=
        div_ne_zero hPne (mul_ne_zero (by positivity) hp0)
      exact_mod_cast hqne
    exact (mul_eq_zero.mp (hterm_zero j)).resolve_right hgj
  -- Express `prodPoly roots = descPoly t + R` where `R.natDegree ≤ t - 1`
  set t := roots.length
  set R : Polynomial ℚ := prodPoly roots - descPoly t
  have hRdeg : R.natDegree ≤ t - 1 :=
    natDegree_sub_le_pred_of_monic (prodPoly_monic roots) (descPoly_monic t)
      (natDegree_prodPoly roots) (natDegree_descPoly t)
  have hP_decomp : ∀ j : ℕ,
      (prodPoly roots).eval ((j : ℚ) + 1) =
        (j.descFactorial t : ℚ) + ∑ i ∈ range t, newtonCoeff R i * (j.descFactorial i : ℚ) := by
    intro j
    have hR := newton_eval R j (t - 1) hRdeg
    have ht1 : t - 1 + 1 = t := Nat.sub_add_cancel hne
    rw [ht1] at hR
    have hev : R.eval ((j : ℚ) + 1) = (prodPoly roots).eval ((j : ℚ) + 1) - (j.descFactorial t : ℚ) := by
      simp [R, eval_descPoly]
    linarith
  -- Compute residual moments of `v j = w j - floorMass floors j` on `T`
  have hv_mom : ∀ i < A.length,
      ∑ r ∈ T, (w (r - 1) - floorMass floors (r - 1)) * ((r - 1).descFactorial i : ℝ) =
        (A.getD i 0 : ℝ) - (floors.map fun x => (x.2 : ℝ) * ((x.1 - 1).descFactorial i : ℝ)).sum := by
    intro i hi
    have hw_i := hwM i hi
    have hfl_i := hasSum_floorMass_mul floors (fun j => (j.descFactorial i : ℝ))
    have hdiff := hw_i.sub hfl_i
    have hfin := hasSum_finset_indicator T hTpos
      (fun r => w (r - 1) - floorMass floors (r - 1)) (fun j => (j.descFactorial i : ℝ))
    have hcongr : HasSum (fun j => (w j - floorMass floors j) * (j.descFactorial i : ℝ))
        (∑ r ∈ T, (w (r - 1) - floorMass floors (r - 1)) * ((r - 1).descFactorial i : ℝ)) := by
      refine hfin.congr_fun fun j => ?_
      by_cases hj : j + 1 ∈ T
      · simp [hj]
      · simp [hj, hsupp j hj]
    have hdiff' : HasSum (fun j => (w j - floorMass floors j) * (j.descFactorial i : ℝ))
        ((A.getD i 0 : ℝ) - (floors.map fun x => (x.2 : ℝ) * ((x.1 - 1).descFactorial i : ℝ)).sum) := by
      refine hdiff.congr_fun fun j => ?_
      ring
    exact hcongr.unique hdiff'
  -- Evaluate `P` against `v` on `T`: gives `0`
  have hPv : ∑ r ∈ T, (w (r - 1) - floorMass floors (r - 1)) * (((prodPoly roots).eval (r : ℚ) : ℚ) : ℝ) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hPr : (prodPoly roots).eval (r : ℚ) = 0 := by
      rw [prodPoly_eq_finsetProdPoly roots hnd, eval_finsetProdPoly_eq_zero_iff]
      exact hr
    simp [hPr]
  -- Evaluate `P` against `u` on `T`: also gives `0`
  have hPu : ∑ r ∈ T, residualWeight roots nums den r * (prodPoly roots).eval (r : ℚ) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hPr : (prodPoly roots).eval (r : ℚ) = 0 := by
      rw [prodPoly_eq_finsetProdPoly roots hnd, eval_finsetProdPoly_eq_zero_iff]
      exact hr
    simp [hPr]
  -- Expand `hPv` using `hP_decomp`
  have hPv_exp :
      ((A.getD t 0 : ℝ) - (floors.map fun x => (x.2 : ℝ) * ((x.1 - 1).descFactorial t : ℝ)).sum) +
        ∑ i ∈ range t, (newtonCoeff R i : ℝ) *
          ((A.getD i 0 : ℝ) - (floors.map fun x => (x.2 : ℝ) * ((x.1 - 1).descFactorial i : ℝ)).sum) = 0 := by
    rw [← hv_mom t (by omega)]
    have hrewrite :
        (∑ r ∈ T, (w (r - 1) - floorMass floors (r - 1)) * ((r - 1).descFactorial t : ℝ)) +
          ∑ i ∈ range t, (newtonCoeff R i : ℝ) *
            ((A.getD i 0 : ℝ) - (floors.map fun x => (x.2 : ℝ) * ((x.1 - 1).descFactorial i : ℝ)).sum) =
        ∑ r ∈ T, (w (r - 1) - floorMass floors (r - 1)) * (((prodPoly roots).eval (r : ℚ) : ℚ) : ℝ) := by
      have h2 : ∑ i ∈ range t, (newtonCoeff R i : ℝ) *
          ((A.getD i 0 : ℝ) - (floors.map fun x => (x.2 : ℝ) * ((x.1 - 1).descFactorial i : ℝ)).sum) =
          ∑ r ∈ T, (w (r - 1) - floorMass floors (r - 1)) *
            ∑ i ∈ range t, (newtonCoeff R i : ℝ) * ((r - 1).descFactorial i : ℝ) := by
        calc
          ∑ i ∈ range t, (newtonCoeff R i : ℝ) *
              ((A.getD i 0 : ℝ) - (floors.map fun x => (x.2 : ℝ) * ((x.1 - 1).descFactorial i : ℝ)).sum)
            = ∑ i ∈ range t, (newtonCoeff R i : ℝ) *
                ∑ r ∈ T, (w (r - 1) - floorMass floors (r - 1)) * ((r - 1).descFactorial i : ℝ) := by
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [hv_mom i (by have := Finset.mem_range.mp hi; omega)]
          _ = ∑ i ∈ range t, ∑ r ∈ T, (newtonCoeff R i : ℝ) *
                ((w (r - 1) - floorMass floors (r - 1)) * ((r - 1).descFactorial i : ℝ)) := by
              refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
          _ = ∑ r ∈ T, ∑ i ∈ range t, (w (r - 1) - floorMass floors (r - 1)) *
                ((newtonCoeff R i : ℝ) * ((r - 1).descFactorial i : ℝ)) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring
          _ = ∑ r ∈ T, (w (r - 1) - floorMass floors (r - 1)) *
                ∑ i ∈ range t, (newtonCoeff R i : ℝ) * ((r - 1).descFactorial i : ℝ) := by
              refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm
      rw [h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [← mul_add]
      congr 1
      have hrp : 0 < r := hTpos r hr
      have hsub : ((r - 1 : ℕ) : ℚ) + 1 = (r : ℚ) := by exact_mod_cast Nat.sub_add_cancel hrp
      have hdec := hP_decomp (r - 1)
      rw [hsub] at hdec
      have hdecR := congrArg (Rat.cast (K := ℝ)) hdec
      simpa using hdecR.symm
    rw [hrewrite, hPv]
  -- Expand `hPu` using `hP_decomp`
  have hmom := witness_moments_of_check hnd hchk
  have hPu_exp :
      (∑ r ∈ T, residualWeight roots nums den r * ((r - 1).descFactorial t : ℚ)) +
        ∑ i ∈ range t, newtonCoeff R i *
          ((A.getD i 0 : ℚ) - (floors.map fun x => x.2 * ((x.1 - 1).descFactorial i : ℚ)).sum) = 0 := by
    have h2 : ∑ i ∈ range t, newtonCoeff R i *
        ((A.getD i 0 : ℚ) - (floors.map fun x => x.2 * ((x.1 - 1).descFactorial i : ℚ)).sum) =
        ∑ r ∈ T, residualWeight roots nums den r *
          ∑ i ∈ range t, newtonCoeff R i * ((r - 1).descFactorial i : ℚ) := by
      calc
        ∑ i ∈ range t, newtonCoeff R i *
            ((A.getD i 0 : ℚ) - (floors.map fun x => x.2 * ((x.1 - 1).descFactorial i : ℚ)).sum)
          = ∑ i ∈ range t, newtonCoeff R i *
              ∑ r ∈ T, residualWeight roots nums den r * ((r - 1).descFactorial i : ℚ) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hm := hmom i (Finset.mem_range.mp hi)
            congr 1; linarith
        _ = ∑ i ∈ range t, ∑ r ∈ T, newtonCoeff R i *
              (residualWeight roots nums den r * ((r - 1).descFactorial i : ℚ)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
        _ = ∑ r ∈ T, ∑ i ∈ range t, residualWeight roots nums den r *
              (newtonCoeff R i * ((r - 1).descFactorial i : ℚ)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ r ∈ T, residualWeight roots nums den r *
              ∑ i ∈ range t, newtonCoeff R i * ((r - 1).descFactorial i : ℚ) := by
            refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm
    rw [h2, ← Finset.sum_add_distrib]
    have : ∑ r ∈ T, (residualWeight roots nums den r * ((r - 1).descFactorial t : ℚ) +
        residualWeight roots nums den r * ∑ i ∈ range t, newtonCoeff R i * ((r - 1).descFactorial i : ℚ)) =
        ∑ r ∈ T, residualWeight roots nums den r * (prodPoly roots).eval (r : ℚ) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [← mul_add]
      congr 1
      have hrp : 0 < r := hTpos r hr
      have hsub : ((r - 1 : ℕ) : ℚ) + 1 = (r : ℚ) := by exact_mod_cast Nat.sub_add_cancel hrp
      have hdec := hP_decomp (r - 1)
      rw [hsub] at hdec
      exact hdec.symm
    rw [this, hPu]
  have hPu_expR :
      ((∑ r ∈ T, residualWeight roots nums den r * ((r - 1).descFactorial t : ℚ) : ℚ) : ℝ) +
        ∑ i ∈ range t, (newtonCoeff R i : ℝ) *
          ((A.getD i 0 : ℝ) - (floors.map fun x => (x.2 : ℝ) * ((x.1 - 1).descFactorial i : ℝ)).sum) = 0 := by
    have hcast := congrArg (Rat.cast (K := ℝ)) hPu_exp
    simpa [Rat.cast_list_sum, List.map_map, Function.comp_def, Rat.cast_mul, Rat.cast_natCast] using hcast
  have hDpos : (0 : ℝ) < ((A.getD t 0 : ℚ) -
      ((∑ r ∈ T, residualWeight roots nums den r * ((r - 1).descFactorial t : ℚ)) +
        (floors.map fun x => x.2 * ((x.1 - 1).descFactorial t : ℚ)).sum) : ℚ) := by
    exact_mod_cast witness_deficit_pos_of_check hnd hchk hdef
  have hDpos' : (0 : ℝ) < (A.getD t 0 : ℝ) -
      (((∑ r ∈ T, residualWeight roots nums den r * ((r - 1).descFactorial t : ℚ) : ℚ) : ℝ) +
        (floors.map fun x => (x.2 : ℝ) * ((x.1 - 1).descFactorial t : ℝ)).sum) := by
    simpa [Rat.cast_list_sum, List.map_map, Function.comp_def, Rat.cast_mul, Rat.cast_natCast] using hDpos
  linarith

/-! ### General Sharpness Theorem (`t = N - 1`, `D > 0`) -/

/-- When `t = N - 1` and `D > 0`, placing weight `D / P(M)` at integer `M > max T` and subtracting
    `D / ((M - r) P'(r))` at each `r ∈ T` yields a feasible law for all sufficiently large `M`,
    with exact signed objective gap `D / (M * P(0))`. -/
theorem sharp_family_of_deficit {A : List ℕ} {floors : List (ℕ × ℚ)}
    {roots nums : List ℕ} {den : ℕ}
    (hA0 : A.getD 0 0 = 1)
    (hlen : roots.length + 1 = A.length)
    (hne : 0 < roots.length)
    (hnd : roots.Nodup)
    (hrpos : ∀ r ∈ roots, 0 < r)
    (hfn : (floors.map Prod.fst).Nodup)
    (hfpos : ∀ x ∈ floors, 0 < x.1)
    (hfnn : ∀ x ∈ floors, (0 : ℚ) ≤ x.2)
    (hchk : checkWitness roots nums den floors A = true)
    (hdef : checkDeficitPos roots nums den floors A = true) :
    let D : ℚ := (A.getD roots.length 0 : ℚ) -
      ((∑ r ∈ roots.toFinset, residualWeight roots nums den r *
          ((r - 1).descFactorial roots.length : ℚ)) +
        (floors.map fun x => x.2 * ((x.1 - 1).descFactorial roots.length : ℚ)).sum)
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ w : Law.Mass, Feasible A floors w ∧
        Law.rho w - (V2Bounds.endpoint A floors roots : ℝ) =
          (D : ℝ) / ((M : ℝ) * (V2Bounds.evalPoly roots 0 : ℝ)) := by
  intro D
  set T : Finset ℕ := roots.toFinset
  have hTcard : T.card = roots.length := List.toFinset_card_of_nodup hnd
  have hTpos : ∀ r ∈ T, 0 < r := fun r hr => hrpos r (List.mem_toFinset.mp hr)
  have hpos := witness_pos_of_check hnd hchk
  have hmom := witness_moments_of_check hnd hchk
  have hDpos : 0 < D := witness_deficit_pos_of_check hnd hchk hdef
  have hP0_ne : (prodPoly roots).eval 0 ≠ 0 := by
    rw [prodPoly_eq_finsetProdPoly roots hnd, eval_finsetProdPoly, Finset.prod_ne_zero_iff]
    intro r hr
    have : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hTpos r hr
    linarith
  -- Choose `M₀` large enough that `M₀ > max T` and `D / ((M - r) * |P'(r)|) ≤ u(r)` for all `r ∈ T`
  have hexM : ∃ M₀ : ℕ, (∀ r ∈ T, r < M₀) ∧
      ∀ M : ℕ, M₀ ≤ M → ∀ r ∈ T,
        0 ≤ residualWeight roots nums den r - D / (((M : ℚ) - (r : ℚ)) * polyDeriv T r) := by
    -- Bound each `r ∈ T` individually
    have hbound : ∀ r ∈ T, ∃ B : ℕ, r < B ∧ ∀ M : ℕ, B ≤ M →
        0 ≤ residualWeight roots nums den r - D / (((M : ℚ) - (r : ℚ)) * polyDeriv T r) := by
      intro r hr
      have hu : 0 < residualWeight roots nums den r := hpos r hr
      have hdne : polyDeriv T r ≠ 0 := polyDeriv_ne_zero T r
      have hdabs : 0 < |polyDeriv T r| := abs_pos.mpr hdne
      obtain ⟨K, hK⟩ := exists_nat_gt (D / (residualWeight roots nums den r * |polyDeriv T r|))
      refine ⟨r + K + 1, by omega, fun M hM => ?_⟩
      have hMr : (0 : ℚ) < (M : ℚ) - (r : ℚ) := by
        have : (r : ℚ) < (M : ℚ) := by exact_mod_cast (show r < M by omega)
        linarith
      have hKlt : (K : ℚ) < (M : ℚ) - (r : ℚ) := by
        have : (r + K : ℕ) < M := by omega
        have : (r : ℚ) + (K : ℚ) < (M : ℚ) := by exact_mod_cast this
        linarith
      have hDK : D / (residualWeight roots nums den r * |polyDeriv T r|) < (M : ℚ) - (r : ℚ) :=
        hK.trans hKlt
      have hmul : D < ((M : ℚ) - (r : ℚ)) * (residualWeight roots nums den r * |polyDeriv T r|) :=
        (div_lt_iff₀ (mul_pos hu hdabs)).mp hDK
      have habs_le : D / (((M : ℚ) - (r : ℚ)) * |polyDeriv T r|) ≤ residualWeight roots nums den r := by
        rw [div_le_iff₀ (mul_pos hMr hdabs)]
        linarith
      have hdiv_le : D / (((M : ℚ) - (r : ℚ)) * polyDeriv T r) ≤
          D / (((M : ℚ) - (r : ℚ)) * |polyDeriv T r|) := by
        rcases lt_or_gt_of_ne hdne with hneg | hposd
        · have h1 : D / (((M : ℚ) - (r : ℚ)) * polyDeriv T r) ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos hDpos.le (mul_nonpos_of_nonneg_of_nonpos hMr.le hneg.le)
          have h2 : 0 ≤ D / (((M : ℚ) - (r : ℚ)) * |polyDeriv T r|) :=
            div_nonneg hDpos.le (mul_pos hMr hdabs).le
          linarith
        · rw [abs_of_pos hposd]
      linarith
    choose B hB using fun r : T => hbound r.1 r.2
    refine ⟨(T.attach.sup B) + 1, fun r hr => ?_, fun M hM r hr => ?_⟩
    · have hle : B ⟨r, hr⟩ ≤ T.attach.sup B := Finset.le_sup (f := B) (Finset.mem_attach T ⟨r, hr⟩)
      exact lt_of_lt_of_le (hB ⟨r, hr⟩).1 (by omega)
    · have hle : B ⟨r, hr⟩ ≤ M := by
        have : B ⟨r, hr⟩ ≤ T.attach.sup B := Finset.le_sup (f := B) (Finset.mem_attach T ⟨r, hr⟩)
        omega
      exact (hB ⟨r, hr⟩).2 M hle
  rcases hexM with ⟨M₀, hM₀_gt, hM₀_nn⟩
  refine ⟨max M₀ 1, fun M hM => ?_⟩
  have hM₀ : M₀ ≤ M := le_trans (le_max_left _ _) hM
  have hMpos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hM)
  have hM_gt : ∀ r ∈ T, r < M := fun r hr => lt_of_lt_of_le (hM₀_gt r hr) hM₀
  have hM_notMem : M ∉ T := fun h => (lt_irrefl M) (hM_gt M h)
  have hPM_pos : 0 < (finsetProdPoly T).eval (M : ℚ) := eval_finsetProdPoly_pos_of_gt T hM_gt
  set S : Finset ℕ := insert M T
  have hSpos : ∀ r ∈ S, 0 < r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrT
    · exact hMpos
    · exact hTpos r hrT
  let c : ℕ → ℚ := fun r =>
    if r = M then D / (finsetProdPoly T).eval (M : ℚ)
    else residualWeight roots nums den r - D / (((M : ℚ) - (r : ℚ)) * polyDeriv T r)
  have hc_nn : ∀ r ∈ S, 0 ≤ c r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrT
    · simp only [c, ↓reduceIte]
      exact div_nonneg hDpos.le hPM_pos.le
    · have hneM : r ≠ M := (hM_gt r hrT).ne
      simp only [c, hneM, ↓reduceIte]
      exact hM₀_nn M hM₀ r hrT
  let w : Law.Mass := fun j =>
    floorMass floors j + if j + 1 ∈ S then (c (j + 1) : ℝ) else 0
  have hwnn : ∀ j, 0 ≤ w j := by
    intro j
    apply add_nonneg (floorMass_nonneg floors hfnn j)
    split_ifs with h
    · exact_mod_cast hc_nn (j + 1) h
    · exact le_rfl
  -- Moment identity via `lagrange_leading_coeff`
  have hwM : V2Bounds.HasMoments w A := by
    intro i hi
    have hfl := hasSum_floorMass_mul floors (fun j => (j.descFactorial i : ℝ))
    have hres := hasSum_finset_indicator S hSpos (fun r => (c r : ℝ)) (fun j => (j.descFactorial i : ℝ))
    have hsum := hfl.add hres
    have hS_sum :
        ∑ r ∈ S, c r * ((r - 1).descFactorial i : ℚ) =
          (∑ r ∈ T, residualWeight roots nums den r * ((r - 1).descFactorial i : ℚ)) +
            D * (descPoly i).coeff T.card := by
      rw [Finset.sum_insert hM_notMem]
      have hM_term : c M * ((M - 1).descFactorial i : ℚ) =
          D * ((descPoly i).eval (M : ℚ) / (finsetProdPoly T).eval (M : ℚ)) := by
        simp only [c, ↓reduceIte, ← eval_descPoly_pos i hMpos]
        ring
      have hT_sum : ∑ r ∈ T, c r * ((r - 1).descFactorial i : ℚ) =
          (∑ r ∈ T, residualWeight roots nums den r * ((r - 1).descFactorial i : ℚ)) -
            D * ∑ r ∈ T, (descPoly i).eval (r : ℚ) / (((M : ℚ) - (r : ℚ)) * polyDeriv T r) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hneM : r ≠ M := (hM_gt r hr).ne
        simp only [c, hneM, ↓reduceIte, ← eval_descPoly_pos i (hTpos r hr)]
        ring
      have hdeg : (descPoly i).natDegree ≤ T.card := by
        rw [natDegree_descPoly, hTcard]; omega
      have hlag := lagrange_leading_coeff T hM_notMem (descPoly i) hdeg
      rw [hM_term, hT_sum, hlag]
      ring
    have hQeq : (floors.map fun x => x.2 * ((x.1 - 1).descFactorial i : ℚ)).sum +
        ∑ r ∈ S, c r * ((r - 1).descFactorial i : ℚ) = (A.getD i 0 : ℚ) := by
      rw [hS_sum]
      rcases lt_or_eq_of_le (show i ≤ roots.length by omega) with hilt | rfl
      · have hcoeff0 : (descPoly i).coeff T.card = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          rw [natDegree_descPoly, hTcard]
          exact hilt
        rw [hcoeff0, mul_zero, add_zero, add_comm]
        exact hmom i hilt
      · have hcoeff1 : (descPoly roots.length).coeff T.card = 1 := by
          rw [hTcard]
          simpa [natDegree_descPoly] using (descPoly_monic roots.length).coeff_natDegree
        rw [hcoeff1, mul_one]
        simp only [D]
        ring
    have hReq := congrArg (Rat.cast (K := ℝ)) hQeq
    have hReq' : (floors.map fun x => (x.2 : ℝ) * ((x.1 - 1).descFactorial i : ℝ)).sum +
        ∑ r ∈ S, (c r : ℝ) * ((r - 1).descFactorial i : ℝ) = (A.getD i 0 : ℝ) := by
      simpa [Rat.cast_list_sum, List.map_map, Function.comp_def, Rat.cast_mul, Rat.cast_natCast] using hReq
    rw [hReq'] at hsum
    refine hsum.congr_fun fun j => ?_
    simp only [w]
    ring
  have hwProb : Law.Probability w := by
    refine ⟨hwnn, ?_⟩
    have h0 := hwM 0 (by omega)
    dsimp only at h0
    rw [hA0] at h0
    simpa using h0
  have hwF : V2Bounds.HasFloors w floors := by
    intro x hx
    simp only [w]
    rw [floorMass_eq_of_mem floors hfn hfpos hx]
    have hnn : (0 : ℝ) ≤ if x.1 - 1 + 1 ∈ S then (c (x.1 - 1 + 1) : ℝ) else 0 := by
      split_ifs with h
      · exact_mod_cast hc_nn _ h
      · exact le_rfl
    linarith
  -- Compute exact objective gap from the master identity
  have hmaster := hasSum_rho_sub_endpoint hwProb hwM roots hP0_ne hne (by omega) hfpos
  have hsingle : HasSum (fun j => (w j - floorMass floors j) *
      (1 / ((j : ℝ) + 1) - evalHR (Dual.H (prodPoly roots) hP0_ne) j))
      ((D : ℝ) / ((M : ℝ) * (V2Bounds.evalPoly roots 0 : ℝ))) := by
    refine (hasSum_ite_eq (M - 1) ((D : ℝ) / ((M : ℝ) * (V2Bounds.evalPoly roots 0 : ℝ)))).congr_fun fun j => ?_
    have hdiff : w j - floorMass floors j = if j + 1 ∈ S then (c (j + 1) : ℝ) else 0 := by
      simp [w]
    rw [hdiff]
    by_cases hj : j = M - 1
    · subst hj
      have hMsub : M - 1 + 1 = M := Nat.sub_add_cancel hMpos
      have hMsubQ : ((M - 1 : ℕ) : ℚ) + 1 = (M : ℚ) := by exact_mod_cast hMsub
      have hM_mem : M ∈ S := Finset.mem_insert_self M T
      simp only [↓reduceIte, hMsub, hM_mem, c, gap_formula roots hP0_ne (M - 1)]
      rw [hMsubQ, prodPoly_eq_finsetProdPoly roots hnd]
      change ((D / (finsetProdPoly T).eval (M : ℚ) : ℚ) : ℝ) *
          (((finsetProdPoly T).eval (M : ℚ) / ((M : ℚ) * (finsetProdPoly T).eval 0) : ℚ) : ℝ) =
        (D : ℝ) / ((M : ℝ) * (V2Bounds.evalPoly roots 0 : ℝ))
      have hPM_ne : (((finsetProdPoly T).eval (M : ℚ) : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hPM_pos.ne'
      have hP0_eq : (((finsetProdPoly T).eval 0 : ℚ) : ℝ) = (V2Bounds.evalPoly roots 0 : ℝ) := by
        rw [← prodPoly_eq_finsetProdPoly roots hnd, eval_prodPoly]
      simp only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
      rw [hP0_eq]
      field_simp [hPM_ne]
    · simp only [hj, ↓reduceIte]
      have hneM : j + 1 ≠ M := by omega
      by_cases hmemT : j + 1 ∈ T
      · have hmemS : j + 1 ∈ S := Finset.mem_insert_of_mem hmemT
        simp only [hmemS, ↓reduceIte, gap_formula roots hP0_ne j]
        have hP0 : (prodPoly roots).eval ((j : ℚ) + 1) = 0 := by
          rw [prodPoly_eq_finsetProdPoly roots hnd]
          have : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by push_cast; rfl
          rw [← this, eval_finsetProdPoly_eq_zero_iff]
          exact hmemT
        simp [hP0]
      · have hnotS : j + 1 ∉ S := by
          simp [S, hneM, hmemT]
        simp [hnotS]
  exact ⟨w, ⟨hwProb, hwM, hwF⟩, hmaster.unique hsingle⟩

/-- On the lower side (`P(0) > 0`), the exact gap `D / (M * P(0)) → 0+` as `M → ∞`,
    so `V2Bounds.endpoint A floors roots` is sharp. -/
theorem sharp_lower_of_deficit {A : List ℕ} {floors : List (ℕ × ℚ)}
    {roots nums : List ℕ} {den : ℕ}
    (hA0 : A.getD 0 0 = 1)
    (hlen : roots.length + 1 = A.length)
    (hne : 0 < roots.length)
    (hnd : roots.Nodup)
    (hrpos : ∀ r ∈ roots, 0 < r)
    (hfn : (floors.map Prod.fst).Nodup)
    (hfpos : ∀ x ∈ floors, 0 < x.1)
    (hfnn : ∀ x ∈ floors, (0 : ℚ) ≤ x.2)
    (hP0 : 0 < V2Bounds.evalPoly roots 0)
    (hchk : checkWitness roots nums den floors A = true)
    (hdef : checkDeficitPos roots nums den floors A = true) :
    ∀ ε : ℝ, 0 < ε → ∃ w : Law.Mass, Feasible A floors w ∧
      Law.rho w < (V2Bounds.endpoint A floors roots : ℝ) + ε := by
  have hfam := sharp_family_of_deficit hA0 hlen hne hnd hrpos hfn hfpos hfnn hchk hdef
  dsimp only at hfam
  obtain ⟨M₀, hM₀⟩ := hfam
  intro ε hε
  set D : ℚ := (A.getD roots.length 0 : ℚ) -
    ((∑ r ∈ roots.toFinset, residualWeight roots nums den r *
        ((r - 1).descFactorial roots.length : ℚ)) +
      (floors.map fun x => x.2 * ((x.1 - 1).descFactorial roots.length : ℚ)).sum)
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast witness_deficit_pos_of_check hnd hchk hdef
  have hP0R : (0 : ℝ) < (V2Bounds.evalPoly roots 0 : ℝ) := by exact_mod_cast hP0
  obtain ⟨K, hK⟩ := exists_nat_gt ((D : ℝ) / (ε * (V2Bounds.evalPoly roots 0 : ℝ)))
  set M := max M₀ (K + 1)
  obtain ⟨w, hFeas, hgap⟩ := hM₀ M (le_max_left _ _)
  refine ⟨w, hFeas, ?_⟩
  have hKM : (K : ℝ) < (M : ℝ) := by
    have : K < M := lt_of_lt_of_le (Nat.lt_succ_self K) (le_max_right _ _)
    exact_mod_cast this
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg K) hKM
  have hlt : (D : ℝ) / ((M : ℝ) * (V2Bounds.evalPoly roots 0 : ℝ)) < ε := by
    rw [div_lt_iff₀ (mul_pos hMpos hP0R)]
    have h1 := (div_lt_iff₀ (mul_pos hε hP0R)).mp (hK.trans hKM)
    linarith
  linarith

/-- On the upper side (`P(0) < 0`), the exact gap `D / (M * P(0)) → 0-` as `M → ∞`,
    so `V2Bounds.endpoint A floors roots` is sharp. -/
theorem sharp_upper_of_deficit {A : List ℕ} {floors : List (ℕ × ℚ)}
    {roots nums : List ℕ} {den : ℕ}
    (hA0 : A.getD 0 0 = 1)
    (hlen : roots.length + 1 = A.length)
    (hne : 0 < roots.length)
    (hnd : roots.Nodup)
    (hrpos : ∀ r ∈ roots, 0 < r)
    (hfn : (floors.map Prod.fst).Nodup)
    (hfpos : ∀ x ∈ floors, 0 < x.1)
    (hfnn : ∀ x ∈ floors, (0 : ℚ) ≤ x.2)
    (hP0 : V2Bounds.evalPoly roots 0 < 0)
    (hchk : checkWitness roots nums den floors A = true)
    (hdef : checkDeficitPos roots nums den floors A = true) :
    ∀ ε : ℝ, 0 < ε → ∃ w : Law.Mass, Feasible A floors w ∧
      (V2Bounds.endpoint A floors roots : ℝ) - ε < Law.rho w := by
  have hfam := sharp_family_of_deficit hA0 hlen hne hnd hrpos hfn hfpos hfnn hchk hdef
  dsimp only at hfam
  obtain ⟨M₀, hM₀⟩ := hfam
  intro ε hε
  set D : ℚ := (A.getD roots.length 0 : ℚ) -
    ((∑ r ∈ roots.toFinset, residualWeight roots nums den r *
        ((r - 1).descFactorial roots.length : ℚ)) +
      (floors.map fun x => x.2 * ((x.1 - 1).descFactorial roots.length : ℚ)).sum)
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast witness_deficit_pos_of_check hnd hchk hdef
  have hP0R : (V2Bounds.evalPoly roots 0 : ℝ) < 0 := by exact_mod_cast hP0
  have hnegP0 : (0 : ℝ) < -(V2Bounds.evalPoly roots 0 : ℝ) := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((D : ℝ) / (ε * (-(V2Bounds.evalPoly roots 0 : ℝ))))
  set M := max M₀ (K + 1)
  obtain ⟨w, hFeas, hgap⟩ := hM₀ M (le_max_left _ _)
  refine ⟨w, hFeas, ?_⟩
  have hKM : (K : ℝ) < (M : ℝ) := by
    have : K < M := lt_of_lt_of_le (Nat.lt_succ_self K) (le_max_right _ _)
    exact_mod_cast this
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg K) hKM
  have hlt : (D : ℝ) / ((M : ℝ) * (-(V2Bounds.evalPoly roots 0 : ℝ))) < ε := by
    rw [div_lt_iff₀ (mul_pos hMpos hnegP0)]
    have h1 := (div_lt_iff₀ (mul_pos hε hnegP0)).mp (hK.trans hKM)
    linarith
  have hneg : (D : ℝ) / ((M : ℝ) * (V2Bounds.evalPoly roots 0 : ℝ)) =
      -((D : ℝ) / ((M : ℝ) * (-(V2Bounds.evalPoly roots 0 : ℝ)))) := by
    rw [mul_neg, div_neg, neg_neg]
  linarith

private theorem evalPoly_pairs_nonneg (starts : List ℕ) (n : ℕ) :
    0 ≤ V2Bounds.evalPoly (V2Data.pairs starts) (n : ℚ) := by
  induction starts with
  | nil => simp [V2Data.pairs, V2Bounds.evalPoly]
  | cons r rs ih =>
    simp only [V2Data.pairs, List.flatMap_cons, List.cons_append, List.nil_append,
      V2Bounds.evalPoly, List.map_cons, List.prod_cons, ← mul_assoc] at ih ⊢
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
    0 < V2Bounds.evalPoly (V2Data.pairs starts) 0 := by
  induction starts with
  | nil => simp [V2Data.pairs, V2Bounds.evalPoly]
  | cons r rs ih =>
    simp only [V2Data.pairs, List.flatMap_cons, List.cons_append, List.nil_append,
      V2Bounds.evalPoly, List.map_cons, List.prod_cons, ← mul_assoc] at ih ⊢
    have hr : (0 : ℚ) < r := by exact_mod_cast hs r (List.mem_cons_self ..)
    have h1 : (0 : ℚ) - r < 0 := by linarith
    have h2 : (0 : ℚ) - ((r + 1 : ℕ) : ℚ) < 0 := by push_cast; linarith
    exact mul_pos (mul_pos_of_neg_of_neg h1 h2)
      (ih fun s hsm => hs s (List.mem_cons_of_mem _ hsm))

private theorem evalPoly_upper_nonneg (starts : List ℕ) {n : ℕ} (hn : 0 < n) :
    0 ≤ V2Bounds.evalPoly (1 :: V2Data.pairs starts) (n : ℚ) := by
  simp only [V2Bounds.evalPoly, List.map_cons, List.prod_cons, Nat.cast_one]
  have h1 : (0 : ℚ) ≤ (n : ℚ) - 1 := by
    have : (1 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  exact mul_nonneg h1 (evalPoly_pairs_nonneg starts n)

private theorem evalPoly_upper_zero_neg (starts : List ℕ) (hs : ∀ r ∈ starts, 0 < r) :
    V2Bounds.evalPoly (1 :: V2Data.pairs starts) 0 < 0 := by
  simp only [V2Bounds.evalPoly, List.map_cons, List.prod_cons, Nat.cast_one]
  have hpos := evalPoly_pairs_zero_pos starts hs
  rw [V2Bounds.evalPoly] at hpos
  linarith

private theorem gap_nonneg_pairs (starts : List ℕ) (hs : ∀ r ∈ starts, 0 < r)
    (k : ℕ) (hk : 0 < k) :
    0 ≤ 1 / (k : ℚ) - V2Bounds.evalH (V2Data.pairs starts) k := by
  have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have hp0 : 0 < V2Bounds.evalPoly (V2Data.pairs starts) 0 := evalPoly_pairs_zero_pos starts hs
  have hpk : 0 ≤ V2Bounds.evalPoly (V2Data.pairs starts) (k : ℚ) := evalPoly_pairs_nonneg starts k
  simp only [V2Bounds.evalH]
  have hrew : 1 / (k : ℚ) - (1 - V2Bounds.evalPoly (V2Data.pairs starts) (k : ℚ) /
      V2Bounds.evalPoly (V2Data.pairs starts) 0) / (k : ℚ) =
      V2Bounds.evalPoly (V2Data.pairs starts) (k : ℚ) /
        ((k : ℚ) * V2Bounds.evalPoly (V2Data.pairs starts) 0) := by
    field_simp [hkQ.ne', hp0.ne']
    ring
  rw [hrew]
  exact div_nonneg hpk (mul_pos hkQ hp0).le

private theorem gap_nonpos_upper (starts : List ℕ) (hs : ∀ r ∈ starts, 0 < r)
    (k : ℕ) (hk : 0 < k) :
    1 / (k : ℚ) - V2Bounds.evalH (1 :: V2Data.pairs starts) k ≤ 0 := by
  have hkQ : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk
  have hp0 : V2Bounds.evalPoly (1 :: V2Data.pairs starts) 0 < 0 := evalPoly_upper_zero_neg starts hs
  have hpk : 0 ≤ V2Bounds.evalPoly (1 :: V2Data.pairs starts) (k : ℚ) := evalPoly_upper_nonneg starts hk
  simp only [V2Bounds.evalH]
  have hrew : 1 / (k : ℚ) - (1 - V2Bounds.evalPoly (1 :: V2Data.pairs starts) (k : ℚ) /
      V2Bounds.evalPoly (1 :: V2Data.pairs starts) 0) / (k : ℚ) =
      V2Bounds.evalPoly (1 :: V2Data.pairs starts) (k : ℚ) /
        ((k : ℚ) * V2Bounds.evalPoly (1 :: V2Data.pairs starts) 0) := by
    field_simp [hkQ.ne', hp0.ne]
    ring
  rw [hrew]
  exact div_nonpos_of_nonneg_of_nonpos hpk (mul_neg_of_pos_of_neg hkQ hp0).le

end GeneralTheory

section Witnesses

@[expose] def square22LowerDen : ℕ :=
  127767206197676341852244735798429229901094635774781905853644800000000000000

@[expose] def square22LowerNums : List ℕ := [
  22362224647956874323898271815279524338144448887369827106548559733207164500,
  12527038794497271954676206618728360960887433344268614870567644934005220560,
  15863452696473108132397703485768166416526392717979295221735809646314360320,
  18297299957475007810420165291171206766703028604090944388211404614158520000,
  21840119374461329194867005968356903610817875992654059946754342634870996000,
  2077877693655269974063276471547968054745700630207039302212617457352370432,
  14579402471868123909059266563173637077964685323298494774878955270822667500,
  1699747538513205614228669762100201611845116894189652839810507802278242000,
  1554189771379963080442194420600610180881493641115940704371998249495062656,
  4971269847054587350222459558503791965830645779023676068432810304464968075,
  970314750602456836047603399063749594103341139301424949476932842999638460,
  301857392194876664997183219523901680407536694652249437343316813151802800,
  54744390654820183236038969105298683689810728599245910437685190930604320,
  68979237398671460425538090027566054788475818754076271212423296890873600,
  428783996629246482889230332110127281802024591682422468511938563959680,
  5084932132256995251603478518892854341254794209601697972420874477598750,
  71265500140664446819375235273399516513040491745893122257328908590400,
  34373295669073614493448347982347430309337421356797591806215723054424,
  228341211501181610143820914939444904478344385176992071119705109375,
  310452772898568571825077743402028832370327284029595488286441464000,
  36496389793710746996952278607764019530691124717988181849974148,
  302751478688809457951460713444648967004128564115800467076212400]

@[expose] def square22UpperDen : ℕ :=
  84126555521103764182547974188266159605659019440185617022976000000000000

@[expose] def square22UpperNums : List ℕ := [
  14755949587651502492108536578744021561895119861047651131795518015323136,
  7842271445606784238175198559403500352240854338015737022043123319091200,
  12718935401171822840132125275012421564049338154782842006638155447901250,
  4831733358015680729669753881746750849772600974180870293044080704472000,
  13727755246308034030997425711725837668180959386879765397993557998277120,
  4964395281194513249614628381394512644634374403642041839728071504998000,
  9606354196540305591928051318932411350002006227407599060977366123625600,
  4906713199022757671008373570035428912794946537231854255704144921242873,
  1944474555474651943927838333601328953698086314153651715713678425532000,
  739411647080891818684485041363014355697136439500110396459615274836000,
  910872656034855256959427519161610918845793368405984007224060020931840,
  51591700466991760227802778376518029913392380396427440262214926305600,
  140552853320570431908542884749366602733334551685595750865356849671680,
  1132612647355076341441211664708650159983071654875455347289273227264,
  9318224165053587136669498909823811867881192846117610211942313258550,
  187627667256797256094568942598721004845648213474316437522829721600,
  45081378659885513137121938847215705958631460398585952518468245990,
  1049252824178509019840333860495139704208253249456101650105475625,
  380082705191704149224400660772842542707358558517481567170852000,
  740314536514712517479085931982627826214865454378865818052080,
  369716255146020808738648371443955901722103124205200540769920]

@[expose] def honey25LowerDen : ℕ :=
  7714856691844926689423940187000285126790639654825016548421157197084243570698420748288000000000000

@[expose] def honey25LowerNums : List ℕ := [
  1081633217362026963346735823495915076216056293929664660350989359662083427218676332876030364104025,
  1202665027970826973900251488905647494164974296008502828213780922035790071763943344363675110638026,
  1366299539952423500278804168287698923019421836548518447597879442648535370300301231693171506456000,
  1637314383925432159102216843034003848774682277948126485553980345260979791400130665158597236480000,
  697876794155025051684232683983822672750217153109787116305009913656733288113433957745907707930000,
  652317603269472358752259199222006673700731879857512099092582354762526471381240077112888859082000,
  296056029494906618347781903081677005219370896706659862910105546479842320279488684624787258013744,
  277461262840830543807586216508823100310460780440502812320708813994369745866155939848164725046400,
  87103025331208564740043167677266361694497645825680202045352250342005463019404899682351648912500,
  65277540409174313122773770090280560979939446050153353620329884348260180184945878761084825284000,
  12494766273905483408908524682213065201713829354980844334187901706168553124958248156663632732000,
  28749680075433076482034075130372870754087962017255136916192135986704880827363223201427521508000,
  3304737098467535617920393872391460466912235184461504411268950250114912840242804847642276431105,
  2446252179446869086705015101057874832982598231744520609457804196854454761321574646314672758625,
  174944253333478489153406574666287979165521850989357770049324445545966535950608138912485306000,
  285325137801032811762508385522130193933043864208024815634310105495206375582400156205970834640,
  6633171196959805252163447927526486029176274070682171693453565444825638537495621391640278100,
  9282304109015285883576753216129989952919019788896777166440007361477535176741560532533213344,
  107361668904475428915389235998827054244187455433663369072785381909527578717906120914469376,
  106475592573095761519708948856896166884570318243722681266945148653111025684948033914669475,
  139960939422355499904840298007015088907485152874581343581766913722771079611064693722000,
  636908658611511320810082854099505843358322293581847527198569437401524313571577758960000,
  279366521066398819772920766141149030676046184518320280824016362728196955958270626875,
  99230835952940461846915893648819532191646604111734202484721954731113907025823818125]

@[expose] def honey25UpperDen : ℕ :=
  3617940553912386675844615849491957764831067184716883746446788494424748851200000000000

@[expose] def honey25UpperNums : List ℕ := [
  507248058416526966688169405987434370199083310509377143474364639416189195038535211200,
  563855446574719684622467135843237924204674069419306410839825756998925155518904846400,
  641934970883627195357248014182295387934808875781431086774879182185937466229826584275,
  761699493154554085210596673004690685908955368087917709292534788838192149272066308864,
  348619849603869219919497538478711389899728936256403893870298058215164087898457280000,
  252907844905315108936447697143009278585837027362299056639600996220443653114255616000,
  234061375557007682599018140640994865278315001182601314307507976314931505324969292000,
  8475087526835436789639798190350514364178724394539068317874082283512722834785664000,
  102305121046183412431615881942265176235579742476304544807338248532856049411244408736,
  13848025296980943543550909793103949204209347005054755628422082047589760271594964400,
  29106810655682548028858675835488069149210876565523266808833061868588465217213483264,
  983684263512246513048425860993957187634931885471184451808019503804361430334863360,
  9208977122355225109015507972165829128391286854223193304852503815111906005130520000,
  403778284059241902997215396339000613792423407172126284330160067187616067700432000,
  924747522654850779672736952364599223197125694365500813526210461438077000793720045,
  74500101184463307571712877734560560077676310110409622516267994129845080349628000,
  7768709657575947941152465654996227317755533703839777029615761242570621750133760,
  2064735425920662046182024015266822315843587091608945959314866596829644607353600,
  367057035537801771833718825965045509455759516571144256688551700307754637436416,
  23338355041904024252123410822902989050277209477056033634042952176719435802944,
  4675555388719420475551271993487244076694630754092054994773649800743666155125,
  51408389421766192176356540072047683142022948811252275871724667979391164000,
  41584810038920653931402513932235619859962352274052909333617261348833088000,
  29496694871639616701832895064157805308242599076707518652855000511803675,
  5774849070447433027676430359253675082175898082409603970743867949369600]

@[expose] def honey26LowerDen : ℕ :=
  1173729322967551792205229474228617487676271988010807864749477743173660996525206263562240000000000000

@[expose] def honey26LowerNums : List ℕ := [
  164559626965923024440486525583222091137260894727586790383620688193904685689989413715262037242934560,
  182951474592350935748247466836116577919507746317946230904975791660085626564071888836562180964736000,
  208027992069249877614892075392353449940875784803925831193267244099135572089892642397219981611820800,
  248342884303623221183538239866173001165374769936404551889395182576921485254629158510891079393825200,
  108533765215988545105936406742459698739080175329826977307173258324200198410759240687000332931465075,
  94211486975917196568560917934046016364827248183810240356395212775527584745386217491140198184724864,
  52173130649331277579974919426282500726303938469859635937889539881773223829887353486479684514784000,
  36510217386076067615607875711620857655195697052308100287783556869195828667000092890180248250224000,
  18852407838219043633792697503640001815772859802555035166516860689223102277079396184001943645312000,
  4511150743303430724182135160628488878657615584780968253390089836049154277847790802092155569086656,
  5940214317140272492753666955513783000095435882961799628327692570959939889815444438696802589638000,
  1432609498371024628739760128723231800361710146259182389648598862887532242388634013379050186576000,
  754372204453683741039094799305844069007090920586845158169849176418145251298706545187670038524160,
  605664643729210870276847550739024994004509789605114605941815278689132270593799269890251082402000,
  112657010642662776231400157808003945399706321938682361286200102081995576116439651375469090796000,
  45539140100141170079535245590026950163721228503659395501298907975950362190668431140495912883045,
  1636150472090732833534702832875891960346433809957581190779788964380031722106198387020321264000,
  6344004384712113753110999862005917009595730464991883910147111047022770885693909419029507544000,
  198146632947985819624384838032100672710559017569157332997403377463636028418964608242790204800,
  2963972964343200992039283334880604061627696493590736891409020913084286145634442515073689216,
  2003362866918476040162364587424713797588788358845024665141586534019506396487953979937840624,
  109947188673914962811687786320762680590203487909888862495647910953355661711894428128873925,
  4163948821468276103544072468651940007611034680920828824098491662266665545826071111336000,
  2164545496542424084949564398050739498975768183590881882747152205969315946477096806928000,
  1671075043074581839841354647979108252093832014467127232996336990513071590534536153075,
  340194169028768286033362140109516726458134804582035692191941986884882647536739356800]

set_option maxHeartbeats 4000000 in
theorem square22_lower_witness_ok :
    checkWitness V2Data.square22.lowerRoots square22LowerNums square22LowerDen
      V2Data.square22.floors V2Data.square22.A = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem square22_upper_witness_ok :
    checkWitness V2Data.square22.upperRoots square22UpperNums square22UpperDen
      V2Data.square22.floors V2Data.square22.A = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem square22_upper_deficit_ok :
    checkDeficitPos V2Data.square22.upperRoots square22UpperNums square22UpperDen
      V2Data.square22.floors V2Data.square22.A = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem honey25_lower_witness_ok :
    checkWitness V2Data.honey25.lowerRoots honey25LowerNums honey25LowerDen
      V2Data.honey25.floors V2Data.honey25.A = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem honey25_lower_deficit_ok :
    checkDeficitPos V2Data.honey25.lowerRoots honey25LowerNums honey25LowerDen
      V2Data.honey25.floors V2Data.honey25.A = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem honey25_upper_witness_ok :
    checkWitness V2Data.honey25.upperRoots honey25UpperNums honey25UpperDen
      V2Data.honey25.floors V2Data.honey25.A = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem honey26_lower_witness_ok :
    checkWitness V2Data.honey26.lowerRoots honey26LowerNums honey26LowerDen
      V2Data.honey26.floors V2Data.honey26.A = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem honey26_upper_witness_ok :
    checkWitness V2Data.honey26.upperRoots honey25UpperNums honey25UpperDen
      V2Data.honey26.floors V2Data.honey26.A = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
theorem honey26_upper_deficit_ok :
    checkDeficitPos V2Data.honey26.upperRoots honey25UpperNums honey25UpperDen
      V2Data.honey26.floors V2Data.honey26.A = true := by
  decide +kernel

end Witnesses

section ConcreteSharpness

theorem square22_lower_attained :
    ∃ w : Law.Mass, Feasible V2Data.square22.A V2Data.square22.floors w ∧
      Law.rho w = (V2Data.square22.lower : ℝ) := by
  obtain ⟨w, hFeas, hrho⟩ := attained_of_witness
    (A := V2Data.square22.A) (floors := V2Data.square22.floors)
    (roots := V2Data.square22.lowerRoots) (nums := square22LowerNums) (den := square22LowerDen)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) V2Data.square22.mass_nonneg square22_lower_witness_ok
  rw [V2Bounds.square22_lower_eq] at hrho
  exact ⟨w, hFeas, hrho⟩

theorem square22_upper_not_attained {w : Law.Mass}
    (hFeas : Feasible V2Data.square22.A V2Data.square22.floors w) :
    Law.rho w < (V2Data.square22.upper : ℝ) := by
  have hle : Law.rho w ≤ (V2Data.square22.upper : ℝ) :=
    (V2Bounds.square22_bounds hFeas.1 hFeas.2.1 hFeas.2.2).2
  have hne : Law.rho w ≠ (V2Bounds.endpoint V2Data.square22.A V2Data.square22.floors
      V2Data.square22.upperRoots : ℝ) := by
    refine not_attained_of_deficit
      (A := V2Data.square22.A) (floors := V2Data.square22.floors)
      (roots := V2Data.square22.upperRoots) (nums := square22UpperNums) (den := square22UpperDen)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inr fun k hk => ?_) square22_upper_witness_ok square22_upper_deficit_ok hFeas
    rw [V2Data.square22.upper_pairs.1]
    exact gap_nonpos_upper V2Data.square22.upperStarts (by decide) k hk
  rw [V2Bounds.square22_upper_eq] at hne
  exact lt_of_le_of_ne hle hne

theorem square22_upper_sharp :
    ∀ ε : ℝ, 0 < ε → ∃ w : Law.Mass, Feasible V2Data.square22.A V2Data.square22.floors w ∧
      (V2Data.square22.upper : ℝ) - ε < Law.rho w := by
  intro ε hε
  have hP0 : V2Bounds.evalPoly V2Data.square22.upperRoots 0 < 0 := by
    rw [V2Data.square22.upper_pairs.1]
    exact evalPoly_upper_zero_neg V2Data.square22.upperStarts (by decide)
  obtain ⟨w, hFeas, hlt⟩ := sharp_upper_of_deficit
    (A := V2Data.square22.A) (floors := V2Data.square22.floors)
    (roots := V2Data.square22.upperRoots) (nums := square22UpperNums) (den := square22UpperDen)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) V2Data.square22.mass_nonneg hP0
    square22_upper_witness_ok square22_upper_deficit_ok ε hε
  rw [V2Bounds.square22_upper_eq] at hlt
  exact ⟨w, hFeas, hlt⟩

theorem honey25_lower_not_attained {w : Law.Mass}
    (hFeas : Feasible V2Data.honey25.A V2Data.honey25.floors w) :
    (V2Data.honey25.lower : ℝ) < Law.rho w := by
  have hle : (V2Data.honey25.lower : ℝ) ≤ Law.rho w :=
    (V2Bounds.honey25_bounds hFeas.1 hFeas.2.1 hFeas.2.2).1
  have hne : Law.rho w ≠ (V2Bounds.endpoint V2Data.honey25.A V2Data.honey25.floors
      V2Data.honey25.lowerRoots : ℝ) := by
    refine not_attained_of_deficit
      (A := V2Data.honey25.A) (floors := V2Data.honey25.floors)
      (roots := V2Data.honey25.lowerRoots) (nums := honey25LowerNums) (den := honey25LowerDen)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inl fun k hk => ?_) honey25_lower_witness_ok honey25_lower_deficit_ok hFeas
    rw [V2Data.honey25.lower_pairs.1]
    exact gap_nonneg_pairs V2Data.honey25.lowerStarts (by decide) k hk
  rw [V2Bounds.honey25_lower_eq] at hne
  exact lt_of_le_of_ne hle hne.symm

theorem honey25_lower_sharp :
    ∀ ε : ℝ, 0 < ε → ∃ w : Law.Mass, Feasible V2Data.honey25.A V2Data.honey25.floors w ∧
      Law.rho w < (V2Data.honey25.lower : ℝ) + ε := by
  intro ε hε
  have hP0 : 0 < V2Bounds.evalPoly V2Data.honey25.lowerRoots 0 := by
    rw [V2Data.honey25.lower_pairs.1]
    exact evalPoly_pairs_zero_pos V2Data.honey25.lowerStarts (by decide)
  obtain ⟨w, hFeas, hlt⟩ := sharp_lower_of_deficit
    (A := V2Data.honey25.A) (floors := V2Data.honey25.floors)
    (roots := V2Data.honey25.lowerRoots) (nums := honey25LowerNums) (den := honey25LowerDen)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) V2Data.honey25.mass_nonneg hP0
    honey25_lower_witness_ok honey25_lower_deficit_ok ε hε
  rw [V2Bounds.honey25_lower_eq] at hlt
  exact ⟨w, hFeas, hlt⟩

theorem honey25_upper_attained :
    ∃ w : Law.Mass, Feasible V2Data.honey25.A V2Data.honey25.floors w ∧
      Law.rho w = (V2Data.honey25.upper : ℝ) := by
  obtain ⟨w, hFeas, hrho⟩ := attained_of_witness
    (A := V2Data.honey25.A) (floors := V2Data.honey25.floors)
    (roots := V2Data.honey25.upperRoots) (nums := honey25UpperNums) (den := honey25UpperDen)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) V2Data.honey25.mass_nonneg honey25_upper_witness_ok
  rw [V2Bounds.honey25_upper_eq] at hrho
  exact ⟨w, hFeas, hrho⟩

theorem honey26_lower_attained :
    ∃ w : Law.Mass, Feasible V2Data.honey26.A V2Data.honey26.floors w ∧
      Law.rho w = (V2Data.honey26.lower : ℝ) := by
  obtain ⟨w, hFeas, hrho⟩ := attained_of_witness
    (A := V2Data.honey26.A) (floors := V2Data.honey26.floors)
    (roots := V2Data.honey26.lowerRoots) (nums := honey26LowerNums) (den := honey26LowerDen)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) V2Data.honey26.mass_nonneg honey26_lower_witness_ok
  rw [V2Bounds.honey26_lower_eq] at hrho
  exact ⟨w, hFeas, hrho⟩

theorem honey26_upper_not_attained {w : Law.Mass}
    (hFeas : Feasible V2Data.honey26.A V2Data.honey26.floors w) :
    Law.rho w < (V2Data.honey26.upper : ℝ) := by
  have hle : Law.rho w ≤ (V2Data.honey26.upper : ℝ) :=
    (V2Bounds.honey26_bounds hFeas.1 hFeas.2.1 hFeas.2.2).2
  have hne : Law.rho w ≠ (V2Bounds.endpoint V2Data.honey26.A V2Data.honey26.floors
      V2Data.honey26.upperRoots : ℝ) := by
    refine not_attained_of_deficit
      (A := V2Data.honey26.A) (floors := V2Data.honey26.floors)
      (roots := V2Data.honey26.upperRoots) (nums := honey25UpperNums) (den := honey25UpperDen)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Or.inr fun k hk => ?_) honey26_upper_witness_ok honey26_upper_deficit_ok hFeas
    rw [V2Data.honey26.upper_pairs.1]
    exact gap_nonpos_upper V2Data.honey26.upperStarts (by decide) k hk
  rw [V2Bounds.honey26_upper_eq] at hne
  exact lt_of_le_of_ne hle hne

theorem honey26_upper_sharp :
    ∀ ε : ℝ, 0 < ε → ∃ w : Law.Mass, Feasible V2Data.honey26.A V2Data.honey26.floors w ∧
      (V2Data.honey26.upper : ℝ) - ε < Law.rho w := by
  intro ε hε
  have hP0 : V2Bounds.evalPoly V2Data.honey26.upperRoots 0 < 0 := by
    rw [V2Data.honey26.upper_pairs.1]
    exact evalPoly_upper_zero_neg V2Data.honey26.upperStarts (by decide)
  obtain ⟨w, hFeas, hlt⟩ := sharp_upper_of_deficit
    (A := V2Data.honey26.A) (floors := V2Data.honey26.floors)
    (roots := V2Data.honey26.upperRoots) (nums := honey25UpperNums) (den := honey25UpperDen)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) V2Data.honey26.mass_nonneg hP0
    honey26_upper_witness_ok honey26_upper_deficit_ok ε hε
  rw [V2Bounds.honey26_upper_eq] at hlt
  exact ⟨w, hFeas, hlt⟩

/-- Summary for Square N = 22 (even): lower endpoint attained; upper endpoint sharp and not attained. -/
theorem square22_sharpness :
    (∃ w : Law.Mass, Feasible V2Data.square22.A V2Data.square22.floors w ∧
      Law.rho w = (V2Data.square22.lower : ℝ)) ∧
    (∀ w : Law.Mass, Feasible V2Data.square22.A V2Data.square22.floors w →
      Law.rho w < (V2Data.square22.upper : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ w : Law.Mass, Feasible V2Data.square22.A V2Data.square22.floors w ∧
      (V2Data.square22.upper : ℝ) - ε < Law.rho w) :=
  ⟨square22_lower_attained, fun _ h => square22_upper_not_attained h, square22_upper_sharp⟩

/-- Summary for Honeycomb N = 25 (odd): lower endpoint sharp and not attained; upper endpoint attained. -/
theorem honey25_sharpness :
    (∀ w : Law.Mass, Feasible V2Data.honey25.A V2Data.honey25.floors w →
      (V2Data.honey25.lower : ℝ) < Law.rho w) ∧
    (∀ ε : ℝ, 0 < ε → ∃ w : Law.Mass, Feasible V2Data.honey25.A V2Data.honey25.floors w ∧
      Law.rho w < (V2Data.honey25.lower : ℝ) + ε) ∧
    (∃ w : Law.Mass, Feasible V2Data.honey25.A V2Data.honey25.floors w ∧
      Law.rho w = (V2Data.honey25.upper : ℝ)) :=
  ⟨fun _ h => honey25_lower_not_attained h, honey25_lower_sharp, honey25_upper_attained⟩

/-- Summary for Honeycomb N = 26 (even): lower endpoint attained; upper endpoint sharp and not attained. -/
theorem honey26_sharpness :
    (∃ w : Law.Mass, Feasible V2Data.honey26.A V2Data.honey26.floors w ∧
      Law.rho w = (V2Data.honey26.lower : ℝ)) ∧
    (∀ w : Law.Mass, Feasible V2Data.honey26.A V2Data.honey26.floors w →
      Law.rho w < (V2Data.honey26.upper : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ w : Law.Mass, Feasible V2Data.honey26.A V2Data.honey26.floors w ∧
      (V2Data.honey26.upper : ℝ) - ε < Law.rho w) :=
  ⟨honey26_lower_attained, fun _ h => honey26_upper_not_attained h, honey26_upper_sharp⟩

end ConcreteSharpness
end RsaMoments.Sharpness
