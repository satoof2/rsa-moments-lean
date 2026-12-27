module
public import RsaMoments.Greedy
import all RsaMoments.Greedy
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.List.Sort
public section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace RsaMoments
variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : V → Ω → ℝ}

private theorem measurableOrder (hm : ∀ x, Measurable (T x)) (l : List V) :
    MeasurableSet {ω | l.Pairwise (fun x y => T x ω < T y ω)} := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.pairwise_cons, Set.ofPred_and]
    refine MeasurableSet.inter ?_ ih
    simp only [Set.ofPred_forall]
    exact MeasurableSet.biInter (List.finite_toSet l).countable fun y _ =>
      measurableSet_lt (hm x) (hm y)

omit [IsProbabilityMeasure μ] in
private theorem orderLaw {ν : Measure ℝ} (hm : ∀ x, Measurable (T x))
    (hi : iIndepFun T μ) (hd : ∀ x, μ.map (T x) = ν)
    (l : List V) (hl : l.Nodup) :
    μ {ω | l.Pairwise (fun x y => T x ω < T y ω)} =
    (Measure.pi (fun _ : Fin l.length => ν))
      {t | (List.ofFn (id : Fin l.length → _)).Pairwise (fun i j => t i < t j)} := by
  have inj : Function.Injective l.get := fun _ _ h => hl.get_inj_iff.mp h
  have law := (hi.precomp inj).map_fun_eq_pi_map (fun i => (hm _).aemeasurable)
  simp only [hd] at law
  rw [← law, Measure.map_apply (Measurable.of_eval fun i => hm (l.get i))
    (measurableOrder (T := fun i (t : Fin l.length → ℝ) => t i) measurable_pi_apply _)]
  apply congrArg μ
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  have e : (List.ofFn (id : Fin l.length → _)).map l.get = l := by
    rw [List.map_ofFn, Function.comp_id, List.ofFn_get]
  exact (congrArg (List.Pairwise (fun x y => T x ω < T y ω)) e).symm.to_iff.trans
    List.pairwise_map

private theorem noTie {ν : Measure ℝ} [NullSingletonClass ν] [IsFiniteMeasure ν]
    (hm : ∀ x, Measurable (T x)) (hi : iIndepFun T μ) (hd : ∀ x, μ.map (T x) = ν)
    {x y : V} (h : x ≠ y) : ∀ᵐ ω ∂μ, T x ω ≠ T y ω := by
  have a : ∀ᵐ z : ℝ × ℝ ∂ν.prod ν, z.1 ≠ z.2 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_fst measurable_snd).compl).2
    exact Eventually.of_forall fun x => by
      rw [ae_iff]
      simp
  have e := (hi.indepFun h).map_prod_eq_prod_map_map (hm x).aemeasurable (hm y).aemeasurable
  rw [hd, hd] at e
  rw [← e] at a
  exact ae_of_ae_map ((hm x).prodMk (hm y)).aemeasurable a

/-- Independent clocks with a common diffuse law induce uniform finite orders. -/
theorem finiteClockOrder {ν : Measure ℝ} [NullSingletonClass ν] [IsFiniteMeasure ν]
    (hm : ∀ x, Measurable (T x)) (hi : iIndepFun T μ) (hd : ∀ x, μ.map (T x) = ν)
    (l : List V) (hl : l.Nodup) :
    μ {ω | l.Pairwise (fun x y => T x ω < T y ω)} =
      (↑(Nat.factorial l.length) : ℝ≥0∞)⁻¹ := by
  classical
  let s := l.toFinset
  let E := fun k : List V => {ω | k.Pairwise (fun x y => T x ω < T y ω)}
  have perm : ∀ k ∈ orders s, k.Perm l := by
    intro k hk
    obtain ⟨hn, he⟩ := mem_orders.mp hk
    exact (List.perm_ext_iff_of_nodup hn hl).mpr fun x => (he x).trans List.mem_toFinset
  have dis : (↑(orders s) : Set (List V)).PairwiseDisjoint E := by
    intro a ha b hb ne
    apply Set.disjoint_left.mpr
    intro ω h g
    exact ne (((perm a ha).trans (perm b hb).symm).eq_of_pairwise
      (le := fun x y => T x ω < T y ω) (fun _ _ _ _ p q => (lt_asymm p q).elim) h g)
  have inj : ∀ᵐ ω ∂μ, ∀ x y : ↥s, x.val ≠ y.val → T x ω ≠ T y ω := by
    refine ae_all_iff.mpr fun x => ae_all_iff.mpr fun y => ?_
    by_cases h : x.val = y.val
    · exact Eventually.of_forall fun _ g => (g h).elim
    exact (noTie hm hi hd h).mono fun _ p _ => p
  have cover : ∀ᵐ ω ∂μ, ω ∈ ⋃ k ∈ orders s, E k := by
    filter_upwards [inj] with ω h
    let r := fun x y => decide (T x ω ≤ T y ω)
    have p := List.mergeSort_perm l r
    have q := List.pairwise_mergeSort (le := r)
      (fun _ _ _ a b => decide_eq_true (le_trans (of_decide_eq_true a) (of_decide_eq_true b)))
      (fun a b => by simp [r, le_total]) l
    refine Set.mem_iUnion₂.mpr ⟨_, mem_orders.mpr ⟨p.symm.nodup hl,
      fun x => p.mem_iff.trans List.mem_toFinset.symm⟩, ?_⟩
    exact (q.and (p.symm.nodup hl)).imp_of_mem fun {x y} hx hy a =>
      lt_of_le_of_ne (of_decide_eq_true a.1)
        (h ⟨x, List.mem_toFinset.mpr (p.mem_iff.mp hx)⟩
           ⟨y, List.mem_toFinset.mpr (p.mem_iff.mp hy)⟩ a.2)
  have eq : ∀ k ∈ orders s, μ (E k) = μ (E l) := by
    intro k hk
    unfold E
    rw [orderLaw hm hi hd k ((perm k hk).symm.nodup hl), orderLaw hm hi hd l hl,
      (perm k hk).length_eq]
  have count : (orders s).card = l.length.factorial := by
    rw [orders, List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList),
      List.length_permutations, Finset.length_toList, List.toFinset_card_of_nodup hl]
  have total : μ (⋃ k ∈ orders s, E k) = 1 := by
    rw [measure_congr (ae_eq_univ.mpr (ae_iff.mp cover))]
    exact IsProbabilityMeasure.measure_univ
  rw [measure_biUnion_finset dis (fun k _ => measurableOrder hm k),
    Finset.sum_congr rfl eq, Finset.sum_const, nsmul_eq_mul, count, mul_comm] at total
  exact ENNReal.eq_inv_of_mul_eq_one_left total

theorem uniformClockOrder (hm : ∀ x, Measurable (T x)) (hi : iIndepFun T μ)
    (hd : ∀ x, μ.map (T x) = volume.restrict (Set.Icc (0 : ℝ) 1))
    (l : List V) (hl : l.Nodup) :
    μ {ω | l.Pairwise (fun x y => T x ω < T y ω)} =
      (↑(Nat.factorial l.length) : ℝ≥0∞)⁻¹ :=
  finiteClockOrder hm hi hd l hl

end RsaMoments
