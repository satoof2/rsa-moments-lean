module
public import RsaMoments.FiniteClocks
public import RsaMoments.InfiniteClocks

public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace RsaMoments

theorem uniformClock_tendsto {V Ω : Type*} [DecidableEq V] [MeasurableSpace Ω]
    {N : V → Finset V} {μ : Measure Ω} [IsProbabilityMeasure μ] {T : V → Ω → ℝ}
    {d : ℕ} (deg : ∀ v, (N v).card ≤ d) (sym : ∀ v w, v ∈ N w → w ∈ N v)
    (hm : ∀ v, Measurable (T v)) (hi : iIndepFun T μ)
    (hd : ∀ v, μ.map (T v) = volume.restrict (Set.Icc (0 : ℝ) 1))
    (x : V) :
    Tendsto (fun i => (rootProb N x (region N x i) : ℝ)) atTop
      (𝓝 (μ.real {ω | accepts N T ω x})) :=
  clock_limit N T μ (uniformClockOrder hm hi hd) hm deg sym x (region N x)
    fun r => (eventually_ge_atTop r).mono fun _ hi => region_mono N x hi

theorem uniformClock_lower {V Ω : Type*} [DecidableEq V] [MeasurableSpace Ω]
    {N : V → Finset V} {μ : Measure Ω} [IsProbabilityMeasure μ] {T : V → Ω → ℝ}
    {d : ℕ} {x : V} {a : ℚ} {r : ℕ}
    (deg : ∀ v, (N v).card ≤ d) (sym : ∀ v w, v ∈ N w → w ∈ N v)
    (hm : ∀ v, Measurable (T v)) (hi : iIndepFun T μ)
    (hd : ∀ v, μ.map (T v) = volume.restrict (Set.Icc (0 : ℝ) 1))
    (hlow : ∀ D, region N x r ⊆ D → a ≤ rootProb N x D) :
    (a : ℝ) ≤ μ.real {ω | accepts N T ω x} :=
  ge_of_tendsto (uniformClock_tendsto deg sym hm hi hd x)
    ((eventually_ge_atTop r).mono fun _ hi => by
      exact_mod_cast hlow _ (region_mono N x hi))

theorem uniformClock_ae_stops_after_deletions {V Ω : Type*} [Countable V] [DecidableEq V]
    [MeasurableSpace Ω] {N : V → Finset V} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : V → Ω → ℝ} {d : ℕ}
    (deg : ∀ v, (N v).card ≤ d) (sym : ∀ v w, v ∈ N w → w ∈ N v)
    (hm : ∀ v, Measurable (T v)) (hi : iIndepFun T μ)
    (hd : ∀ v, μ.map (T v) = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    ∀ᵐ ω ∂μ, ∀ x, ∃ n, ∀ M : V → Finset V, (∀ y, M y ⊆ N y) → ¬ falls M T ω n x :=
  ae_stops_after_deletions N T μ (uniformClockOrder hm hi hd) deg sym

end RsaMoments
