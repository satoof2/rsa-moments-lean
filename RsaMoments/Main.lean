module
public import RsaMoments.CheckedCounts
public import RsaMoments.Counts
public import RsaMoments.FiniteBounds
public import RsaMoments.ClockBounds
public import RsaMoments.Targets

public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace RsaMoments

theorem square_region_lower (D : Finset Vertex) (h : region square origin 9 ⊆ D) :
    17132383 / 47713050 ≤ rootProb square origin D :=
  square_finite_lower h
    square_count_0 square_count_1 square_count_2 square_count_3 square_count_4
    square_count_5 square_count_6 square_count_7 square_count_8 square_count_9

theorem square_limit_lower :
    ∃ ρ : ℝ, Tendsto (fun i => (rootProb square origin (region square origin i) : ℝ))
      atTop (𝓝 ρ) ∧ (↑(17132383 / 47713050 : ℚ) : ℝ) ≤ ρ ∧ (↑(1 / 3 : ℚ) : ℝ) < (↑(17132383 / 47713050 : ℚ) : ℝ) := by
  obtain ⟨ρ, h⟩ := root_limit square (fun v => (square_card v).le) (fun _ _ => square_symm) origin
  have ht := h (region square origin) fun r =>
    (eventually_ge_atTop r).mono fun _ hi => region_mono square origin hi
  refine ⟨ρ, ht, ge_of_tendsto ht ?_, by exact_mod_cast square_improvement⟩
  exact (eventually_ge_atTop 9).mono fun _ hi => by
    exact_mod_cast square_region_lower _ (region_mono square origin hi)

theorem square_clock_lower {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Vertex → Ω → ℝ}
    (hm : ∀ v, Measurable (T v)) (hi : iIndepFun T μ)
    (hd : ∀ v, μ.map (T v) = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    (↑(17132383 / 47713050 : ℚ) : ℝ) ≤ μ.real {ω | accepts square T ω origin} ∧
      (↑(1 / 3 : ℚ) : ℝ) < (↑(17132383 / 47713050 : ℚ) : ℝ) := by
  refine ⟨?_, by exact_mod_cast square_improvement⟩
  exact uniformClock_lower (fun v => (square_card v).le) (fun _ _ => square_symm)
    hm hi hd square_region_lower

theorem honeycomb_region_lower (D : Finset Vertex) (h : region honeycomb origin 9 ⊆ D) :
    57677 / 152880 ≤ rootProb honeycomb origin D :=
  honeycomb_finite_lower h
    honeycomb_count_0 honeycomb_count_1 honeycomb_count_2 honeycomb_count_3 honeycomb_count_4
    honeycomb_count_5 honeycomb_count_6 honeycomb_count_7 honeycomb_count_8 honeycomb_count_9

theorem honeycomb_limit_lower :
    ∃ ρ : ℝ, Tendsto (fun i => (rootProb honeycomb origin (region honeycomb origin i) : ℝ))
      atTop (𝓝 ρ) ∧ (↑(57677 / 152880 : ℚ) : ℝ) ≤ ρ ∧ (↑(3 / 8 : ℚ) : ℝ) < (↑(57677 / 152880 : ℚ) : ℝ) := by
  obtain ⟨ρ, h⟩ := root_limit honeycomb (fun v => (honeycomb_card v).le) (fun _ _ => honeycomb_symm) origin
  have ht := h (region honeycomb origin) fun r =>
    (eventually_ge_atTop r).mono fun _ hi => region_mono honeycomb origin hi
  refine ⟨ρ, ht, ge_of_tendsto ht ?_, by exact_mod_cast honeycomb_improvement⟩
  exact (eventually_ge_atTop 9).mono fun _ hi => by
    exact_mod_cast honeycomb_region_lower _ (region_mono honeycomb origin hi)

theorem honeycomb_clock_lower {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Vertex → Ω → ℝ}
    (hm : ∀ v, Measurable (T v)) (hi : iIndepFun T μ)
    (hd : ∀ v, μ.map (T v) = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    (↑(57677 / 152880 : ℚ) : ℝ) ≤ μ.real {ω | accepts honeycomb T ω origin} ∧
      (↑(3 / 8 : ℚ) : ℝ) < (↑(57677 / 152880 : ℚ) : ℝ) := by
  refine ⟨?_, by exact_mod_cast honeycomb_improvement⟩
  exact uniformClock_lower (fun v => (honeycomb_card v).le) (fun _ _ => honeycomb_symm)
    hm hi hd honeycomb_region_lower

end RsaMoments
