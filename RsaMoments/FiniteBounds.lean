module
public import RsaMoments.Graph
public import RsaMoments.Moments
import all RsaMoments.Greedy
import all RsaMoments.Certificate

public section
namespace RsaMoments

section
variable {V : Type*} [DecidableEq V]

private noncomputable def empiricalSupport (N : V → Finset V) (D : Finset V) (x : V) : Finset ℕ :=
  (orders (D.erase x)).image (J N x)

private noncomputable def empiricalWeight (N : V → Finset V) (D : Finset V) (x : V) (j : ℕ) : ℚ :=
  (((orders (D.erase x)).filter fun l => J N x l = j).card : ℚ) / (orders (D.erase x)).card

private theorem empiricalWeight_nonneg (N : V → Finset V) (D : Finset V) (x : V)
    (j : ℕ) : 0 ≤ empiricalWeight N D x j := by
  unfold empiricalWeight
  positivity

private theorem empiricalWeight_sum (N : V → Finset V) (D : Finset V) (x : V) (f : ℕ → ℚ) :
    ∑ j ∈ empiricalSupport N D x, empiricalWeight N D x j * f j =
    (∑ l ∈ orders (D.erase x), f (J N x l)) / (orders (D.erase x)).card := by
  unfold empiricalSupport empiricalWeight
  rw [← Finset.sum_fiberwise_of_maps_to (t := (orders (D.erase x)).image (J N x))
        (g := J N x) (fun _ h => Finset.mem_image_of_mem _ h),
      Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [div_mul_eq_mul_div]
  congr 1
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun l hl => congrArg f (Finset.mem_filter.mp hl).2.symm

private theorem empirical_reciprocal (N : V → Finset V)
    (sym : ∀ x y, x ∈ N y → y ∈ N x)
    {D : Finset V} {x : V} (hx : x ∈ D) :
    ∑ j ∈ empiricalSupport N D x, empiricalWeight N D x j * Certificate.reciprocal j =
    rootProb N x D := by
  rw [empiricalWeight_sum]
  simpa [Certificate.reciprocal, rootProb, probability] using
    (root_representation N sym hx).symm

private theorem empirical_moment (N : V → Finset V)
    (sym : ∀ x y, x ∈ N y → y ∈ N x)
    {D : Finset V} {x : V} {k i : ℕ} (hik : i ≤ k) (hD : region N x k ⊆ D)
    {c : ℕ} (hc : historyCount N {x} i = c) :
    Certificate.moment (empiricalSupport N D x) (empiricalWeight N D x) i = (c : ℚ) := by
  rw [Certificate.moment, empiricalWeight_sum]
  change factorialMoment N D x i = (c : ℚ)
  rw [factorialMoment_stable N sym ((region_mono N x hik).trans hD), hc]

private theorem mem_of_region_subset (N : V → Finset V) {D : Finset V} {x : V} {k : ℕ}
    (hD : region N x k ⊆ D) : x ∈ D :=
  hD (region_mono N x (Nat.zero_le k) (by simp [region]))

end

theorem square_finite_lower {D : Finset Vertex}
    (hD : region square origin 9 ⊆ D)
    (h0 : historyCount square {origin} 0 = 1)
    (h1 : historyCount square {origin} 1 = 4)
    (h2 : historyCount square {origin} 2 = 24)
    (h3 : historyCount square {origin} 3 = 176)
    (h4 : historyCount square {origin} 4 = 1504)
    (h5 : historyCount square {origin} 5 = 14560)
    (h6 : historyCount square {origin} 6 = 156768)
    (h7 : historyCount square {origin} 7 = 1852512)
    (h8 : historyCount square {origin} 8 = 23783264)
    (h9 : historyCount square {origin} 9 = 329070176) :
    (17132383 : ℚ) / 47713050 ≤ rootProb square origin D := by
  have hx : origin ∈ D := mem_of_region_subset square hD
  rw [← empirical_reciprocal square (fun _ _ => square_symm) hx]
  exact Certificate.square
    (fun j _ => empiricalWeight_nonneg square D origin j)
    ((empirical_moment square (fun _ _ => square_symm) (by omega) hD h0).trans (by norm_num))
    ((empirical_moment square (fun _ _ => square_symm) (by omega) hD h1).trans (by norm_num))
    ((empirical_moment square (fun _ _ => square_symm) (by omega) hD h2).trans (by norm_num))
    ((empirical_moment square (fun _ _ => square_symm) (by omega) hD h3).trans (by norm_num))
    ((empirical_moment square (fun _ _ => square_symm) (by omega) hD h4).trans (by norm_num))
    ((empirical_moment square (fun _ _ => square_symm) (by omega) hD h5).trans (by norm_num))
    ((empirical_moment square (fun _ _ => square_symm) (by omega) hD h6).trans (by norm_num))
    ((empirical_moment square (fun _ _ => square_symm) (by omega) hD h7).trans (by norm_num))
    ((empirical_moment square (fun _ _ => square_symm) (by omega) hD h8).trans (by norm_num))
    ((empirical_moment square (fun _ _ => square_symm) (by omega) hD h9).trans (by norm_num))

theorem honeycomb_finite_lower {D : Finset Vertex}
    (hD : region honeycomb origin 9 ⊆ D)
    (h0 : historyCount honeycomb {origin} 0 = 1)
    (h1 : historyCount honeycomb {origin} 1 = 3)
    (h2 : historyCount honeycomb {origin} 2 = 12)
    (h3 : historyCount honeycomb {origin} 3 = 60)
    (h4 : historyCount honeycomb {origin} 4 = 360)
    (h5 : historyCount honeycomb {origin} 5 = 2472)
    (h6 : historyCount honeycomb {origin} 6 = 18912)
    (h7 : historyCount honeycomb {origin} 7 = 158544)
    (h8 : historyCount honeycomb {origin} 8 = 1437552)
    (h9 : historyCount honeycomb {origin} 9 = 13969680) :
    (57677 : ℚ) / 152880 ≤ rootProb honeycomb origin D := by
  have hx : origin ∈ D := mem_of_region_subset honeycomb hD
  rw [← empirical_reciprocal honeycomb (fun _ _ => honeycomb_symm) hx]
  exact Certificate.honeycomb
    (fun j _ => empiricalWeight_nonneg honeycomb D origin j)
    ((empirical_moment honeycomb (fun _ _ => honeycomb_symm) (by omega) hD h0).trans (by norm_num))
    ((empirical_moment honeycomb (fun _ _ => honeycomb_symm) (by omega) hD h1).trans (by norm_num))
    ((empirical_moment honeycomb (fun _ _ => honeycomb_symm) (by omega) hD h2).trans (by norm_num))
    ((empirical_moment honeycomb (fun _ _ => honeycomb_symm) (by omega) hD h3).trans (by norm_num))
    ((empirical_moment honeycomb (fun _ _ => honeycomb_symm) (by omega) hD h4).trans (by norm_num))
    ((empirical_moment honeycomb (fun _ _ => honeycomb_symm) (by omega) hD h5).trans (by norm_num))
    ((empirical_moment honeycomb (fun _ _ => honeycomb_symm) (by omega) hD h6).trans (by norm_num))
    ((empirical_moment honeycomb (fun _ _ => honeycomb_symm) (by omega) hD h7).trans (by norm_num))
    ((empirical_moment honeycomb (fun _ _ => honeycomb_symm) (by omega) hD h8).trans (by norm_num))
    ((empirical_moment honeycomb (fun _ _ => honeycomb_symm) (by omega) hD h9).trans (by norm_num))

end RsaMoments
