module
public import RsaMoments.Enumeration
public import RsaMoments.RateUpper

public section
namespace RsaMoments.GeneralCost
open Finset

def slots (d j : ℕ) := d + (d-1)*j
noncomputable def growth (d : ℕ) : ℝ := ((d:ℝ)-1)^(d-1) / ((d:ℝ)-2)^(d-2)

theorem choose_bound {d : ℕ} (hd : 3 ≤ d) (j : ℕ) :
    ((slots d j).choose j : ℝ) ≤ (((d:ℝ)-1)/(d-2))^d * growth d ^ j := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (d:ℝ)-2 := by linarith
  have he : slots d j = d + (d-2)*j + j := by
    unfold slots
    rw [show d-1 = d-2+1 by omega, add_mul, one_mul, add_assoc]
  have h := single_le_sum (f := fun i => (1:ℝ)^i * ((d:ℝ)-2)^(slots d j-i) *
      ((slots d j).choose i : ℝ)) (fun i _ => by positivity)
      (show j ∈ range (slots d j + 1) by rw [mem_range, he]; omega)
  rw [← add_pow, one_pow, one_mul, show (1:ℝ)+(d-2) = d-1 by ring,
    show slots d j - j = d + (d-2)*j by omega, mul_comm] at h
  unfold growth
  rw [div_pow, div_pow, ← mul_div_mul_comm, ← pow_mul, ← pow_mul,
    ← pow_add, ← pow_add, le_div_iff₀ (by positivity)]
  exact h

theorem layer_bound {V : Type*} [DecidableEq V] (adj : V → Finset V) (root : V)
    {d : ℕ} (hd : 3 ≤ d) (j : ℕ)
    (encode : Finset V → Finset (Fin (slots d j)))
    (decode : Finset (Fin (slots d j)) → Finset V)
    (size : ∀ s ∈ layer adj root j, (encode s).card = j)
    (recover : ∀ s ∈ layer adj root j, decode (encode s) = s) :
    ((layer adj root j).card : ℝ) ≤ (((d:ℝ)-1)/(d-2))^d * growth d ^ j := by
  refine le_trans ?_ (choose_bound hd j)
  have h := card_le_card_of_injOn encode
    (s := layer adj root j) (t := powersetCard j (univ : Finset (Fin (slots d j))))
    (fun s hs => mem_powersetCard.mpr ⟨subset_univ _, size s hs⟩)
    (fun s hs t ht eq => (recover s hs).symm.trans ((congrArg decode eq).trans (recover t ht)))
  simp only [card_powersetCard, card_univ, Fintype.card_fin] at h
  exact_mod_cast h

structure LocalAccess {V : Type*} [DecidableEq V] (adj : V → Finset V) (root : V) where
  name : V → List Bool
  unique : Function.Injective name
  bits : V → ℕ
  C : ℕ
  degree : ℕ
  bound : ∀ j, ∀ s ∈ layer adj root j, ∀ v ∈ s,
    (name v).length + bits v ≤ C * (j+1)^degree

def integralQ (c : ℚ) (N j : ℕ) : ℚ :=
  (1-c^2) * ∑ k ∈ range N, ((k:ℚ)+1)*c^(2*k)/((j:ℚ)+k+1)

theorem tail_block {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (j N m : ℕ) :
    (1-r) * (∑ k ∈ Ico N (N+m), ((k:ℝ)+1)*r^k/((j:ℝ)+k+1)) ≤ r^N := by
  have aux : (1-r) * (∑ k ∈ Ico N (N+m), r^k) = r^N - r^(N+m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, sum_Ico_succ_top (by omega), mul_add, ih, pow_succ]
      ring
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (sub_nonneg.mpr hu))
    (aux.le.trans (sub_le_self _ (by positivity)))
  intro k _
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left (by simp) (by positivity)

end RsaMoments.GeneralCost
