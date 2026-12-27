module
public import Mathlib.Tactic.NormNum

public section
namespace RsaMoments

theorem square_improvement : (1 : ℚ) / 3 < 17132383 / 47713050 := by norm_num

theorem honeycomb_improvement : (3 : ℚ) / 8 < 57677 / 152880 := by norm_num

end RsaMoments
