module
public import RsaMoments.CheckedData.Square2B0

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem squareRow0 : Row square {(0, 0)} [1, 4, 24, 176, 1504, 14560, 156768, 1852512, 23783264, 329070176] := by
  have p0 := start (g := square) (s := ({(0, 0)} : Shape)) 9
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 6, 44, 376, 3640, 39192, 463128, 5945816, 82267544]) square_shift (-1, 0) (-1, 0) squareRow2 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 12, 88, 752, 7280, 78384, 926256, 11891632, 164535088]) square_shift (0, -1) (0, -1) squareRow1 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 18, 132, 1128, 10920, 117576, 1389384, 17837448, 246802632]) square_shift (0, 1) (0, 0) squareRow1 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 24, 176, 1504, 14560, 156768, 1852512, 23783264, 329070176]) square_shift (1, 0) (0, 0) squareRow2 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p4 (by decide +kernel)

end RsaMoments.Checked
