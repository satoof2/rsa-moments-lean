module
public import RsaMoments.CheckedData.Square3B0

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem squareRow1 : Row square {(0, 0), (0, 1)} [1, 6, 44, 376, 3640, 39192, 463128, 5945816, 82267544] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1)} : Shape)) 8
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 7, 58, 548, 5780, 67076, 847264, 11550724]) square_shift (-1, 0) (-1, 0) squareRow7 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 14, 116, 1096, 11560, 134152, 1694528, 23101448]) square_shift (-1, 1) (-1, 1) squareRow6 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 22, 188, 1820, 19596, 231564, 2972908, 41133772]) square_shift (0, -1) (0, -1) squareRow3 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 30, 260, 2544, 27632, 328976, 4251288, 59166096]) square_shift (0, 2) (0, 0) squareRow3 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 37, 318, 3092, 33412, 396052, 5098552, 70716820]) square_shift (1, 0) (0, 0) squareRow4 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 44, 376, 3640, 39192, 463128, 5945816, 82267544]) square_shift (1, 1) (0, 0) squareRow5 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p6 (by decide +kernel)

theorem squareRow2 : Row square {(0, 0), (1, 0)} [1, 6, 44, 376, 3640, 39192, 463128, 5945816, 82267544] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0)} : Shape)) 8
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 8, 72, 724, 8036, 97412, 1278380, 18032324]) square_shift (-1, 0) (-1, 0) squareRow8 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 15, 130, 1272, 13816, 164488, 2125644, 29583048]) square_shift (0, -1) (0, -1) squareRow5 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 22, 188, 1820, 19596, 231564, 2972908, 41133772]) square_shift (0, 1) (0, 0) squareRow4 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 29, 246, 2368, 25376, 298640, 3820172, 52684496]) square_shift (1, -1) (0, 0) squareRow6 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 36, 304, 2916, 31156, 365716, 4667436, 64235220]) square_shift (1, 1) (0, 0) squareRow7 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 44, 376, 3640, 39192, 463128, 5945816, 82267544]) square_shift (2, 0) (0, 0) squareRow8 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p6 (by decide +kernel)

end RsaMoments.Checked
