module
public import RsaMoments.CheckedData.Square6B3

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem squareRow28 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)} [1, 12, 152, 2044, 29212, 443052] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2576, 39416]) square_shift (-1, 0) (-1, 0) squareRow244 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 332, 4690, 70370]) square_shift (-1, 1) (-1, 1) squareRow215 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 486, 6804, 101324]) square_shift (-1, 2) (-1, 2) squareRow201 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 640, 8918, 132278]) square_shift (-1, 3) (-1, 3) squareRow196 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 62, 818, 11494, 171694]) square_shift (-1, 4) (-1, 4) squareRow195 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1022, 14606, 221526]) square_shift (0, -1) (0, -1) squareRow91 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1226, 17718, 271358]) square_shift (0, 5) (0, 0) squareRow91 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 103, 1404, 20294, 310774]) square_shift (1, 0) (0, 0) squareRow92 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1558, 22408, 341728]) square_shift (1, 1) (0, 0) squareRow93 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1712, 24522, 372682]) square_shift (1, 2) (0, 0) squareRow94 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 139, 1866, 26636, 403636]) square_shift (1, 3) (0, 0) squareRow95 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 152, 2044, 29212, 443052]) square_shift (1, 4) (0, 0) squareRow96 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow29 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)} [1, 11, 130, 1652, 22508, 327454] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2114, 30954]) square_shift (-1, 0) (-1, 0) squareRow245 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3830, 54948]) square_shift (-1, 1) (-1, 1) squareRow216 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 418, 5546, 78942]) square_shift (-1, 2) (-1, 2) squareRow202 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 46, 572, 7658, 109806]) square_shift (-1, 3) (-1, 3) squareRow197 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 58, 726, 9772, 140760]) square_shift (0, -1) (0, -1) squareRow93 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 904, 12348, 180176]) square_shift (0, 4) (0, 0) squareRow92 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1058, 14460, 211040]) square_shift (1, -1) (0, 0) squareRow97 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 94, 1188, 16110, 233466]) square_shift (1, 1) (0, 0) squareRow98 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 105, 1320, 17822, 257286]) square_shift (1, 2) (0, 0) squareRow99 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 117, 1474, 19934, 288142]) square_shift (1, 3) (0, 0) squareRow100 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1652, 22508, 327454]) square_shift (2, 0) (0, 0) squareRow101 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow30 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1)} [1, 10, 110, 1322, 17214, 241076] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1716, 23994]) square_shift (-1, 0) (-1, 0) squareRow246 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 244, 3096, 42462]) square_shift (-1, 1) (-1, 1) squareRow217 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 31, 356, 4476, 60930]) square_shift (-1, 2) (-1, 2) squareRow203 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 42, 488, 6192, 84924]) square_shift (-1, 3) (-1, 3) squareRow198 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 54, 642, 8306, 115878]) square_shift (0, -1) (0, -1) squareRow94 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 796, 10420, 146832]) square_shift (0, 4) (0, 0) squareRow93 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 926, 12070, 169258]) square_shift (1, 0) (0, 0) squareRow98 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1036, 13390, 186398]) square_shift (1, 2) (0, 0) squareRow102 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1168, 15102, 210218]) square_shift (1, 3) (0, 0) squareRow103 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1322, 17214, 241076]) square_shift (2, 1) (0, 0) squareRow104 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow31 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (1, 2)} [1, 10, 110, 1322, 17214, 241076] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 2)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1716, 23994]) square_shift (-1, 0) (-1, 0) squareRow247 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 244, 3096, 42462]) square_shift (-1, 1) (-1, 1) squareRow218 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 31, 356, 4476, 60930]) square_shift (-1, 2) (-1, 2) squareRow204 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 42, 488, 6192, 84924]) square_shift (-1, 3) (-1, 3) squareRow199 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 54, 642, 8306, 115878]) square_shift (0, -1) (0, -1) squareRow95 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 796, 10420, 146832]) square_shift (0, 4) (0, 0) squareRow94 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 928, 12132, 170652]) square_shift (1, 0) (0, 0) squareRow99 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1038, 13452, 187792]) square_shift (1, 1) (0, 0) squareRow102 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1168, 15102, 210218]) square_shift (1, 3) (0, 0) squareRow105 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1322, 17214, 241076]) square_shift (2, 2) (0, 0) squareRow106 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow32 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (1, 3)} [1, 11, 130, 1652, 22508, 327454] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 3)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112, 30864]) square_shift (-1, 0) (-1, 0) squareRow248 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3828, 54858]) square_shift (-1, 1) (-1, 1) squareRow219 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 418, 5544, 78852]) square_shift (-1, 2) (-1, 2) squareRow205 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 46, 572, 7658, 109806]) square_shift (-1, 3) (-1, 3) squareRow200 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 750, 10234, 149222]) square_shift (0, -1) (0, -1) squareRow96 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 904, 12348, 180176]) square_shift (0, 4) (0, 0) squareRow95 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1058, 14460, 211032]) square_shift (1, 0) (0, 0) squareRow100 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 94, 1190, 16172, 234852]) square_shift (1, 1) (0, 0) squareRow103 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 105, 1320, 17822, 257278]) square_shift (1, 2) (0, 0) squareRow105 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 117, 1474, 19934, 288142]) square_shift (1, 4) (0, 0) squareRow107 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1652, 22508, 327454]) square_shift (2, 3) (0, 0) squareRow108 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow33 : Row square {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0)} [1, 10, 110, 1320, 17140, 239158] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, -1), (1, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1716, 23994]) square_shift (-1, 0) (-1, 0) squareRow249 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 244, 3094, 42388]) square_shift (-1, 1) (-1, 1) squareRow220 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 32, 376, 4808, 66300]) square_shift (-1, 2) (-1, 2) squareRow206 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 43, 506, 6458, 88726]) square_shift (0, -1) (0, -1) squareRow98 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 660, 8570, 119590]) square_shift (0, 3) (0, 0) squareRow97 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 814, 10682, 150454]) square_shift (1, -2) (0, 0) squareRow109 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 924, 12002, 167594]) square_shift (1, 1) (0, 0) squareRow110 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 88, 1056, 13712, 191340]) square_shift (1, 2) (0, 0) squareRow111 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1188, 15426, 215252]) square_shift (2, -1) (0, 0) squareRow112 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140, 239158]) square_shift (2, 0) (0, 0) squareRow113 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow34 : Row square {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} [1, 9, 90, 990, 11870, 153920] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 110, 1320, 17140]) square_shift (-1, 0) (-1, 0) squareRow250 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 19, 202, 2362, 30032]) square_shift (-1, 1) (-1, 1) squareRow221 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 29, 312, 3680, 47098]) square_shift (-1, 2) (-1, 2) squareRow207 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 39, 422, 5000, 64238]) square_shift (0, -1) (0, -1) squareRow102 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 50, 552, 6650, 86664]) square_shift (0, 3) (0, 0) squareRow98 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 60, 662, 7970, 103804]) square_shift (1, -1) (0, 0) squareRow110 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 70, 770, 9230, 119640]) square_shift (1, 2) (0, 0) squareRow114 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 80, 880, 10550, 136780]) square_shift (2, 0) (0, 0) squareRow115 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 90, 990, 11870, 153920]) square_shift (2, 1) (0, 0) squareRow116 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow35 : Row square {(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)} [1, 10, 110, 1316, 16982, 234896] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 2)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1712, 23820]) square_shift (-1, 0) (-1, 0) squareRow251 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 244, 3086, 42056]) square_shift (-1, 1) (-1, 1) squareRow222 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 32, 376, 4798, 65876]) square_shift (-1, 2) (-1, 2) squareRow208 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 43, 508, 6510, 89696]) square_shift (0, -1) (0, -1) squareRow103 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 54, 640, 8222, 113516]) square_shift (0, 3) (0, 0) squareRow99 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 65, 772, 9932, 137262]) square_shift (1, -1) (0, 0) squareRow111 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 75, 880, 11192, 153098]) square_shift (1, 1) (0, 0) squareRow114 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 86, 1012, 12902, 176844]) square_shift (1, 3) (0, 0) squareRow117 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1164, 14942, 205870]) square_shift (2, 0) (0, 0) squareRow118 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1316, 16982, 234896]) square_shift (2, 2) (0, 0) squareRow119 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow36 : Row square {(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)} [1, 11, 130, 1650, 22420, 324880] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (2, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112, 30858]) square_shift (-1, 0) (-1, 0) squareRow252 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3826, 54764]) square_shift (-1, 1) (-1, 1) squareRow223 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 35, 440, 5936, 85532]) square_shift (-1, 2) (-1, 2) squareRow209 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 47, 594, 8048, 116390]) square_shift (0, -1) (0, -1) squareRow104 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 772, 10622, 155702]) square_shift (0, 3) (0, 0) squareRow101 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 904, 12336, 179608]) square_shift (1, -1) (0, 0) squareRow113 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 81, 1014, 13656, 196748]) square_shift (1, 1) (0, 0) squareRow115 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 93, 1166, 15696, 225774]) square_shift (1, 2) (0, 0) squareRow118 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 105, 1320, 17806, 256542]) square_shift (2, -1) (0, 0) squareRow120 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 117, 1472, 19846, 285568]) square_shift (2, 1) (0, 0) squareRow121 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1650, 22420, 324880]) square_shift (3, 0) (0, 0) squareRow122 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow37 : Row square {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2)} [1, 9, 90, 990, 11870, 153920] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 110, 1318, 17066]) square_shift (-1, 0) (-1, 0) squareRow253 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 19, 202, 2360, 29958]) square_shift (-1, 1) (-1, 1) squareRow224 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 29, 312, 3680, 47098]) square_shift (-1, 2) (-1, 2) squareRow210 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 40, 442, 5330, 69524]) square_shift (0, -1) (0, -1) squareRow105 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 50, 552, 6650, 86664]) square_shift (0, 3) (0, 0) squareRow102 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 60, 660, 7910, 102500]) square_shift (1, 0) (0, 0) squareRow114 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 70, 770, 9230, 119640]) square_shift (1, 3) (0, 0) squareRow123 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 80, 880, 10550, 136780]) square_shift (2, 1) (0, 0) squareRow124 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 90, 990, 11870, 153920]) square_shift (2, 2) (0, 0) squareRow125 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow38 : Row square {(0, 0), (0, 1), (0, 2), (1, 1), (2, 1)} [1, 10, 110, 1322, 17214, 241046] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (2, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1716, 23994]) square_shift (-1, 0) (-1, 0) squareRow254 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 244, 3096, 42462]) square_shift (-1, 1) (-1, 1) squareRow225 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 32, 376, 4812, 66456]) square_shift (-1, 2) (-1, 2) squareRow211 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 530, 6924, 97314]) square_shift (0, -1) (0, -1) squareRow106 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 684, 9036, 128172]) square_shift (0, 3) (0, 0) squareRow104 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 794, 10356, 145312]) square_shift (1, 0) (0, 0) squareRow116 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 904, 11676, 162452]) square_shift (1, 2) (0, 0) squareRow124 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1036, 13388, 186272]) square_shift (2, 0) (0, 0) squareRow126 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1168, 15100, 210092]) square_shift (2, 2) (0, 0) squareRow127 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1322, 17214, 241046]) square_shift (3, 1) (0, 0) squareRow128 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow39 : Row square {(0, 0), (0, 1), (0, 2), (1, 2), (1, 3)} [1, 10, 110, 1320, 17140, 239158] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 2), (1, 3)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1714, 23912]) square_shift (-1, 0) (-1, 0) squareRow255 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 244, 3092, 42306]) square_shift (-1, 1) (-1, 1) squareRow226 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 32, 376, 4808, 66300]) square_shift (-1, 2) (-1, 2) squareRow212 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 530, 6920, 97164]) square_shift (0, -1) (0, -1) squareRow107 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 660, 8570, 119590]) square_shift (0, 3) (0, 0) squareRow105 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 792, 10280, 143336]) square_shift (1, 0) (0, 0) squareRow117 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 902, 11600, 160476]) square_shift (1, 1) (0, 0) squareRow123 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 88, 1056, 13712, 191340]) square_shift (1, 4) (0, 0) squareRow129 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1188, 15426, 215246]) square_shift (2, 2) (0, 0) squareRow130 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140, 239158]) square_shift (2, 3) (0, 0) squareRow131 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow40 : Row square {(0, 0), (0, 1), (0, 2), (1, 2), (2, 2)} [1, 11, 130, 1650, 22420, 324880] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 2), (2, 2)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2110, 30768]) square_shift (-1, 0) (-1, 0) squareRow256 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3824, 54674]) square_shift (-1, 1) (-1, 1) squareRow227 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 35, 440, 5936, 85532]) square_shift (-1, 2) (-1, 2) squareRow213 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 618, 8510, 124844]) square_shift (0, -1) (0, -1) squareRow108 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 772, 10622, 155702]) square_shift (0, 3) (0, 0) squareRow106 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 924, 12662, 184728]) square_shift (1, 0) (0, 0) squareRow119 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 82, 1034, 13982, 201868]) square_shift (1, 1) (0, 0) squareRow125 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 93, 1166, 15696, 225774]) square_shift (1, 3) (0, 0) squareRow130 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 105, 1318, 17736, 254800]) square_shift (2, 1) (0, 0) squareRow132 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 117, 1472, 19846, 285568]) square_shift (2, 3) (0, 0) squareRow133 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1650, 22420, 324880]) square_shift (3, 2) (0, 0) squareRow134 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow41 : Row square {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0)} [1, 10, 110, 1320, 17140, 239158] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, -2), (1, -1), (1, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1714, 23906]) square_shift (-1, 0) (-1, 0) squareRow257 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 264, 3428, 47818]) square_shift (-1, 1) (-1, 1) squareRow228 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 396, 5138, 71564]) square_shift (0, -2) (0, -2) squareRow188 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 43, 506, 6458, 88704]) square_shift (0, -1) (0, -1) squareRow110 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 660, 8570, 119568]) square_shift (0, 2) (0, 0) squareRow109 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 814, 10682, 150432]) square_shift (1, -3) (0, 0) squareRow136 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 944, 12332, 172858]) square_shift (1, 1) (0, 0) squareRow137 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1076, 14046, 196770]) square_shift (2, -2) (0, 0) squareRow138 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1188, 15424, 215164]) square_shift (2, -1) (0, 0) squareRow139 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140, 239158]) square_shift (2, 0) (0, 0) squareRow140 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow42 : Row square {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1)} [1, 9, 90, 990, 11870, 153920] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 110, 1320, 17140]) square_shift (-1, 0) (-1, 0) squareRow258 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 20, 220, 2640, 34280]) square_shift (-1, 1) (-1, 1) squareRow229 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 30, 328, 3900, 50116]) square_shift (0, -1) (0, -1) squareRow114 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 40, 438, 5220, 67256]) square_shift (0, 2) (0, 0) squareRow110 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 51, 568, 6870, 89682]) square_shift (1, -2) (0, 0) squareRow137 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 61, 678, 8190, 106822]) square_shift (1, 2) (0, 0) squareRow141 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 71, 788, 9508, 123888]) square_shift (2, -1) (0, 0) squareRow142 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 80, 880, 10550, 136780]) square_shift (2, 0) (0, 0) squareRow143 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 90, 990, 11870, 153920]) square_shift (2, 1) (0, 0) squareRow144 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow43 : Row square {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1)} [1, 9, 92, 1042, 12892, 172524] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 112, 1378, 18394]) square_shift (-1, 0) (-1, 0) squareRow259 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 20, 224, 2754, 36714]) square_shift (-1, 1) (-1, 1) squareRow230 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 30, 334, 4074, 53854]) square_shift (0, -1) (0, -1) squareRow115 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 41, 466, 5788, 77766]) square_shift (0, 2) (0, 0) squareRow112 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 51, 578, 7166, 96160]) square_shift (1, -2) (0, 0) squareRow139 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 61, 688, 8484, 113226]) square_shift (1, 1) (0, 0) squareRow142 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 71, 800, 9860, 131546]) square_shift (2, -2) (0, 0) squareRow145 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 81, 910, 11178, 148612]) square_shift (2, 0) (0, 0) squareRow146 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 92, 1042, 12892, 172524]) square_shift (3, -1) (0, 0) squareRow147 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow44 : Row square {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0)} [1, 9, 92, 1044, 12958, 174090] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 112, 1380, 18468]) square_shift (-1, 0) (-1, 0) squareRow260 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 20, 224, 2758, 36862]) square_shift (-1, 1) (-1, 1) squareRow231 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 30, 334, 4078, 54002]) square_shift (0, -1) (0, -1) squareRow116 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 41, 466, 5792, 77908]) square_shift (0, 2) (0, 0) squareRow113 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 52, 598, 7508, 101902]) square_shift (1, -2) (0, 0) squareRow140 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 61, 690, 8550, 114794]) square_shift (1, 1) (0, 0) squareRow143 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 71, 800, 9868, 131860]) square_shift (2, -1) (0, 0) squareRow146 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 81, 912, 11242, 150096]) square_shift (2, 1) (0, 0) squareRow148 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 92, 1044, 12958, 174090]) square_shift (3, 0) (0, 0) squareRow149 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow45 : Row square {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)} [1, 9, 90, 990, 11870, 153920] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 110, 1320, 17140]) square_shift (-1, 0) (-1, 0) squareRow261 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 20, 220, 2640, 34280]) square_shift (-1, 1) (-1, 1) squareRow232 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 30, 330, 3960, 51420]) square_shift (0, -1) (0, -1) squareRow123 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 40, 438, 5220, 67256]) square_shift (0, 2) (0, 0) squareRow114 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 50, 548, 6540, 84396]) square_shift (1, -1) (0, 0) squareRow141 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 61, 678, 8190, 106822]) square_shift (1, 3) (0, 0) squareRow150 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 71, 788, 9510, 123962]) square_shift (2, 0) (0, 0) squareRow151 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 80, 880, 10552, 136854]) square_shift (2, 1) (0, 0) squareRow152 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 90, 990, 11870, 153920]) square_shift (2, 2) (0, 0) squareRow153 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow46 : Row square {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)} [1, 9, 90, 990, 11870, 153920] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 110, 1320, 17140]) square_shift (-1, 0) (-1, 0) squareRow262 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 20, 220, 2640, 34280]) square_shift (-1, 1) (-1, 1) squareRow233 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 30, 330, 3960, 51420]) square_shift (0, -1) (0, -1) squareRow124 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 40, 440, 5280, 68560]) square_shift (0, 2) (0, 0) squareRow115 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 49, 532, 6322, 81452]) square_shift (1, -1) (0, 0) squareRow143 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 59, 642, 7642, 98592]) square_shift (1, 2) (0, 0) squareRow151 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 69, 752, 8960, 115658]) square_shift (2, -1) (0, 0) squareRow154 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 79, 860, 10220, 131494]) square_shift (2, 1) (0, 0) squareRow155 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 90, 990, 11870, 153920]) square_shift (3, 0) (0, 0) squareRow156 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow47 : Row square {(0, 0), (0, 1), (1, 0), (1, 1), (2, 1)} [1, 9, 90, 990, 11870, 153920] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 110, 1320, 17140]) square_shift (-1, 0) (-1, 0) squareRow263 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 20, 220, 2640, 34280]) square_shift (-1, 1) (-1, 1) squareRow234 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 30, 330, 3960, 51420]) square_shift (0, -1) (0, -1) squareRow125 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 40, 440, 5280, 68560]) square_shift (0, 2) (0, 0) squareRow116 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 50, 550, 6600, 85700]) square_shift (1, -1) (0, 0) squareRow144 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 59, 642, 7642, 98592]) square_shift (1, 2) (0, 0) squareRow152 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 69, 750, 8902, 114428]) square_shift (2, 0) (0, 0) squareRow155 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 79, 860, 10220, 131494]) square_shift (2, 2) (0, 0) squareRow157 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 90, 990, 11870, 153920]) square_shift (3, 1) (0, 0) squareRow158 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow48 : Row square {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0)} [1, 10, 110, 1320, 17140, 239120] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (2, -1), (2, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1716, 23994]) square_shift (-1, 0) (-1, 0) squareRow264 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 264, 3430, 47906]) square_shift (-1, 1) (-1, 1) squareRow235 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 396, 5142, 71726]) square_shift (0, -1) (0, -1) squareRow126 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 550, 7252, 102494]) square_shift (0, 2) (0, 0) squareRow120 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 660, 8570, 119560]) square_shift (1, -1) (0, 0) squareRow146 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 65, 770, 9888, 136626]) square_shift (1, 1) (0, 0) squareRow154 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 924, 11998, 167394]) square_shift (2, -2) (0, 0) squareRow159 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 88, 1056, 13710, 191214]) square_shift (2, 1) (0, 0) squareRow160 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1188, 15424, 215126]) square_shift (3, -1) (0, 0) squareRow161 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140, 239120]) square_shift (3, 0) (0, 0) squareRow162 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow49 : Row square {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)} [1, 10, 110, 1316, 16982, 234896] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1712, 23820]) square_shift (-1, 0) (-1, 0) squareRow265 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 264, 3422, 47566]) square_shift (-1, 1) (-1, 1) squareRow236 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 396, 5134, 71386]) square_shift (0, -1) (0, -1) squareRow127 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 548, 7174, 100412]) square_shift (0, 2) (0, 0) squareRow121 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 660, 8548, 118648]) square_shift (1, -1) (0, 0) squareRow148 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 65, 768, 9808, 134484]) square_shift (1, 1) (0, 0) squareRow155 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 900, 11520, 158304]) square_shift (2, -1) (0, 0) squareRow160 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 88, 1052, 13560, 187330]) square_shift (2, 2) (0, 0) squareRow163 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1184, 15272, 211150]) square_shift (3, 0) (0, 0) squareRow164 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1316, 16982, 234896]) square_shift (3, 1) (0, 0) squareRow165 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow50 : Row square {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0)} [1, 11, 130, 1652, 22508, 327454] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2114, 30954]) square_shift (-1, 0) (-1, 0) squareRow266 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 308, 4226, 61818]) square_shift (-1, 1) (-1, 1) squareRow237 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 462, 6340, 92772]) square_shift (0, -1) (0, -1) squareRow128 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 640, 8914, 132084]) square_shift (0, 2) (0, 0) squareRow122 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 772, 10630, 156078]) square_shift (1, -1) (0, 0) squareRow149 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 902, 12280, 178504]) square_shift (1, 1) (0, 0) squareRow156 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 82, 1034, 13996, 202498]) square_shift (2, -1) (0, 0) squareRow162 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 93, 1166, 15708, 226318]) square_shift (2, 1) (0, 0) squareRow164 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 105, 1320, 17820, 257182]) square_shift (3, -1) (0, 0) squareRow166 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 117, 1474, 19932, 288038]) square_shift (3, 1) (0, 0) squareRow167 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1652, 22508, 327454]) square_shift (4, 0) (0, 0) squareRow168 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow51 : Row square {(0, 0), (0, 1), (1, 1), (1, 2), (1, 3)} [1, 10, 110, 1320, 17140, 239158] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (1, 3)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1714, 23912]) square_shift (-1, 0) (-1, 0) squareRow267 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 264, 3428, 47818]) square_shift (-1, 1) (-1, 1) squareRow238 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 418, 5540, 78682]) square_shift (0, -1) (0, -1) squareRow129 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 528, 6860, 95822]) square_shift (0, 2) (0, 0) squareRow123 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 660, 8570, 119568]) square_shift (0, 3) (0, 0) squareRow135 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 790, 10220, 141994]) square_shift (1, 0) (0, 0) squareRow150 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 944, 12332, 172858]) square_shift (1, 4) (0, 0) squareRow169 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1076, 14048, 196852]) square_shift (2, 1) (0, 0) squareRow170 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1188, 15426, 215246]) square_shift (2, 2) (0, 0) squareRow171 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140, 239158]) square_shift (2, 3) (0, 0) squareRow172 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow52 : Row square {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1)} [1, 9, 92, 1044, 12958, 174090] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 112, 1378, 18394]) square_shift (-1, 0) (-1, 0) squareRow268 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 20, 224, 2758, 36862]) square_shift (-1, 1) (-1, 1) squareRow239 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 31, 356, 4472, 60768]) square_shift (0, -1) (0, -1) squareRow130 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 41, 466, 5792, 77908]) square_shift (0, 2) (0, 0) squareRow124 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 50, 558, 6834, 90800]) square_shift (1, 0) (0, 0) squareRow152 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 61, 690, 8550, 114794]) square_shift (1, 3) (0, 0) squareRow170 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 71, 802, 9924, 133030]) square_shift (2, 0) (0, 0) squareRow173 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 81, 912, 11242, 150096]) square_shift (2, 2) (0, 0) squareRow174 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 92, 1044, 12958, 174090]) square_shift (3, 1) (0, 0) squareRow175 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow53 : Row square {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)} [1, 9, 92, 1042, 12892, 172524] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 112, 1376, 18320]) square_shift (-1, 0) (-1, 0) squareRow269 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 20, 224, 2754, 36714]) square_shift (-1, 1) (-1, 1) squareRow240 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 31, 356, 4468, 60626]) square_shift (0, -1) (0, -1) squareRow131 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 41, 466, 5788, 77766]) square_shift (0, 2) (0, 0) squareRow125 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 51, 576, 7106, 94832]) square_shift (1, 0) (0, 0) squareRow153 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 61, 688, 8484, 113226]) square_shift (1, 3) (0, 0) squareRow171 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 71, 798, 9802, 130292]) square_shift (2, 1) (0, 0) squareRow174 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 81, 910, 11178, 148612]) square_shift (2, 3) (0, 0) squareRow176 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 92, 1042, 12892, 172524]) square_shift (3, 2) (0, 0) squareRow177 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow54 : Row square {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1)} [1, 10, 110, 1316, 16982, 234896] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1710, 23746]) square_shift (-1, 0) (-1, 0) squareRow270 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 264, 3422, 47566]) square_shift (-1, 1) (-1, 1) squareRow241 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 416, 5462, 76592]) square_shift (0, -1) (0, -1) squareRow132 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 548, 7174, 100412]) square_shift (0, 2) (0, 0) squareRow126 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 656, 8434, 116248]) square_shift (1, 0) (0, 0) squareRow155 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 65, 768, 9808, 134484]) square_shift (1, 2) (0, 0) squareRow173 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 920, 11848, 163510]) square_shift (2, -1) (0, 0) squareRow178 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 88, 1052, 13560, 187330]) square_shift (2, 2) (0, 0) squareRow179 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1184, 15270, 211076]) square_shift (3, 0) (0, 0) squareRow180 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1316, 16982, 234896]) square_shift (3, 1) (0, 0) squareRow181 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow55 : Row square {(0, 0), (0, 1), (1, 1), (2, 1), (2, 2)} [1, 10, 110, 1320, 17140, 239120] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (2, 2)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1714, 23912]) square_shift (-1, 0) (-1, 0) squareRow271 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 264, 3430, 47906]) square_shift (-1, 1) (-1, 1) squareRow242 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 418, 5540, 78674]) square_shift (0, -1) (0, -1) squareRow133 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 550, 7252, 102494]) square_shift (0, 2) (0, 0) squareRow127 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 660, 8570, 119560]) square_shift (1, 0) (0, 0) squareRow157 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 65, 770, 9888, 136626]) square_shift (1, 2) (0, 0) squareRow174 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 902, 11600, 160446]) square_shift (2, 0) (0, 0) squareRow179 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 88, 1056, 13710, 191214]) square_shift (2, 3) (0, 0) squareRow182 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1188, 15426, 215208]) square_shift (3, 1) (0, 0) squareRow183 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140, 239120]) square_shift (3, 2) (0, 0) squareRow184 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow56 : Row square {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1)} [1, 11, 130, 1652, 22508, 327454] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112, 30864]) square_shift (-1, 0) (-1, 0) squareRow272 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 308, 4226, 61818]) square_shift (-1, 1) (-1, 1) squareRow243 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 486, 6800, 101130]) square_shift (0, -1) (0, -1) squareRow134 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 640, 8914, 132084]) square_shift (0, 2) (0, 0) squareRow128 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 770, 10564, 154510]) square_shift (1, 0) (0, 0) squareRow158 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 902, 12280, 178504]) square_shift (1, 2) (0, 0) squareRow175 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 82, 1034, 13992, 202324]) square_shift (2, 0) (0, 0) squareRow181 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 93, 1166, 15708, 226318]) square_shift (2, 2) (0, 0) squareRow183 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 105, 1320, 17820, 257174]) square_shift (3, 0) (0, 0) squareRow185 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 117, 1474, 19932, 288038]) square_shift (3, 2) (0, 0) squareRow186 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1652, 22508, 327454]) square_shift (4, 1) (0, 0) squareRow187 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow57 : Row square {(0, 0), (0, 2), (1, 0), (1, 1), (1, 2)} [1, 10, 110, 1316, 16982, 234896] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 2), (1, 0), (1, 1), (1, 2)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 152, 2040, 29026]) square_shift (-1, 0) (-1, 0) squareRow273 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 304, 4080, 58052]) square_shift (-1, 2) (-1, 2) squareRow214 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 35, 436, 5790, 81798]) square_shift (0, -1) (0, -1) squareRow135 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 544, 7050, 97634]) square_shift (0, 1) (0, 0) squareRow114 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 676, 8760, 121380]) square_shift (0, 3) (0, 0) squareRow188 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 808, 10472, 145200]) square_shift (1, -1) (0, 0) squareRow189 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 940, 12184, 169020]) square_shift (1, 3) (0, 0) squareRow190 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1072, 13896, 192840]) square_shift (2, 0) (0, 0) squareRow191 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1184, 15270, 211076]) square_shift (2, 1) (0, 0) squareRow192 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1316, 16982, 234896]) square_shift (2, 2) (0, 0) squareRow193 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow58 : Row square {(0, 0), (1, -3), (1, -2), (1, -1), (1, 0)} [1, 11, 130, 1652, 22508, 327454] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -3), (1, -2), (1, -1), (1, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2574, 39312]) square_shift (-1, 0) (-1, 0) squareRow274 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 332, 4686, 70168]) square_shift (0, -3) (0, -3) squareRow194 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 464, 6398, 93988]) square_shift (0, -2) (0, -2) squareRow189 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 47, 594, 8048, 116414]) square_shift (0, -1) (0, -1) squareRow137 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 748, 10160, 147278]) square_shift (0, 1) (0, 0) squareRow136 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 926, 12736, 186694]) square_shift (1, -4) (0, 0) squareRow195 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1080, 14850, 217648]) square_shift (1, 1) (0, 0) squareRow196 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1234, 16962, 248512]) square_shift (2, -3) (0, 0) squareRow197 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1366, 18678, 272506]) square_shift (2, -2) (0, 0) squareRow198 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 118, 1498, 20394, 296500]) square_shift (2, -1) (0, 0) squareRow199 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1652, 22508, 327454]) square_shift (2, 0) (0, 0) squareRow200 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow59 : Row square {(0, 0), (1, -2), (1, -1), (1, 0), (1, 1)} [1, 10, 110, 1322, 17214, 241076] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (1, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112, 30858]) square_shift (-1, 0) (-1, 0) squareRow275 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3824, 54678]) square_shift (0, -2) (0, -2) squareRow190 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 396, 5144, 71818]) square_shift (0, -1) (0, -1) squareRow141 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 526, 6794, 94244]) square_shift (0, 1) (0, 0) squareRow137 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 680, 8908, 125198]) square_shift (1, -3) (0, 0) squareRow196 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 68, 834, 11022, 156152]) square_shift (1, 2) (0, 0) squareRow201 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 79, 966, 12738, 180146]) square_shift (2, -2) (0, 0) squareRow202 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1078, 14118, 198614]) square_shift (2, -1) (0, 0) squareRow203 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1190, 15498, 217082]) square_shift (2, 0) (0, 0) squareRow204 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1322, 17214, 241076]) square_shift (2, 1) (0, 0) squareRow205 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow60 : Row square {(0, 0), (1, -2), (1, -1), (1, 0), (2, -2)} [1, 10, 110, 1320, 17140, 239120] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -2)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2110, 30768]) square_shift (-1, 0) (-1, 0) squareRow276 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3822, 54588]) square_shift (0, -2) (0, -2) squareRow191 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 396, 5140, 71654]) square_shift (0, -1) (0, -1) squareRow142 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 528, 6854, 95566]) square_shift (0, 1) (0, 0) squareRow138 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 660, 8570, 119560]) square_shift (1, -3) (0, 0) squareRow198 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 792, 10286, 143554]) square_shift (1, 1) (0, 0) squareRow202 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 924, 12000, 167466]) square_shift (2, -3) (0, 0) squareRow206 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1034, 13318, 184532]) square_shift (2, -1) (0, 0) squareRow207 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1166, 15030, 208352]) square_shift (2, 0) (0, 0) squareRow208 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140, 239120]) square_shift (3, -2) (0, 0) squareRow209 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow61 : Row square {(0, 0), (1, -2), (1, -1), (1, 0), (2, -1)} [1, 9, 92, 1044, 12958, 174090] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1714, 23906]) square_shift (-1, 0) (-1, 0) squareRow277 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 244, 3088, 42142]) square_shift (0, -2) (0, -2) squareRow192 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 30, 336, 4130, 55034]) square_shift (0, -1) (0, -1) squareRow143 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 40, 448, 5508, 73428]) square_shift (0, 1) (0, 0) squareRow139 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 51, 580, 7224, 97422]) square_shift (1, -3) (0, 0) squareRow199 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 61, 692, 8604, 115890]) square_shift (1, 1) (0, 0) squareRow203 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 71, 802, 9922, 132956]) square_shift (2, -2) (0, 0) squareRow207 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 81, 912, 11242, 150096]) square_shift (2, 0) (0, 0) squareRow210 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 92, 1044, 12958, 174090]) square_shift (3, -1) (0, 0) squareRow211 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow62 : Row square {(0, 0), (1, -2), (1, -1), (1, 0), (2, 0)} [1, 10, 110, 1322, 17214, 241046] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112, 30858]) square_shift (-1, 0) (-1, 0) squareRow278 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3824, 54678]) square_shift (0, -2) (0, -2) squareRow193 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 396, 5144, 71818]) square_shift (0, -1) (0, -1) squareRow144 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 528, 6860, 95812]) square_shift (0, 1) (0, 0) squareRow140 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 682, 8974, 126766]) square_shift (1, -3) (0, 0) squareRow200 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 794, 10354, 145234]) square_shift (1, 1) (0, 0) squareRow204 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 926, 12066, 169054]) square_shift (2, -2) (0, 0) squareRow208 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1036, 13386, 186194]) square_shift (2, -1) (0, 0) squareRow210 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1168, 15102, 210188]) square_shift (2, 1) (0, 0) squareRow212 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1322, 17214, 241046]) square_shift (3, 0) (0, 0) squareRow213 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow63 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2)} [1, 10, 110, 1322, 17214, 241076] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112, 30858]) square_shift (-1, 0) (-1, 0) squareRow279 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 284, 3762, 53284]) square_shift (0, -1) (0, -1) squareRow150 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 394, 5082, 70424]) square_shift (0, 1) (0, 0) squareRow141 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 526, 6794, 94244]) square_shift (0, 2) (0, 0) squareRow189 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 680, 8908, 125198]) square_shift (1, -2) (0, 0) squareRow201 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 68, 834, 11022, 156152]) square_shift (1, 3) (0, 0) squareRow215 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 79, 966, 12738, 180146]) square_shift (2, -1) (0, 0) squareRow216 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1078, 14118, 198614]) square_shift (2, 0) (0, 0) squareRow217 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1190, 15498, 217082]) square_shift (2, 1) (0, 0) squareRow218 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1322, 17214, 241076]) square_shift (2, 2) (0, 0) squareRow219 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow64 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, -1)} [1, 9, 92, 1044, 12958, 174090] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1716, 23994]) square_shift (-1, 0) (-1, 0) squareRow280 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 242, 3036, 41134]) square_shift (0, -1) (0, -1) squareRow151 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 31, 352, 4354, 58200]) square_shift (0, 1) (0, 0) squareRow142 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 41, 464, 5734, 76668]) square_shift (1, -2) (0, 0) squareRow203 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 52, 596, 7450, 100662]) square_shift (1, 2) (0, 0) squareRow216 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 62, 708, 8828, 119056]) square_shift (2, -2) (0, 0) squareRow220 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 71, 800, 9870, 131948]) square_shift (2, 0) (0, 0) squareRow221 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 81, 912, 11244, 150184]) square_shift (2, 1) (0, 0) squareRow222 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 92, 1044, 12958, 174090]) square_shift (3, -1) (0, 0) squareRow223 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow65 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, 0)} [1, 8, 76, 816, 9688, 125440] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 112, 1380, 18468]) square_shift (-1, 0) (-1, 0) squareRow281 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 19, 204, 2422, 31360]) square_shift (0, -1) (0, -1) squareRow152 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 28, 296, 3464, 44252]) square_shift (0, 1) (0, 0) squareRow143 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 38, 408, 4844, 62720]) square_shift (1, -2) (0, 0) squareRow204 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 48, 520, 6224, 81188]) square_shift (1, 2) (0, 0) squareRow217 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 57, 612, 7266, 94080]) square_shift (2, -1) (0, 0) squareRow221 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 66, 704, 8308, 106972]) square_shift (2, 1) (0, 0) squareRow224 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 76, 816, 9688, 125440]) square_shift (3, 0) (0, 0) squareRow225 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem squareRow66 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, 1)} [1, 9, 92, 1044, 12958, 174090] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1716, 23994]) square_shift (-1, 0) (-1, 0) squareRow282 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 242, 3034, 41060]) square_shift (0, -1) (0, -1) squareRow153 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 31, 352, 4354, 58200]) square_shift (0, 1) (0, 0) squareRow144 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 42, 484, 6070, 82194]) square_shift (1, -2) (0, 0) squareRow205 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 52, 596, 7450, 100662]) square_shift (1, 2) (0, 0) squareRow218 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 62, 708, 8824, 118898]) square_shift (2, -1) (0, 0) squareRow222 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 71, 800, 9866, 131790]) square_shift (2, 0) (0, 0) squareRow224 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 81, 912, 11244, 150184]) square_shift (2, 2) (0, 0) squareRow226 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 92, 1044, 12958, 174090]) square_shift (3, 1) (0, 0) squareRow227 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow67 : Row square {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1)} [1, 9, 92, 1042, 12892, 172524] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1714, 23912]) square_shift (-1, 0) (-1, 0) squareRow283 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 242, 3032, 40978]) square_shift (0, -1) (0, -1) squareRow154 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 31, 354, 4408, 59298]) square_shift (0, 1) (0, 0) squareRow145 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 41, 464, 5726, 76364]) square_shift (1, -2) (0, 0) squareRow207 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 51, 576, 7104, 94758]) square_shift (1, 1) (0, 0) squareRow220 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 62, 708, 8818, 118670]) square_shift (2, -3) (0, 0) squareRow228 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 72, 818, 10138, 135810]) square_shift (2, 0) (0, 0) squareRow229 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 82, 930, 11514, 154130]) square_shift (3, -2) (0, 0) squareRow230 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 92, 1042, 12892, 172524]) square_shift (3, -1) (0, 0) squareRow231 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow68 : Row square {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0)} [1, 9, 90, 990, 11870, 153920] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 130, 1650, 22426]) square_shift (-1, 0) (-1, 0) squareRow284 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 238, 2910, 38262]) square_shift (0, -1) (0, -1) squareRow155 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 31, 348, 4228, 55328]) square_shift (0, 1) (0, 0) squareRow146 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 41, 458, 5548, 72468]) square_shift (1, -2) (0, 0) squareRow210 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 50, 550, 6590, 85360]) square_shift (1, 1) (0, 0) squareRow221 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 60, 660, 7910, 102500]) square_shift (2, -2) (0, 0) squareRow229 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 70, 770, 9230, 119640]) square_shift (2, 1) (0, 0) squareRow232 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 80, 880, 10550, 136780]) square_shift (3, -1) (0, 0) squareRow233 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 90, 990, 11870, 153920]) square_shift (3, 0) (0, 0) squareRow234 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow69 : Row square {(0, 0), (1, -1), (1, 0), (2, -1), (3, -1)} [1, 10, 110, 1320, 17140, 239158] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (3, -1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112, 30864]) square_shift (-1, 0) (-1, 0) squareRow285 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 284, 3762, 53290]) square_shift (0, -1) (0, -1) squareRow156 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 416, 5476, 77202]) square_shift (0, 1) (0, 0) squareRow147 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 548, 7192, 101196]) square_shift (1, -2) (0, 0) squareRow211 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 680, 8906, 125102]) square_shift (1, 1) (0, 0) squareRow223 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 792, 10284, 143496]) square_shift (2, -2) (0, 0) squareRow231 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 902, 11604, 160636]) square_shift (2, 0) (0, 0) squareRow233 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1034, 13318, 184548]) square_shift (3, -2) (0, 0) squareRow235 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1166, 15028, 208294]) square_shift (3, 0) (0, 0) squareRow236 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140, 239158]) square_shift (4, -1) (0, 0) squareRow237 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow70 : Row square {(0, 0), (1, -1), (1, 0), (2, 0), (2, 1)} [1, 9, 92, 1044, 12958, 174090] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (2, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1716, 23994]) square_shift (-1, 0) (-1, 0) squareRow286 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 242, 3034, 41060]) square_shift (0, -1) (0, -1) squareRow157 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 31, 354, 4408, 59296]) square_shift (0, 1) (0, 0) squareRow148 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 42, 486, 6124, 83290]) square_shift (1, -2) (0, 0) squareRow212 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 51, 578, 7166, 96182]) square_shift (1, 1) (0, 0) squareRow224 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 61, 688, 8486, 113322]) square_shift (2, -1) (0, 0) squareRow232 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 72, 820, 10200, 137228]) square_shift (2, 2) (0, 0) squareRow238 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 82, 932, 11580, 155696]) square_shift (3, 0) (0, 0) squareRow239 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 92, 1044, 12958, 174090]) square_shift (3, 1) (0, 0) squareRow240 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow71 : Row square {(0, 0), (1, -1), (1, 0), (2, 0), (3, 0)} [1, 10, 110, 1322, 17214, 241076] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (3, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2114, 30954]) square_shift (-1, 0) (-1, 0) squareRow287 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 284, 3764, 53380]) square_shift (0, -1) (0, -1) squareRow158 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 416, 5480, 77374]) square_shift (0, 1) (0, 0) squareRow149 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 46, 570, 7592, 108232]) square_shift (1, -2) (0, 0) squareRow213 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 682, 8972, 126700]) square_shift (1, 1) (0, 0) squareRow225 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 792, 10292, 143840]) square_shift (2, -1) (0, 0) squareRow234 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 904, 11672, 162308]) square_shift (2, 1) (0, 0) squareRow239 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1036, 13384, 186128]) square_shift (3, -1) (0, 0) squareRow241 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1168, 15100, 210122]) square_shift (3, 1) (0, 0) squareRow242 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1322, 17214, 241076]) square_shift (4, 0) (0, 0) squareRow243 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow72 : Row square {(0, 0), (1, 0), (1, 1), (1, 2), (1, 3)} [1, 11, 130, 1652, 22508, 327454] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (1, 3)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2574, 39312]) square_shift (-1, 0) (-1, 0) squareRow288 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 332, 4686, 70176]) square_shift (0, -1) (0, -1) squareRow169 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 462, 6336, 92602]) square_shift (0, 1) (0, 0) squareRow150 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 47, 594, 8048, 116422]) square_shift (0, 2) (0, 0) squareRow190 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 748, 10160, 147278]) square_shift (0, 3) (0, 0) squareRow194 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 902, 12274, 178232]) square_shift (1, -1) (0, 0) squareRow215 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1080, 14850, 217648]) square_shift (1, 4) (0, 0) squareRow244 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1234, 16964, 248602]) square_shift (2, 0) (0, 0) squareRow245 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1366, 18680, 272596]) square_shift (2, 1) (0, 0) squareRow246 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 118, 1498, 20396, 296590]) square_shift (2, 2) (0, 0) squareRow247 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1652, 22508, 327454]) square_shift (2, 3) (0, 0) squareRow248 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow73 : Row square {(0, 0), (1, 0), (1, 1), (1, 2), (2, 0)} [1, 10, 110, 1322, 17214, 241046] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (2, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112, 30858]) square_shift (-1, 0) (-1, 0) squareRow289 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3828, 54852]) square_shift (0, -1) (0, -1) squareRow170 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 396, 5148, 71992]) square_shift (0, 1) (0, 0) squareRow151 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 528, 6860, 95812]) square_shift (0, 2) (0, 0) squareRow191 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 54, 640, 8240, 114280]) square_shift (1, -1) (0, 0) squareRow217 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 794, 10354, 145234]) square_shift (1, 3) (0, 0) squareRow245 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 926, 12070, 169228]) square_shift (2, -1) (0, 0) squareRow249 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1036, 13390, 186368]) square_shift (2, 1) (0, 0) squareRow250 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1168, 15102, 210188]) square_shift (2, 2) (0, 0) squareRow251 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1322, 17214, 241046]) square_shift (3, 0) (0, 0) squareRow252 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow74 : Row square {(0, 0), (1, 0), (1, 1), (1, 2), (2, 1)} [1, 9, 92, 1044, 12958, 174090] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (2, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1714, 23906]) square_shift (-1, 0) (-1, 0) squareRow290 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 244, 3092, 42300]) square_shift (0, -1) (0, -1) squareRow171 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 30, 336, 4134, 55192]) square_shift (0, 1) (0, 0) squareRow152 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 40, 448, 5508, 73428]) square_shift (0, 2) (0, 0) squareRow192 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 50, 560, 6888, 91896]) square_shift (1, -1) (0, 0) squareRow218 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 61, 692, 8604, 115890]) square_shift (1, 3) (0, 0) squareRow246 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 71, 802, 9924, 133030]) square_shift (2, 0) (0, 0) squareRow250 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 81, 912, 11242, 150096]) square_shift (2, 2) (0, 0) squareRow253 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 92, 1044, 12958, 174090]) square_shift (3, 1) (0, 0) squareRow254 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow75 : Row square {(0, 0), (1, 0), (1, 1), (1, 2), (2, 2)} [1, 10, 110, 1320, 17140, 239120] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (2, 2)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2110, 30768]) square_shift (-1, 0) (-1, 0) squareRow291 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3824, 54680]) square_shift (0, -1) (0, -1) squareRow172 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 396, 5142, 71746]) square_shift (0, 1) (0, 0) squareRow153 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 528, 6854, 95566]) square_shift (0, 2) (0, 0) squareRow193 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 660, 8570, 119560]) square_shift (1, -1) (0, 0) squareRow219 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 792, 10286, 143554]) square_shift (1, 3) (0, 0) squareRow247 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 924, 11998, 167374]) square_shift (2, 0) (0, 0) squareRow251 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1034, 13316, 184440]) square_shift (2, 1) (0, 0) squareRow253 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1166, 15030, 208352]) square_shift (2, 3) (0, 0) squareRow255 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140, 239120]) square_shift (3, 2) (0, 0) squareRow256 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow76 : Row square {(0, 0), (1, 0), (1, 1), (2, -1), (2, 0)} [1, 9, 92, 1044, 12958, 174090] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, -1), (2, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1716, 23994]) square_shift (-1, 0) (-1, 0) squareRow292 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 244, 3090, 42230]) square_shift (0, -1) (0, -1) squareRow173 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 31, 354, 4408, 59296]) square_shift (0, 1) (0, 0) squareRow154 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 40, 446, 5450, 72188]) square_shift (1, -1) (0, 0) squareRow221 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 51, 578, 7166, 96182]) square_shift (1, 2) (0, 0) squareRow249 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 62, 710, 8880, 120088]) square_shift (2, -2) (0, 0) squareRow257 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 72, 820, 10200, 137228]) square_shift (2, 1) (0, 0) squareRow258 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 82, 932, 11578, 155622]) square_shift (3, -1) (0, 0) squareRow259 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 92, 1044, 12958, 174090]) square_shift (3, 0) (0, 0) squareRow260 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow77 : Row square {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1)} [1, 9, 90, 990, 11870, 153920] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 130, 1650, 22426]) square_shift (-1, 0) (-1, 0) squareRow293 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 240, 2968, 39492]) square_shift (0, -1) (0, -1) squareRow174 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 31, 348, 4228, 55328]) square_shift (0, 1) (0, 0) squareRow155 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 40, 440, 5270, 68220]) square_shift (1, -1) (0, 0) squareRow224 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 50, 550, 6590, 85360]) square_shift (1, 2) (0, 0) squareRow250 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 60, 660, 7910, 102500]) square_shift (2, -1) (0, 0) squareRow258 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 70, 770, 9230, 119640]) square_shift (2, 2) (0, 0) squareRow261 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 80, 880, 10550, 136780]) square_shift (3, 0) (0, 0) squareRow262 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 90, 990, 11870, 153920]) square_shift (3, 1) (0, 0) squareRow263 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow78 : Row square {(0, 0), (1, 0), (1, 1), (2, 0), (3, 0)} [1, 10, 110, 1322, 17214, 241076] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, 0), (3, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2114, 30954]) square_shift (-1, 0) (-1, 0) squareRow294 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3830, 54948]) square_shift (0, -1) (0, -1) squareRow175 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 416, 5480, 77374]) square_shift (0, 1) (0, 0) squareRow156 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 528, 6860, 95842]) square_shift (1, -1) (0, 0) squareRow225 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 682, 8972, 126700]) square_shift (1, 2) (0, 0) squareRow252 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 794, 10352, 145168]) square_shift (2, -1) (0, 0) squareRow260 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 904, 11672, 162308]) square_shift (2, 1) (0, 0) squareRow262 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1036, 13388, 186302]) square_shift (3, -1) (0, 0) squareRow264 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1168, 15100, 210122]) square_shift (3, 1) (0, 0) squareRow265 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1322, 17214, 241076]) square_shift (4, 0) (0, 0) squareRow266 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow79 : Row square {(0, 0), (1, 0), (1, 1), (2, 1), (2, 2)} [1, 9, 92, 1042, 12892, 172524] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, 1), (2, 2)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1714, 23912]) square_shift (-1, 0) (-1, 0) squareRow295 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 244, 3090, 42232]) square_shift (0, -1) (0, -1) squareRow176 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 31, 354, 4408, 59298]) square_shift (0, 1) (0, 0) squareRow157 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 41, 466, 5786, 77692]) square_shift (1, -1) (0, 0) squareRow226 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 51, 576, 7104, 94758]) square_shift (1, 2) (0, 0) squareRow253 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 61, 686, 8424, 111898]) square_shift (2, 0) (0, 0) squareRow261 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 72, 818, 10138, 135810]) square_shift (2, 3) (0, 0) squareRow267 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 82, 930, 11516, 154204]) square_shift (3, 1) (0, 0) squareRow268 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 92, 1042, 12892, 172524]) square_shift (3, 2) (0, 0) squareRow269 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow80 : Row square {(0, 0), (1, 0), (1, 1), (2, 1), (3, 1)} [1, 10, 110, 1320, 17140, 239158] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, 1), (3, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112, 30864]) square_shift (-1, 0) (-1, 0) squareRow296 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3826, 54776]) square_shift (0, -1) (0, -1) squareRow177 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 416, 5476, 77202]) square_shift (0, 1) (0, 0) squareRow158 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 548, 7190, 101108]) square_shift (1, -1) (0, 0) squareRow227 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 680, 8906, 125102]) square_shift (1, 2) (0, 0) squareRow254 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 790, 10226, 142242]) square_shift (2, 0) (0, 0) squareRow263 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 902, 11604, 160636]) square_shift (2, 2) (0, 0) squareRow268 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1034, 13314, 184382]) square_shift (3, 0) (0, 0) squareRow270 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1166, 15028, 208294]) square_shift (3, 2) (0, 0) squareRow271 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140, 239158]) square_shift (4, 1) (0, 0) squareRow272 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow81 : Row square {(0, 0), (1, 0), (2, -2), (2, -1), (2, 0)} [1, 11, 130, 1650, 22420, 324880] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, -2), (2, -1), (2, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2574, 39312]) square_shift (-1, 0) (-1, 0) squareRow297 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 330, 4614, 68338]) square_shift (0, -1) (0, -1) squareRow178 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 484, 6724, 99106]) square_shift (0, 1) (0, 0) squareRow159 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 636, 8764, 128132]) square_shift (1, -2) (0, 0) squareRow214 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 746, 10084, 145272]) square_shift (1, -1) (0, 0) squareRow229 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 70, 878, 11798, 169178]) square_shift (1, 1) (0, 0) squareRow257 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1056, 14372, 208490]) square_shift (2, -3) (0, 0) squareRow274 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1210, 16484, 239348]) square_shift (2, 1) (0, 0) squareRow275 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1364, 18594, 270116]) square_shift (3, -2) (0, 0) squareRow276 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 118, 1496, 20308, 294022]) square_shift (3, -1) (0, 0) squareRow277 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1650, 22420, 324880]) square_shift (3, 0) (0, 0) squareRow278 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow82 : Row square {(0, 0), (1, 0), (2, -1), (2, 0), (2, 1)} [1, 10, 110, 1322, 17214, 241046] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, -1), (2, 0), (2, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2114, 30954]) square_shift (-1, 0) (-1, 0) squareRow298 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3826, 54774]) square_shift (0, -1) (0, -1) squareRow179 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 418, 5538, 78594]) square_shift (0, 1) (0, 0) squareRow160 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 528, 6858, 95734]) square_shift (1, -1) (0, 0) squareRow232 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 54, 638, 8178, 112874]) square_shift (1, 1) (0, 0) squareRow258 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 792, 10290, 143732]) square_shift (2, -2) (0, 0) squareRow275 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 946, 12402, 174590]) square_shift (2, 2) (0, 0) squareRow279 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1078, 14118, 198584]) square_shift (3, -1) (0, 0) squareRow280 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1190, 15498, 217052]) square_shift (3, 0) (0, 0) squareRow281 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1322, 17214, 241046]) square_shift (3, 1) (0, 0) squareRow282 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow83 : Row square {(0, 0), (1, 0), (2, -1), (2, 0), (3, -1)} [1, 10, 110, 1320, 17140, 239158] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, -1), (2, 0), (3, -1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112, 30864]) square_shift (-1, 0) (-1, 0) squareRow299 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3822, 54610]) square_shift (0, -1) (0, -1) squareRow180 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 418, 5536, 78522]) square_shift (0, 1) (0, 0) squareRow161 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 528, 6856, 95662]) square_shift (1, -1) (0, 0) squareRow233 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 54, 640, 8234, 114056]) square_shift (1, 1) (0, 0) squareRow259 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 65, 772, 9948, 137962]) square_shift (2, -2) (0, 0) squareRow277 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 904, 11664, 161956]) square_shift (2, 1) (0, 0) squareRow280 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1036, 13378, 185868]) square_shift (3, -2) (0, 0) squareRow283 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1166, 15028, 208294]) square_shift (3, 0) (0, 0) squareRow284 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140, 239158]) square_shift (4, -1) (0, 0) squareRow285 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow84 : Row square {(0, 0), (1, 0), (2, -1), (2, 0), (3, 0)} [1, 10, 110, 1322, 17214, 241076] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, -1), (2, 0), (3, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2114, 30954]) square_shift (-1, 0) (-1, 0) squareRow300 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3826, 54774]) square_shift (0, -1) (0, -1) squareRow181 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 418, 5542, 78768]) square_shift (0, 1) (0, 0) squareRow162 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 528, 6862, 95908]) square_shift (1, -1) (0, 0) squareRow234 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 54, 640, 8242, 114376]) square_shift (1, 1) (0, 0) squareRow260 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 794, 10354, 145234]) square_shift (2, -2) (0, 0) squareRow278 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 906, 11734, 163702]) square_shift (2, 1) (0, 0) squareRow281 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1036, 13384, 186128]) square_shift (3, -1) (0, 0) squareRow284 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1168, 15100, 210122]) square_shift (3, 1) (0, 0) squareRow286 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1322, 17214, 241076]) square_shift (4, 0) (0, 0) squareRow287 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow85 : Row square {(0, 0), (1, 0), (2, 0), (2, 1), (2, 2)} [1, 11, 130, 1650, 22420, 324880] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (2, 2)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2574, 39312]) square_shift (-1, 0) (-1, 0) squareRow301 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 332, 4684, 70080]) square_shift (0, -1) (0, -1) squareRow182 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 484, 6724, 99106]) square_shift (0, 1) (0, 0) squareRow163 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 616, 8438, 123012]) square_shift (1, -1) (0, 0) squareRow238 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 58, 726, 9758, 140152]) square_shift (1, 1) (0, 0) squareRow261 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 70, 878, 11798, 169178]) square_shift (1, 2) (0, 0) squareRow273 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 82, 1032, 13910, 200036]) square_shift (2, -1) (0, 0) squareRow279 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1210, 16484, 239348]) square_shift (2, 3) (0, 0) squareRow288 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1364, 18596, 270206]) square_shift (3, 0) (0, 0) squareRow289 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 118, 1496, 20310, 294112]) square_shift (3, 1) (0, 0) squareRow290 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1650, 22420, 324880]) square_shift (3, 2) (0, 0) squareRow291 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow86 : Row square {(0, 0), (1, 0), (2, 0), (2, 1), (3, 0)} [1, 10, 110, 1322, 17214, 241076] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2114, 30954]) square_shift (-1, 0) (-1, 0) squareRow302 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3830, 54948]) square_shift (0, -1) (0, -1) squareRow183 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 418, 5542, 78768]) square_shift (0, 1) (0, 0) squareRow164 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 530, 6922, 97236]) square_shift (1, -1) (0, 0) squareRow239 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 54, 640, 8242, 114376]) square_shift (1, 1) (0, 0) squareRow262 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 64, 752, 9622, 132844]) square_shift (2, -1) (0, 0) squareRow281 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 906, 11734, 163702]) square_shift (2, 2) (0, 0) squareRow289 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1038, 13450, 187696]) square_shift (3, -1) (0, 0) squareRow292 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1168, 15100, 210122]) square_shift (3, 1) (0, 0) squareRow293 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1322, 17214, 241076]) square_shift (4, 0) (0, 0) squareRow294 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow87 : Row square {(0, 0), (1, 0), (2, 0), (2, 1), (3, 1)} [1, 10, 110, 1320, 17140, 239158] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112, 30864]) square_shift (-1, 0) (-1, 0) squareRow303 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3826, 54776]) square_shift (0, -1) (0, -1) squareRow184 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 418, 5536, 78522]) square_shift (0, 1) (0, 0) squareRow165 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 530, 6914, 96916]) square_shift (1, -1) (0, 0) squareRow240 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 54, 640, 8234, 114056]) square_shift (1, 1) (0, 0) squareRow263 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 65, 772, 9950, 138050]) square_shift (2, -1) (0, 0) squareRow282 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 904, 11664, 161956]) square_shift (2, 2) (0, 0) squareRow290 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1034, 13314, 184382]) square_shift (3, 0) (0, 0) squareRow293 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1166, 15028, 208294]) square_shift (3, 2) (0, 0) squareRow295 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140, 239158]) square_shift (4, 1) (0, 0) squareRow296 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow88 : Row square {(0, 0), (1, 0), (2, 0), (3, -1), (3, 0)} [1, 11, 130, 1652, 22508, 327454] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (3, -1), (3, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2576, 39416]) square_shift (-1, 0) (-1, 0) squareRow304 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 332, 4688, 70272]) square_shift (0, -1) (0, -1) squareRow185 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 486, 6800, 101136]) square_shift (0, 1) (0, 0) squareRow166 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 618, 8512, 124956]) square_shift (1, -1) (0, 0) squareRow241 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 750, 10228, 148950]) square_shift (1, 1) (0, 0) squareRow264 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 70, 880, 11878, 171376]) square_shift (2, -1) (0, 0) squareRow284 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 81, 1012, 13594, 195370]) square_shift (2, 1) (0, 0) squareRow292 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 94, 1190, 16168, 234682]) square_shift (3, -2) (0, 0) squareRow297 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 106, 1344, 18282, 265636]) square_shift (3, 1) (0, 0) squareRow298 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 118, 1498, 20394, 296500]) square_shift (4, -1) (0, 0) squareRow299 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1652, 22508, 327454]) square_shift (4, 0) (0, 0) squareRow300 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow89 : Row square {(0, 0), (1, 0), (2, 0), (3, 0), (3, 1)} [1, 11, 130, 1652, 22508, 327454] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (3, 0), (3, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2576, 39416]) square_shift (-1, 0) (-1, 0) squareRow305 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 332, 4688, 70280]) square_shift (0, -1) (0, -1) squareRow186 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 486, 6800, 101136]) square_shift (0, 1) (0, 0) squareRow167 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 618, 8516, 125130]) square_shift (1, -1) (0, 0) squareRow242 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 750, 10228, 148950]) square_shift (1, 1) (0, 0) squareRow265 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 70, 882, 11944, 172944]) square_shift (2, -1) (0, 0) squareRow286 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 81, 1012, 13594, 195370]) square_shift (2, 1) (0, 0) squareRow293 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 93, 1166, 15708, 226324]) square_shift (3, -1) (0, 0) squareRow298 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 106, 1344, 18282, 265636]) square_shift (3, 2) (0, 0) squareRow301 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 118, 1498, 20396, 296590]) square_shift (4, 0) (0, 0) squareRow302 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1652, 22508, 327454]) square_shift (4, 1) (0, 0) squareRow303 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow90 : Row square {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)} [1, 12, 152, 2044, 29212, 443052] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 204, 3112, 49832]) square_shift (-1, 0) (-1, 0) squareRow306 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 382, 5688, 89248]) square_shift (0, -1) (0, -1) squareRow187 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 560, 8264, 128664]) square_shift (0, 1) (0, 0) squareRow168 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 714, 10378, 159618]) square_shift (1, -1) (0, 0) squareRow243 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 868, 12492, 190572]) square_shift (1, 1) (0, 0) squareRow266 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1022, 14606, 221526]) square_shift (2, -1) (0, 0) squareRow287 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 88, 1176, 16720, 252480]) square_shift (2, 1) (0, 0) squareRow294 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 100, 1330, 18834, 283434]) square_shift (3, -1) (0, 0) squareRow300 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 112, 1484, 20948, 314388]) square_shift (3, 1) (0, 0) squareRow302 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 125, 1662, 23524, 353804]) square_shift (4, -1) (0, 0) squareRow304 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 138, 1840, 26100, 393220]) square_shift (4, 1) (0, 0) squareRow305 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 152, 2044, 29212, 443052]) square_shift (5, 0) (0, 0) squareRow306 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

end RsaMoments.Checked
