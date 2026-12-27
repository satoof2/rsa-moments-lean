module
public import RsaMoments.CheckedData.Square6B0

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem squareRow155 : Row square {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)} [1, 10, 108, 1260, 15836] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 130, 1650]) square_shift (-1, 0) (-1, 0) squareRow915 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 260, 3300]) square_shift (-1, 1) (-1, 1) squareRow818 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 390, 4950]) square_shift (0, -1) (0, -1) squareRow426 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 520, 6600]) square_shift (0, 2) (0, 0) squareRow396 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 54, 630, 7918]) square_shift (1, -1) (0, 0) squareRow495 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 64, 740, 9236]) square_shift (1, 2) (0, 0) squareRow522 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 75, 870, 10886]) square_shift (2, -1) (0, 0) squareRow530 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 86, 1000, 12536]) square_shift (2, 2) (0, 0) squareRow533 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 97, 1130, 14186]) square_shift (3, 0) (0, 0) squareRow534 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 108, 1260, 15836]) square_shift (3, 1) (0, 0) squareRow535 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow156 : Row square {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, 0)} [1, 11, 130, 1650, 22426] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112]) square_shift (-1, 0) (-1, 0) squareRow916 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 308, 4224]) square_shift (-1, 1) (-1, 1) squareRow819 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 462, 6336]) square_shift (0, -1) (0, -1) squareRow427 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 616, 8448]) square_shift (0, 2) (0, 0) squareRow397 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 748, 10162]) square_shift (1, -1) (0, 0) squareRow496 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 902, 12272]) square_shift (1, 2) (0, 0) squareRow524 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 82, 1034, 13986]) square_shift (2, -1) (0, 0) squareRow532 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 93, 1164, 15636]) square_shift (2, 1) (0, 0) squareRow534 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 105, 1318, 17746]) square_shift (3, -1) (0, 0) squareRow536 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 117, 1472, 19852]) square_shift (3, 1) (0, 0) squareRow537 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1650, 22426]) square_shift (4, 0) (0, 0) squareRow538 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow157 : Row square {(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (2, 2)} [1, 10, 110, 1318, 17066] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1714]) square_shift (-1, 0) (-1, 0) squareRow917 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 264, 3428]) square_shift (-1, 1) (-1, 1) squareRow820 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 396, 5142]) square_shift (0, -1) (0, -1) squareRow428 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 528, 6852]) square_shift (0, 2) (0, 0) squareRow398 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 660, 8566]) square_shift (1, -1) (0, 0) squareRow497 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 65, 770, 9882]) square_shift (1, 2) (0, 0) squareRow525 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 900, 11532]) square_shift (2, 0) (0, 0) squareRow533 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 88, 1054, 13640]) square_shift (2, 3) (0, 0) squareRow539 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1186, 15354]) square_shift (3, 1) (0, 0) squareRow540 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1318, 17066]) square_shift (3, 2) (0, 0) squareRow541 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow158 : Row square {(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (3, 1)} [1, 11, 130, 1650, 22426] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112]) square_shift (-1, 0) (-1, 0) squareRow918 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 308, 4224]) square_shift (-1, 1) (-1, 1) squareRow821 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 462, 6336]) square_shift (0, -1) (0, -1) squareRow429 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 616, 8448]) square_shift (0, 2) (0, 0) squareRow399 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 770, 10558]) square_shift (1, -1) (0, 0) squareRow498 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 902, 12272]) square_shift (1, 2) (0, 0) squareRow526 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 82, 1032, 13922]) square_shift (2, 0) (0, 0) squareRow535 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 93, 1164, 15636]) square_shift (2, 2) (0, 0) squareRow540 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 105, 1318, 17742]) square_shift (3, 0) (0, 0) squareRow542 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 117, 1472, 19852]) square_shift (3, 2) (0, 0) squareRow543 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1650, 22426]) square_shift (4, 1) (0, 0) squareRow544 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow159 : Row square {(0, 0), (0, 1), (1, 0), (2, -2), (2, -1), (2, 0)} [1, 12, 154, 2110, 30768] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (2, -2), (2, -1), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow919 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 26, 360, 5298]) square_shift (-1, 1) (-1, 1) squareRow822 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 538, 7872]) square_shift (0, -1) (0, -1) squareRow430 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 744, 11060]) square_shift (0, 2) (0, 0) squareRow411 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 66, 922, 13632]) square_shift (1, -2) (0, 0) squareRow485 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1054, 15346]) square_shift (1, -1) (0, 0) squareRow500 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 89, 1208, 17454]) square_shift (1, 1) (0, 0) squareRow529 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 103, 1414, 20644]) square_shift (2, -3) (0, 0) squareRow546 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 116, 1594, 23290]) square_shift (2, 1) (0, 0) squareRow547 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1774, 25938]) square_shift (3, -2) (0, 0) squareRow548 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1930, 28118]) square_shift (3, -1) (0, 0) squareRow549 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2110, 30768]) square_shift (3, 0) (0, 0) squareRow550 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow160 : Row square {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (2, 1)} [1, 11, 132, 1712, 23820] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2180]) square_shift (-1, 0) (-1, 0) squareRow920 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 312, 4358]) square_shift (-1, 1) (-1, 1) squareRow823 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 468, 6534]) square_shift (0, -1) (0, -1) squareRow431 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 646, 9108]) square_shift (0, 2) (0, 0) squareRow412 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 778, 10818]) square_shift (1, -1) (0, 0) squareRow503 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 908, 12468]) square_shift (1, 1) (0, 0) squareRow530 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1088, 15114]) square_shift (2, -2) (0, 0) squareRow547 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 97, 1266, 17688]) square_shift (2, 2) (0, 0) squareRow551 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 109, 1422, 19866]) square_shift (3, -1) (0, 0) squareRow552 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1556, 21642]) square_shift (3, 0) (0, 0) squareRow553 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1712, 23820]) square_shift (3, 1) (0, 0) squareRow554 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow161 : Row square {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (3, -1)} [1, 11, 132, 1714, 23912] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (3, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2182]) square_shift (-1, 0) (-1, 0) squareRow921 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 312, 4362]) square_shift (-1, 1) (-1, 1) squareRow824 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 468, 6540]) square_shift (0, -1) (0, -1) squareRow432 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 648, 9188]) square_shift (0, 2) (0, 0) squareRow413 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 780, 10902]) square_shift (1, -1) (0, 0) squareRow504 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 912, 12614]) square_shift (1, 1) (0, 0) squareRow531 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1068, 14794]) square_shift (2, -2) (0, 0) squareRow549 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1224, 16972]) square_shift (2, 1) (0, 0) squareRow552 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19152]) square_shift (3, -2) (0, 0) squareRow555 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534, 21262]) square_shift (3, 0) (0, 0) squareRow556 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23912]) square_shift (4, -1) (0, 0) squareRow557 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow162 : Row square {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (3, 0)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2184]) square_shift (-1, 0) (-1, 0) squareRow922 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 312, 4366]) square_shift (-1, 1) (-1, 1) squareRow825 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 468, 6546]) square_shift (0, -1) (0, -1) squareRow433 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 648, 9196]) square_shift (0, 2) (0, 0) squareRow414 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 780, 10910]) square_shift (1, -1) (0, 0) squareRow505 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 912, 12624]) square_shift (1, 1) (0, 0) squareRow532 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1092, 15274]) square_shift (2, -2) (0, 0) squareRow550 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1226, 17050]) square_shift (2, 1) (0, 0) squareRow553 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19160]) square_shift (3, -1) (0, 0) squareRow556 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536, 21342]) square_shift (3, 1) (0, 0) squareRow558 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (4, 0) (0, 0) squareRow559 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow163 : Row square {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (2, 2)} [1, 12, 152, 2040, 29026] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2574]) square_shift (-1, 0) (-1, 0) squareRow923 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 26, 356, 5148]) square_shift (-1, 1) (-1, 1) squareRow826 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 534, 7722]) square_shift (0, -1) (0, -1) squareRow434 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 712, 10292]) square_shift (0, 2) (0, 0) squareRow415 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 866, 12402]) square_shift (1, -1) (0, 0) squareRow509 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 75, 996, 14052]) square_shift (1, 1) (0, 0) squareRow533 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 87, 1148, 16090]) square_shift (1, 2) (0, 0) squareRow545 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 100, 1326, 18664]) square_shift (2, -1) (0, 0) squareRow551 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1530, 21770]) square_shift (2, 3) (0, 0) squareRow560 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1708, 24344]) square_shift (3, 0) (0, 0) squareRow561 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 139, 1862, 26454]) square_shift (3, 1) (0, 0) squareRow562 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 152, 2040, 29026]) square_shift (3, 2) (0, 0) squareRow563 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow164 : Row square {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0)} [1, 11, 132, 1712, 23820] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2180]) square_shift (-1, 0) (-1, 0) squareRow924 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 312, 4358]) square_shift (-1, 1) (-1, 1) squareRow827 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 468, 6538]) square_shift (0, -1) (0, -1) squareRow435 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 646, 9112]) square_shift (0, 2) (0, 0) squareRow416 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 780, 10888]) square_shift (1, -1) (0, 0) squareRow510 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 910, 12538]) square_shift (1, 1) (0, 0) squareRow534 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 82, 1044, 14314]) square_shift (2, -1) (0, 0) squareRow553 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1222, 16888]) square_shift (2, 2) (0, 0) squareRow561 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1378, 19066]) square_shift (3, -1) (0, 0) squareRow564 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1532, 21172]) square_shift (3, 1) (0, 0) squareRow565 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1712, 23820]) square_shift (4, 0) (0, 0) squareRow566 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow165 : Row square {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 1)} [1, 11, 132, 1710, 23746] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2178]) square_shift (-1, 0) (-1, 0) squareRow925 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 312, 4354]) square_shift (-1, 1) (-1, 1) squareRow828 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 468, 6532]) square_shift (0, -1) (0, -1) squareRow436 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 646, 9106]) square_shift (0, 2) (0, 0) squareRow417 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 780, 10880]) square_shift (1, -1) (0, 0) squareRow511 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 910, 12530]) square_shift (1, 1) (0, 0) squareRow535 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1066, 14708]) square_shift (2, -1) (0, 0) squareRow554 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1220, 16818]) square_shift (2, 2) (0, 0) squareRow562 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1374, 18924]) square_shift (3, 0) (0, 0) squareRow565 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1530, 21100]) square_shift (3, 2) (0, 0) squareRow567 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1710, 23746]) square_shift (4, 1) (0, 0) squareRow568 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow166 : Row square {(0, 0), (0, 1), (1, 0), (2, 0), (3, -1), (3, 0)} [1, 12, 154, 2112, 30864] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, -1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2652]) square_shift (-1, 0) (-1, 0) squareRow926 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 26, 360, 5302]) square_shift (-1, 1) (-1, 1) squareRow829 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 540, 7954]) square_shift (0, -1) (0, -1) squareRow437 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 746, 11144]) square_shift (0, 2) (0, 0) squareRow418 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 65, 902, 13322]) square_shift (1, -1) (0, 0) squareRow512 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1056, 15432]) square_shift (1, 1) (0, 0) squareRow536 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 89, 1210, 17542]) square_shift (2, -1) (0, 0) squareRow556 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 101, 1366, 19720]) square_shift (2, 1) (0, 0) squareRow564 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1572, 22910]) square_shift (3, -2) (0, 0) squareRow569 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 128, 1752, 25562]) square_shift (3, 1) (0, 0) squareRow570 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1932, 28212]) square_shift (4, -1) (0, 0) squareRow571 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30864]) square_shift (4, 0) (0, 0) squareRow572 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow167 : Row square {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (3, 1)} [1, 12, 154, 2112, 30856] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2652]) square_shift (-1, 0) (-1, 0) squareRow927 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 26, 360, 5302]) square_shift (-1, 1) (-1, 1) squareRow830 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 540, 7954]) square_shift (0, -1) (0, -1) squareRow438 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 746, 11140]) square_shift (0, 2) (0, 0) squareRow419 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 65, 902, 13322]) square_shift (1, -1) (0, 0) squareRow513 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1056, 15428]) square_shift (1, 1) (0, 0) squareRow537 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 89, 1212, 17610]) square_shift (2, -1) (0, 0) squareRow558 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 101, 1366, 19716]) square_shift (2, 1) (0, 0) squareRow565 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1546, 22368]) square_shift (3, -1) (0, 0) squareRow570 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 128, 1752, 25554]) square_shift (3, 2) (0, 0) squareRow573 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1932, 28206]) square_shift (4, 0) (0, 0) squareRow574 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30856]) square_shift (4, 1) (0, 0) squareRow575 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow168 : Row square {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (4, 0)} [1, 13, 178, 2576, 39416] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (4, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3194]) square_shift (-1, 0) (-1, 0) squareRow928 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 28, 412, 6386]) square_shift (-1, 1) (-1, 1) squareRow831 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 42, 618, 9580]) square_shift (0, -1) (0, -1) squareRow439 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 57, 852, 13390]) square_shift (0, 2) (0, 0) squareRow420 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 70, 1032, 16042]) square_shift (1, -1) (0, 0) squareRow514 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 83, 1210, 18616]) square_shift (1, 1) (0, 0) squareRow538 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 96, 1390, 21268]) square_shift (2, -1) (0, 0) squareRow559 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 109, 1570, 23916]) square_shift (2, 1) (0, 0) squareRow566 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 122, 1750, 26568]) square_shift (3, -1) (0, 0) squareRow572 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 135, 1930, 29220]) square_shift (3, 1) (0, 0) squareRow574 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 149, 2136, 32412]) square_shift (4, -1) (0, 0) squareRow576 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 163, 2342, 35604]) square_shift (4, 1) (0, 0) squareRow577 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 178, 2576, 39416]) square_shift (5, 0) (0, 0) squareRow578 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow169 : Row square {(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} [1, 12, 154, 2112, 30864] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow929 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 26, 360, 5300]) square_shift (-1, 1) (-1, 1) squareRow832 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 566, 8492]) square_shift (0, -1) (0, -1) squareRow440 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 720, 10604]) square_shift (0, 2) (0, 0) squareRow421 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 876, 12782]) square_shift (0, 3) (0, 0) squareRow461 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1056, 15432]) square_shift (0, 4) (0, 0) squareRow465 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1234, 18006]) square_shift (1, 0) (0, 0) squareRow516 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 104, 1440, 21198]) square_shift (1, 5) (0, 0) squareRow579 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 117, 1620, 23850]) square_shift (2, 1) (0, 0) squareRow580 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1776, 26032]) square_shift (2, 2) (0, 0) squareRow581 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1932, 28214]) square_shift (2, 3) (0, 0) squareRow582 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30864]) square_shift (2, 4) (0, 0) squareRow583 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow170 : Row square {(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 1)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2182]) square_shift (-1, 0) (-1, 0) squareRow930 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 312, 4364]) square_shift (-1, 1) (-1, 1) squareRow833 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7014]) square_shift (0, -1) (0, -1) squareRow441 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 624, 8730]) square_shift (0, 2) (0, 0) squareRow422 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 780, 10908]) square_shift (0, 3) (0, 0) squareRow462 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 912, 12622]) square_shift (1, 0) (0, 0) squareRow518 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1092, 15274]) square_shift (1, 4) (0, 0) squareRow580 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1248, 17452]) square_shift (2, 0) (0, 0) squareRow584 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19166]) square_shift (2, 2) (0, 0) squareRow585 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536, 21344]) square_shift (2, 3) (0, 0) squareRow586 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (3, 1) (0, 0) squareRow587 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow171 : Row square {(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 2)} [1, 10, 112, 1378, 18394] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 134, 1778]) square_shift (-1, 0) (-1, 0) squareRow931 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 268, 3556]) square_shift (-1, 1) (-1, 1) squareRow834 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 424, 5738]) square_shift (0, -1) (0, -1) squareRow442 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 536, 7116]) square_shift (0, 2) (0, 0) squareRow423 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 670, 8890]) square_shift (0, 3) (0, 0) squareRow463 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 802, 10604]) square_shift (1, 0) (0, 0) squareRow519 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 958, 12786]) square_shift (1, 4) (0, 0) squareRow581 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1090, 14500]) square_shift (2, 1) (0, 0) squareRow585 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1222, 16212]) square_shift (2, 3) (0, 0) squareRow588 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1378, 18394]) square_shift (3, 2) (0, 0) squareRow589 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow172 : Row square {(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 3)} [1, 11, 132, 1714, 23912] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2180]) square_shift (-1, 0) (-1, 0) squareRow932 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 312, 4360]) square_shift (-1, 1) (-1, 1) squareRow835 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7010]) square_shift (0, -1) (0, -1) squareRow443 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 624, 8724]) square_shift (0, 2) (0, 0) squareRow424 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 780, 10902]) square_shift (0, 3) (0, 0) squareRow464 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 934, 13012]) square_shift (1, 0) (0, 0) squareRow520 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1090, 15194]) square_shift (1, 4) (0, 0) squareRow582 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1246, 17372]) square_shift (2, 1) (0, 0) squareRow586 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1378, 19084]) square_shift (2, 2) (0, 0) squareRow588 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534, 21264]) square_shift (2, 4) (0, 0) squareRow590 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23912]) square_shift (3, 3) (0, 0) squareRow591 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow173 : Row square {(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1)} [1, 10, 112, 1374, 18236] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 134, 1774]) square_shift (-1, 0) (-1, 0) squareRow933 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 268, 3550]) square_shift (-1, 1) (-1, 1) squareRow836 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 422, 5660]) square_shift (0, -1) (0, -1) squareRow444 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 554, 7370]) square_shift (0, 2) (0, 0) squareRow425 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 664, 8688]) square_shift (1, 0) (0, 0) squareRow522 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 820, 10866]) square_shift (1, 3) (0, 0) squareRow584 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 79, 974, 12976]) square_shift (2, -1) (0, 0) squareRow592 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 90, 1106, 14686]) square_shift (2, 2) (0, 0) squareRow593 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 101, 1240, 16460]) square_shift (3, 0) (0, 0) squareRow594 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1374, 18236]) square_shift (3, 1) (0, 0) squareRow595 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow174 : Row square {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2)} [1, 10, 110, 1318, 17066] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1712]) square_shift (-1, 0) (-1, 0) squareRow934 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 264, 3426]) square_shift (-1, 1) (-1, 1) squareRow837 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 418, 5534]) square_shift (0, -1) (0, -1) squareRow445 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 548, 7184]) square_shift (0, 2) (0, 0) squareRow426 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 658, 8500]) square_shift (1, 0) (0, 0) squareRow525 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 790, 10214]) square_shift (1, 3) (0, 0) squareRow585 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 922, 11924]) square_shift (2, 0) (0, 0) squareRow593 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 88, 1054, 13638]) square_shift (2, 3) (0, 0) squareRow596 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1186, 15352]) square_shift (3, 1) (0, 0) squareRow597 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1318, 17066]) square_shift (3, 2) (0, 0) squareRow598 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow175 : Row square {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2182]) square_shift (-1, 0) (-1, 0) squareRow935 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 312, 4366]) square_shift (-1, 1) (-1, 1) squareRow838 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7016]) square_shift (0, -1) (0, -1) squareRow446 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 646, 9128]) square_shift (0, 2) (0, 0) squareRow427 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 778, 10842]) square_shift (1, 0) (0, 0) squareRow526 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 958, 13492]) square_shift (1, 3) (0, 0) squareRow587 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1092, 15268]) square_shift (2, 0) (0, 0) squareRow595 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1224, 16982]) square_shift (2, 2) (0, 0) squareRow597 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19164]) square_shift (3, 0) (0, 0) squareRow599 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536, 21342]) square_shift (3, 2) (0, 0) squareRow600 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (4, 1) (0, 0) squareRow601 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow176 : Row square {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3)} [1, 10, 112, 1376, 18320] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 134, 1776]) square_shift (-1, 0) (-1, 0) squareRow936 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 268, 3554]) square_shift (-1, 1) (-1, 1) squareRow839 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 424, 5734]) square_shift (0, -1) (0, -1) squareRow447 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 556, 7448]) square_shift (0, 2) (0, 0) squareRow428 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 688, 9160]) square_shift (1, 0) (0, 0) squareRow527 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 820, 10872]) square_shift (1, 3) (0, 0) squareRow588 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 952, 12586]) square_shift (2, 1) (0, 0) squareRow596 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 90, 1108, 14766]) square_shift (2, 4) (0, 0) squareRow602 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 101, 1242, 16544]) square_shift (3, 2) (0, 0) squareRow603 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1376, 18320]) square_shift (3, 3) (0, 0) squareRow604 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow177 : Row square {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 2)} [1, 11, 132, 1714, 23912] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2180]) square_shift (-1, 0) (-1, 0) squareRow937 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 312, 4362]) square_shift (-1, 1) (-1, 1) squareRow840 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7012]) square_shift (0, -1) (0, -1) squareRow448 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 646, 9124]) square_shift (0, 2) (0, 0) squareRow429 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 800, 11232]) square_shift (1, 0) (0, 0) squareRow528 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 956, 13414]) square_shift (1, 3) (0, 0) squareRow589 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1088, 15128]) square_shift (2, 1) (0, 0) squareRow598 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1222, 16906]) square_shift (2, 3) (0, 0) squareRow603 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1378, 19082]) square_shift (3, 1) (0, 0) squareRow605 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534, 21262]) square_shift (3, 3) (0, 0) squareRow606 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23912]) square_shift (4, 2) (0, 0) squareRow607 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow178 : Row square {(0, 0), (0, 1), (1, 1), (2, -1), (2, 0), (2, 1)} [1, 12, 152, 2040, 29026] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (2, -1), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2574]) square_shift (-1, 0) (-1, 0) squareRow938 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 26, 356, 5148]) square_shift (-1, 1) (-1, 1) squareRow841 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 534, 7718]) square_shift (0, -1) (0, -1) squareRow449 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 712, 10292]) square_shift (0, 2) (0, 0) squareRow430 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 864, 12330]) square_shift (1, -1) (0, 0) squareRow515 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 75, 994, 13980]) square_shift (1, 0) (0, 0) squareRow530 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 87, 1148, 16090]) square_shift (1, 2) (0, 0) squareRow592 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 101, 1352, 19196]) square_shift (2, -2) (0, 0) squareRow609 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1530, 21770]) square_shift (2, 2) (0, 0) squareRow610 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1708, 24342]) square_shift (3, -1) (0, 0) squareRow611 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 139, 1862, 26452]) square_shift (3, 0) (0, 0) squareRow612 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 152, 2040, 29026]) square_shift (3, 1) (0, 0) squareRow613 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow179 : Row square {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (2, 2)} [1, 11, 132, 1712, 23820] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2178]) square_shift (-1, 0) (-1, 0) squareRow939 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 312, 4358]) square_shift (-1, 1) (-1, 1) squareRow842 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490, 6932]) square_shift (0, -1) (0, -1) squareRow450 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 646, 9108]) square_shift (0, 2) (0, 0) squareRow431 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 776, 10758]) square_shift (1, 0) (0, 0) squareRow533 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 908, 12468]) square_shift (1, 2) (0, 0) squareRow593 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1086, 15042]) square_shift (2, -1) (0, 0) squareRow610 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 97, 1266, 17688]) square_shift (2, 3) (0, 0) squareRow614 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 109, 1422, 19866]) square_shift (3, 0) (0, 0) squareRow615 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1556, 21642]) square_shift (3, 1) (0, 0) squareRow616 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1712, 23820]) square_shift (3, 2) (0, 0) squareRow617 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow180 : Row square {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 0)} [1, 11, 132, 1710, 23746] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2176]) square_shift (-1, 0) (-1, 0) squareRow940 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 312, 4354]) square_shift (-1, 1) (-1, 1) squareRow843 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490, 6928]) square_shift (0, -1) (0, -1) squareRow451 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 646, 9106]) square_shift (0, 2) (0, 0) squareRow432 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 776, 10756]) square_shift (1, 0) (0, 0) squareRow534 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 910, 12530]) square_shift (1, 2) (0, 0) squareRow594 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1064, 14640]) square_shift (2, -1) (0, 0) squareRow612 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1220, 16818]) square_shift (2, 2) (0, 0) squareRow615 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1376, 18994]) square_shift (3, -1) (0, 0) squareRow618 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1530, 21100]) square_shift (3, 1) (0, 0) squareRow619 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1710, 23746]) square_shift (4, 0) (0, 0) squareRow620 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow181 : Row square {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 1)} [1, 11, 132, 1712, 23820] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2178]) square_shift (-1, 0) (-1, 0) squareRow941 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 312, 4358]) square_shift (-1, 1) (-1, 1) squareRow844 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490, 6932]) square_shift (0, -1) (0, -1) squareRow452 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 646, 9112]) square_shift (0, 2) (0, 0) squareRow433 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 776, 10762]) square_shift (1, 0) (0, 0) squareRow535 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 910, 12538]) square_shift (1, 2) (0, 0) squareRow595 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1088, 15112]) square_shift (2, -1) (0, 0) squareRow613 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1222, 16888]) square_shift (2, 2) (0, 0) squareRow616 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1376, 18994]) square_shift (3, 0) (0, 0) squareRow619 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1532, 21172]) square_shift (3, 2) (0, 0) squareRow621 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1712, 23820]) square_shift (4, 1) (0, 0) squareRow622 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow182 : Row square {(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (2, 3)} [1, 12, 154, 2110, 30768] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (2, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2648]) square_shift (-1, 0) (-1, 0) squareRow942 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 26, 360, 5298]) square_shift (-1, 1) (-1, 1) squareRow845 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 566, 8486]) square_shift (0, -1) (0, -1) squareRow453 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 744, 11060]) square_shift (0, 2) (0, 0) squareRow434 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 65, 898, 13168]) square_shift (1, 0) (0, 0) squareRow539 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1030, 14882]) square_shift (1, 2) (0, 0) squareRow596 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 89, 1208, 17454]) square_shift (1, 3) (0, 0) squareRow608 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1388, 20100]) square_shift (2, 0) (0, 0) squareRow614 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 116, 1594, 23290]) square_shift (2, 4) (0, 0) squareRow623 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1774, 25940]) square_shift (3, 1) (0, 0) squareRow624 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1930, 28120]) square_shift (3, 2) (0, 0) squareRow625 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2110, 30768]) square_shift (3, 3) (0, 0) squareRow626 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow183 : Row square {(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (3, 1)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2182]) square_shift (-1, 0) (-1, 0) squareRow943 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 312, 4366]) square_shift (-1, 1) (-1, 1) squareRow846 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7016]) square_shift (0, -1) (0, -1) squareRow454 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 648, 9196]) square_shift (0, 2) (0, 0) squareRow435 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 780, 10910]) square_shift (1, 0) (0, 0) squareRow540 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 912, 12624]) square_shift (1, 2) (0, 0) squareRow597 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 82, 1046, 14400]) square_shift (2, 0) (0, 0) squareRow616 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1226, 17050]) square_shift (2, 3) (0, 0) squareRow624 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1382, 19232]) square_shift (3, 0) (0, 0) squareRow627 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536, 21342]) square_shift (3, 2) (0, 0) squareRow628 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (4, 1) (0, 0) squareRow629 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow184 : Row square {(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (3, 2)} [1, 11, 132, 1714, 23912] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (3, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2180]) square_shift (-1, 0) (-1, 0) squareRow944 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 312, 4362]) square_shift (-1, 1) (-1, 1) squareRow847 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7010]) square_shift (0, -1) (0, -1) squareRow455 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 648, 9188]) square_shift (0, 2) (0, 0) squareRow436 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 780, 10900]) square_shift (1, 0) (0, 0) squareRow541 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 912, 12614]) square_shift (1, 2) (0, 0) squareRow598 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1068, 14792]) square_shift (2, 0) (0, 0) squareRow617 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1224, 16972]) square_shift (2, 3) (0, 0) squareRow625 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1378, 19082]) square_shift (3, 1) (0, 0) squareRow628 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534, 21262]) square_shift (3, 3) (0, 0) squareRow630 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23912]) square_shift (4, 2) (0, 0) squareRow631 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow185 : Row square {(0, 0), (0, 1), (1, 1), (2, 1), (3, 0), (3, 1)} [1, 12, 154, 2112, 30856] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 0), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow945 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 26, 360, 5302]) square_shift (-1, 1) (-1, 1) squareRow848 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 566, 8488]) square_shift (0, -1) (0, -1) squareRow456 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 746, 11140]) square_shift (0, 2) (0, 0) squareRow437 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 65, 900, 13246]) square_shift (1, 0) (0, 0) squareRow542 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1056, 15428]) square_shift (1, 2) (0, 0) squareRow599 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 89, 1210, 17534]) square_shift (2, 0) (0, 0) squareRow619 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 101, 1366, 19716]) square_shift (2, 2) (0, 0) squareRow627 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1572, 22902]) square_shift (3, -1) (0, 0) squareRow632 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 128, 1752, 25554]) square_shift (3, 2) (0, 0) squareRow633 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1932, 28204]) square_shift (4, 0) (0, 0) squareRow634 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30856]) square_shift (4, 1) (0, 0) squareRow635 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow186 : Row square {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)} [1, 12, 154, 2112, 30864] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow946 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 26, 360, 5302]) square_shift (-1, 1) (-1, 1) squareRow849 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 566, 8492]) square_shift (0, -1) (0, -1) squareRow457 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 746, 11144]) square_shift (0, 2) (0, 0) squareRow438 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 65, 900, 13254]) square_shift (1, 0) (0, 0) squareRow543 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1056, 15432]) square_shift (1, 2) (0, 0) squareRow600 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 89, 1212, 17610]) square_shift (2, 0) (0, 0) squareRow621 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 101, 1366, 19720]) square_shift (2, 2) (0, 0) squareRow628 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1546, 22372]) square_shift (3, 0) (0, 0) squareRow633 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 128, 1752, 25562]) square_shift (3, 3) (0, 0) squareRow636 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1932, 28214]) square_shift (4, 1) (0, 0) squareRow637 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30864]) square_shift (4, 2) (0, 0) squareRow638 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow187 : Row square {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)} [1, 13, 178, 2576, 39416] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3192]) square_shift (-1, 0) (-1, 0) squareRow947 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 28, 412, 6386]) square_shift (-1, 1) (-1, 1) squareRow850 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 43, 646, 10196]) square_shift (0, -1) (0, -1) squareRow458 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 57, 852, 13390]) square_shift (0, 2) (0, 0) squareRow439 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 70, 1030, 15964]) square_shift (1, 0) (0, 0) squareRow544 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 83, 1210, 18616]) square_shift (1, 2) (0, 0) squareRow601 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 96, 1390, 21264]) square_shift (2, 0) (0, 0) squareRow622 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 109, 1570, 23916]) square_shift (2, 2) (0, 0) squareRow629 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 122, 1750, 26568]) square_shift (3, 0) (0, 0) squareRow635 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 135, 1930, 29220]) square_shift (3, 2) (0, 0) squareRow637 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 149, 2136, 32412]) square_shift (4, 0) (0, 0) squareRow639 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 163, 2342, 35604]) square_shift (4, 2) (0, 0) squareRow640 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 178, 2576, 39416]) square_shift (5, 1) (0, 0) squareRow641 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow188 : Row square {(0, 0), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2)} [1, 11, 132, 1710, 23746] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2574]) square_shift (-1, 0) (-1, 0) squareRow948 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 332, 4684]) square_shift (-1, 2) (-1, 2) squareRow748 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 488, 6860]) square_shift (-1, 3) (-1, 3) squareRow702 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 644, 9036]) square_shift (0, -1) (0, -1) squareRow459 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 774, 10686]) square_shift (0, 1) (0, 0) squareRow337 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 954, 13332]) square_shift (0, 4) (0, 0) squareRow642 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1110, 15510]) square_shift (1, -1) (0, 0) squareRow643 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 97, 1264, 17616]) square_shift (1, 3) (0, 0) squareRow644 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 109, 1420, 19794]) square_shift (2, 0) (0, 0) squareRow645 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1554, 21568]) square_shift (2, 1) (0, 0) squareRow646 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1710, 23746]) square_shift (2, 2) (0, 0) squareRow647 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow189 : Row square {(0, 0), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2)} [1, 11, 132, 1712, 23820] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2574]) square_shift (-1, 0) (-1, 0) squareRow949 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 26, 356, 5148]) square_shift (-1, 2) (-1, 2) squareRow749 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 38, 510, 7254]) square_shift (0, -1) (0, -1) squareRow460 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 640, 8904]) square_shift (0, 1) (0, 0) squareRow378 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 796, 11082]) square_shift (0, 3) (0, 0) squareRow643 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 74, 976, 13730]) square_shift (1, -2) (0, 0) squareRow648 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 86, 1132, 15910]) square_shift (1, 3) (0, 0) squareRow649 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 98, 1288, 18088]) square_shift (2, -1) (0, 0) squareRow650 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 109, 1422, 19864]) square_shift (2, 0) (0, 0) squareRow651 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1556, 21640]) square_shift (2, 1) (0, 0) squareRow652 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1712, 23820]) square_shift (2, 2) (0, 0) squareRow653 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow190 : Row square {(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3)} [1, 11, 132, 1712, 23820] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (1, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2574]) square_shift (-1, 0) (-1, 0) squareRow950 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 26, 356, 5148]) square_shift (-1, 2) (-1, 2) squareRow750 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 38, 512, 7326]) square_shift (0, -1) (0, -1) squareRow461 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 642, 8976]) square_shift (0, 1) (0, 0) squareRow391 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 796, 11082]) square_shift (0, 3) (0, 0) squareRow644 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 952, 13262]) square_shift (1, -1) (0, 0) squareRow649 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 86, 1132, 15910]) square_shift (1, 4) (0, 0) squareRow654 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 98, 1288, 18090]) square_shift (2, 0) (0, 0) squareRow655 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 109, 1422, 19866]) square_shift (2, 1) (0, 0) squareRow656 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1556, 21642]) square_shift (2, 2) (0, 0) squareRow657 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1712, 23820]) square_shift (2, 3) (0, 0) squareRow658 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow191 : Row square {(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0)} [1, 11, 132, 1712, 23820] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2574]) square_shift (-1, 0) (-1, 0) squareRow951 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 26, 356, 5148]) square_shift (-1, 2) (-1, 2) squareRow751 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 38, 512, 7326]) square_shift (0, -1) (0, -1) squareRow462 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 642, 8976]) square_shift (0, 1) (0, 0) squareRow392 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 798, 11154]) square_shift (0, 3) (0, 0) squareRow645 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 932, 12930]) square_shift (1, -1) (0, 0) squareRow651 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1088, 15110]) square_shift (1, 3) (0, 0) squareRow655 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1244, 17288]) square_shift (2, -1) (0, 0) squareRow659 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1376, 18998]) square_shift (2, 1) (0, 0) squareRow660 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1532, 21174]) square_shift (2, 2) (0, 0) squareRow661 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1712, 23820]) square_shift (3, 0) (0, 0) squareRow662 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow192 : Row square {(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1)} [1, 10, 112, 1374, 18236] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2110]) square_shift (-1, 0) (-1, 0) squareRow952 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 308, 4220]) square_shift (-1, 2) (-1, 2) squareRow752 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 35, 442, 5994]) square_shift (0, -1) (0, -1) squareRow463 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 552, 7312]) square_shift (0, 1) (0, 0) squareRow393 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 686, 9086]) square_shift (0, 3) (0, 0) squareRow646 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 820, 10862]) square_shift (1, -1) (0, 0) squareRow652 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 954, 12638]) square_shift (1, 3) (0, 0) squareRow656 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1086, 14348]) square_shift (2, 0) (0, 0) squareRow660 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1218, 16058]) square_shift (2, 2) (0, 0) squareRow663 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1374, 18236]) square_shift (3, 1) (0, 0) squareRow664 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow193 : Row square {(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 2)} [1, 11, 132, 1712, 23820] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2574]) square_shift (-1, 0) (-1, 0) squareRow953 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 26, 356, 5148]) square_shift (-1, 2) (-1, 2) squareRow753 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 38, 512, 7326]) square_shift (0, -1) (0, -1) squareRow464 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 642, 8976]) square_shift (0, 1) (0, 0) squareRow394 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 798, 11154]) square_shift (0, 3) (0, 0) squareRow647 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 954, 13334]) square_shift (1, -1) (0, 0) squareRow653 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1088, 15110]) square_shift (1, 3) (0, 0) squareRow657 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1244, 17286]) square_shift (2, 0) (0, 0) squareRow661 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1376, 18996]) square_shift (2, 1) (0, 0) squareRow663 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1532, 21174]) square_shift (2, 3) (0, 0) squareRow665 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1712, 23820]) square_shift (3, 2) (0, 0) squareRow666 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow194 : Row square {(0, 0), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)} [1, 12, 154, 2112, 30856] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3186]) square_shift (-1, 0) (-1, 0) squareRow954 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 28, 412, 6372]) square_shift (-1, 3) (-1, 3) squareRow703 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 41, 592, 9022]) square_shift (0, -1) (0, -1) squareRow465 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 746, 11128]) square_shift (0, 1) (0, 0) squareRow460 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 65, 900, 13234]) square_shift (0, 2) (0, 0) squareRow644 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1080, 15884]) square_shift (0, 4) (0, 0) squareRow668 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 91, 1260, 18536]) square_shift (1, -1) (0, 0) squareRow669 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 104, 1440, 21188]) square_shift (1, 4) (0, 0) squareRow670 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 117, 1620, 23840]) square_shift (2, 0) (0, 0) squareRow671 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1776, 26022]) square_shift (2, 1) (0, 0) squareRow672 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1932, 28204]) square_shift (2, 2) (0, 0) squareRow673 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30856]) square_shift (2, 3) (0, 0) squareRow674 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow195 : Row square {(0, 0), (1, -4), (1, -3), (1, -2), (1, -1), (1, 0)} [1, 13, 178, 2576, 39416] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -4), (1, -3), (1, -2), (1, -1), (1, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 15, 234, 3810]) square_shift (-1, 0) (-1, 0) squareRow955 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 29, 440, 7002]) square_shift (0, -4) (0, -4) squareRow675 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 42, 620, 9654]) square_shift (0, -3) (0, -3) squareRow669 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 55, 800, 12302]) square_shift (0, -2) (0, -2) squareRow648 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 68, 978, 14876]) square_shift (0, -1) (0, -1) squareRow467 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 82, 1184, 18068]) square_shift (0, 1) (0, 0) squareRow466 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 97, 1418, 21880]) square_shift (1, -5) (0, 0) squareRow676 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 111, 1624, 25074]) square_shift (1, 1) (0, 0) squareRow677 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 125, 1830, 28266]) square_shift (2, -4) (0, 0) squareRow678 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 138, 2010, 30918]) square_shift (2, -3) (0, 0) squareRow679 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 151, 2190, 33570]) square_shift (2, -2) (0, 0) squareRow680 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 164, 2370, 36222]) square_shift (2, -1) (0, 0) squareRow681 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 178, 2576, 39416]) square_shift (2, 0) (0, 0) squareRow682 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow196 : Row square {(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (1, 1)} [1, 12, 154, 2114, 30954] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (1, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3192]) square_shift (-1, 0) (-1, 0) squareRow956 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5844]) square_shift (0, -3) (0, -3) squareRow670 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 542, 8024]) square_shift (0, -2) (0, -2) squareRow649 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 51, 696, 10136]) square_shift (0, -1) (0, -1) squareRow472 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 874, 12710]) square_shift (0, 1) (0, 0) squareRow467 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1080, 15904]) square_shift (1, -4) (0, 0) squareRow677 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 92, 1286, 19098]) square_shift (1, 2) (0, 0) squareRow683 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 105, 1466, 21750]) square_shift (2, -3) (0, 0) squareRow684 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 117, 1622, 23934]) square_shift (2, -2) (0, 0) squareRow685 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1778, 26118]) square_shift (2, -1) (0, 0) squareRow686 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1934, 28302]) square_shift (2, 0) (0, 0) squareRow687 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2114, 30954]) square_shift (2, 1) (0, 0) squareRow688 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow197 : Row square {(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -3)} [1, 12, 154, 2112, 30864] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3190]) square_shift (-1, 0) (-1, 0) squareRow957 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5842]) square_shift (0, -3) (0, -3) squareRow671 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 542, 8020]) square_shift (0, -2) (0, -2) squareRow650 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 51, 696, 10130]) square_shift (0, -1) (0, -1) squareRow473 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 876, 12780]) square_shift (0, 1) (0, 0) squareRow468 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1056, 15432]) square_shift (1, -4) (0, 0) squareRow679 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1236, 18084]) square_shift (1, 1) (0, 0) squareRow684 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 103, 1416, 20734]) square_shift (2, -4) (0, 0) squareRow689 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1570, 22844]) square_shift (2, -2) (0, 0) squareRow690 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1726, 25022]) square_shift (2, -1) (0, 0) squareRow691 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1906, 27674]) square_shift (2, 0) (0, 0) squareRow692 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30864]) square_shift (3, -3) (0, 0) squareRow693 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow198 : Row square {(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -2)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow958 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4832]) square_shift (0, -3) (0, -3) squareRow672 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 470, 6608]) square_shift (0, -2) (0, -2) squareRow651 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 47, 602, 8322]) square_shift (0, -1) (0, -1) squareRow474 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 758, 10504]) square_shift (0, 1) (0, 0) squareRow469 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 938, 13156]) square_shift (1, -4) (0, 0) squareRow680 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1094, 15340]) square_shift (1, 1) (0, 0) squareRow685 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1248, 17450]) square_shift (2, -3) (0, 0) squareRow690 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19164]) square_shift (2, -1) (0, 0) squareRow694 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536, 21344]) square_shift (2, 0) (0, 0) squareRow695 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (3, -2) (0, 0) squareRow696 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow199 : Row square {(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -1)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow959 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4832]) square_shift (0, -3) (0, -3) squareRow673 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 470, 6608]) square_shift (0, -2) (0, -2) squareRow652 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 47, 602, 8322]) square_shift (0, -1) (0, -1) squareRow475 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 758, 10504]) square_shift (0, 1) (0, 0) squareRow470 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 938, 13156]) square_shift (1, -4) (0, 0) squareRow681 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1094, 15340]) square_shift (1, 1) (0, 0) squareRow686 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1250, 17518]) square_shift (2, -3) (0, 0) squareRow691 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1382, 19232]) square_shift (2, -2) (0, 0) squareRow694 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536, 21344]) square_shift (2, 0) (0, 0) squareRow697 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (3, -1) (0, 0) squareRow698 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow200 : Row square {(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, 0)} [1, 12, 154, 2114, 30954] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3192]) square_shift (-1, 0) (-1, 0) squareRow960 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5844]) square_shift (0, -3) (0, -3) squareRow674 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 542, 8024]) square_shift (0, -2) (0, -2) squareRow653 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 51, 696, 10136]) square_shift (0, -1) (0, -1) squareRow476 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 876, 12788]) square_shift (0, 1) (0, 0) squareRow471 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1082, 15982]) square_shift (1, -4) (0, 0) squareRow682 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1238, 18166]) square_shift (1, 1) (0, 0) squareRow687 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 103, 1418, 20818]) square_shift (2, -3) (0, 0) squareRow692 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1574, 22998]) square_shift (2, -2) (0, 0) squareRow695 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1728, 25110]) square_shift (2, -1) (0, 0) squareRow697 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1908, 27762]) square_shift (2, 1) (0, 0) squareRow699 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2114, 30954]) square_shift (3, 0) (0, 0) squareRow700 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow201 : Row square {(0, 0), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2)} [1, 12, 154, 2114, 30954] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (1, 1), (1, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3190]) square_shift (-1, 0) (-1, 0) squareRow961 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5838]) square_shift (0, -2) (0, -2) squareRow654 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 540, 7950]) square_shift (0, -1) (0, -1) squareRow486 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 51, 694, 10062]) square_shift (0, 1) (0, 0) squareRow472 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 874, 12710]) square_shift (0, 2) (0, 0) squareRow648 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1080, 15904]) square_shift (1, -3) (0, 0) squareRow683 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 92, 1286, 19098]) square_shift (1, 3) (0, 0) squareRow704 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 105, 1466, 21750]) square_shift (2, -2) (0, 0) squareRow705 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 117, 1622, 23934]) square_shift (2, -1) (0, 0) squareRow706 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1778, 26118]) square_shift (2, 0) (0, 0) squareRow707 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1934, 28302]) square_shift (2, 1) (0, 0) squareRow708 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2114, 30954]) square_shift (2, 2) (0, 0) squareRow709 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow202 : Row square {(0, 0), (1, -2), (1, -1), (1, 0), (1, 1), (2, -2)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (1, 1), (2, -2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow962 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4830]) square_shift (0, -2) (0, -2) squareRow655 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 468, 6544]) square_shift (0, -1) (0, -1) squareRow487 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 622, 8654]) square_shift (0, 1) (0, 0) squareRow473 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 778, 10838]) square_shift (1, -3) (0, 0) squareRow685 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 958, 13490]) square_shift (1, 2) (0, 0) squareRow705 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1114, 15672]) square_shift (2, -3) (0, 0) squareRow710 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1246, 17386]) square_shift (2, -1) (0, 0) squareRow711 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19162]) square_shift (2, 0) (0, 0) squareRow712 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536, 21344]) square_shift (2, 1) (0, 0) squareRow713 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (3, -2) (0, 0) squareRow714 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow203 : Row square {(0, 0), (1, -2), (1, -1), (1, 0), (1, 1), (2, -1)} [1, 10, 112, 1380, 18468] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (1, 1), (2, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2182]) square_shift (-1, 0) (-1, 0) squareRow963 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 290, 3958]) square_shift (0, -2) (0, -2) squareRow656 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 402, 5336]) square_shift (0, -1) (0, -1) squareRow488 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 534, 7050]) square_shift (0, 1) (0, 0) squareRow474 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 690, 9234]) square_shift (1, -3) (0, 0) squareRow686 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 68, 846, 11418]) square_shift (1, 2) (0, 0) squareRow706 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 79, 978, 13132]) square_shift (2, -2) (0, 0) squareRow711 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1090, 14510]) square_shift (2, 0) (0, 0) squareRow715 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1224, 16286]) square_shift (2, 1) (0, 0) squareRow716 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1380, 18468]) square_shift (3, -1) (0, 0) squareRow717 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow204 : Row square {(0, 0), (1, -2), (1, -1), (1, 0), (1, 1), (2, 0)} [1, 10, 112, 1380, 18468] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (1, 1), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2182]) square_shift (-1, 0) (-1, 0) squareRow964 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 290, 3958]) square_shift (0, -2) (0, -2) squareRow657 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 402, 5336]) square_shift (0, -1) (0, -1) squareRow489 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 534, 7050]) square_shift (0, 1) (0, 0) squareRow475 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 690, 9234]) square_shift (1, -3) (0, 0) squareRow687 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 68, 846, 11418]) square_shift (1, 2) (0, 0) squareRow707 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 79, 980, 13194]) square_shift (2, -2) (0, 0) squareRow712 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1092, 14572]) square_shift (2, -1) (0, 0) squareRow715 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1224, 16286]) square_shift (2, 1) (0, 0) squareRow718 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1380, 18468]) square_shift (3, 0) (0, 0) squareRow719 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow205 : Row square {(0, 0), (1, -2), (1, -1), (1, 0), (1, 1), (2, 1)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (1, 1), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow965 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4828]) square_shift (0, -2) (0, -2) squareRow658 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 468, 6542]) square_shift (0, -1) (0, -1) squareRow490 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 622, 8654]) square_shift (0, 1) (0, 0) squareRow476 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 802, 11306]) square_shift (1, -3) (0, 0) squareRow688 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 958, 13490]) square_shift (1, 2) (0, 0) squareRow708 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1114, 15672]) square_shift (2, -2) (0, 0) squareRow713 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1248, 17448]) square_shift (2, -1) (0, 0) squareRow716 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19162]) square_shift (2, 0) (0, 0) squareRow718 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536, 21344]) square_shift (2, 2) (0, 0) squareRow720 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (3, 1) (0, 0) squareRow721 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow206 : Row square {(0, 0), (1, -2), (1, -1), (1, 0), (2, -3), (2, -2)} [1, 11, 132, 1714, 23912] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -3), (2, -2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2648]) square_shift (-1, 0) (-1, 0) squareRow966 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4826]) square_shift (0, -2) (0, -2) squareRow659 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 468, 6538]) square_shift (0, -1) (0, -1) squareRow491 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 624, 8718]) square_shift (0, 1) (0, 0) squareRow477 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 778, 10828]) square_shift (1, -3) (0, 0) squareRow690 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 934, 13010]) square_shift (1, 1) (0, 0) squareRow710 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1114, 15660]) square_shift (2, -4) (0, 0) squareRow722 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1246, 17374]) square_shift (2, -1) (0, 0) squareRow723 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1402, 19552]) square_shift (2, 0) (0, 0) squareRow724 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1558, 21732]) square_shift (3, -3) (0, 0) squareRow725 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23912]) square_shift (3, -2) (0, 0) squareRow726 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow207 : Row square {(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1)} [1, 10, 110, 1318, 17066] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2108]) square_shift (-1, 0) (-1, 0) squareRow967 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3818]) square_shift (0, -2) (0, -2) squareRow660 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 396, 5134]) square_shift (0, -1) (0, -1) squareRow492 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 528, 6846]) square_shift (0, 1) (0, 0) squareRow478 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 660, 8560]) square_shift (1, -3) (0, 0) squareRow694 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 792, 10274]) square_shift (1, 1) (0, 0) squareRow711 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 924, 11988]) square_shift (2, -3) (0, 0) squareRow723 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 88, 1054, 13638]) square_shift (2, 0) (0, 0) squareRow727 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1186, 15352]) square_shift (3, -2) (0, 0) squareRow728 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1318, 17066]) square_shift (3, -1) (0, 0) squareRow729 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow208 : Row square {(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, 0)} [1, 11, 132, 1712, 23820] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2646]) square_shift (-1, 0) (-1, 0) squareRow968 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4822]) square_shift (0, -2) (0, -2) squareRow661 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 468, 6532]) square_shift (0, -1) (0, -1) squareRow493 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 624, 8710]) square_shift (0, 1) (0, 0) squareRow479 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 780, 10890]) square_shift (1, -3) (0, 0) squareRow695 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 914, 12666]) square_shift (1, 1) (0, 0) squareRow712 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1070, 14844]) square_shift (2, -3) (0, 0) squareRow724 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 94, 1200, 16494]) square_shift (2, -1) (0, 0) squareRow727 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 106, 1356, 18672]) square_shift (2, 1) (0, 0) squareRow730 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534, 21246]) square_shift (3, -2) (0, 0) squareRow731 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1712, 23820]) square_shift (3, 0) (0, 0) squareRow732 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow209 : Row square {(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (3, -2)} [1, 12, 154, 2110, 30768] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (3, -2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3188]) square_shift (-1, 0) (-1, 0) squareRow969 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5834]) square_shift (0, -2) (0, -2) squareRow662 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 540, 7942]) square_shift (0, -1) (0, -1) squareRow494 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 720, 10590]) square_shift (0, 1) (0, 0) squareRow480 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 65, 900, 13240]) square_shift (1, -3) (0, 0) squareRow696 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1080, 15890]) square_shift (1, 1) (0, 0) squareRow714 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1236, 18070]) square_shift (2, -3) (0, 0) squareRow726 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 101, 1368, 19784]) square_shift (2, -1) (0, 0) squareRow728 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1546, 22358]) square_shift (2, 0) (0, 0) squareRow731 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1726, 25006]) square_shift (3, -3) (0, 0) squareRow733 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1904, 27578]) square_shift (3, -1) (0, 0) squareRow734 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2110, 30768]) square_shift (4, -2) (0, 0) squareRow735 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow210 : Row square {(0, 0), (1, -2), (1, -1), (1, 0), (2, -1), (2, 0)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -1), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2110]) square_shift (-1, 0) (-1, 0) squareRow970 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3820]) square_shift (0, -2) (0, -2) squareRow663 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 396, 5138]) square_shift (0, -1) (0, -1) squareRow495 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 528, 6852]) square_shift (0, 1) (0, 0) squareRow481 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 682, 8964]) square_shift (1, -3) (0, 0) squareRow697 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 794, 10342]) square_shift (1, 1) (0, 0) squareRow715 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 924, 11992]) square_shift (2, -2) (0, 0) squareRow727 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 88, 1056, 13708]) square_shift (2, 1) (0, 0) squareRow736 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1188, 15424]) square_shift (3, -1) (0, 0) squareRow737 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (3, 0) (0, 0) squareRow738 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow211 : Row square {(0, 0), (1, -2), (1, -1), (1, 0), (2, -1), (3, -1)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -1), (3, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow971 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4828]) square_shift (0, -2) (0, -2) squareRow664 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 468, 6542]) square_shift (0, -1) (0, -1) squareRow496 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 624, 8724]) square_shift (0, 1) (0, 0) squareRow482 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 804, 11374]) square_shift (1, -3) (0, 0) squareRow698 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 960, 13556]) square_shift (1, 1) (0, 0) squareRow717 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1092, 15270]) square_shift (2, -2) (0, 0) squareRow729 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1224, 16986]) square_shift (2, 0) (0, 0) squareRow737 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19164]) square_shift (3, -2) (0, 0) squareRow739 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536, 21342]) square_shift (3, 0) (0, 0) squareRow740 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (4, -1) (0, 0) squareRow741 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow212 : Row square {(0, 0), (1, -2), (1, -1), (1, 0), (2, 0), (2, 1)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow972 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4828]) square_shift (0, -2) (0, -2) squareRow665 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 468, 6542]) square_shift (0, -1) (0, -1) squareRow497 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 624, 8720]) square_shift (0, 1) (0, 0) squareRow483 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 804, 11372]) square_shift (1, -3) (0, 0) squareRow699 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 936, 13086]) square_shift (1, 1) (0, 0) squareRow718 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1092, 15264]) square_shift (2, -2) (0, 0) squareRow730 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1224, 16980]) square_shift (2, -1) (0, 0) squareRow736 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1404, 19630]) square_shift (2, 2) (0, 0) squareRow742 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1560, 21812]) square_shift (3, 0) (0, 0) squareRow743 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (3, 1) (0, 0) squareRow744 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow213 : Row square {(0, 0), (1, -2), (1, -1), (1, 0), (2, 0), (3, 0)} [1, 12, 154, 2112, 30858] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, 0), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3190]) square_shift (-1, 0) (-1, 0) squareRow973 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5836]) square_shift (0, -2) (0, -2) squareRow666 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 540, 7946]) square_shift (0, -1) (0, -1) squareRow498 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 720, 10596]) square_shift (0, 1) (0, 0) squareRow484 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 66, 926, 13788]) square_shift (1, -3) (0, 0) squareRow700 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1082, 15970]) square_shift (1, 1) (0, 0) squareRow719 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 91, 1260, 18544]) square_shift (2, -2) (0, 0) squareRow732 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1392, 20260]) square_shift (2, -1) (0, 0) squareRow738 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1548, 22442]) square_shift (2, 1) (0, 0) squareRow743 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1726, 25016]) square_shift (3, -1) (0, 0) squareRow745 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1906, 27666]) square_shift (3, 1) (0, 0) squareRow746 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30858]) square_shift (4, 0) (0, 0) squareRow747 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow214 : Row square {(0, 0), (1, -2), (1, 0), (2, -2), (2, -1), (2, 0)} [1, 12, 152, 2040, 29026] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -2), (1, 0), (2, -2), (2, -1), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 204, 3106]) square_shift (-1, 0) (-1, 0) squareRow974 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 382, 5676]) square_shift (0, -2) (0, -2) squareRow667 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 534, 7714]) square_shift (0, -1) (0, -1) squareRow515 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 712, 10286]) square_shift (0, 1) (0, 0) squareRow485 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 65, 890, 12860]) square_shift (1, -3) (0, 0) squareRow701 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1020, 14510]) square_shift (1, -1) (0, 0) squareRow727 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 88, 1174, 16620]) square_shift (1, 1) (0, 0) squareRow748 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 101, 1352, 19194]) square_shift (2, -3) (0, 0) squareRow749 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1530, 21768]) square_shift (2, 1) (0, 0) squareRow750 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1708, 24342]) square_shift (3, -2) (0, 0) squareRow751 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 139, 1862, 26452]) square_shift (3, -1) (0, 0) squareRow752 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 152, 2040, 29026]) square_shift (3, 0) (0, 0) squareRow753 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow215 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (1, 3)} [1, 12, 154, 2114, 30954] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (1, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3192]) square_shift (-1, 0) (-1, 0) squareRow975 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 384, 5766]) square_shift (0, -1) (0, -1) squareRow516 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 538, 7878]) square_shift (0, 1) (0, 0) squareRow486 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 51, 694, 10058]) square_shift (0, 2) (0, 0) squareRow649 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 874, 12710]) square_shift (0, 3) (0, 0) squareRow669 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1080, 15904]) square_shift (1, -2) (0, 0) squareRow704 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 92, 1286, 19098]) square_shift (1, 4) (0, 0) squareRow754 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 105, 1466, 21750]) square_shift (2, -1) (0, 0) squareRow755 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 117, 1622, 23934]) square_shift (2, 0) (0, 0) squareRow756 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1778, 26118]) square_shift (2, 1) (0, 0) squareRow757 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1934, 28302]) square_shift (2, 2) (0, 0) squareRow758 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2114, 30954]) square_shift (2, 3) (0, 0) squareRow759 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow216 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow976 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334, 4762]) square_shift (0, -1) (0, -1) squareRow517 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 466, 6476]) square_shift (0, 1) (0, 0) squareRow487 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 622, 8654]) square_shift (0, 2) (0, 0) squareRow650 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 778, 10838]) square_shift (1, -2) (0, 0) squareRow706 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 958, 13490]) square_shift (1, 3) (0, 0) squareRow755 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1114, 15672]) square_shift (2, -2) (0, 0) squareRow760 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1246, 17386]) square_shift (2, 0) (0, 0) squareRow761 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19162]) square_shift (2, 1) (0, 0) squareRow762 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536, 21344]) square_shift (2, 2) (0, 0) squareRow763 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (3, -1) (0, 0) squareRow764 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow217 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0)} [1, 10, 112, 1380, 18468] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2182]) square_shift (-1, 0) (-1, 0) squareRow977 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 288, 3896]) square_shift (0, -1) (0, -1) squareRow518 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 400, 5274]) square_shift (0, 1) (0, 0) squareRow488 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 534, 7050]) square_shift (0, 2) (0, 0) squareRow651 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 690, 9234]) square_shift (1, -2) (0, 0) squareRow707 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 68, 846, 11418]) square_shift (1, 3) (0, 0) squareRow756 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 79, 978, 13132]) square_shift (2, -1) (0, 0) squareRow761 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1090, 14510]) square_shift (2, 1) (0, 0) squareRow765 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1224, 16286]) square_shift (2, 2) (0, 0) squareRow766 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1380, 18468]) square_shift (3, 0) (0, 0) squareRow767 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow218 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 1)} [1, 10, 112, 1380, 18468] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2182]) square_shift (-1, 0) (-1, 0) squareRow978 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 288, 3896]) square_shift (0, -1) (0, -1) squareRow519 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 400, 5274]) square_shift (0, 1) (0, 0) squareRow489 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 534, 7050]) square_shift (0, 2) (0, 0) squareRow652 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 690, 9234]) square_shift (1, -2) (0, 0) squareRow708 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 68, 846, 11418]) square_shift (1, 3) (0, 0) squareRow757 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 79, 980, 13194]) square_shift (2, -1) (0, 0) squareRow762 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1092, 14572]) square_shift (2, 0) (0, 0) squareRow765 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1224, 16286]) square_shift (2, 2) (0, 0) squareRow768 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1380, 18468]) square_shift (3, 1) (0, 0) squareRow769 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

end RsaMoments.Checked
