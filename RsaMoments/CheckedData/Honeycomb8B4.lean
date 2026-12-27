module
public import RsaMoments.CheckedData.Honeycomb8B3

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem honeycombRow544 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (2, 2), (3, 1), (3, 2)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (2, 2), (3, 1), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1725 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1784 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26]) honeycomb_shift (1, 0) (0, 0) honeycombRow1263 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34]) honeycomb_shift (1, 2) (0, 0) honeycombRow1393 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43]) honeycomb_shift (2, 3) (0, 0) honeycombRow1459 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (3, 0) (0, 0) honeycombRow1460 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, 1) (0, 0) honeycombRow1461 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 2) (0, 0) honeycombRow1462 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow545 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, -1), (3, 0), (3, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, -1), (3, 0), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1732 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1785 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, 0) (0, 0) honeycombRow1264 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 2) (0, 0) honeycombRow1396 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, -1) (0, 0) honeycombRow1456 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (3, 2) (0, 0) honeycombRow1463 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (4, -1) (0, 0) honeycombRow1464 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78]) honeycomb_shift (4, 0) (0, 0) honeycombRow1465 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 1) (0, 0) honeycombRow1466 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow546 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, -1), (3, 0), (4, -1)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, -1), (3, 0), (4, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1738 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1786 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, 0) (0, 0) honeycombRow1265 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 2) (0, 0) honeycombRow1397 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, -1) (0, 0) honeycombRow1457 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (3, 1) (0, 0) honeycombRow1464 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (4, -2) (0, 0) honeycombRow1467 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (4, 0) (0, 0) honeycombRow1468 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (5, -1) (0, 0) honeycombRow1469 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow547 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, -1), (3, 0), (4, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, -1), (3, 0), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1737 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1787 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, 0) (0, 0) honeycombRow1266 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 2) (0, 0) honeycombRow1398 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, -1) (0, 0) honeycombRow1458 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (3, 1) (0, 0) honeycombRow1465 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (4, -1) (0, 0) honeycombRow1468 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 1) (0, 0) honeycombRow1470 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 0) (0, 0) honeycombRow1471 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow548 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1729 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1788 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, 0) (0, 0) honeycombRow1267 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (1, 2) (0, 0) honeycombRow1399 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (2, 2) (0, 0) honeycombRow1460 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (3, -1) (0, 0) honeycombRow1463 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66]) honeycomb_shift (4, 0) (0, 0) honeycombRow1472 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (4, 1) (0, 0) honeycombRow1473 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, 2) (0, 0) honeycombRow1474 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow549 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1734 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1789 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26]) honeycomb_shift (1, 0) (0, 0) honeycombRow1268 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 2) (0, 0) honeycombRow1400 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (3, -1) (0, 0) honeycombRow1465 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53]) honeycomb_shift (3, 2) (0, 0) honeycombRow1472 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, 1) (0, 0) honeycombRow1475 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (5, 0) (0, 0) honeycombRow1476 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow550 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (4, 1)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1733 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1790 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26]) honeycomb_shift (1, 0) (0, 0) honeycombRow1269 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 2) (0, 0) honeycombRow1401 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (3, -1) (0, 0) honeycombRow1466 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53]) honeycomb_shift (3, 2) (0, 0) honeycombRow1473 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, 0) (0, 0) honeycombRow1475 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (5, 1) (0, 0) honeycombRow1477 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow551 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 0), (4, 0), (4, 1)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 0), (4, 0), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1739 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1791 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26]) honeycomb_shift (1, 0) (0, 0) honeycombRow1270 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 2) (0, 0) honeycombRow1402 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (3, -1) (0, 0) honeycombRow1470 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (3, 1) (0, 0) honeycombRow1475 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (5, 0) (0, 0) honeycombRow1478 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (5, 1) (0, 0) honeycombRow1479 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow552 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 0), (4, 0), (5, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 0), (4, 0), (5, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1740 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1792 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, 0) (0, 0) honeycombRow1271 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 2) (0, 0) honeycombRow1403 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (3, -1) (0, 0) honeycombRow1471 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (3, 1) (0, 0) honeycombRow1476 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, 1) (0, 0) honeycombRow1478 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (5, -1) (0, 0) honeycombRow1480 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (6, 0) (0, 0) honeycombRow1481 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow553 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 1), (3, 2), (4, 1)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 1), (3, 2), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1731 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1793 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, 0) (0, 0) honeycombRow1272 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (1, 2) (0, 0) honeycombRow1404 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (2, 2) (0, 0) honeycombRow1461 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56]) honeycomb_shift (3, 0) (0, 0) honeycombRow1473 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 65]) honeycomb_shift (4, 0) (0, 0) honeycombRow1482 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (4, 2) (0, 0) honeycombRow1483 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (5, 1) (0, 0) honeycombRow1484 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow554 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 1), (3, 2), (4, 2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 1), (3, 2), (4, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1730 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1794 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, 0) (0, 0) honeycombRow1273 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (1, 2) (0, 0) honeycombRow1405 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (2, 2) (0, 0) honeycombRow1462 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (3, 0) (0, 0) honeycombRow1474 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, 1) (0, 0) honeycombRow1483 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 3) (0, 0) honeycombRow1485 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 2) (0, 0) honeycombRow1486 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow555 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 1), (4, 0), (4, 1)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 1), (4, 0), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1735 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1795 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26]) honeycomb_shift (1, 0) (0, 0) honeycombRow1274 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 2) (0, 0) honeycombRow1406 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43]) honeycomb_shift (3, 0) (0, 0) honeycombRow1475 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (3, 2) (0, 0) honeycombRow1482 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (5, 0) (0, 0) honeycombRow1487 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (5, 1) (0, 0) honeycombRow1488 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow556 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 1), (4, 1), (5, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 1), (4, 1), (5, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1736 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1796 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, 0) (0, 0) honeycombRow1275 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 2) (0, 0) honeycombRow1407 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (3, 0) (0, 0) honeycombRow1477 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (3, 2) (0, 0) honeycombRow1484 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, 0) (0, 0) honeycombRow1488 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (5, 2) (0, 0) honeycombRow1489 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (6, 1) (0, 0) honeycombRow1490 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow557 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1724 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1797 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, 0) (0, 0) honeycombRow1286 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (1, 2) (0, 0) honeycombRow1408 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, 3) (0, 0) honeycombRow1454 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 0) (0, 0) honeycombRow1459 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 3) (0, 0) honeycombRow1491 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 1) (0, 0) honeycombRow1492 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 2) (0, 0) honeycombRow1493 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow558 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (4, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1727 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1798 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, 0) (0, 0) honeycombRow1287 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (1, 2) (0, 0) honeycombRow1415 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (2, 0) (0, 0) honeycombRow1461 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 3) (0, 0) honeycombRow1492 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, 0) (0, 0) honeycombRow1494 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 2) (0, 0) honeycombRow1495 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 1) (0, 0) honeycombRow1496 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow559 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (4, 2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (3, 1), (3, 2), (4, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1726 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1799 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, 0) (0, 0) honeycombRow1288 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (1, 2) (0, 0) honeycombRow1416 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (2, 0) (0, 0) honeycombRow1462 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 3) (0, 0) honeycombRow1493 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, 1) (0, 0) honeycombRow1495 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 3) (0, 0) honeycombRow1497 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 2) (0, 0) honeycombRow1498 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow560 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1746 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1800 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, 0) (0, 0) honeycombRow1289 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 2) (0, 0) honeycombRow1421 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (2, 0) (0, 0) honeycombRow1475 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (3, -1) (0, 0) honeycombRow1499 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 2) (0, 0) honeycombRow1500 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (5, 0) (0, 0) honeycombRow1501 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 1) (0, 0) honeycombRow1502 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow561 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (4, 0), (4, 1)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (4, 0), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1744 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1801 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (1, 0) (0, 0) honeycombRow1290 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (1, 2) (0, 0) honeycombRow1422 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 51]) honeycomb_shift (2, 0) (0, 0) honeycombRow1482 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 61]) honeycomb_shift (2, 2) (0, 0) honeycombRow1494 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 71]) honeycomb_shift (3, 0) (0, 0) honeycombRow1500 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 82]) honeycomb_shift (4, 2) (0, 0) honeycombRow1504 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (5, 0) (0, 0) honeycombRow1505 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (5, 1) (0, 0) honeycombRow1506 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow562 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (4, 1), (4, 2)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (4, 1), (4, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1742 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1802 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (1, 0) (0, 0) honeycombRow1291 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (1, 2) (0, 0) honeycombRow1423 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (2, 0) (0, 0) honeycombRow1483 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, 2) (0, 0) honeycombRow1495 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (4, 0) (0, 0) honeycombRow1504 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (4, 3) (0, 0) honeycombRow1507 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 94]) honeycomb_shift (5, 1) (0, 0) honeycombRow1508 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (5, 2) (0, 0) honeycombRow1509 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow563 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (4, 1), (5, 1)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (4, 1), (5, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1745 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1803 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (1, 0) (0, 0) honeycombRow1292 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (1, 2) (0, 0) honeycombRow1424 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (2, 0) (0, 0) honeycombRow1484 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, 2) (0, 0) honeycombRow1496 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (4, 0) (0, 0) honeycombRow1506 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 83]) honeycomb_shift (4, 2) (0, 0) honeycombRow1508 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (5, 2) (0, 0) honeycombRow1510 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (6, 1) (0, 0) honeycombRow1511 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow564 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (4, 2), (4, 3)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (4, 2), (4, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1741 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1804 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (1, 0) (0, 0) honeycombRow1293 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (1, 2) (0, 0) honeycombRow1425 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (2, 0) (0, 0) honeycombRow1485 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, 2) (0, 0) honeycombRow1497 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (3, 3) (0, 0) honeycombRow1503 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (4, 1) (0, 0) honeycombRow1507 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (5, 2) (0, 0) honeycombRow1512 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (5, 3) (0, 0) honeycombRow1513 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow565 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (4, 2), (5, 2)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (4, 2), (5, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1743 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1805 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (1, 0) (0, 0) honeycombRow1294 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (1, 2) (0, 0) honeycombRow1426 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (2, 0) (0, 0) honeycombRow1486 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, 2) (0, 0) honeycombRow1498 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 72]) honeycomb_shift (4, 1) (0, 0) honeycombRow1509 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 83]) honeycomb_shift (4, 3) (0, 0) honeycombRow1512 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (5, 1) (0, 0) honeycombRow1514 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (6, 2) (0, 0) honeycombRow1515 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow566 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 0), (4, 1), (5, 0)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 0), (4, 1), (5, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1748 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1806 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (1, 0) (0, 0) honeycombRow1295 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 43]) honeycomb_shift (1, 2) (0, 0) honeycombRow1427 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (2, 0) (0, 0) honeycombRow1487 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (3, 0) (0, 0) honeycombRow1501 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (3, 2) (0, 0) honeycombRow1505 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (5, -1) (0, 0) honeycombRow1516 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (5, 1) (0, 0) honeycombRow1517 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (6, 0) (0, 0) honeycombRow1518 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow567 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 0), (4, 1), (5, 1)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 0), (4, 1), (5, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1747 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1807 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (1, 0) (0, 0) honeycombRow1296 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 43]) honeycomb_shift (1, 2) (0, 0) honeycombRow1428 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (2, 0) (0, 0) honeycombRow1488 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (3, 0) (0, 0) honeycombRow1502 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (3, 2) (0, 0) honeycombRow1506 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (5, 0) (0, 0) honeycombRow1517 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (5, 2) (0, 0) honeycombRow1519 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (6, 1) (0, 0) honeycombRow1520 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow568 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1749 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1808 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (1, 0) (0, 0) honeycombRow1297 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 43]) honeycomb_shift (1, 2) (0, 0) honeycombRow1429 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (2, 0) (0, 0) honeycombRow1489 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (3, 2) (0, 0) honeycombRow1510 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (4, 0) (0, 0) honeycombRow1519 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (4, 2) (0, 0) honeycombRow1521 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (6, 1) (0, 0) honeycombRow1522 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (6, 2) (0, 0) honeycombRow1523 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow569 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)} [1, 10, 108] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1750 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1809 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (1, 0) (0, 0) honeycombRow1298 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 43]) honeycomb_shift (1, 2) (0, 0) honeycombRow1430 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (2, 0) (0, 0) honeycombRow1490 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (3, 2) (0, 0) honeycombRow1511 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (4, 0) (0, 0) honeycombRow1520 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 86]) honeycomb_shift (5, 2) (0, 0) honeycombRow1522 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 97]) honeycomb_shift (6, 0) (0, 0) honeycombRow1524 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 108]) honeycomb_shift (7, 1) (0, 0) honeycombRow1525 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow570 : Row honeycomb {(0, 0), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1559 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1628 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow1560 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (0, 1) (0, 0) honeycombRow948 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (1, -1) (0, 0) honeycombRow1526 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (1, 3) (0, 0) honeycombRow1527 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (2, 2) (0, 0) honeycombRow1528 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (3, 0) (0, 0) honeycombRow1529 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (3, 1) (0, 0) honeycombRow1530 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow571 : Row honeycomb {(0, 0), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1586 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1871 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow774 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (0, 1) (0, 0) honeycombRow983 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (0, 3) (0, 0) honeycombRow1526 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, -1) (0, 0) honeycombRow1531 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (2, 2) (0, 0) honeycombRow1532 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (3, 0) (0, 0) honeycombRow1533 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (3, 1) (0, 0) honeycombRow1534 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow572 : Row honeycomb {(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1587 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1872 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (0, 1) (0, 0) honeycombRow991 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (0, 3) (0, 0) honeycombRow1528 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (1, -1) (0, 0) honeycombRow1532 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 3) (0, 0) honeycombRow1535 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (3, 0) (0, 0) honeycombRow1536 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78]) honeycomb_shift (3, 1) (0, 0) honeycombRow1537 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 2) (0, 0) honeycombRow1538 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow573 : Row honeycomb {(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1589 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1874 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (0, 1) (0, 0) honeycombRow992 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (0, 3) (0, 0) honeycombRow1529 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (1, -1) (0, 0) honeycombRow1533 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 2) (0, 0) honeycombRow1536 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (3, -1) (0, 0) honeycombRow1539 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (3, 1) (0, 0) honeycombRow1540 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (4, 0) (0, 0) honeycombRow1541 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow574 : Row honeycomb {(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1588 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1873 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (0, 1) (0, 0) honeycombRow993 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (0, 3) (0, 0) honeycombRow1530 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (1, -1) (0, 0) honeycombRow1534 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 2) (0, 0) honeycombRow1537 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (3, 0) (0, 0) honeycombRow1540 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 2) (0, 0) honeycombRow1542 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 1) (0, 0) honeycombRow1543 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow575 : Row honeycomb {(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -3), (2, -2), (2, -1)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -3), (2, -2), (2, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1914 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (0, -3) (0, -3) honeycombRow776 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (0, -2) (0, -2) honeycombRow1531 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, -1) (0, -1) honeycombRow855 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (0, 1) (0, 0) honeycombRow1047 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (2, -4) (0, 0) honeycombRow1545 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (2, 0) (0, 0) honeycombRow1546 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 85]) honeycomb_shift (3, -3) (0, 0) honeycombRow1547 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (3, -2) (0, 0) honeycombRow1548 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (3, -1) (0, 0) honeycombRow1549 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow576 : Row honeycomb {(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1913 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (0, -3) (0, -3) honeycombRow775 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (0, -2) (0, -2) honeycombRow1532 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, -1) (0, -1) honeycombRow854 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (0, 1) (0, 0) honeycombRow1048 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (2, -3) (0, 0) honeycombRow1546 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (2, 1) (0, 0) honeycombRow1550 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 86]) honeycomb_shift (3, -2) (0, 0) honeycombRow1551 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 96]) honeycomb_shift (3, -1) (0, 0) honeycombRow1552 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (3, 0) (0, 0) honeycombRow1553 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow577 : Row honeycomb {(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1916 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (0, -3) (0, -3) honeycombRow778 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (0, -2) (0, -2) honeycombRow1533 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, -1) (0, -1) honeycombRow857 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (0, 1) (0, 0) honeycombRow1049 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (2, -3) (0, 0) honeycombRow1548 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (2, 0) (0, 0) honeycombRow1551 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (3, -3) (0, 0) honeycombRow1554 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (3, -1) (0, 0) honeycombRow1555 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, -2) (0, 0) honeycombRow1556 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow578 : Row honeycomb {(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1915 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (0, -3) (0, -3) honeycombRow777 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (0, -2) (0, -2) honeycombRow1534 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, -1) (0, -1) honeycombRow856 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (0, 1) (0, 0) honeycombRow1050 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (2, -3) (0, 0) honeycombRow1549 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (2, 0) (0, 0) honeycombRow1552 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 85]) honeycomb_shift (3, -2) (0, 0) honeycombRow1555 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (3, 0) (0, 0) honeycombRow1557 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, -1) (0, 0) honeycombRow1558 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow579 : Row honeycomb {(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1917 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (0, -2) (0, -2) honeycombRow1535 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (0, -1) (0, -1) honeycombRow858 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 41]) honeycomb_shift (0, 1) (0, 0) honeycombRow1056 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (1, -3) (0, 0) honeycombRow1550 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (1, 1) (0, 0) honeycombRow1561 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (3, -2) (0, 0) honeycombRow1563 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 83]) honeycomb_shift (3, -1) (0, 0) honeycombRow1564 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (3, 0) (0, 0) honeycombRow1565 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (3, 1) (0, 0) honeycombRow1566 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow580 : Row honeycomb {(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -2)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1920 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (0, -2) (0, -2) honeycombRow1536 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (0, -1) (0, -1) honeycombRow861 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 1) (0, 0) honeycombRow1057 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, -3) (0, 0) honeycombRow1551 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (2, 1) (0, 0) honeycombRow1563 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (3, -3) (0, 0) honeycombRow1567 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 85]) honeycomb_shift (3, -1) (0, 0) honeycombRow1568 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (3, 0) (0, 0) honeycombRow1569 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, -2) (0, 0) honeycombRow1570 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow581 : Row honeycomb {(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1919 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (0, -2) (0, -2) honeycombRow1537 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (0, -1) (0, -1) honeycombRow860 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, 0) honeycombRow1058 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, -3) (0, 0) honeycombRow1552 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 1) (0, 0) honeycombRow1564 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (3, -2) (0, 0) honeycombRow1568 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 0) (0, 0) honeycombRow1571 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, -1) (0, 0) honeycombRow1572 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow582 : Row honeycomb {(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1918 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (0, -2) (0, -2) honeycombRow1538 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (0, -1) (0, -1) honeycombRow859 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, 0) honeycombRow1059 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, -3) (0, 0) honeycombRow1553 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 1) (0, 0) honeycombRow1565 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (3, -2) (0, 0) honeycombRow1569 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, -1) (0, 0) honeycombRow1571 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 0) (0, 0) honeycombRow1573 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow583 : Row honeycomb {(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -3), (3, -2)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -3), (3, -2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1924 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (0, -2) (0, -2) honeycombRow1539 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (0, -1) (0, -1) honeycombRow865 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 1) (0, 0) honeycombRow1060 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (1, -3) (0, 0) honeycombRow1554 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, -3) (0, 0) honeycombRow1562 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (2, 0) (0, 0) honeycombRow1567 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (3, -1) (0, 0) honeycombRow1574 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (4, -3) (0, 0) honeycombRow1575 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, -2) (0, 0) honeycombRow1576 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow584 : Row honeycomb {(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (3, -1)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1922 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (0, -2) (0, -2) honeycombRow1540 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (0, -1) (0, -1) honeycombRow863 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 1) (0, 0) honeycombRow1061 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, -3) (0, 0) honeycombRow1555 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (2, 0) (0, 0) honeycombRow1568 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (3, -3) (0, 0) honeycombRow1574 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (3, 0) (0, 0) honeycombRow1577 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 94]) honeycomb_shift (4, -2) (0, 0) honeycombRow1578 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (4, -1) (0, 0) honeycombRow1579 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow585 : Row honeycomb {(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (4, -2)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (4, -2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1925 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (0, -2) (0, -2) honeycombRow1541 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (0, -1) (0, -1) honeycombRow866 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 1) (0, 0) honeycombRow1062 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, -3) (0, 0) honeycombRow1556 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (2, 0) (0, 0) honeycombRow1570 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (3, -3) (0, 0) honeycombRow1576 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 85]) honeycomb_shift (3, -1) (0, 0) honeycombRow1578 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (4, -1) (0, 0) honeycombRow1580 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (5, -2) (0, 0) honeycombRow1581 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow586 : Row honeycomb {(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (3, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1921 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (0, -2) (0, -2) honeycombRow1542 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (0, -1) (0, -1) honeycombRow862 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, 0) honeycombRow1063 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, -3) (0, 0) honeycombRow1557 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 0) (0, 0) honeycombRow1571 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, -2) (0, 0) honeycombRow1577 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, -1) (0, 0) honeycombRow1582 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 0) (0, 0) honeycombRow1583 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow587 : Row honeycomb {(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (4, -1)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (4, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1923 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (0, -2) (0, -2) honeycombRow1543 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (0, -1) (0, -1) honeycombRow864 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 1) (0, 0) honeycombRow1064 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, -3) (0, 0) honeycombRow1558 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (2, 0) (0, 0) honeycombRow1572 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (3, -2) (0, 0) honeycombRow1579 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 83]) honeycomb_shift (3, 0) (0, 0) honeycombRow1582 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (4, -2) (0, 0) honeycombRow1584 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (5, -1) (0, 0) honeycombRow1585 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow588 : Row honeycomb {(0, 0), (1, -2), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1), (3, 0)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -2), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1996 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (0, -2) (0, -2) honeycombRow1544 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 1) (0, 0) honeycombRow1065 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, -3) (0, 0) honeycombRow1559 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (1, -1) (0, 0) honeycombRow1571 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 1) (0, 0) honeycombRow1586 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (3, -2) (0, 0) honeycombRow1587 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (4, -1) (0, 0) honeycombRow1588 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (4, 0) (0, 0) honeycombRow1589 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow589 : Row honeycomb {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 0), (2, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 0), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1877 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (0, -1) (0, -1) honeycombRow842 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (0, 1) (0, 0) honeycombRow1072 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (0, 2) (0, 0) honeycombRow1531 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, -2) (0, 0) honeycombRow1590 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 2) (0, 0) honeycombRow1591 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (3, -1) (0, 0) honeycombRow1592 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 0) (0, 0) honeycombRow1593 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 1) (0, 0) honeycombRow1594 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow590 : Row honeycomb {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1876 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (0, -1) (0, -1) honeycombRow841 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (0, 1) (0, 0) honeycombRow1084 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (0, 2) (0, 0) honeycombRow1532 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, -1) (0, 0) honeycombRow1591 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 3) (0, 0) honeycombRow1595 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (3, 0) (0, 0) honeycombRow1596 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78]) honeycomb_shift (3, 1) (0, 0) honeycombRow1597 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 2) (0, 0) honeycombRow1598 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow591 : Row honeycomb {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1879 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (0, -1) (0, -1) honeycombRow844 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (0, 1) (0, 0) honeycombRow1085 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (0, 2) (0, 0) honeycombRow1533 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, -1) (0, 0) honeycombRow1593 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 2) (0, 0) honeycombRow1596 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, -1) (0, 0) honeycombRow1599 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 1) (0, 0) honeycombRow1600 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 0) (0, 0) honeycombRow1601 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow592 : Row honeycomb {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1878 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (0, -1) (0, -1) honeycombRow843 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (0, 1) (0, 0) honeycombRow1086 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (0, 2) (0, 0) honeycombRow1534 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, -1) (0, 0) honeycombRow1594 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 2) (0, 0) honeycombRow1597 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (3, 0) (0, 0) honeycombRow1600 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 2) (0, 0) honeycombRow1602 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 1) (0, 0) honeycombRow1603 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow593 : Row honeycomb {(0, 0), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (2, 0), (2, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (2, 0), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1890 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (0, -1) (0, -1) honeycombRow845 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (0, 1) (0, 0) honeycombRow1101 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, -2) (0, 0) honeycombRow1561 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (1, 2) (0, 0) honeycombRow1590 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (3, -2) (0, 0) honeycombRow1604 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (3, -1) (0, 0) honeycombRow1605 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 0) (0, 0) honeycombRow1606 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 1) (0, 0) honeycombRow1607 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow594 : Row honeycomb {(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1), (3, -1)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1893 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (0, -1) (0, -1) honeycombRow848 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26]) honeycomb_shift (0, 1) (0, 0) honeycombRow1113 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 2) (0, 0) honeycombRow1592 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (2, -2) (0, 0) honeycombRow1605 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (3, 0) (0, 0) honeycombRow1608 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (3, 1) (0, 0) honeycombRow1609 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, -1) (0, 0) honeycombRow1610 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow595 : Row honeycomb {(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1), (3, 0)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1892 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (0, -1) (0, -1) honeycombRow847 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26]) honeycomb_shift (0, 1) (0, 0) honeycombRow1114 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 2) (0, 0) honeycombRow1593 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (2, -2) (0, 0) honeycombRow1606 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (3, -1) (0, 0) honeycombRow1608 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (3, 1) (0, 0) honeycombRow1611 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 0) (0, 0) honeycombRow1612 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow596 : Row honeycomb {(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1), (3, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1891 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (0, -1) (0, -1) honeycombRow846 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (0, 1) (0, 0) honeycombRow1115 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 2) (0, 0) honeycombRow1594 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, -2) (0, 0) honeycombRow1607 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (3, -1) (0, 0) honeycombRow1609 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 0) (0, 0) honeycombRow1611 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 2) (0, 0) honeycombRow1613 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 1) (0, 0) honeycombRow1614 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow597 : Row honeycomb {(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, -1), (3, 0)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1897 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (0, -1) (0, -1) honeycombRow852 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26]) honeycomb_shift (0, 1) (0, 0) honeycombRow1128 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 2) (0, 0) honeycombRow1599 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43]) honeycomb_shift (2, -1) (0, 0) honeycombRow1608 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (3, 1) (0, 0) honeycombRow1616 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, -1) (0, 0) honeycombRow1617 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 0) (0, 0) honeycombRow1618 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow598 : Row honeycomb {(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1895 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (0, -1) (0, -1) honeycombRow850 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (0, 1) (0, 0) honeycombRow1129 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 2) (0, 0) honeycombRow1600 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, -1) (0, 0) honeycombRow1611 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (3, -1) (0, 0) honeycombRow1616 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 2) (0, 0) honeycombRow1619 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76]) honeycomb_shift (4, 0) (0, 0) honeycombRow1620 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, 1) (0, 0) honeycombRow1621 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow599 : Row honeycomb {(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (4, 0)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1898 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (0, -1) (0, -1) honeycombRow853 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (0, 1) (0, 0) honeycombRow1130 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 2) (0, 0) honeycombRow1601 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, -1) (0, 0) honeycombRow1612 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (3, -1) (0, 0) honeycombRow1618 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66]) honeycomb_shift (3, 1) (0, 0) honeycombRow1620 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (4, 1) (0, 0) honeycombRow1622 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (5, 0) (0, 0) honeycombRow1623 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow600 : Row honeycomb {(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1), (3, 2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1894 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (0, -1) (0, -1) honeycombRow849 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (0, 1) (0, 0) honeycombRow1131 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (1, 2) (0, 0) honeycombRow1602 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, -1) (0, 0) honeycombRow1613 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 2) (0, 0) honeycombRow1615 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 0) (0, 0) honeycombRow1619 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 1) (0, 0) honeycombRow1624 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 2) (0, 0) honeycombRow1625 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow601 : Row honeycomb {(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1), (4, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1896 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (0, -1) (0, -1) honeycombRow851 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (0, 1) (0, 0) honeycombRow1132 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 2) (0, 0) honeycombRow1603 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, -1) (0, 0) honeycombRow1614 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (3, 0) (0, 0) honeycombRow1621 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (3, 2) (0, 0) honeycombRow1624 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 0) (0, 0) honeycombRow1626 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 1) (0, 0) honeycombRow1627 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow602 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -3), (2, -2), (2, -1), (3, -3), (3, -2)} [1, 10, 108] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -3), (2, -2), (2, -1), (3, -3), (3, -2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1973 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (0, -1) (0, -1) honeycombRow914 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, 1) (0, 0) honeycombRow1142 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 43]) honeycomb_shift (1, -3) (0, 0) honeycombRow1560 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, -2) (0, 0) honeycombRow1562 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (2, -4) (0, 0) honeycombRow1629 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (2, 0) (0, 0) honeycombRow1630 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 86]) honeycomb_shift (3, -1) (0, 0) honeycombRow1631 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 97]) honeycomb_shift (4, -3) (0, 0) honeycombRow1632 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 108]) honeycomb_shift (4, -2) (0, 0) honeycombRow1633 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow603 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1), (3, -2)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1), (3, -2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1930 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (0, -1) (0, -1) honeycombRow871 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (0, 1) (0, 0) honeycombRow1143 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 43]) honeycomb_shift (1, -2) (0, 0) honeycombRow1563 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, 1) (0, 0) honeycombRow1604 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (3, -3) (0, 0) honeycombRow1634 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (3, -1) (0, 0) honeycombRow1635 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (3, 0) (0, 0) honeycombRow1636 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (3, 1) (0, 0) honeycombRow1637 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, -2) (0, 0) honeycombRow1638 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow604 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1), (3, -1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1929 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (0, -1) (0, -1) honeycombRow870 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (0, 1) (0, 0) honeycombRow1144 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, -2) (0, 0) honeycombRow1564 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, 1) (0, 0) honeycombRow1605 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (3, -2) (0, 0) honeycombRow1635 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 0) (0, 0) honeycombRow1639 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 1) (0, 0) honeycombRow1640 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, -1) (0, 0) honeycombRow1641 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow605 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1), (3, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1928 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (0, -1) (0, -1) honeycombRow869 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (0, 1) (0, 0) honeycombRow1145 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, -2) (0, 0) honeycombRow1565 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, 1) (0, 0) honeycombRow1606 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (3, -2) (0, 0) honeycombRow1636 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, -1) (0, 0) honeycombRow1639 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 1) (0, 0) honeycombRow1642 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 0) (0, 0) honeycombRow1643 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow606 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1), (3, 1)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1927 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (0, -1) (0, -1) honeycombRow868 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (0, 1) (0, 0) honeycombRow1146 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 43]) honeycomb_shift (1, -2) (0, 0) honeycombRow1566 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, 1) (0, 0) honeycombRow1607 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (3, -2) (0, 0) honeycombRow1637 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (3, -1) (0, 0) honeycombRow1640 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (3, 0) (0, 0) honeycombRow1642 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (3, 2) (0, 0) honeycombRow1644 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, 1) (0, 0) honeycombRow1645 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow607 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -3), (3, -2)} [1, 10, 108] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -3), (3, -2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1955 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (0, -1) (0, -1) honeycombRow896 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, 1) (0, 0) honeycombRow1147 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, -2) (0, 0) honeycombRow1567 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (2, -3) (0, 0) honeycombRow1630 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 66]) honeycomb_shift (2, 1) (0, 0) honeycombRow1634 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 76]) honeycomb_shift (3, -1) (0, 0) honeycombRow1646 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 86]) honeycomb_shift (3, 0) (0, 0) honeycombRow1647 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 97]) honeycomb_shift (4, -3) (0, 0) honeycombRow1648 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 108]) honeycomb_shift (4, -2) (0, 0) honeycombRow1649 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

end RsaMoments.Checked
