module
public import RsaMoments.CheckedData.Honeycomb9B5

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem honeycombRow288 : Row honeycomb {(0, -3), (0, -2), (0, -1), (0, 0), (1, -3), (1, -2), (1, -1), (1, 0)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, -3), (0, -2), (0, -1), (0, 0), (1, -3), (1, -2), (1, -1), (1, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -3) (-1, -3) honeycombRow1810 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1561 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1561 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1810 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 51]) honeycomb_shift (0, -4) (0, -4) honeycombRow937 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (0, 1) (0, -3) honeycombRow767 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (2, -3) (0, -3) honeycombRow772 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 83]) honeycomb_shift (2, -2) (0, -3) honeycombRow771 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (2, -1) (0, -3) honeycombRow770 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (2, 0) (0, -3) honeycombRow769 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow289 : Row honeycomb {(0, -3), (0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1)} [1, 10, 108] := by
  have p0 := start (g := honeycomb) (s := ({(0, -3), (0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, -3) (-1, -3) honeycombRow1875 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1875 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, -4) (0, -4) honeycombRow1045 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 43]) honeycomb_shift (0, -2) (0, -3) honeycombRow774 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (0, -1) (0, -3) honeycombRow773 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (0, 1) (0, -3) honeycombRow768 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (2, -3) (0, -3) honeycombRow776 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 86]) honeycomb_shift (2, 0) (0, -3) honeycombRow775 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 97]) honeycomb_shift (3, -2) (0, -3) honeycombRow778 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 108]) honeycomb_shift (3, -1) (0, -3) honeycombRow777 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow290 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -3)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1566 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1604 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1815 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, -3) (0, -3) honeycombRow772 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (0, 1) (0, -2) honeycombRow939 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (2, -4) (0, -2) honeycombRow978 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (2, -2) (0, -2) honeycombRow979 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (2, -1) (0, -2) honeycombRow980 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (2, 0) (0, -2) honeycombRow981 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (3, -3) (0, -2) honeycombRow982 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow291 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1565 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1605 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1814 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, -3) (0, -3) honeycombRow771 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (0, 1) (0, -2) honeycombRow940 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, -3) (0, -2) honeycombRow979 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, -1) (0, -2) honeycombRow983 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (2, 0) (0, -2) honeycombRow984 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, -2) (0, -2) honeycombRow985 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow292 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1564 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1606 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1813 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, -3) (0, -3) honeycombRow770 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (0, 1) (0, -2) honeycombRow941 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, -3) (0, -2) honeycombRow980 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, -2) (0, -2) honeycombRow983 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (2, 0) (0, -2) honeycombRow986 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, -1) (0, -2) honeycombRow987 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow293 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, 0)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1563 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1607 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1812 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, -3) (0, -3) honeycombRow769 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (0, 1) (0, -2) honeycombRow942 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (2, -3) (0, -2) honeycombRow981 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (2, -2) (0, -2) honeycombRow984 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (2, -1) (0, -2) honeycombRow986 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (2, 1) (0, -2) honeycombRow988 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (3, 0) (0, -2) honeycombRow989 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow294 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1571 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1608 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1820 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34]) honeycomb_shift (0, 1) (0, -2) honeycombRow948 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43]) honeycomb_shift (1, -3) (0, -2) honeycombRow983 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (2, 0) (0, -2) honeycombRow991 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (3, -2) (0, -2) honeycombRow992 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (3, -1) (0, -2) honeycombRow993 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow295 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1569 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1609 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1818 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, -2) honeycombRow949 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, -3) (0, -2) honeycombRow984 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, -1) (0, -2) honeycombRow991 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 1) (0, -2) honeycombRow994 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, -2) (0, -2) honeycombRow995 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 0) (0, -2) honeycombRow996 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow296 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (3, -2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (3, -2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1573 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1610 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1822 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, -2) honeycombRow950 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, -3) (0, -2) honeycombRow985 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, -1) (0, -2) honeycombRow992 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 0) (0, -2) honeycombRow995 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, -3) (0, -2) honeycombRow997 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, -2) (0, -2) honeycombRow998 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow297 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -1), (2, 0)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -1), (2, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1568 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1611 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1817 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, -2) honeycombRow951 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, -3) (0, -2) honeycombRow986 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, -2) (0, -2) honeycombRow991 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 1) (0, -2) honeycombRow999 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76]) honeycomb_shift (3, -1) (0, -2) honeycombRow1000 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (3, 0) (0, -2) honeycombRow1001 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow298 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -1), (3, -1)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -1), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1572 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1612 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1821 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, -2) honeycombRow952 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, -3) (0, -2) honeycombRow987 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, -2) (0, -2) honeycombRow993 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66]) honeycomb_shift (2, 0) (0, -2) honeycombRow1000 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (3, 0) (0, -2) honeycombRow1002 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, -1) (0, -2) honeycombRow1003 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow299 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, 0), (2, 1)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, 0), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1567 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1613 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1816 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 41]) honeycomb_shift (0, 1) (0, -2) honeycombRow953 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (1, -3) (0, -2) honeycombRow988 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (1, 1) (0, -2) honeycombRow990 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 72]) honeycomb_shift (2, -2) (0, -2) honeycombRow994 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 82]) honeycomb_shift (2, -1) (0, -2) honeycombRow999 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (3, 0) (0, -2) honeycombRow1004 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (3, 1) (0, -2) honeycombRow1005 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow300 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, 0), (3, 0)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, 0), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1570 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1614 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1819 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 1) (0, -2) honeycombRow954 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, -3) (0, -2) honeycombRow989 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (2, -2) (0, -2) honeycombRow996 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 72]) honeycomb_shift (2, -1) (0, -2) honeycombRow1001 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 83]) honeycomb_shift (2, 1) (0, -2) honeycombRow1004 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (3, -1) (0, -2) honeycombRow1006 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (4, 0) (0, -2) honeycombRow1007 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow301 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1562 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1615 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1811 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37]) honeycomb_shift (0, 1) (0, -2) honeycombRow963 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, -2) (0, -2) honeycombRow990 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (1, 2) (0, -2) honeycombRow1008 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, -1) (0, -2) honeycombRow1009 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 0) (0, -2) honeycombRow1010 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 1) (0, -2) honeycombRow1011 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow302 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1577 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1616 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1826 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, -2) honeycombRow966 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, -2) (0, -2) honeycombRow991 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 1) (0, -2) honeycombRow1012 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, -2) (0, -2) honeycombRow1013 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76]) honeycomb_shift (3, -1) (0, -2) honeycombRow1014 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (3, 0) (0, -2) honeycombRow1015 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow303 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1583 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1617 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1832 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, -2) honeycombRow967 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, -2) (0, -2) honeycombRow992 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 0) (0, -2) honeycombRow1013 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, -3) (0, -2) honeycombRow1016 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, -1) (0, -2) honeycombRow1017 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, -2) (0, -2) honeycombRow1018 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow304 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1582 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1618 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1831 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, -2) honeycombRow968 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, -2) (0, -2) honeycombRow993 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56]) honeycomb_shift (2, 0) (0, -2) honeycombRow1014 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66]) honeycomb_shift (3, -2) (0, -2) honeycombRow1017 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (3, 0) (0, -2) honeycombRow1019 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, -1) (0, -2) honeycombRow1020 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow305 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1)} [1, 10, 102] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1574 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1619 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1823 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 41]) honeycomb_shift (0, 1) (0, -2) honeycombRow969 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 51]) honeycomb_shift (1, -2) (0, -2) honeycombRow999 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 61]) honeycomb_shift (1, 1) (0, -2) honeycombRow1009 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 71]) honeycomb_shift (2, -2) (0, -2) honeycombRow1012 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 81]) honeycomb_shift (3, -1) (0, -2) honeycombRow1021 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 91]) honeycomb_shift (3, 0) (0, -2) honeycombRow1022 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 102]) honeycomb_shift (3, 1) (0, -2) honeycombRow1023 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow306 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1579 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1620 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1828 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, -2) honeycombRow970 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, -2) (0, -2) honeycombRow1000 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56]) honeycomb_shift (2, -2) (0, -2) honeycombRow1014 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66]) honeycomb_shift (2, 1) (0, -2) honeycombRow1021 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (3, 0) (0, -2) honeycombRow1024 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, -1) (0, -2) honeycombRow1025 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow307 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, 0)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1578 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1621 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1827 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, -2) honeycombRow971 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, -2) (0, -2) honeycombRow1001 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56]) honeycomb_shift (2, -2) (0, -2) honeycombRow1015 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66]) honeycomb_shift (2, 1) (0, -2) honeycombRow1022 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (3, -1) (0, -2) honeycombRow1024 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, 0) (0, -2) honeycombRow1026 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow308 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1584 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1622 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1833 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, -2) honeycombRow972 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, -2) (0, -2) honeycombRow1002 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56]) honeycomb_shift (2, -2) (0, -2) honeycombRow1019 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 65]) honeycomb_shift (2, 0) (0, -2) honeycombRow1024 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (4, -1) (0, -2) honeycombRow1027 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, 0) (0, -2) honeycombRow1028 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow309 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (4, -1)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (4, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1585 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1623 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1834 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 1) (0, -2) honeycombRow973 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (1, -2) (0, -2) honeycombRow1003 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, -2) (0, -2) honeycombRow1020 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 72]) honeycomb_shift (2, 0) (0, -2) honeycombRow1025 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 82]) honeycomb_shift (3, 0) (0, -2) honeycombRow1027 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (4, -2) (0, -2) honeycombRow1029 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (5, -1) (0, -2) honeycombRow1030 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow310 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1576 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1624 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1825 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 41]) honeycomb_shift (0, 1) (0, -2) honeycombRow974 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (1, -2) (0, -2) honeycombRow1004 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (1, 1) (0, -2) honeycombRow1010 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 72]) honeycomb_shift (2, -1) (0, -2) honeycombRow1022 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 82]) honeycomb_shift (3, -1) (0, -2) honeycombRow1031 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (3, 1) (0, -2) honeycombRow1032 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (4, 0) (0, -2) honeycombRow1033 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow311 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1575 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1625 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1824 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 41]) honeycomb_shift (0, 1) (0, -2) honeycombRow975 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (1, -2) (0, -2) honeycombRow1005 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (1, 1) (0, -2) honeycombRow1011 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (2, -1) (0, -2) honeycombRow1023 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (3, 0) (0, -2) honeycombRow1032 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (3, 2) (0, -2) honeycombRow1034 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, 1) (0, -2) honeycombRow1035 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow312 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1580 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1626 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1829 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, -2) honeycombRow976 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, -2) (0, -2) honeycombRow1006 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, -1) (0, -2) honeycombRow1024 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 1) (0, -2) honeycombRow1031 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, -1) (0, -2) honeycombRow1036 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 0) (0, -2) honeycombRow1037 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow313 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow1581 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1627 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1830 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 1) (0, -2) honeycombRow977 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, -2) (0, -2) honeycombRow1007 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (2, -1) (0, -2) honeycombRow1026 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (2, 1) (0, -2) honeycombRow1033 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (3, -1) (0, -2) honeycombRow1037 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (4, 1) (0, -2) honeycombRow1038 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (5, 0) (0, -2) honeycombRow1039 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow314 : Row honeycomb {(0, -1), (0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1835 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1839 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (0, -3) (0, -3) honeycombRow773 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37]) honeycomb_shift (0, -2) (0, -2) honeycombRow983 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (0, 1) (0, -1) honeycombRow809 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, -3) (0, -1) honeycombRow855 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 0) (0, -1) honeycombRow854 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, -2) (0, -1) honeycombRow857 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, -1) (0, -1) honeycombRow856 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow315 : Row honeycomb {(0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1836 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1840 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, -2) (0, -2) honeycombRow991 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37]) honeycomb_shift (0, 1) (0, -1) honeycombRow810 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, -3) (0, -1) honeycombRow854 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 1) (0, -1) honeycombRow858 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, -2) (0, -1) honeycombRow861 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76]) honeycomb_shift (3, -1) (0, -1) honeycombRow860 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (3, 0) (0, -1) honeycombRow859 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow316 : Row honeycomb {(0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1837 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1842 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, -2) (0, -2) honeycombRow992 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37]) honeycomb_shift (0, 1) (0, -1) honeycombRow812 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, -3) (0, -1) honeycombRow857 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 0) (0, -1) honeycombRow861 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, -3) (0, -1) honeycombRow865 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, -1) (0, -1) honeycombRow863 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, -2) (0, -1) honeycombRow866 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow317 : Row honeycomb {(0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1838 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1841 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, -2) (0, -2) honeycombRow993 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37]) honeycomb_shift (0, 1) (0, -1) honeycombRow811 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, -3) (0, -1) honeycombRow856 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56]) honeycomb_shift (2, 0) (0, -1) honeycombRow860 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66]) honeycomb_shift (3, -2) (0, -1) honeycombRow863 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (3, 0) (0, -1) honeycombRow862 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, -1) (0, -1) honeycombRow864 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow318 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1839 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1835 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (0, -2) (0, -2) honeycombRow1008 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37]) honeycomb_shift (0, 1) (0, -1) honeycombRow784 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (0, 2) (0, -1) honeycombRow774 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, -1) (0, -1) honeycombRow842 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 2) (0, -1) honeycombRow841 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 0) (0, -1) honeycombRow844 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 1) (0, -1) honeycombRow843 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow319 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1840 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1836 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (0, -2) (0, -2) honeycombRow1009 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37]) honeycomb_shift (0, 1) (0, -1) honeycombRow792 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, 2) (0, -1) honeycombRow842 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, -2) (0, -1) honeycombRow845 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66]) honeycomb_shift (3, -1) (0, -1) honeycombRow848 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (3, 0) (0, -1) honeycombRow847 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (3, 1) (0, -1) honeycombRow846 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow320 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1841 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1838 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (0, -2) (0, -2) honeycombRow1010 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37]) honeycomb_shift (0, 1) (0, -1) honeycombRow794 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, 2) (0, -1) honeycombRow844 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56]) honeycomb_shift (2, -1) (0, -1) honeycombRow847 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 65]) honeycomb_shift (3, -1) (0, -1) honeycombRow852 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (3, 1) (0, -1) honeycombRow850 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, 0) (0, -1) honeycombRow853 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow321 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1842 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1837 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (0, -2) (0, -2) honeycombRow1011 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37]) honeycomb_shift (0, 1) (0, -1) honeycombRow793 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, 2) (0, -1) honeycombRow843 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, -1) (0, -1) honeycombRow846 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 0) (0, -1) honeycombRow850 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 2) (0, -1) honeycombRow849 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 1) (0, -1) honeycombRow851 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow322 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1)} [1, 10, 102] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1843 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1843 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -2) (0, -2) honeycombRow1012 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (0, 1) (0, -1) honeycombRow813 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50]) honeycomb_shift (1, -2) (0, -1) honeycombRow858 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 60]) honeycomb_shift (1, 1) (0, -1) honeycombRow845 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 71]) honeycomb_shift (3, -2) (0, -1) honeycombRow871 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 81]) honeycomb_shift (3, -1) (0, -1) honeycombRow870 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 91]) honeycomb_shift (3, 0) (0, -1) honeycombRow869 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 102]) honeycomb_shift (3, 1) (0, -1) honeycombRow868 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow323 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -2)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1844 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1854 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -2) (0, -2) honeycombRow1013 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 41]) honeycomb_shift (0, 1) (0, -1) honeycombRow824 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 51]) honeycomb_shift (1, -2) (0, -1) honeycombRow861 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, 1) (0, -1) honeycombRow871 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (3, -3) (0, -1) honeycombRow896 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 83]) honeycomb_shift (3, -1) (0, -1) honeycombRow894 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (3, 0) (0, -1) honeycombRow892 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (4, -2) (0, -1) honeycombRow897 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow324 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1845 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1853 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, -2) (0, -2) honeycombRow1014 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37]) honeycomb_shift (0, 1) (0, -1) honeycombRow823 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 46]) honeycomb_shift (1, -2) (0, -1) honeycombRow860 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56]) honeycomb_shift (2, 1) (0, -1) honeycombRow870 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66]) honeycomb_shift (3, -2) (0, -1) honeycombRow894 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (3, 0) (0, -1) honeycombRow891 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, -1) (0, -1) honeycombRow895 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow325 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, 0)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1846 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1852 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, -2) (0, -2) honeycombRow1015 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37]) honeycomb_shift (0, 1) (0, -1) honeycombRow822 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 46]) honeycomb_shift (1, -2) (0, -1) honeycombRow859 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56]) honeycomb_shift (2, 1) (0, -1) honeycombRow869 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66]) honeycomb_shift (3, -2) (0, -1) honeycombRow892 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (3, -1) (0, -1) honeycombRow891 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, 0) (0, -1) honeycombRow893 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow326 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -3), (3, -2)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -3), (3, -2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1847 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1865 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -2) (0, -2) honeycombRow1016 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 41]) honeycomb_shift (0, 1) (0, -1) honeycombRow835 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 51]) honeycomb_shift (1, -2) (0, -1) honeycombRow865 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, -3) (0, -1) honeycombRow914 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (2, 0) (0, -1) honeycombRow896 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (3, -1) (0, -1) honeycombRow918 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (4, -3) (0, -1) honeycombRow924 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, -2) (0, -1) honeycombRow923 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow327 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (3, -1)} [1, 10, 102] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1848 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1863 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -2) (0, -2) honeycombRow1017 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 41]) honeycomb_shift (0, 1) (0, -1) honeycombRow833 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 51]) honeycomb_shift (1, -2) (0, -1) honeycombRow863 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 61]) honeycomb_shift (2, 0) (0, -1) honeycombRow894 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 72]) honeycomb_shift (3, -3) (0, -1) honeycombRow918 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 82]) honeycomb_shift (3, 0) (0, -1) honeycombRow915 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 92]) honeycomb_shift (4, -2) (0, -1) honeycombRow920 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 102]) honeycomb_shift (4, -1) (0, -1) honeycombRow919 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow328 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (4, -2)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (4, -2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1849 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1866 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -2) (0, -2) honeycombRow1018 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 41]) honeycomb_shift (0, 1) (0, -1) honeycombRow836 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 51]) honeycomb_shift (1, -2) (0, -1) honeycombRow866 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, 0) (0, -1) honeycombRow897 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (3, -3) (0, -1) honeycombRow923 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 83]) honeycomb_shift (3, -1) (0, -1) honeycombRow920 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (4, -1) (0, -1) honeycombRow925 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (5, -2) (0, -1) honeycombRow926 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow329 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (3, 0)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1850 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1862 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, -2) (0, -2) honeycombRow1019 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37]) honeycomb_shift (0, 1) (0, -1) honeycombRow832 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 46]) honeycomb_shift (1, -2) (0, -1) honeycombRow862 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 55]) honeycomb_shift (2, 0) (0, -1) honeycombRow891 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 65]) honeycomb_shift (3, -2) (0, -1) honeycombRow915 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (4, -1) (0, -1) honeycombRow917 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, 0) (0, -1) honeycombRow916 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow330 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (4, -1)} [1, 10, 102] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (4, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1851 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1864 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -2) (0, -2) honeycombRow1020 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 41]) honeycomb_shift (0, 1) (0, -1) honeycombRow834 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 51]) honeycomb_shift (1, -2) (0, -1) honeycombRow864 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 61]) honeycomb_shift (2, 0) (0, -1) honeycombRow895 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 71]) honeycomb_shift (3, -2) (0, -1) honeycombRow919 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 81]) honeycomb_shift (3, 0) (0, -1) honeycombRow917 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 91]) honeycomb_shift (4, -2) (0, -1) honeycombRow921 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 102]) honeycomb_shift (5, -1) (0, -1) honeycombRow922 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow331 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, -1)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1852 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1846 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (0, -2) (0, -2) honeycombRow1021 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37]) honeycomb_shift (0, 1) (0, -1) honeycombRow816 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 46]) honeycomb_shift (1, 1) (0, -1) honeycombRow848 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56]) honeycomb_shift (2, -2) (0, -1) honeycombRow870 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 65]) honeycomb_shift (3, 0) (0, -1) honeycombRow876 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (3, 1) (0, -1) honeycombRow874 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, -1) (0, -1) honeycombRow878 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow332 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, 0)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1853 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1845 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (0, -2) (0, -2) honeycombRow1022 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37]) honeycomb_shift (0, 1) (0, -1) honeycombRow815 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 46]) honeycomb_shift (1, 1) (0, -1) honeycombRow847 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56]) honeycomb_shift (2, -2) (0, -1) honeycombRow869 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 65]) honeycomb_shift (3, -1) (0, -1) honeycombRow876 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (3, 1) (0, -1) honeycombRow873 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, 0) (0, -1) honeycombRow877 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow333 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, 1)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1854 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1844 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (0, -2) (0, -2) honeycombRow1023 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 41]) honeycomb_shift (0, 1) (0, -1) honeycombRow814 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 51]) honeycomb_shift (1, 1) (0, -1) honeycombRow846 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, -2) (0, -1) honeycombRow868 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 72]) honeycomb_shift (3, -1) (0, -1) honeycombRow874 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 82]) honeycomb_shift (3, 0) (0, -1) honeycombRow873 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (3, 2) (0, -1) honeycombRow872 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (4, 1) (0, -1) honeycombRow875 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow334 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1855 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1855 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25]) honeycomb_shift (0, -2) (0, -2) honeycombRow1024 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34]) honeycomb_shift (0, 1) (0, -1) honeycombRow825 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43]) honeycomb_shift (2, -2) (0, -1) honeycombRow891 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (2, 1) (0, -1) honeycombRow876 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, -1) (0, -1) honeycombRow899 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 0) (0, -1) honeycombRow898 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow335 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1), (4, -1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1), (4, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1856 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1857 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (0, -2) (0, -2) honeycombRow1025 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, -1) honeycombRow827 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, -2) (0, -1) honeycombRow895 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 1) (0, -1) honeycombRow878 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 0) (0, -1) honeycombRow899 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, -2) (0, -1) honeycombRow902 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, -1) (0, -1) honeycombRow903 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow336 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, 0), (4, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, 0), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1857 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1856 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (0, -2) (0, -2) honeycombRow1026 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, -1) honeycombRow826 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, -2) (0, -1) honeycombRow893 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 1) (0, -1) honeycombRow877 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, -1) (0, -1) honeycombRow898 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 1) (0, -1) honeycombRow900 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 0) (0, -1) honeycombRow901 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow337 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0), (4, -1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0), (4, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1858 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1868 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (0, -2) (0, -2) honeycombRow1027 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, -1) honeycombRow838 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, -2) (0, -1) honeycombRow917 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 0) (0, -1) honeycombRow899 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, -2) (0, -1) honeycombRow930 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 0) (0, -1) honeycombRow928 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, -1) (0, -1) honeycombRow931 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow338 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0), (4, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1859 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1867 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (0, -2) (0, -2) honeycombRow1028 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, -1) honeycombRow837 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, -2) (0, -1) honeycombRow916 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 0) (0, -1) honeycombRow898 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, -1) (0, -1) honeycombRow928 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 1) (0, -1) honeycombRow927 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 0) (0, -1) honeycombRow929 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow339 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (4, -2), (4, -1)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (4, -2), (4, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1860 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1869 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (0, -2) (0, -2) honeycombRow1029 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 1) (0, -1) honeycombRow839 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (2, -2) (0, -1) honeycombRow921 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, 0) (0, -1) honeycombRow902 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 72]) honeycomb_shift (3, -2) (0, -1) honeycombRow932 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 82]) honeycomb_shift (3, 0) (0, -1) honeycombRow930 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (5, -2) (0, -1) honeycombRow934 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (5, -1) (0, -1) honeycombRow933 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow340 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (4, -1), (5, -1)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (4, -1), (5, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1861 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1870 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (0, -2) (0, -2) honeycombRow1030 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 1) (0, -1) honeycombRow840 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (2, -2) (0, -1) honeycombRow922 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (2, 0) (0, -1) honeycombRow903 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (3, 0) (0, -1) honeycombRow931 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (4, -2) (0, -1) honeycombRow933 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (5, 0) (0, -1) honeycombRow935 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (6, -1) (0, -1) honeycombRow936 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow341 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1862 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1850 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (0, -2) (0, -2) honeycombRow1031 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37]) honeycomb_shift (0, 1) (0, -1) honeycombRow820 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 46]) honeycomb_shift (1, 1) (0, -1) honeycombRow852 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 55]) honeycomb_shift (2, -1) (0, -1) honeycombRow876 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 65]) honeycomb_shift (3, 1) (0, -1) honeycombRow882 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (4, -1) (0, -1) honeycombRow888 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, 0) (0, -1) honeycombRow887 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow342 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1)} [1, 10, 102] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1863 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1848 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (0, -2) (0, -2) honeycombRow1032 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 41]) honeycomb_shift (0, 1) (0, -1) honeycombRow818 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 51]) honeycomb_shift (1, 1) (0, -1) honeycombRow850 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 61]) honeycomb_shift (2, -1) (0, -1) honeycombRow873 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 71]) honeycomb_shift (3, -1) (0, -1) honeycombRow882 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 82]) honeycomb_shift (3, 2) (0, -1) honeycombRow879 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 92]) honeycomb_shift (4, 0) (0, -1) honeycombRow884 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 102]) honeycomb_shift (4, 1) (0, -1) honeycombRow883 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow343 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0)} [1, 10, 102] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1864 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1851 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (0, -2) (0, -2) honeycombRow1033 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 41]) honeycomb_shift (0, 1) (0, -1) honeycombRow821 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 51]) honeycomb_shift (1, 1) (0, -1) honeycombRow853 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 61]) honeycomb_shift (2, -1) (0, -1) honeycombRow877 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 71]) honeycomb_shift (3, -1) (0, -1) honeycombRow887 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 81]) honeycomb_shift (3, 1) (0, -1) honeycombRow884 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 91]) honeycomb_shift (4, 1) (0, -1) honeycombRow889 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 102]) honeycomb_shift (5, 0) (0, -1) honeycombRow890 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow344 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1865 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1847 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (0, -2) (0, -2) honeycombRow1034 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 41]) honeycomb_shift (0, 1) (0, -1) honeycombRow817 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 51]) honeycomb_shift (1, 1) (0, -1) honeycombRow849 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, -1) (0, -1) honeycombRow872 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (2, 2) (0, -1) honeycombRow867 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (3, 0) (0, -1) honeycombRow879 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (4, 1) (0, -1) honeycombRow881 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, 2) (0, -1) honeycombRow880 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow345 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1866 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1849 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (0, -2) (0, -2) honeycombRow1035 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 41]) honeycomb_shift (0, 1) (0, -1) honeycombRow819 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 51]) honeycomb_shift (1, 1) (0, -1) honeycombRow851 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, -1) (0, -1) honeycombRow875 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 72]) honeycomb_shift (3, 0) (0, -1) honeycombRow883 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 83]) honeycomb_shift (3, 2) (0, -1) honeycombRow881 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (4, 0) (0, -1) honeycombRow885 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (5, 1) (0, -1) honeycombRow886 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow346 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1867 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1859 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (0, -2) (0, -2) honeycombRow1036 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, -1) honeycombRow829 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (2, -1) (0, -1) honeycombRow899 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 1) (0, -1) honeycombRow888 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, -2) (0, -1) honeycombRow908 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 0) (0, -1) honeycombRow906 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, -1) (0, -1) honeycombRow909 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow347 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1868 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1858 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (0, -2) (0, -2) honeycombRow1037 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 1) (0, -1) honeycombRow828 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (2, -1) (0, -1) honeycombRow898 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 1) (0, -1) honeycombRow887 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, -1) (0, -1) honeycombRow906 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 1) (0, -1) honeycombRow905 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 0) (0, -1) honeycombRow907 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow348 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1869 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1860 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (0, -2) (0, -2) honeycombRow1038 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 1) (0, -1) honeycombRow830 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (2, -1) (0, -1) honeycombRow900 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, 1) (0, -1) honeycombRow889 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 72]) honeycomb_shift (3, -1) (0, -1) honeycombRow905 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 82]) honeycomb_shift (3, 1) (0, -1) honeycombRow904 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (5, 0) (0, -1) honeycombRow911 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (5, 1) (0, -1) honeycombRow910 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow349 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow1870 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1861 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (0, -2) (0, -2) honeycombRow1039 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 1) (0, -1) honeycombRow831 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (2, -1) (0, -1) honeycombRow901 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (2, 1) (0, -1) honeycombRow890 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (3, -1) (0, -1) honeycombRow907 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (4, 1) (0, -1) honeycombRow911 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (5, -1) (0, -1) honeycombRow912 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (6, 0) (0, -1) honeycombRow913 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow350 : Row honeycomb {(0, 0), (0, 1), (0, 2), (0, 3), (1, -1), (1, 0), (1, 1), (1, 2)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, -1), (1, 0), (1, 1), (1, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1550 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1590 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1595 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow1545 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (0, -1) (0, -1) honeycombRow767 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (1, 3) (0, 0) honeycombRow938 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (2, -1) (0, 0) honeycombRow939 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 85]) honeycomb_shift (2, 0) (0, 0) honeycombRow940 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (2, 1) (0, 0) honeycombRow941 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (2, 2) (0, 0) honeycombRow942 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow351 : Row honeycomb {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1546 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1591 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1591 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow1546 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, -1) (0, 0) honeycombRow938 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (1, 4) (0, 0) honeycombRow943 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (2, 0) (0, 0) honeycombRow944 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (2, 1) (0, 0) honeycombRow945 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 94]) honeycomb_shift (2, 2) (0, 0) honeycombRow946 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (2, 3) (0, 0) honeycombRow947 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

end RsaMoments.Checked
