module
public import RsaMoments.CheckedData.Honeycomb8B1

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem honeycombRow416 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (3, -1), (4, -1)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (3, -1), (4, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1708 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1656 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, -1) (0, -1) honeycombRow808 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, 2) (0, 0) honeycombRow1083 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (2, -2) (0, 0) honeycombRow1112 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (2, 0) (0, 0) honeycombRow1117 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (2, 1) (0, 0) honeycombRow1121 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (3, 0) (0, 0) honeycombRow1124 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (4, -2) (0, 0) honeycombRow1126 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (5, -1) (0, 0) honeycombRow1127 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow417 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1694 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1657 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, -1) (0, -1) honeycombRow794 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36]) honeycomb_shift (1, 2) (0, 0) honeycombRow1085 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (2, -1) (0, 0) honeycombRow1114 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (3, -1) (0, 0) honeycombRow1128 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (3, 1) (0, 0) honeycombRow1129 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 0) (0, 0) honeycombRow1130 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow418 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1)} [1, 8, 72] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1693 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1658 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, -1) (0, -1) honeycombRow793 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36]) honeycomb_shift (1, 2) (0, 0) honeycombRow1086 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45]) honeycomb_shift (2, -1) (0, 0) honeycombRow1115 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 54]) honeycomb_shift (3, 0) (0, 0) honeycombRow1129 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 63]) honeycomb_shift (3, 2) (0, 0) honeycombRow1131 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 72]) honeycomb_shift (4, 1) (0, 0) honeycombRow1132 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow419 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 0), (3, -1), (3, 0)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 0), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1703 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1659 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, -1) (0, -1) honeycombRow803 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36]) honeycomb_shift (1, 2) (0, 0) honeycombRow1090 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (2, -1) (0, 0) honeycombRow1116 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (2, 1) (0, 0) honeycombRow1128 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, -1) (0, 0) honeycombRow1133 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 0) (0, 0) honeycombRow1134 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow420 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 0), (3, 0), (4, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 0), (3, 0), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1704 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1660 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow804 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, 2) (0, 0) honeycombRow1091 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, -1) (0, 0) honeycombRow1118 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 1) (0, 0) honeycombRow1130 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, -1) (0, 0) honeycombRow1134 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 1) (0, 0) honeycombRow1135 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 0) (0, 0) honeycombRow1136 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow421 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 1), (3, 1), (3, 2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 1), (3, 1), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1698 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1661 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow798 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 2) (0, 0) honeycombRow1095 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, -1) (0, 0) honeycombRow1122 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 0) (0, 0) honeycombRow1131 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 2) (0, 0) honeycombRow1137 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 1) (0, 0) honeycombRow1138 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 2) (0, 0) honeycombRow1139 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow422 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 1), (3, 1), (4, 1)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 1), (3, 1), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1699 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1662 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow799 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, 2) (0, 0) honeycombRow1096 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50]) honeycomb_shift (2, -1) (0, 0) honeycombRow1123 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 0) (0, 0) honeycombRow1132 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (3, 2) (0, 0) honeycombRow1138 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (4, 0) (0, 0) honeycombRow1140 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (5, 1) (0, 0) honeycombRow1141 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow423 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1755 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1663 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow813 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, -2) (0, 0) honeycombRow1056 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (1, 1) (0, 0) honeycombRow1101 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (3, -2) (0, 0) honeycombRow1143 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (3, -1) (0, 0) honeycombRow1144 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 0) (0, 0) honeycombRow1145 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 1) (0, 0) honeycombRow1146 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow424 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -2)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1766 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1664 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, -1) (0, -1) honeycombRow824 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, -2) (0, 0) honeycombRow1057 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 54]) honeycomb_shift (1, 1) (0, 0) honeycombRow1102 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (2, 1) (0, 0) honeycombRow1143 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (3, -3) (0, 0) honeycombRow1147 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 85]) honeycomb_shift (3, -1) (0, 0) honeycombRow1148 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (3, 0) (0, 0) honeycombRow1149 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, -2) (0, 0) honeycombRow1150 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow425 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1765 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1665 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow823 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, -2) (0, 0) honeycombRow1058 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (1, 1) (0, 0) honeycombRow1103 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 1) (0, 0) honeycombRow1144 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (3, -2) (0, 0) honeycombRow1148 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 0) (0, 0) honeycombRow1151 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, -1) (0, 0) honeycombRow1152 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow426 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1764 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1666 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow822 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, -2) (0, 0) honeycombRow1059 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (1, 1) (0, 0) honeycombRow1104 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 1) (0, 0) honeycombRow1145 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (3, -2) (0, 0) honeycombRow1149 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, -1) (0, 0) honeycombRow1151 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 0) (0, 0) honeycombRow1153 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow427 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (3, -3), (3, -2)} [1, 10, 110] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (3, -3), (3, -2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1777 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1667 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, -1) (0, -1) honeycombRow835 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, -2) (0, 0) honeycombRow1060 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (1, 1) (0, 0) honeycombRow1108 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 66]) honeycomb_shift (2, -3) (0, 0) honeycombRow1142 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 77]) honeycomb_shift (2, 0) (0, 0) honeycombRow1147 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 88]) honeycomb_shift (3, -1) (0, 0) honeycombRow1154 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 99]) honeycomb_shift (4, -3) (0, 0) honeycombRow1155 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 110]) honeycomb_shift (4, -2) (0, 0) honeycombRow1156 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow428 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (3, -1)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1775 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1668 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, -1) (0, -1) honeycombRow833 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, -2) (0, 0) honeycombRow1061 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (1, 1) (0, 0) honeycombRow1109 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 65]) honeycomb_shift (2, 0) (0, 0) honeycombRow1148 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 76]) honeycomb_shift (3, -3) (0, 0) honeycombRow1154 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 86]) honeycomb_shift (3, 0) (0, 0) honeycombRow1157 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 96]) honeycomb_shift (4, -2) (0, 0) honeycombRow1158 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, -1) (0, 0) honeycombRow1159 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow429 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (4, -2)} [1, 10, 108] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (4, -2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1778 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1669 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, -1) (0, -1) honeycombRow836 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, -2) (0, 0) honeycombRow1062 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (1, 1) (0, 0) honeycombRow1110 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 66]) honeycomb_shift (2, 0) (0, 0) honeycombRow1150 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 77]) honeycomb_shift (3, -3) (0, 0) honeycombRow1156 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 87]) honeycomb_shift (3, -1) (0, 0) honeycombRow1158 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 97]) honeycomb_shift (4, -1) (0, 0) honeycombRow1160 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 108]) honeycomb_shift (5, -2) (0, 0) honeycombRow1161 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow430 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (3, 0)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1774 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1670 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow832 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, -2) (0, 0) honeycombRow1063 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50]) honeycomb_shift (1, 1) (0, 0) honeycombRow1111 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 0) (0, 0) honeycombRow1151 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (3, -2) (0, 0) honeycombRow1157 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (4, -1) (0, 0) honeycombRow1162 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (4, 0) (0, 0) honeycombRow1163 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow431 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (4, -1)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (4, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1776 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1671 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, -1) (0, -1) honeycombRow834 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, -2) (0, 0) honeycombRow1064 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (1, 1) (0, 0) honeycombRow1112 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 65]) honeycomb_shift (2, 0) (0, 0) honeycombRow1152 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (3, -2) (0, 0) honeycombRow1159 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 85]) honeycomb_shift (3, 0) (0, 0) honeycombRow1162 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (4, -2) (0, 0) honeycombRow1164 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (5, -1) (0, 0) honeycombRow1165 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow432 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, -1)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1758 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1672 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, -1) (0, -1) honeycombRow816 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 1) (0, 0) honeycombRow1113 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (2, -2) (0, 0) honeycombRow1144 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (3, 0) (0, 0) honeycombRow1166 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (3, 1) (0, 0) honeycombRow1167 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, -1) (0, 0) honeycombRow1168 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow433 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, 0)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1757 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1673 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, -1) (0, -1) honeycombRow815 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 1) (0, 0) honeycombRow1114 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (2, -2) (0, 0) honeycombRow1145 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (3, -1) (0, 0) honeycombRow1166 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (3, 1) (0, 0) honeycombRow1169 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 0) (0, 0) honeycombRow1170 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow434 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1756 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1674 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow814 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 1) (0, 0) honeycombRow1115 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, -2) (0, 0) honeycombRow1146 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (3, -1) (0, 0) honeycombRow1167 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 0) (0, 0) honeycombRow1169 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 2) (0, 0) honeycombRow1171 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 1) (0, 0) honeycombRow1172 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow435 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1767 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1675 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, -1) (0, -1) honeycombRow825 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 1) (0, 0) honeycombRow1116 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (2, -2) (0, 0) honeycombRow1151 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (2, 1) (0, 0) honeycombRow1166 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, -1) (0, 0) honeycombRow1173 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 0) (0, 0) honeycombRow1174 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow436 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1), (4, -1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1), (4, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1769 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1676 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow827 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 1) (0, 0) honeycombRow1117 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, -2) (0, 0) honeycombRow1152 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 1) (0, 0) honeycombRow1168 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 0) (0, 0) honeycombRow1173 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, -2) (0, 0) honeycombRow1175 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, -1) (0, 0) honeycombRow1176 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow437 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0), (3, 0), (4, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0), (3, 0), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1768 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1677 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow826 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 1) (0, 0) honeycombRow1118 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, -2) (0, 0) honeycombRow1153 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 1) (0, 0) honeycombRow1170 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, -1) (0, 0) honeycombRow1174 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 1) (0, 0) honeycombRow1177 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 0) (0, 0) honeycombRow1178 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow438 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0), (4, -1)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0), (4, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1780 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1678 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow838 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, 1) (0, 0) honeycombRow1124 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50]) honeycomb_shift (2, -2) (0, 0) honeycombRow1162 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 0) (0, 0) honeycombRow1173 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (4, -2) (0, 0) honeycombRow1180 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (4, 0) (0, 0) honeycombRow1181 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (5, -1) (0, 0) honeycombRow1182 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow439 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0), (4, 0)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1779 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1679 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow837 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, 1) (0, 0) honeycombRow1125 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50]) honeycomb_shift (2, -2) (0, 0) honeycombRow1163 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 0) (0, 0) honeycombRow1174 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (4, -1) (0, 0) honeycombRow1181 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (4, 1) (0, 0) honeycombRow1183 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (5, 0) (0, 0) honeycombRow1184 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow440 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1), (4, -2), (4, -1)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1), (4, -2), (4, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1781 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1680 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, -1) (0, -1) honeycombRow839 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, 1) (0, 0) honeycombRow1126 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 54]) honeycomb_shift (2, -2) (0, 0) honeycombRow1164 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (2, 0) (0, 0) honeycombRow1175 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (3, -2) (0, 0) honeycombRow1179 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (3, 0) (0, 0) honeycombRow1180 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (5, -2) (0, 0) honeycombRow1185 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (5, -1) (0, 0) honeycombRow1186 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow441 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1), (4, -1), (5, -1)} [1, 10, 108] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1), (4, -1), (5, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1782 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1681 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, -1) (0, -1) honeycombRow840 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, 1) (0, 0) honeycombRow1127 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (2, -2) (0, 0) honeycombRow1165 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 65]) honeycomb_shift (2, 0) (0, 0) honeycombRow1176 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (3, 0) (0, 0) honeycombRow1182 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 86]) honeycomb_shift (4, -2) (0, 0) honeycombRow1186 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 97]) honeycomb_shift (5, 0) (0, 0) honeycombRow1187 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 108]) honeycomb_shift (6, -1) (0, 0) honeycombRow1188 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow442 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1762 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1682 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, -1) (0, -1) honeycombRow820 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 1) (0, 0) honeycombRow1128 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43]) honeycomb_shift (2, -1) (0, 0) honeycombRow1166 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (3, 1) (0, 0) honeycombRow1190 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, -1) (0, 0) honeycombRow1191 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 0) (0, 0) honeycombRow1192 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow443 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1760 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1683 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow818 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 1) (0, 0) honeycombRow1129 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, -1) (0, 0) honeycombRow1169 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (3, -1) (0, 0) honeycombRow1190 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 2) (0, 0) honeycombRow1193 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76]) honeycomb_shift (4, 0) (0, 0) honeycombRow1194 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, 1) (0, 0) honeycombRow1195 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow444 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1763 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1684 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow821 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 1) (0, 0) honeycombRow1130 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, -1) (0, 0) honeycombRow1170 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (3, -1) (0, 0) honeycombRow1192 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66]) honeycomb_shift (3, 1) (0, 0) honeycombRow1194 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (4, 1) (0, 0) honeycombRow1196 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (5, 0) (0, 0) honeycombRow1197 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow445 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1759 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1685 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow817 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 1) (0, 0) honeycombRow1131 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, -1) (0, 0) honeycombRow1171 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 2) (0, 0) honeycombRow1189 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (3, 0) (0, 0) honeycombRow1193 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (4, 1) (0, 0) honeycombRow1198 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (4, 2) (0, 0) honeycombRow1199 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow446 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1761 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1686 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow819 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 1) (0, 0) honeycombRow1132 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, -1) (0, 0) honeycombRow1172 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (3, 0) (0, 0) honeycombRow1195 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (3, 2) (0, 0) honeycombRow1198 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 0) (0, 0) honeycombRow1200 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 1) (0, 0) honeycombRow1201 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow447 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1771 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1687 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow829 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 1) (0, 0) honeycombRow1133 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, -1) (0, 0) honeycombRow1173 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 1) (0, 0) honeycombRow1191 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, -2) (0, 0) honeycombRow1202 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 0) (0, 0) honeycombRow1203 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, -1) (0, 0) honeycombRow1204 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow448 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1770 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1688 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow828 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 1) (0, 0) honeycombRow1134 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, -1) (0, 0) honeycombRow1174 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 1) (0, 0) honeycombRow1192 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, -1) (0, 0) honeycombRow1203 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 1) (0, 0) honeycombRow1205 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 0) (0, 0) honeycombRow1206 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow449 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1772 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1689 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, -1) (0, -1) honeycombRow830 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 43]) honeycomb_shift (1, 1) (0, 0) honeycombRow1135 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (2, -1) (0, 0) honeycombRow1177 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, 1) (0, 0) honeycombRow1196 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 72]) honeycomb_shift (3, -1) (0, 0) honeycombRow1205 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 82]) honeycomb_shift (3, 1) (0, 0) honeycombRow1207 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (5, 0) (0, 0) honeycombRow1208 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (5, 1) (0, 0) honeycombRow1209 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow450 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1773 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1690 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, -1) (0, -1) honeycombRow831 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 43]) honeycomb_shift (1, 1) (0, 0) honeycombRow1136 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (2, -1) (0, 0) honeycombRow1178 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (2, 1) (0, 0) honeycombRow1197 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (3, -1) (0, 0) honeycombRow1206 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (4, 1) (0, 0) honeycombRow1208 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (5, -1) (0, 0) honeycombRow1210 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (6, 0) (0, 0) honeycombRow1211 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow451 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1630 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1691 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (0, 2) (0, 0) honeycombRow990 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 3) (0, 0) honeycombRow1040 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, -1) (0, 0) honeycombRow1066 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (1, 4) (0, 0) honeycombRow1213 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (2, 0) (0, 0) honeycombRow1214 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (2, 1) (0, 0) honeycombRow1215 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (3, 2) (0, 0) honeycombRow1216 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (3, 3) (0, 0) honeycombRow1217 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow452 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1650 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1692 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, 2) (0, 0) honeycombRow991 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36]) honeycomb_shift (1, -1) (0, 0) honeycombRow1084 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45]) honeycomb_shift (2, 3) (0, 0) honeycombRow1219 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 54]) honeycomb_shift (3, 0) (0, 0) honeycombRow1220 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62]) honeycomb_shift (3, 1) (0, 0) honeycombRow1221 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (3, 2) (0, 0) honeycombRow1222 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow453 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)} [1, 8, 72] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1658 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1693 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, 2) (0, 0) honeycombRow992 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36]) honeycomb_shift (1, -1) (0, 0) honeycombRow1085 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45]) honeycomb_shift (2, 2) (0, 0) honeycombRow1220 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 54]) honeycomb_shift (3, -1) (0, 0) honeycombRow1223 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 63]) honeycomb_shift (3, 1) (0, 0) honeycombRow1224 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 72]) honeycomb_shift (4, 0) (0, 0) honeycombRow1225 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow454 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 1)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1657 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1694 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, 2) (0, 0) honeycombRow993 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36]) honeycomb_shift (1, -1) (0, 0) honeycombRow1086 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (2, 2) (0, 0) honeycombRow1221 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53]) honeycomb_shift (3, 0) (0, 0) honeycombRow1224 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (3, 2) (0, 0) honeycombRow1226 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 1) (0, 0) honeycombRow1227 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow455 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2), (2, 3)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2), (2, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1647 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1695 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow994 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, -1) (0, 0) honeycombRow1087 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50]) honeycomb_shift (1, 3) (0, 0) honeycombRow1214 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 1) (0, 0) honeycombRow1219 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (3, 0) (0, 0) honeycombRow1228 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (3, 2) (0, 0) honeycombRow1229 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (3, 3) (0, 0) honeycombRow1230 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow456 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2), (3, 0)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1654 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1696 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow995 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, -1) (0, 0) honeycombRow1088 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, 1) (0, 0) honeycombRow1220 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 3) (0, 0) honeycombRow1228 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (3, -1) (0, 0) honeycombRow1231 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (3, 2) (0, 0) honeycombRow1232 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (4, 0) (0, 0) honeycombRow1233 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow457 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2), (3, 2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1653 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1697 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow996 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, -1) (0, 0) honeycombRow1089 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, 1) (0, 0) honeycombRow1222 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 3) (0, 0) honeycombRow1229 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (3, 0) (0, 0) honeycombRow1232 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 1) (0, 0) honeycombRow1234 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 2) (0, 0) honeycombRow1235 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow458 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (3, -1), (3, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1661 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1698 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow997 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, -1) (0, 0) honeycombRow1090 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, -1) (0, 0) honeycombRow1218 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 1) (0, 0) honeycombRow1223 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 2) (0, 0) honeycombRow1231 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, -1) (0, 0) honeycombRow1236 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 0) (0, 0) honeycombRow1237 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow459 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0), (4, 0)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1662 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1699 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow998 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, -1) (0, 0) honeycombRow1091 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, 1) (0, 0) honeycombRow1225 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 2) (0, 0) honeycombRow1233 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (3, -1) (0, 0) honeycombRow1237 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (4, 1) (0, 0) honeycombRow1238 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (5, 0) (0, 0) honeycombRow1239 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow460 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2), (2, 3)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2), (2, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1646 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1700 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow999 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, -1) (0, 0) honeycombRow1092 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50]) honeycomb_shift (1, 3) (0, 0) honeycombRow1215 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 0) (0, 0) honeycombRow1219 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (3, 1) (0, 0) honeycombRow1240 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 2) (0, 0) honeycombRow1241 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 3) (0, 0) honeycombRow1242 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow461 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1652 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1701 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, 2) (0, 0) honeycombRow1000 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36]) honeycomb_shift (1, -1) (0, 0) honeycombRow1093 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (2, 0) (0, 0) honeycombRow1221 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53]) honeycomb_shift (2, 3) (0, 0) honeycombRow1240 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (3, 2) (0, 0) honeycombRow1243 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 1) (0, 0) honeycombRow1244 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow462 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2), (3, 2)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1651 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1702 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, 2) (0, 0) honeycombRow1001 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36]) honeycomb_shift (1, -1) (0, 0) honeycombRow1094 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (2, 0) (0, 0) honeycombRow1222 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53]) honeycomb_shift (2, 3) (0, 0) honeycombRow1241 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (3, 1) (0, 0) honeycombRow1243 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 2) (0, 0) honeycombRow1245 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow463 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (3, 1), (3, 2)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (3, 1), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1659 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1703 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, 2) (0, 0) honeycombRow1002 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36]) honeycomb_shift (1, -1) (0, 0) honeycombRow1095 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (2, 0) (0, 0) honeycombRow1226 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (2, 2) (0, 0) honeycombRow1243 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, 1) (0, 0) honeycombRow1246 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 2) (0, 0) honeycombRow1247 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow464 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (3, 1), (4, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (3, 1), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1660 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1704 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow1003 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, -1) (0, 0) honeycombRow1096 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, 0) (0, 0) honeycombRow1227 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 2) (0, 0) honeycombRow1244 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 2) (0, 0) honeycombRow1246 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 0) (0, 0) honeycombRow1248 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 1) (0, 0) honeycombRow1249 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow465 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 2), (2, 3), (3, 2)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 2), (2, 3), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1649 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1705 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, 2) (0, 0) honeycombRow1004 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, -1) (0, 0) honeycombRow1097 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (1, 3) (0, 0) honeycombRow1216 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 65]) honeycomb_shift (2, 0) (0, 0) honeycombRow1229 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (2, 1) (0, 0) honeycombRow1241 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (3, 1) (0, 0) honeycombRow1250 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (3, 3) (0, 0) honeycombRow1251 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, 2) (0, 0) honeycombRow1252 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow466 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3)} [1, 10, 108] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1648 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1706 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, 2) (0, 0) honeycombRow1005 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, -1) (0, 0) honeycombRow1098 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (1, 3) (0, 0) honeycombRow1217 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 65]) honeycomb_shift (2, 0) (0, 0) honeycombRow1230 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (2, 1) (0, 0) honeycombRow1242 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 86]) honeycomb_shift (3, 2) (0, 0) honeycombRow1251 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 97]) honeycomb_shift (3, 4) (0, 0) honeycombRow1253 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 108]) honeycomb_shift (4, 3) (0, 0) honeycombRow1254 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow467 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 2), (3, 1), (3, 2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 2), (3, 1), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1655 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1707 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow1006 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, -1) (0, 0) honeycombRow1099 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, 0) (0, 0) honeycombRow1234 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 1) (0, 0) honeycombRow1243 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 3) (0, 0) honeycombRow1250 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 1) (0, 0) honeycombRow1255 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 2) (0, 0) honeycombRow1256 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow468 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 2), (3, 2), (4, 2)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 2), (3, 2), (4, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1656 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1708 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, 2) (0, 0) honeycombRow1007 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, -1) (0, 0) honeycombRow1100 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 54]) honeycomb_shift (2, 0) (0, 0) honeycombRow1235 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (2, 1) (0, 0) honeycombRow1245 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (2, 3) (0, 0) honeycombRow1252 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (3, 1) (0, 0) honeycombRow1256 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (4, 3) (0, 0) honeycombRow1257 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (5, 2) (0, 0) honeycombRow1258 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow469 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, -1), (2, 0), (3, -1), (3, 0)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, -1), (2, 0), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1719 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1709 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26]) honeycomb_shift (1, -1) (0, 0) honeycombRow1116 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 2) (0, 0) honeycombRow1218 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (2, -2) (0, 0) honeycombRow1259 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (2, 1) (0, 0) honeycombRow1260 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, -1) (0, 0) honeycombRow1261 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 0) (0, 0) honeycombRow1262 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow470 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, -1), (3, 0)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1713 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1710 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26]) honeycomb_shift (1, -1) (0, 0) honeycombRow1128 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 2) (0, 0) honeycombRow1223 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43]) honeycomb_shift (2, -1) (0, 0) honeycombRow1260 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (3, 1) (0, 0) honeycombRow1264 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, -1) (0, 0) honeycombRow1265 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 0) (0, 0) honeycombRow1266 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow471 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1711 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1711 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (1, -1) (0, 0) honeycombRow1129 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36]) honeycomb_shift (1, 2) (0, 0) honeycombRow1224 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45]) honeycomb_shift (3, -1) (0, 0) honeycombRow1264 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 54]) honeycomb_shift (3, 2) (0, 0) honeycombRow1267 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62]) honeycomb_shift (4, 0) (0, 0) honeycombRow1268 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 1) (0, 0) honeycombRow1269 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow472 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (4, 0)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1714 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1712 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (1, -1) (0, 0) honeycombRow1130 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36]) honeycomb_shift (1, 2) (0, 0) honeycombRow1225 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45]) honeycomb_shift (3, -1) (0, 0) honeycombRow1266 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53]) honeycomb_shift (3, 1) (0, 0) honeycombRow1268 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, 1) (0, 0) honeycombRow1270 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (5, 0) (0, 0) honeycombRow1271 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow473 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1), (3, 2)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1710 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1713 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (1, -1) (0, 0) honeycombRow1131 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 2) (0, 0) honeycombRow1226 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43]) honeycomb_shift (2, 2) (0, 0) honeycombRow1263 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (3, 0) (0, 0) honeycombRow1267 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, 1) (0, 0) honeycombRow1272 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 2) (0, 0) honeycombRow1273 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow474 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1), (4, 1)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1712 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1714 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (1, -1) (0, 0) honeycombRow1132 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36]) honeycomb_shift (1, 2) (0, 0) honeycombRow1227 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (3, 0) (0, 0) honeycombRow1269 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53]) honeycomb_shift (3, 2) (0, 0) honeycombRow1272 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, 0) (0, 0) honeycombRow1274 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (5, 1) (0, 0) honeycombRow1275 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow475 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, -1), (3, 0), (4, -1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, -1), (3, 0), (4, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1721 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1715 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, -1) (0, 0) honeycombRow1133 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 2) (0, 0) honeycombRow1236 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, -1) (0, 0) honeycombRow1261 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 1) (0, 0) honeycombRow1265 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, -2) (0, 0) honeycombRow1276 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 0) (0, 0) honeycombRow1277 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, -1) (0, 0) honeycombRow1278 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow476 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, -1), (3, 0), (4, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, -1), (3, 0), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1720 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1716 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, -1) (0, 0) honeycombRow1134 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 2) (0, 0) honeycombRow1237 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, -1) (0, 0) honeycombRow1262 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 1) (0, 0) honeycombRow1266 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, -1) (0, 0) honeycombRow1277 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 1) (0, 0) honeycombRow1279 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 0) (0, 0) honeycombRow1280 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow477 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, 0), (4, 0), (4, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, 0), (4, 0), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1722 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1717 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (1, -1) (0, 0) honeycombRow1135 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, 2) (0, 0) honeycombRow1238 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, 1) (0, 0) honeycombRow1270 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (3, -1) (0, 0) honeycombRow1279 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 1) (0, 0) honeycombRow1281 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (5, 0) (0, 0) honeycombRow1282 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 1) (0, 0) honeycombRow1283 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow478 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, 0), (4, 0), (5, 0)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, 0), (4, 0), (5, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1723 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1718 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (1, -1) (0, 0) honeycombRow1136 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, 2) (0, 0) honeycombRow1239 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, 1) (0, 0) honeycombRow1271 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (3, -1) (0, 0) honeycombRow1280 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (4, 1) (0, 0) honeycombRow1282 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (5, -1) (0, 0) honeycombRow1284 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (6, 0) (0, 0) honeycombRow1285 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow479 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (2, 2), (3, 1), (3, 2)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (2, 2), (3, 1), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1709 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1719 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (1, -1) (0, 0) honeycombRow1137 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 2) (0, 0) honeycombRow1243 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43]) honeycomb_shift (2, 0) (0, 0) honeycombRow1263 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (2, 3) (0, 0) honeycombRow1286 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, 1) (0, 0) honeycombRow1287 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 2) (0, 0) honeycombRow1288 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

end RsaMoments.Checked
