module
public import RsaMoments.CheckedData.Honeycomb8B2

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem honeycombRow480 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (3, 1), (3, 2), (4, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (3, 1), (3, 2), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1716 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1720 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (1, -1) (0, 0) honeycombRow1138 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 2) (0, 0) honeycombRow1246 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, 0) (0, 0) honeycombRow1272 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 2) (0, 0) honeycombRow1287 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, 0) (0, 0) honeycombRow1290 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 2) (0, 0) honeycombRow1291 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 1) (0, 0) honeycombRow1292 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow481 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (3, 1), (3, 2), (4, 2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (3, 1), (3, 2), (4, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1715 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1721 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (1, -1) (0, 0) honeycombRow1139 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 2) (0, 0) honeycombRow1247 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, 0) (0, 0) honeycombRow1273 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 2) (0, 0) honeycombRow1288 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, 1) (0, 0) honeycombRow1291 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 3) (0, 0) honeycombRow1293 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 2) (0, 0) honeycombRow1294 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow482 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (3, 1), (4, 0), (4, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (3, 1), (4, 0), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1717 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1722 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (1, -1) (0, 0) honeycombRow1140 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, 2) (0, 0) honeycombRow1248 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, 0) (0, 0) honeycombRow1274 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (3, 0) (0, 0) honeycombRow1289 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 2) (0, 0) honeycombRow1290 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (5, 0) (0, 0) honeycombRow1295 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 1) (0, 0) honeycombRow1296 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow483 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1718 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1723 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (1, -1) (0, 0) honeycombRow1141 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, 2) (0, 0) honeycombRow1249 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, 0) (0, 0) honeycombRow1275 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (3, 2) (0, 0) honeycombRow1292 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (4, 0) (0, 0) honeycombRow1296 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (5, 2) (0, 0) honeycombRow1297 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (6, 1) (0, 0) honeycombRow1298 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow484 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1), (3, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1797 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1724 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (1, -2) (0, 0) honeycombRow1065 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, -1) (0, 0) honeycombRow1151 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, 1) (0, 0) honeycombRow1259 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 1) (0, 0) honeycombRow1300 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, -2) (0, 0) honeycombRow1301 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, -1) (0, 0) honeycombRow1302 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 0) (0, 0) honeycombRow1303 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow485 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (2, 1), (3, -1), (3, 0)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (2, 1), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1784 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1725 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26]) honeycomb_shift (1, -1) (0, 0) honeycombRow1166 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34]) honeycomb_shift (1, 1) (0, 0) honeycombRow1260 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43]) honeycomb_shift (2, -2) (0, 0) honeycombRow1300 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (3, 1) (0, 0) honeycombRow1304 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, -1) (0, 0) honeycombRow1305 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 0) (0, 0) honeycombRow1306 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow486 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0), (4, -1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0), (4, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1799 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1726 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, -1) (0, 0) honeycombRow1173 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (1, 1) (0, 0) honeycombRow1261 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, -2) (0, 0) honeycombRow1302 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 1) (0, 0) honeycombRow1305 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, -2) (0, 0) honeycombRow1307 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 0) (0, 0) honeycombRow1308 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, -1) (0, 0) honeycombRow1309 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow487 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0), (4, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1798 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1727 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, -1) (0, 0) honeycombRow1174 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (1, 1) (0, 0) honeycombRow1262 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, -2) (0, 0) honeycombRow1303 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 1) (0, 0) honeycombRow1306 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, -1) (0, 0) honeycombRow1308 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 1) (0, 0) honeycombRow1310 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 0) (0, 0) honeycombRow1311 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow488 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (2, 2), (3, 1), (3, 2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (2, 2), (3, 1), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1783 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1728 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (1, -1) (0, 0) honeycombRow1189 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (1, 1) (0, 0) honeycombRow1263 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, 2) (0, 0) honeycombRow1299 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 3) (0, 0) honeycombRow1312 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 0) (0, 0) honeycombRow1313 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 1) (0, 0) honeycombRow1314 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 2) (0, 0) honeycombRow1315 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow489 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0), (3, 1)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1788 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1729 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, -1) (0, 0) honeycombRow1190 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (1, 1) (0, 0) honeycombRow1264 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (2, -1) (0, 0) honeycombRow1304 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (3, 2) (0, 0) honeycombRow1316 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, -1) (0, 0) honeycombRow1317 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76]) honeycomb_shift (4, 0) (0, 0) honeycombRow1318 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, 1) (0, 0) honeycombRow1319 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow490 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0), (4, -1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0), (4, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1794 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1730 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, -1) (0, 0) honeycombRow1191 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (1, 1) (0, 0) honeycombRow1265 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (2, -1) (0, 0) honeycombRow1305 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (3, 1) (0, 0) honeycombRow1317 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, -2) (0, 0) honeycombRow1320 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 0) (0, 0) honeycombRow1321 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, -1) (0, 0) honeycombRow1322 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow491 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0), (4, 0)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1793 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1731 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, -1) (0, 0) honeycombRow1192 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (1, 1) (0, 0) honeycombRow1266 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (2, -1) (0, 0) honeycombRow1306 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56]) honeycomb_shift (3, 1) (0, 0) honeycombRow1318 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66]) honeycomb_shift (4, -1) (0, 0) honeycombRow1321 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (4, 1) (0, 0) honeycombRow1323 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (5, 0) (0, 0) honeycombRow1324 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow492 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1785 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1732 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (1, -1) (0, 0) honeycombRow1193 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 1) (0, 0) honeycombRow1267 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, 2) (0, 0) honeycombRow1313 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (3, -1) (0, 0) honeycombRow1316 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (4, 0) (0, 0) honeycombRow1325 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 1) (0, 0) honeycombRow1326 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 2) (0, 0) honeycombRow1327 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow493 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1790 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1733 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (1, -1) (0, 0) honeycombRow1194 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 1) (0, 0) honeycombRow1268 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (3, -1) (0, 0) honeycombRow1318 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53]) honeycomb_shift (3, 2) (0, 0) honeycombRow1325 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, 1) (0, 0) honeycombRow1328 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (5, 0) (0, 0) honeycombRow1329 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow494 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (4, 1)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1789 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1734 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (1, -1) (0, 0) honeycombRow1195 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 1) (0, 0) honeycombRow1269 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (3, -1) (0, 0) honeycombRow1319 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53]) honeycomb_shift (3, 2) (0, 0) honeycombRow1326 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, 0) (0, 0) honeycombRow1328 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (5, 1) (0, 0) honeycombRow1330 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow495 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0), (4, 1)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1795 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1735 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (1, -1) (0, 0) honeycombRow1196 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 1) (0, 0) honeycombRow1270 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (3, -1) (0, 0) honeycombRow1323 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (3, 1) (0, 0) honeycombRow1328 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (5, 0) (0, 0) honeycombRow1331 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (5, 1) (0, 0) honeycombRow1332 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow496 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0), (5, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0), (5, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1796 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1736 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (1, -1) (0, 0) honeycombRow1197 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 1) (0, 0) honeycombRow1271 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (3, -1) (0, 0) honeycombRow1324 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (3, 1) (0, 0) honeycombRow1329 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, 1) (0, 0) honeycombRow1331 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (5, -1) (0, 0) honeycombRow1333 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (6, 0) (0, 0) honeycombRow1334 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow497 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2), (4, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1787 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1737 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (1, -1) (0, 0) honeycombRow1198 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 1) (0, 0) honeycombRow1272 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, 2) (0, 0) honeycombRow1314 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (3, 0) (0, 0) honeycombRow1326 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, 0) (0, 0) honeycombRow1335 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 2) (0, 0) honeycombRow1336 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 1) (0, 0) honeycombRow1337 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow498 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2), (4, 2)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2), (4, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1786 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1738 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (1, -1) (0, 0) honeycombRow1199 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 1) (0, 0) honeycombRow1273 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, 2) (0, 0) honeycombRow1315 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (3, 0) (0, 0) honeycombRow1327 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (4, 1) (0, 0) honeycombRow1336 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (4, 3) (0, 0) honeycombRow1338 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (5, 2) (0, 0) honeycombRow1339 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow499 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 1), (4, 0), (4, 1)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 1), (4, 0), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1791 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1739 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (1, -1) (0, 0) honeycombRow1200 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 1) (0, 0) honeycombRow1274 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43]) honeycomb_shift (3, 0) (0, 0) honeycombRow1328 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (3, 2) (0, 0) honeycombRow1335 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (5, 0) (0, 0) honeycombRow1340 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (5, 1) (0, 0) honeycombRow1341 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow500 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1), (5, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1), (5, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1792 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1740 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (1, -1) (0, 0) honeycombRow1201 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 1) (0, 0) honeycombRow1275 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (3, 0) (0, 0) honeycombRow1330 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (3, 2) (0, 0) honeycombRow1337 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, 0) (0, 0) honeycombRow1341 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (5, 2) (0, 0) honeycombRow1342 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (6, 1) (0, 0) honeycombRow1343 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow501 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (3, -1), (3, 0), (4, -2), (4, -1)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, -1), (3, 0), (4, -2), (4, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1804 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1741 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (1, -1) (0, 0) honeycombRow1202 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (1, 1) (0, 0) honeycombRow1276 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (2, -1) (0, 0) honeycombRow1307 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, 1) (0, 0) honeycombRow1320 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (3, -2) (0, 0) honeycombRow1344 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (4, 0) (0, 0) honeycombRow1346 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (5, -2) (0, 0) honeycombRow1347 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (5, -1) (0, 0) honeycombRow1348 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow502 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1), (4, 0)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1802 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1742 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (1, -1) (0, 0) honeycombRow1203 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (1, 1) (0, 0) honeycombRow1277 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (2, -1) (0, 0) honeycombRow1308 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, 1) (0, 0) honeycombRow1321 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (4, -2) (0, 0) honeycombRow1346 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (4, 1) (0, 0) honeycombRow1349 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 94]) honeycomb_shift (5, -1) (0, 0) honeycombRow1350 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (5, 0) (0, 0) honeycombRow1351 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow503 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1), (5, -1)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1), (5, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1805 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1743 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (1, -1) (0, 0) honeycombRow1204 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (1, 1) (0, 0) honeycombRow1278 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (2, -1) (0, 0) honeycombRow1309 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, 1) (0, 0) honeycombRow1322 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (4, -2) (0, 0) honeycombRow1348 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 83]) honeycomb_shift (4, 0) (0, 0) honeycombRow1350 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (5, 0) (0, 0) honeycombRow1352 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (6, -1) (0, 0) honeycombRow1353 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow504 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0), (4, 1)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1801 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1744 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (1, -1) (0, 0) honeycombRow1205 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (1, 1) (0, 0) honeycombRow1279 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (2, -1) (0, 0) honeycombRow1310 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 61]) honeycomb_shift (2, 1) (0, 0) honeycombRow1323 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 71]) honeycomb_shift (3, 1) (0, 0) honeycombRow1345 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 82]) honeycomb_shift (4, -1) (0, 0) honeycombRow1349 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (5, 0) (0, 0) honeycombRow1354 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (5, 1) (0, 0) honeycombRow1355 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow505 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0), (5, 0)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0), (5, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1803 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1745 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (1, -1) (0, 0) honeycombRow1206 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (1, 1) (0, 0) honeycombRow1280 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (2, -1) (0, 0) honeycombRow1311 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, 1) (0, 0) honeycombRow1324 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 72]) honeycomb_shift (4, -1) (0, 0) honeycombRow1351 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 83]) honeycomb_shift (4, 1) (0, 0) honeycombRow1354 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (5, -1) (0, 0) honeycombRow1356 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (6, 0) (0, 0) honeycombRow1357 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow506 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (3, 1), (4, 0), (4, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (3, 1), (4, 0), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1800 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1746 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (1, -1) (0, 0) honeycombRow1207 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 1) (0, 0) honeycombRow1281 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (2, 1) (0, 0) honeycombRow1328 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (3, -1) (0, 0) honeycombRow1345 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 2) (0, 0) honeycombRow1358 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (5, 0) (0, 0) honeycombRow1359 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 1) (0, 0) honeycombRow1360 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow507 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (5, 0)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (5, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1807 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1747 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (1, -1) (0, 0) honeycombRow1208 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 43]) honeycomb_shift (1, 1) (0, 0) honeycombRow1282 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (2, 1) (0, 0) honeycombRow1331 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (3, -1) (0, 0) honeycombRow1354 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (3, 1) (0, 0) honeycombRow1359 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (5, -1) (0, 0) honeycombRow1362 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (5, 1) (0, 0) honeycombRow1363 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (6, 0) (0, 0) honeycombRow1364 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow508 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (5, 1)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (5, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1806 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1748 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (1, -1) (0, 0) honeycombRow1209 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 43]) honeycomb_shift (1, 1) (0, 0) honeycombRow1283 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (2, 1) (0, 0) honeycombRow1332 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (3, -1) (0, 0) honeycombRow1355 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (3, 1) (0, 0) honeycombRow1360 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (5, 0) (0, 0) honeycombRow1363 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (5, 2) (0, 0) honeycombRow1365 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (6, 1) (0, 0) honeycombRow1366 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow509 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (4, 0), (5, -1), (5, 0)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (4, 0), (5, -1), (5, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1808 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1749 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (1, -1) (0, 0) honeycombRow1210 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 43]) honeycomb_shift (1, 1) (0, 0) honeycombRow1284 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (2, 1) (0, 0) honeycombRow1333 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (3, -1) (0, 0) honeycombRow1356 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (4, -1) (0, 0) honeycombRow1361 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (4, 1) (0, 0) honeycombRow1362 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (6, -1) (0, 0) honeycombRow1367 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (6, 0) (0, 0) honeycombRow1368 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow510 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)} [1, 10, 108] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1809 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1750 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (1, -1) (0, 0) honeycombRow1211 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 43]) honeycomb_shift (1, 1) (0, 0) honeycombRow1285 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (2, 1) (0, 0) honeycombRow1334 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (3, -1) (0, 0) honeycombRow1357 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (4, 1) (0, 0) honeycombRow1364 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 86]) honeycomb_shift (5, -1) (0, 0) honeycombRow1368 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 97]) honeycomb_shift (6, 1) (0, 0) honeycombRow1369 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 108]) honeycomb_shift (7, 0) (0, 0) honeycombRow1370 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow511 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3)} [1, 10, 108] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1629 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1751 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (0, 2) (0, 0) honeycombRow1008 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 3) (0, 0) honeycombRow1041 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (0, 4) (0, 0) honeycombRow1045 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (1, 0) (0, 0) honeycombRow1213 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (2, 1) (0, 0) honeycombRow1371 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 86]) honeycomb_shift (2, 4) (0, 0) honeycombRow1372 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 97]) honeycomb_shift (3, 2) (0, 0) honeycombRow1373 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 108]) honeycomb_shift (3, 3) (0, 0) honeycombRow1374 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow512 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1631 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1752 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (0, 2) (0, 0) honeycombRow1009 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 3) (0, 0) honeycombRow1042 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (1, 0) (0, 0) honeycombRow1215 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (1, 4) (0, 0) honeycombRow1371 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (2, 0) (0, 0) honeycombRow1375 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 83]) honeycomb_shift (3, 1) (0, 0) honeycombRow1376 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (3, 2) (0, 0) honeycombRow1377 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (3, 3) (0, 0) honeycombRow1378 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow513 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 2)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1633 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1753 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (0, 2) (0, 0) honeycombRow1010 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 3) (0, 0) honeycombRow1043 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, 0) (0, 0) honeycombRow1216 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (1, 4) (0, 0) honeycombRow1373 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (2, 1) (0, 0) honeycombRow1377 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (3, 1) (0, 0) honeycombRow1379 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (3, 3) (0, 0) honeycombRow1380 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, 2) (0, 0) honeycombRow1381 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow514 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)} [1, 10, 108] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1632 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1754 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (0, 2) (0, 0) honeycombRow1011 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 3) (0, 0) honeycombRow1044 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, 0) (0, 0) honeycombRow1217 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (1, 4) (0, 0) honeycombRow1374 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (2, 1) (0, 0) honeycombRow1378 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 86]) honeycomb_shift (3, 2) (0, 0) honeycombRow1380 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 97]) honeycomb_shift (3, 4) (0, 0) honeycombRow1382 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 108]) honeycomb_shift (4, 3) (0, 0) honeycombRow1383 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow515 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (2, 3)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (2, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1663 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1755 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow1012 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 0) (0, 0) honeycombRow1219 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (1, 3) (0, 0) honeycombRow1375 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (3, 0) (0, 0) honeycombRow1385 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (3, 1) (0, 0) honeycombRow1386 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 2) (0, 0) honeycombRow1387 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 3) (0, 0) honeycombRow1388 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow516 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1674 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1756 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow1013 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 0) (0, 0) honeycombRow1220 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, 3) (0, 0) honeycombRow1385 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (3, -1) (0, 0) honeycombRow1389 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (3, 1) (0, 0) honeycombRow1390 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 2) (0, 0) honeycombRow1391 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 0) (0, 0) honeycombRow1392 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow517 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 1)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1673 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1757 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, 2) (0, 0) honeycombRow1014 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 0) (0, 0) honeycombRow1221 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (2, 3) (0, 0) honeycombRow1386 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53]) honeycomb_shift (3, 0) (0, 0) honeycombRow1390 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (3, 2) (0, 0) honeycombRow1393 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 1) (0, 0) honeycombRow1394 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow518 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 2)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1672 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1758 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, 2) (0, 0) honeycombRow1015 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 0) (0, 0) honeycombRow1222 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44]) honeycomb_shift (2, 3) (0, 0) honeycombRow1387 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53]) honeycomb_shift (3, 0) (0, 0) honeycombRow1391 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (3, 1) (0, 0) honeycombRow1393 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 2) (0, 0) honeycombRow1395 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow519 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (3, -1), (3, 0)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1685 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1759 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow1016 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 0) (0, 0) honeycombRow1223 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, -1) (0, 0) honeycombRow1384 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 2) (0, 0) honeycombRow1389 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (3, 1) (0, 0) honeycombRow1396 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (4, -1) (0, 0) honeycombRow1397 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (4, 0) (0, 0) honeycombRow1398 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow520 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0), (3, 1)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1683 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1760 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow1017 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 0) (0, 0) honeycombRow1224 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, 2) (0, 0) honeycombRow1390 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (3, -1) (0, 0) honeycombRow1396 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 2) (0, 0) honeycombRow1399 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76]) honeycomb_shift (4, 0) (0, 0) honeycombRow1400 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, 1) (0, 0) honeycombRow1401 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow521 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0), (4, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0), (4, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1686 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1761 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow1018 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 0) (0, 0) honeycombRow1225 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, 2) (0, 0) honeycombRow1392 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (3, -1) (0, 0) honeycombRow1398 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (3, 1) (0, 0) honeycombRow1400 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 1) (0, 0) honeycombRow1402 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 0) (0, 0) honeycombRow1403 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow522 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (3, 1), (3, 2)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (3, 1), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1682 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1762 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, 2) (0, 0) honeycombRow1019 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 0) (0, 0) honeycombRow1226 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43]) honeycomb_shift (2, 2) (0, 0) honeycombRow1393 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (3, 0) (0, 0) honeycombRow1399 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, 1) (0, 0) honeycombRow1404 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 2) (0, 0) honeycombRow1405 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow523 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (3, 1), (4, 1)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (3, 1), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1684 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1763 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow1020 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 0) (0, 0) honeycombRow1227 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, 2) (0, 0) honeycombRow1394 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (3, 0) (0, 0) honeycombRow1401 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66]) honeycomb_shift (3, 2) (0, 0) honeycombRow1404 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (4, 0) (0, 0) honeycombRow1406 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (5, 1) (0, 0) honeycombRow1407 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow524 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1666 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1764 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow1021 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 0) (0, 0) honeycombRow1240 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (1, 3) (0, 0) honeycombRow1376 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 0) (0, 0) honeycombRow1386 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 2) (0, 0) honeycombRow1408 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 3) (0, 0) honeycombRow1409 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 1) (0, 0) honeycombRow1410 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow525 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1665 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1765 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow1022 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 0) (0, 0) honeycombRow1241 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (1, 3) (0, 0) honeycombRow1377 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 0) (0, 0) honeycombRow1387 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 1) (0, 0) honeycombRow1408 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 3) (0, 0) honeycombRow1411 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 2) (0, 0) honeycombRow1412 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow526 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 3)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (2, 3), (3, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1664 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1766 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, 2) (0, 0) honeycombRow1023 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 43]) honeycomb_shift (1, 0) (0, 0) honeycombRow1242 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 54]) honeycomb_shift (1, 3) (0, 0) honeycombRow1378 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (2, 0) (0, 0) honeycombRow1388 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (3, 1) (0, 0) honeycombRow1409 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (3, 2) (0, 0) honeycombRow1411 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (3, 4) (0, 0) honeycombRow1413 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, 3) (0, 0) honeycombRow1414 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow527 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (3, 2)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1675 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1767 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, 2) (0, 0) honeycombRow1024 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35]) honeycomb_shift (1, 0) (0, 0) honeycombRow1243 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43]) honeycomb_shift (2, 0) (0, 0) honeycombRow1393 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (2, 3) (0, 0) honeycombRow1408 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (4, 1) (0, 0) honeycombRow1415 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 2) (0, 0) honeycombRow1416 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow528 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (4, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1677 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1768 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow1025 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 0) (0, 0) honeycombRow1244 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, 0) (0, 0) honeycombRow1394 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 3) (0, 0) honeycombRow1410 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 2) (0, 0) honeycombRow1415 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 0) (0, 0) honeycombRow1417 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 1) (0, 0) honeycombRow1418 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow529 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (3, 2), (4, 2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (3, 2), (4, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1676 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1769 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow1026 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 0) (0, 0) honeycombRow1245 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, 0) (0, 0) honeycombRow1395 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 3) (0, 0) honeycombRow1412 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 1) (0, 0) honeycombRow1416 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 3) (0, 0) honeycombRow1419 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 2) (0, 0) honeycombRow1420 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow530 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1), (3, 2), (4, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1), (3, 2), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1688 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1770 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow1027 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 0) (0, 0) honeycombRow1246 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, 0) (0, 0) honeycombRow1404 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 2) (0, 0) honeycombRow1415 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, 0) (0, 0) honeycombRow1422 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 2) (0, 0) honeycombRow1423 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 1) (0, 0) honeycombRow1424 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow531 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1), (3, 2), (4, 2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1), (3, 2), (4, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1687 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1771 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow1028 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (1, 0) (0, 0) honeycombRow1247 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (2, 0) (0, 0) honeycombRow1405 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 2) (0, 0) honeycombRow1416 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (4, 1) (0, 0) honeycombRow1423 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 3) (0, 0) honeycombRow1425 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (5, 2) (0, 0) honeycombRow1426 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow532 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1), (4, 0), (4, 1)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1), (4, 0), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1689 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1772 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, 2) (0, 0) honeycombRow1029 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 43]) honeycomb_shift (1, 0) (0, 0) honeycombRow1248 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (2, 0) (0, 0) honeycombRow1406 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, 2) (0, 0) honeycombRow1417 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 72]) honeycomb_shift (3, 0) (0, 0) honeycombRow1421 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 82]) honeycomb_shift (3, 2) (0, 0) honeycombRow1422 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (5, 0) (0, 0) honeycombRow1427 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (5, 1) (0, 0) honeycombRow1428 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow533 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1), (4, 1), (5, 1)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1), (4, 1), (5, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1690 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1773 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, 2) (0, 0) honeycombRow1030 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 43]) honeycomb_shift (1, 0) (0, 0) honeycombRow1249 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (2, 0) (0, 0) honeycombRow1407 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (2, 2) (0, 0) honeycombRow1418 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (3, 2) (0, 0) honeycombRow1424 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (4, 0) (0, 0) honeycombRow1428 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (5, 2) (0, 0) honeycombRow1429 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (6, 1) (0, 0) honeycombRow1430 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow534 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 1), (3, 2)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 1), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1670 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1774 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow1031 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, 0) (0, 0) honeycombRow1250 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50]) honeycomb_shift (1, 3) (0, 0) honeycombRow1379 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 1) (0, 0) honeycombRow1408 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (3, 3) (0, 0) honeycombRow1432 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (4, 1) (0, 0) honeycombRow1433 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (4, 2) (0, 0) honeycombRow1434 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow535 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 2), (3, 3)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 2), (3, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1668 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1775 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, 2) (0, 0) honeycombRow1032 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, 0) (0, 0) honeycombRow1251 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (1, 3) (0, 0) honeycombRow1380 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 65]) honeycomb_shift (2, 1) (0, 0) honeycombRow1411 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (3, 1) (0, 0) honeycombRow1432 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 86]) honeycomb_shift (3, 4) (0, 0) honeycombRow1435 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 96]) honeycomb_shift (4, 2) (0, 0) honeycombRow1436 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, 3) (0, 0) honeycombRow1437 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow536 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 2), (4, 2)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 2), (4, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1671 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1776 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, 2) (0, 0) honeycombRow1033 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, 0) (0, 0) honeycombRow1252 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (1, 3) (0, 0) honeycombRow1381 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 65]) honeycomb_shift (2, 1) (0, 0) honeycombRow1412 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (3, 1) (0, 0) honeycombRow1434 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 85]) honeycomb_shift (3, 3) (0, 0) honeycombRow1436 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (4, 3) (0, 0) honeycombRow1438 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (5, 2) (0, 0) honeycombRow1439 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow537 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (3, 4)} [1, 10, 110] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (3, 4)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1667 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1777 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, 2) (0, 0) honeycombRow1034 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, 0) (0, 0) honeycombRow1253 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (1, 3) (0, 0) honeycombRow1382 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 66]) honeycomb_shift (2, 1) (0, 0) honeycombRow1413 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 77]) honeycomb_shift (2, 4) (0, 0) honeycombRow1431 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 88]) honeycomb_shift (3, 2) (0, 0) honeycombRow1435 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 99]) honeycomb_shift (4, 3) (0, 0) honeycombRow1440 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 110]) honeycomb_shift (4, 4) (0, 0) honeycombRow1441 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow538 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (4, 3)} [1, 10, 108] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3), (4, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1669 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1778 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, 2) (0, 0) honeycombRow1035 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, 0) (0, 0) honeycombRow1254 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (1, 3) (0, 0) honeycombRow1383 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 66]) honeycomb_shift (2, 1) (0, 0) honeycombRow1414 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 76]) honeycomb_shift (3, 2) (0, 0) honeycombRow1437 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 87]) honeycomb_shift (3, 4) (0, 0) honeycombRow1440 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 97]) honeycomb_shift (4, 2) (0, 0) honeycombRow1442 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 108]) honeycomb_shift (5, 3) (0, 0) honeycombRow1443 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow539 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 1), (3, 2), (4, 1)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 1), (3, 2), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1679 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1779 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow1036 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, 0) (0, 0) honeycombRow1255 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, 1) (0, 0) honeycombRow1415 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 3) (0, 0) honeycombRow1433 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (4, 0) (0, 0) honeycombRow1444 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (4, 2) (0, 0) honeycombRow1445 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (5, 1) (0, 0) honeycombRow1446 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow540 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 1), (3, 2), (4, 2)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 1), (3, 2), (4, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1678 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1780 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, 2) (0, 0) honeycombRow1037 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, 0) (0, 0) honeycombRow1256 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, 1) (0, 0) honeycombRow1416 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 3) (0, 0) honeycombRow1434 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (4, 1) (0, 0) honeycombRow1445 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (4, 3) (0, 0) honeycombRow1447 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (5, 2) (0, 0) honeycombRow1448 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow541 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 2), (4, 2), (4, 3)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 2), (4, 2), (4, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1680 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1781 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, 2) (0, 0) honeycombRow1038 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, 0) (0, 0) honeycombRow1257 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 54]) honeycomb_shift (2, 1) (0, 0) honeycombRow1419 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (2, 3) (0, 0) honeycombRow1438 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (3, 1) (0, 0) honeycombRow1447 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (3, 3) (0, 0) honeycombRow1449 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (5, 2) (0, 0) honeycombRow1450 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (5, 3) (0, 0) honeycombRow1451 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow542 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)} [1, 10, 108] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 2), (4, 2), (5, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1681 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1782 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, 2) (0, 0) honeycombRow1039 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, 0) (0, 0) honeycombRow1258 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 54]) honeycomb_shift (2, 1) (0, 0) honeycombRow1420 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 65]) honeycomb_shift (2, 3) (0, 0) honeycombRow1439 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (3, 1) (0, 0) honeycombRow1448 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 86]) honeycomb_shift (4, 3) (0, 0) honeycombRow1450 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 97]) honeycomb_shift (5, 1) (0, 0) honeycombRow1452 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 108]) honeycomb_shift (6, 2) (0, 0) honeycombRow1453 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow543 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, -1), (2, 0), (2, 1), (3, -1), (3, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, -1), (2, 0), (2, 1), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1728 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1783 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29]) honeycomb_shift (1, -1) (0, 0) honeycombRow1212 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37]) honeycomb_shift (1, 0) (0, 0) honeycombRow1260 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, 2) (0, 0) honeycombRow1384 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, -2) (0, 0) honeycombRow1455 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 1) (0, 0) honeycombRow1456 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, -1) (0, 0) honeycombRow1457 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 0) (0, 0) honeycombRow1458 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

end RsaMoments.Checked
