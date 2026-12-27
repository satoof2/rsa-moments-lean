module
public import RsaMoments.CheckedData.Honeycomb8B0

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem honeycombRow352 : Row honeycomb {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1553 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1592 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1598 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow1547 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, -1) (0, 0) honeycombRow940 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (1, 3) (0, 0) honeycombRow944 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 1) (0, 0) honeycombRow948 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (2, 2) (0, 0) honeycombRow949 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 0) (0, 0) honeycombRow950 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow353 : Row honeycomb {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1552 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1593 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1597 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow1548 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, -1) (0, 0) honeycombRow941 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (1, 3) (0, 0) honeycombRow945 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 0) (0, 0) honeycombRow948 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (2, 2) (0, 0) honeycombRow951 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 1) (0, 0) honeycombRow952 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow354 : Row honeycomb {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 2)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1551 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1594 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1596 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow1549 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, -1) (0, 0) honeycombRow942 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (1, 3) (0, 0) honeycombRow946 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (2, 0) (0, 0) honeycombRow949 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 83]) honeycomb_shift (2, 1) (0, 0) honeycombRow951 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (2, 3) (0, 0) honeycombRow953 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (3, 2) (0, 0) honeycombRow954 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow355 : Row honeycomb {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (1, 4)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (1, 4)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1545 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1595 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1590 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow1550 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (0, 4) (0, 0) honeycombRow937 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (1, 0) (0, 0) honeycombRow943 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (2, 1) (0, 0) honeycombRow955 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 85]) honeycomb_shift (2, 2) (0, 0) honeycombRow956 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (2, 3) (0, 0) honeycombRow957 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (2, 4) (0, 0) honeycombRow958 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow356 : Row honeycomb {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 1)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1549 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1596 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1594 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow1551 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (1, 0) (0, 0) honeycombRow945 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (1, 4) (0, 0) honeycombRow955 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (2, 0) (0, 0) honeycombRow959 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 83]) honeycomb_shift (2, 2) (0, 0) honeycombRow960 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (2, 3) (0, 0) honeycombRow961 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (3, 1) (0, 0) honeycombRow962 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow357 : Row honeycomb {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1548 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1597 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1593 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow1552 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, 0) (0, 0) honeycombRow946 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (1, 4) (0, 0) honeycombRow956 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (2, 1) (0, 0) honeycombRow960 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (2, 3) (0, 0) honeycombRow963 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 2) (0, 0) honeycombRow964 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow358 : Row honeycomb {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 3)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1547 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1598 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1592 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow1553 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, 0) (0, 0) honeycombRow947 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (1, 4) (0, 0) honeycombRow957 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (2, 1) (0, 0) honeycombRow961 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (2, 2) (0, 0) honeycombRow963 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 3) (0, 0) honeycombRow965 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow359 : Row honeycomb {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 0), (2, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 0), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1557 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1599 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1602 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow1554 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, 0) (0, 0) honeycombRow948 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (1, 3) (0, 0) honeycombRow959 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 2) (0, 0) honeycombRow966 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 0) (0, 0) honeycombRow967 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 1) (0, 0) honeycombRow968 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow360 : Row honeycomb {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1), (2, 2)} [1, 10, 102] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1), (2, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1555 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1600 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1600 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow1555 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (1, 0) (0, 0) honeycombRow951 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (1, 3) (0, 0) honeycombRow960 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 72]) honeycomb_shift (2, 0) (0, 0) honeycombRow966 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 82]) honeycomb_shift (2, 3) (0, 0) honeycombRow969 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 92]) honeycomb_shift (3, 1) (0, 0) honeycombRow970 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 102]) honeycomb_shift (3, 2) (0, 0) honeycombRow971 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow361 : Row honeycomb {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1), (3, 1)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1558 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1601 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1603 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow1556 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (1, 0) (0, 0) honeycombRow952 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (1, 3) (0, 0) honeycombRow962 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (2, 0) (0, 0) honeycombRow968 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 83]) honeycomb_shift (2, 2) (0, 0) honeycombRow970 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (3, 2) (0, 0) honeycombRow972 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (4, 1) (0, 0) honeycombRow973 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow362 : Row honeycomb {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 2), (2, 3)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 2), (2, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1554 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1602 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1599 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow1557 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, 0) (0, 0) honeycombRow953 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (1, 3) (0, 0) honeycombRow963 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 1) (0, 0) honeycombRow969 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 2) (0, 0) honeycombRow974 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 3) (0, 0) honeycombRow975 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow363 : Row honeycomb {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 2), (3, 2)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 2), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1556 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1603 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1601 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow1558 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, 0) (0, 0) honeycombRow954 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (1, 3) (0, 0) honeycombRow964 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (2, 1) (0, 0) honeycombRow971 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 83]) honeycomb_shift (2, 3) (0, 0) honeycombRow974 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (3, 1) (0, 0) honeycombRow976 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (4, 2) (0, 0) honeycombRow977 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow364 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1566 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1604 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1815 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, -1) (0, -1) honeycombRow772 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (0, 3) (0, 0) honeycombRow939 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (2, -2) (0, 0) honeycombRow978 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (2, 0) (0, 0) honeycombRow979 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (2, 1) (0, 0) honeycombRow980 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (2, 2) (0, 0) honeycombRow981 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (3, -1) (0, 0) honeycombRow982 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow365 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1565 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1605 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1814 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, -1) (0, -1) honeycombRow771 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (0, 3) (0, 0) honeycombRow940 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, -1) (0, 0) honeycombRow979 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 1) (0, 0) honeycombRow983 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (2, 2) (0, 0) honeycombRow984 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 0) (0, 0) honeycombRow985 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow366 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2), (2, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1564 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1606 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1813 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, -1) (0, -1) honeycombRow770 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (0, 3) (0, 0) honeycombRow941 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, -1) (0, 0) honeycombRow980 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 0) (0, 0) honeycombRow983 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (2, 2) (0, 0) honeycombRow986 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 1) (0, 0) honeycombRow987 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow367 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2), (2, 2)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2), (2, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1563 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1607 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1812 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, -1) (0, -1) honeycombRow769 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (0, 3) (0, 0) honeycombRow942 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (2, -1) (0, 0) honeycombRow981 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (2, 0) (0, 0) honeycombRow984 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (2, 1) (0, 0) honeycombRow986 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (2, 3) (0, 0) honeycombRow988 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (3, 2) (0, 0) honeycombRow989 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow368 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1571 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1608 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1820 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34]) honeycomb_shift (0, 3) (0, 0) honeycombRow948 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43]) honeycomb_shift (1, -1) (0, 0) honeycombRow983 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52]) honeycomb_shift (2, 2) (0, 0) honeycombRow991 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (3, 0) (0, 0) honeycombRow992 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (3, 1) (0, 0) honeycombRow993 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow369 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1569 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1609 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1818 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 3) (0, 0) honeycombRow949 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, -1) (0, 0) honeycombRow984 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 1) (0, 0) honeycombRow991 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 3) (0, 0) honeycombRow994 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 0) (0, 0) honeycombRow995 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 2) (0, 0) honeycombRow996 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow370 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1573 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1610 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1822 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 3) (0, 0) honeycombRow950 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, -1) (0, 0) honeycombRow985 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 1) (0, 0) honeycombRow992 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 2) (0, 0) honeycombRow995 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, -1) (0, 0) honeycombRow997 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 0) (0, 0) honeycombRow998 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow371 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1568 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1611 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1817 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 3) (0, 0) honeycombRow951 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, -1) (0, 0) honeycombRow986 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 0) (0, 0) honeycombRow991 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 3) (0, 0) honeycombRow999 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76]) honeycomb_shift (3, 1) (0, 0) honeycombRow1000 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (3, 2) (0, 0) honeycombRow1001 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow372 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1), (3, 1)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1572 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1612 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1821 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 3) (0, 0) honeycombRow952 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, -1) (0, 0) honeycombRow987 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 0) (0, 0) honeycombRow993 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66]) honeycomb_shift (2, 2) (0, 0) honeycombRow1000 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (3, 2) (0, 0) honeycombRow1002 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, 1) (0, 0) honeycombRow1003 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow373 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 2), (2, 3)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 2), (2, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1567 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1613 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1816 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 41]) honeycomb_shift (0, 3) (0, 0) honeycombRow953 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (1, -1) (0, 0) honeycombRow988 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (1, 3) (0, 0) honeycombRow990 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 72]) honeycomb_shift (2, 0) (0, 0) honeycombRow994 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 82]) honeycomb_shift (2, 1) (0, 0) honeycombRow999 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (3, 2) (0, 0) honeycombRow1004 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (3, 3) (0, 0) honeycombRow1005 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow374 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 2), (3, 2)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 2), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1570 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1614 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1819 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 3) (0, 0) honeycombRow954 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, -1) (0, 0) honeycombRow989 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (2, 0) (0, 0) honeycombRow996 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 72]) honeycomb_shift (2, 1) (0, 0) honeycombRow1001 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 83]) honeycomb_shift (2, 3) (0, 0) honeycombRow1004 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (3, 1) (0, 0) honeycombRow1006 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (4, 2) (0, 0) honeycombRow1007 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow375 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1562 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1615 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1811 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37]) honeycomb_shift (0, 3) (0, 0) honeycombRow963 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, 0) (0, 0) honeycombRow990 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (1, 4) (0, 0) honeycombRow1008 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 1) (0, 0) honeycombRow1009 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 2) (0, 0) honeycombRow1010 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 3) (0, 0) honeycombRow1011 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow376 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1577 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1616 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1826 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 3) (0, 0) honeycombRow966 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, 0) (0, 0) honeycombRow991 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 3) (0, 0) honeycombRow1012 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 0) (0, 0) honeycombRow1013 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76]) honeycomb_shift (3, 1) (0, 0) honeycombRow1014 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (3, 2) (0, 0) honeycombRow1015 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow377 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1583 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1617 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1832 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 3) (0, 0) honeycombRow967 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, 0) (0, 0) honeycombRow992 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 2) (0, 0) honeycombRow1013 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, -1) (0, 0) honeycombRow1016 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 1) (0, 0) honeycombRow1017 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 0) (0, 0) honeycombRow1018 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow378 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 1), (3, 1)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 1), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1582 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1618 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1831 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 3) (0, 0) honeycombRow968 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, 0) (0, 0) honeycombRow993 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56]) honeycomb_shift (2, 2) (0, 0) honeycombRow1014 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66]) honeycomb_shift (3, 0) (0, 0) honeycombRow1017 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (3, 2) (0, 0) honeycombRow1019 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, 1) (0, 0) honeycombRow1020 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow379 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (2, 3)} [1, 10, 102] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (2, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1574 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1619 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1823 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 41]) honeycomb_shift (0, 3) (0, 0) honeycombRow969 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 51]) honeycomb_shift (1, 0) (0, 0) honeycombRow999 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 61]) honeycomb_shift (1, 3) (0, 0) honeycombRow1009 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 71]) honeycomb_shift (2, 0) (0, 0) honeycombRow1012 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 81]) honeycomb_shift (3, 1) (0, 0) honeycombRow1021 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 91]) honeycomb_shift (3, 2) (0, 0) honeycombRow1022 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 102]) honeycomb_shift (3, 3) (0, 0) honeycombRow1023 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow380 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1579 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1620 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1828 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 3) (0, 0) honeycombRow970 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, 0) (0, 0) honeycombRow1000 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56]) honeycomb_shift (2, 0) (0, 0) honeycombRow1014 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66]) honeycomb_shift (2, 3) (0, 0) honeycombRow1021 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (3, 2) (0, 0) honeycombRow1024 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, 1) (0, 0) honeycombRow1025 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow381 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (3, 2)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1578 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1621 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1827 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 3) (0, 0) honeycombRow971 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, 0) (0, 0) honeycombRow1001 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56]) honeycomb_shift (2, 0) (0, 0) honeycombRow1015 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66]) honeycomb_shift (2, 3) (0, 0) honeycombRow1022 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (3, 1) (0, 0) honeycombRow1024 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, 2) (0, 0) honeycombRow1026 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow382 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (3, 1), (3, 2)} [1, 9, 85] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (3, 1), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1584 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1622 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1833 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 3) (0, 0) honeycombRow972 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47]) honeycomb_shift (1, 0) (0, 0) honeycombRow1002 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56]) honeycomb_shift (2, 0) (0, 0) honeycombRow1019 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 65]) honeycomb_shift (2, 2) (0, 0) honeycombRow1024 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75]) honeycomb_shift (4, 1) (0, 0) honeycombRow1027 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 85]) honeycomb_shift (4, 2) (0, 0) honeycombRow1028 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow383 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (3, 1), (4, 1)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (3, 1), (4, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1585 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1623 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1834 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 3) (0, 0) honeycombRow973 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (1, 0) (0, 0) honeycombRow1003 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (2, 0) (0, 0) honeycombRow1020 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 72]) honeycomb_shift (2, 2) (0, 0) honeycombRow1025 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 82]) honeycomb_shift (3, 2) (0, 0) honeycombRow1027 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (4, 0) (0, 0) honeycombRow1029 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (5, 1) (0, 0) honeycombRow1030 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow384 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2), (2, 3), (3, 2)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2), (2, 3), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1576 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1624 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1825 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 41]) honeycomb_shift (0, 3) (0, 0) honeycombRow974 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (1, 0) (0, 0) honeycombRow1004 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (1, 3) (0, 0) honeycombRow1010 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 72]) honeycomb_shift (2, 1) (0, 0) honeycombRow1022 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 82]) honeycomb_shift (3, 1) (0, 0) honeycombRow1031 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 93]) honeycomb_shift (3, 3) (0, 0) honeycombRow1032 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (4, 2) (0, 0) honeycombRow1033 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow385 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1575 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1625 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1824 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 41]) honeycomb_shift (0, 3) (0, 0) honeycombRow975 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 52]) honeycomb_shift (1, 0) (0, 0) honeycombRow1005 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 62]) honeycomb_shift (1, 3) (0, 0) honeycombRow1011 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (2, 1) (0, 0) honeycombRow1023 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (3, 2) (0, 0) honeycombRow1032 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (3, 4) (0, 0) honeycombRow1034 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, 3) (0, 0) honeycombRow1035 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow386 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2), (3, 1), (3, 2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2), (3, 1), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1580 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1626 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1829 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38]) honeycomb_shift (0, 3) (0, 0) honeycombRow976 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48]) honeycomb_shift (1, 0) (0, 0) honeycombRow1006 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57]) honeycomb_shift (2, 1) (0, 0) honeycombRow1024 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 3) (0, 0) honeycombRow1031 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, 1) (0, 0) honeycombRow1036 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 2) (0, 0) honeycombRow1037 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow387 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2), (3, 2), (4, 2)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2), (3, 2), (4, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1581 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 21]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1627 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 31]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow1830 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, 3) (0, 0) honeycombRow977 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, 0) (0, 0) honeycombRow1007 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (2, 1) (0, 0) honeycombRow1026 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (2, 3) (0, 0) honeycombRow1033 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (3, 1) (0, 0) honeycombRow1037 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (4, 3) (0, 0) honeycombRow1038 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (5, 2) (0, 0) honeycombRow1039 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow388 : Row honeycomb {(0, 0), (0, 1), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1560 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1628 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow1559 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39]) honeycomb_shift (0, 2) (0, 0) honeycombRow963 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (1, 0) (0, 0) honeycombRow1040 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (1, 4) (0, 0) honeycombRow1041 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (2, 1) (0, 0) honeycombRow1042 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (3, 2) (0, 0) honeycombRow1043 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (3, 3) (0, 0) honeycombRow1044 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow389 : Row honeycomb {(0, 0), (0, 1), (1, -3), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1)} [1, 10, 108] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -3), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1751 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1629 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, -3) (0, -3) honeycombRow768 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 43]) honeycomb_shift (0, -2) (0, -2) honeycombRow1526 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (0, -1) (0, -1) honeycombRow809 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (1, 1) (0, 0) honeycombRow1046 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (2, -3) (0, 0) honeycombRow1047 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 86]) honeycomb_shift (2, 0) (0, 0) honeycombRow1048 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 97]) honeycomb_shift (3, -2) (0, 0) honeycombRow1049 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 108]) honeycomb_shift (3, -1) (0, 0) honeycombRow1050 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow390 : Row honeycomb {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1691 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1630 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (0, -2) (0, -2) honeycombRow1527 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, -1) (0, -1) honeycombRow791 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, -3) (0, 0) honeycombRow1046 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (1, 2) (0, 0) honeycombRow1051 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (2, 0) (0, 0) honeycombRow1052 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (2, 1) (0, 0) honeycombRow1053 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (3, -2) (0, 0) honeycombRow1054 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (3, -1) (0, 0) honeycombRow1055 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow391 : Row honeycomb {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0)} [1, 10, 104] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1752 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1631 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (0, -2) (0, -2) honeycombRow1528 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, -1) (0, -1) honeycombRow810 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, -3) (0, 0) honeycombRow1048 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 63]) honeycomb_shift (1, 1) (0, 0) honeycombRow1052 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 73]) honeycomb_shift (2, 1) (0, 0) honeycombRow1056 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 84]) honeycomb_shift (3, -2) (0, 0) honeycombRow1057 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 94]) honeycomb_shift (3, -1) (0, 0) honeycombRow1058 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 104]) honeycomb_shift (3, 0) (0, 0) honeycombRow1059 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow392 : Row honeycomb {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2)} [1, 10, 108] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1754 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1632 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (0, -2) (0, -2) honeycombRow1529 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, -1) (0, -1) honeycombRow812 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, -3) (0, 0) honeycombRow1049 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (1, 1) (0, 0) honeycombRow1054 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (2, 0) (0, 0) honeycombRow1057 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 86]) honeycomb_shift (3, -3) (0, 0) honeycombRow1060 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 97]) honeycomb_shift (3, -1) (0, 0) honeycombRow1061 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 108]) honeycomb_shift (4, -2) (0, 0) honeycombRow1062 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow393 : Row honeycomb {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1753 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1633 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 32]) honeycomb_shift (0, -2) (0, -2) honeycombRow1530 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 42]) honeycomb_shift (0, -1) (0, -1) honeycombRow811 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 53]) honeycomb_shift (1, -3) (0, 0) honeycombRow1050 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (1, 1) (0, 0) honeycombRow1055 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (2, 0) (0, 0) honeycombRow1058 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 85]) honeycomb_shift (3, -2) (0, 0) honeycombRow1061 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (3, 0) (0, 0) honeycombRow1063 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, -1) (0, 0) honeycombRow1064 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow394 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, -2), (2, -1)} [1, 10, 108] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, -2), (2, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1644 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1634 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, -1) (0, -1) honeycombRow789 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (0, 2) (0, 0) honeycombRow978 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (1, -2) (0, 0) honeycombRow1051 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 65]) honeycomb_shift (2, 0) (0, 0) honeycombRow1067 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (2, 1) (0, 0) honeycombRow1068 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 86]) honeycomb_shift (2, 2) (0, 0) honeycombRow1069 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 97]) honeycomb_shift (3, -2) (0, 0) honeycombRow1070 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 108]) honeycomb_shift (3, -1) (0, 0) honeycombRow1071 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow395 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1642 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1635 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow787 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (0, 2) (0, 0) honeycombRow979 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50]) honeycomb_shift (2, -2) (0, 0) honeycombRow1067 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 1) (0, 0) honeycombRow1072 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (2, 2) (0, 0) honeycombRow1073 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78]) honeycomb_shift (3, -1) (0, 0) honeycombRow1074 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 0) (0, 0) honeycombRow1075 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow396 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 1)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1640 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1636 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow785 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (0, 2) (0, 0) honeycombRow980 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50]) honeycomb_shift (2, -2) (0, 0) honeycombRow1068 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 0) (0, 0) honeycombRow1072 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (2, 2) (0, 0) honeycombRow1076 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (3, -1) (0, 0) honeycombRow1077 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (3, 1) (0, 0) honeycombRow1078 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow397 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 2)} [1, 10, 108] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1637 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1637 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, -1) (0, -1) honeycombRow782 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (0, 2) (0, 0) honeycombRow981 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (2, -2) (0, 0) honeycombRow1069 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 65]) honeycomb_shift (2, 0) (0, 0) honeycombRow1073 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (2, 1) (0, 0) honeycombRow1076 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 86]) honeycomb_shift (2, 3) (0, 0) honeycombRow1079 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 97]) honeycomb_shift (3, -1) (0, 0) honeycombRow1080 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 108]) honeycomb_shift (3, 2) (0, 0) honeycombRow1081 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow398 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (3, -1)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1645 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1638 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, -1) (0, -1) honeycombRow790 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (0, 2) (0, 0) honeycombRow982 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (2, -2) (0, 0) honeycombRow1071 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (2, 0) (0, 0) honeycombRow1074 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (2, 1) (0, 0) honeycombRow1077 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 85]) honeycomb_shift (2, 2) (0, 0) honeycombRow1080 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (3, 0) (0, 0) honeycombRow1082 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, -1) (0, 0) honeycombRow1083 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow399 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} [1, 8, 72] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1639 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1639 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, -1) (0, -1) honeycombRow784 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36]) honeycomb_shift (0, 2) (0, 0) honeycombRow983 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45]) honeycomb_shift (2, -1) (0, 0) honeycombRow1072 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 54]) honeycomb_shift (2, 2) (0, 0) honeycombRow1084 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 63]) honeycomb_shift (3, 0) (0, 0) honeycombRow1085 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 72]) honeycomb_shift (3, 1) (0, 0) honeycombRow1086 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow400 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1636 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1640 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow781 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (0, 2) (0, 0) honeycombRow984 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50]) honeycomb_shift (2, -1) (0, 0) honeycombRow1073 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 1) (0, 0) honeycombRow1084 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (2, 3) (0, 0) honeycombRow1087 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (3, 0) (0, 0) honeycombRow1088 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (3, 2) (0, 0) honeycombRow1089 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow401 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1643 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1641 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow788 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (0, 2) (0, 0) honeycombRow985 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49]) honeycomb_shift (2, -1) (0, 0) honeycombRow1075 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 1) (0, 0) honeycombRow1085 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (2, 2) (0, 0) honeycombRow1088 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, -1) (0, 0) honeycombRow1090 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 0) (0, 0) honeycombRow1091 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow402 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1635 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1642 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow780 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (0, 2) (0, 0) honeycombRow986 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50]) honeycomb_shift (2, -1) (0, 0) honeycombRow1076 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 0) (0, 0) honeycombRow1084 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (2, 3) (0, 0) honeycombRow1092 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78]) honeycomb_shift (3, 1) (0, 0) honeycombRow1093 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 2) (0, 0) honeycombRow1094 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow403 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 1), (3, 1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 1), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1641 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1643 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow786 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (0, 2) (0, 0) honeycombRow987 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50]) honeycomb_shift (2, -1) (0, 0) honeycombRow1078 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 0) (0, 0) honeycombRow1086 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68]) honeycomb_shift (2, 2) (0, 0) honeycombRow1093 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 2) (0, 0) honeycombRow1095 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 1) (0, 0) honeycombRow1096 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow404 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 2), (2, 3)} [1, 10, 108] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 2), (2, 3)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1634 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1644 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, -1) (0, -1) honeycombRow779 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (0, 2) (0, 0) honeycombRow988 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (1, 3) (0, 0) honeycombRow1066 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 66]) honeycomb_shift (2, -1) (0, 0) honeycombRow1079 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 76]) honeycomb_shift (2, 0) (0, 0) honeycombRow1087 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 86]) honeycomb_shift (2, 1) (0, 0) honeycombRow1092 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 97]) honeycomb_shift (3, 2) (0, 0) honeycombRow1097 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 108]) honeycomb_shift (3, 3) (0, 0) honeycombRow1098 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow405 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 2), (3, 2)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 2), (3, 2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1638 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1645 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, -1) (0, -1) honeycombRow783 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (0, 2) (0, 0) honeycombRow989 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (2, -1) (0, 0) honeycombRow1081 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 65]) honeycomb_shift (2, 0) (0, 0) honeycombRow1089 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (2, 1) (0, 0) honeycombRow1094 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 85]) honeycomb_shift (2, 3) (0, 0) honeycombRow1097 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (3, 1) (0, 0) honeycombRow1099 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, 2) (0, 0) honeycombRow1100 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow406 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (2, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (2, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1700 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1646 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow800 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, -2) (0, 0) honeycombRow1052 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50]) honeycomb_shift (1, 2) (0, 0) honeycombRow1067 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 1) (0, 0) honeycombRow1101 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (3, -2) (0, 0) honeycombRow1102 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78]) honeycomb_shift (3, -1) (0, 0) honeycombRow1103 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (3, 0) (0, 0) honeycombRow1104 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow407 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (2, 1)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1695 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1647 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow795 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, -2) (0, 0) honeycombRow1053 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50]) honeycomb_shift (1, 2) (0, 0) honeycombRow1068 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 0) (0, 0) honeycombRow1101 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (3, -2) (0, 0) honeycombRow1105 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (3, -1) (0, 0) honeycombRow1106 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (3, 1) (0, 0) honeycombRow1107 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow408 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (3, -2)} [1, 10, 108] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (3, -2)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1706 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1648 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, -1) (0, -1) honeycombRow806 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, -2) (0, 0) honeycombRow1054 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (1, 2) (0, 0) honeycombRow1070 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 65]) honeycomb_shift (2, 0) (0, 0) honeycombRow1102 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 75]) honeycomb_shift (2, 1) (0, 0) honeycombRow1105 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 86]) honeycomb_shift (3, -3) (0, 0) honeycombRow1108 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 97]) honeycomb_shift (3, -1) (0, 0) honeycombRow1109 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 108]) honeycomb_shift (4, -2) (0, 0) honeycombRow1110 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow409 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (3, -1)} [1, 10, 106] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 11]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1705 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 22]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1649 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 33]) honeycomb_shift (0, -1) (0, -1) honeycombRow805 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 44]) honeycomb_shift (1, -2) (0, 0) honeycombRow1055 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 55]) honeycomb_shift (1, 2) (0, 0) honeycombRow1071 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 64]) honeycomb_shift (2, 0) (0, 0) honeycombRow1103 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 74]) honeycomb_shift (2, 1) (0, 0) honeycombRow1106 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 85]) honeycomb_shift (3, -2) (0, 0) honeycombRow1109 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 95]) honeycomb_shift (3, 0) (0, 0) honeycombRow1111 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [10, 106]) honeycomb_shift (4, -1) (0, 0) honeycombRow1112 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem honeycombRow410 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1692 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1650 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, -1) (0, -1) honeycombRow792 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36]) honeycomb_shift (1, 2) (0, 0) honeycombRow1072 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45]) honeycomb_shift (2, -2) (0, 0) honeycombRow1101 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53]) honeycomb_shift (3, -1) (0, 0) honeycombRow1113 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (3, 0) (0, 0) honeycombRow1114 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (3, 1) (0, 0) honeycombRow1115 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow411 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (3, -1)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1702 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1651 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, -1) (0, -1) honeycombRow802 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36]) honeycomb_shift (1, 2) (0, 0) honeycombRow1074 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45]) honeycomb_shift (2, -2) (0, 0) honeycombRow1103 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53]) honeycomb_shift (2, 1) (0, 0) honeycombRow1113 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (3, 0) (0, 0) honeycombRow1116 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, -1) (0, 0) honeycombRow1117 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow412 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (3, 0)} [1, 8, 70] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1701 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1652 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27]) honeycomb_shift (0, -1) (0, -1) honeycombRow801 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36]) honeycomb_shift (1, 2) (0, 0) honeycombRow1075 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45]) honeycomb_shift (2, -2) (0, 0) honeycombRow1104 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53]) honeycomb_shift (2, 1) (0, 0) honeycombRow1114 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61]) honeycomb_shift (3, -1) (0, 0) honeycombRow1116 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70]) honeycomb_shift (4, 0) (0, 0) honeycombRow1118 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow413 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (2, 1), (3, -1)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (2, 1), (3, -1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1697 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1653 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow797 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, 2) (0, 0) honeycombRow1077 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50]) honeycomb_shift (2, -2) (0, 0) honeycombRow1106 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 0) (0, 0) honeycombRow1113 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (3, 0) (0, 0) honeycombRow1119 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (3, 1) (0, 0) honeycombRow1120 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, -1) (0, 0) honeycombRow1121 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow414 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (2, 1), (3, 1)} [1, 9, 89] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (2, 1), (3, 1)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1696 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1654 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow796 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, 2) (0, 0) honeycombRow1078 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50]) honeycomb_shift (2, -2) (0, 0) honeycombRow1107 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59]) honeycomb_shift (2, 0) (0, 0) honeycombRow1115 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69]) honeycomb_shift (3, -1) (0, 0) honeycombRow1120 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 79]) honeycomb_shift (3, 2) (0, 0) honeycombRow1122 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 89]) honeycomb_shift (4, 1) (0, 0) honeycombRow1123 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow415 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (3, -1), (3, 0)} [1, 9, 87] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (3, -1), (3, 0)} : Shape)) 2
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow1707 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow1655 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30]) honeycomb_shift (0, -1) (0, -1) honeycombRow807 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40]) honeycomb_shift (1, 2) (0, 0) honeycombRow1082 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50]) honeycomb_shift (2, -2) (0, 0) honeycombRow1111 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58]) honeycomb_shift (2, 0) (0, 0) honeycombRow1116 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67]) honeycomb_shift (2, 1) (0, 0) honeycombRow1119 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77]) honeycomb_shift (4, -1) (0, 0) honeycombRow1124 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 87]) honeycomb_shift (4, 0) (0, 0) honeycombRow1125 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

end RsaMoments.Checked
