module
public import RsaMoments.CheckedData.Honeycomb8B7

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem honeycombRow110 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -3), (1, -2), (1, -1), (1, 0)} [1, 9, 86, 874] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -3), (1, -2), (1, -1), (1, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow579 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 191]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow593 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 278]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow672 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 382]) honeycomb_shift (0, -3) (0, -3) honeycombRow288 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 488]) honeycomb_shift (0, 1) (0, -2) honeycombRow350 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 594]) honeycomb_shift (2, -3) (0, -2) honeycombRow364 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67, 681]) honeycomb_shift (2, -2) (0, -2) honeycombRow365 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 768]) honeycomb_shift (2, -1) (0, -2) honeycombRow366 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 874]) honeycomb_shift (2, 0) (0, -2) honeycombRow367 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow111 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -2)} [1, 8, 69, 645] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow582 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 157]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow594 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 227]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow675 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 314]) honeycomb_shift (0, 1) (0, -2) honeycombRow352 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 401]) honeycomb_shift (1, -3) (0, -2) honeycombRow365 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 471]) honeycomb_shift (2, -1) (0, -2) honeycombRow368 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 558]) honeycomb_shift (2, 0) (0, -2) honeycombRow369 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 645]) honeycomb_shift (3, -2) (0, -2) honeycombRow370 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow112 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -1)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow581 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 157]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow595 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 227]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow674 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 314]) honeycomb_shift (0, 1) (0, -2) honeycombRow353 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 401]) honeycomb_shift (1, -3) (0, -2) honeycombRow366 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 471]) honeycomb_shift (2, -2) (0, -2) honeycombRow368 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 556]) honeycomb_shift (2, 0) (0, -2) honeycombRow371 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (3, -1) (0, -2) honeycombRow372 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow113 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, 0)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow580 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 193]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow596 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 280]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow673 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 384]) honeycomb_shift (0, 1) (0, -2) honeycombRow354 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 490]) honeycomb_shift (1, -3) (0, -2) honeycombRow367 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 577]) honeycomb_shift (2, -2) (0, -2) honeycombRow369 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 662]) honeycomb_shift (2, -1) (0, -2) honeycombRow371 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 766]) honeycomb_shift (2, 1) (0, -2) honeycombRow373 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (3, 0) (0, -2) honeycombRow374 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow114 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow586 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 157]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow597 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 227]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow679 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 314]) honeycomb_shift (0, 1) (0, -2) honeycombRow359 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 384]) honeycomb_shift (1, -2) (0, -2) honeycombRow368 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 469]) honeycomb_shift (2, 0) (0, -2) honeycombRow376 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 556]) honeycomb_shift (3, -2) (0, -2) honeycombRow377 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (3, -1) (0, -2) honeycombRow378 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow115 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0)} [1, 9, 84, 818] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow584 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 189]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow598 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 274]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow677 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 376]) honeycomb_shift (0, 1) (0, -2) honeycombRow360 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47, 461]) honeycomb_shift (1, -2) (0, -2) honeycombRow371 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 546]) honeycomb_shift (2, -2) (0, -2) honeycombRow376 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 648]) honeycomb_shift (2, 1) (0, -2) honeycombRow379 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75, 733]) honeycomb_shift (3, -1) (0, -2) honeycombRow380 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 84, 818]) honeycomb_shift (3, 0) (0, -2) honeycombRow381 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow116 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1)} [1, 9, 84, 822] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow587 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 189]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow599 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 274]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow680 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 378]) honeycomb_shift (0, 1) (0, -2) honeycombRow361 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47, 463]) honeycomb_shift (1, -2) (0, -2) honeycombRow372 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 548]) honeycomb_shift (2, -2) (0, -2) honeycombRow378 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 65, 633]) honeycomb_shift (2, 0) (0, -2) honeycombRow380 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 74, 718]) honeycomb_shift (3, 0) (0, -2) honeycombRow382 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 84, 822]) honeycomb_shift (4, -1) (0, -2) honeycombRow383 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow117 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow583 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 193]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow600 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 280]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow676 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37, 367]) honeycomb_shift (0, 1) (0, -2) honeycombRow362 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47, 471]) honeycomb_shift (1, -2) (0, -2) honeycombRow373 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 558]) honeycomb_shift (1, 1) (0, -2) honeycombRow375 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 660]) honeycomb_shift (2, -1) (0, -2) honeycombRow379 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 764]) honeycomb_shift (3, 0) (0, -2) honeycombRow384 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (3, 1) (0, -2) honeycombRow385 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow118 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, 0)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow585 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 193]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow601 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 280]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow678 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 384]) honeycomb_shift (0, 1) (0, -2) honeycombRow363 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 488]) honeycomb_shift (1, -2) (0, -2) honeycombRow374 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 573]) honeycomb_shift (2, -1) (0, -2) honeycombRow381 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67, 677]) honeycomb_shift (2, 1) (0, -2) honeycombRow384 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 764]) honeycomb_shift (3, -1) (0, -2) honeycombRow386 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (4, 0) (0, -2) honeycombRow387 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow119 : Row honeycomb {(0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 70]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow681 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 140]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow682 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 210]) honeycomb_shift (0, -2) (0, -2) honeycombRow368 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 33, 297]) honeycomb_shift (0, 1) (0, -1) honeycombRow301 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 384]) honeycomb_shift (1, -3) (0, -1) honeycombRow318 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 469]) honeycomb_shift (2, 0) (0, -1) honeycombRow319 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 556]) honeycomb_shift (3, -2) (0, -1) honeycombRow321 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (3, -1) (0, -1) honeycombRow320 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow120 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 70]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow682 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 140]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow681 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 227]) honeycomb_shift (0, -2) (0, -2) honeycombRow375 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 33, 297]) honeycomb_shift (0, 1) (0, -1) honeycombRow294 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 384]) honeycomb_shift (1, 2) (0, -1) honeycombRow314 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 469]) honeycomb_shift (2, -1) (0, -1) honeycombRow315 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (3, 0) (0, -1) honeycombRow317 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (3, 1) (0, -1) honeycombRow316 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow121 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0)} [1, 9, 84, 818] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 85]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow683 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 170]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow686 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 255]) honeycomb_shift (0, -2) (0, -2) honeycombRow376 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37, 357]) honeycomb_shift (0, 1) (0, -1) honeycombRow305 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 46, 442]) honeycomb_shift (1, -2) (0, -1) honeycombRow319 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 544]) honeycomb_shift (2, 1) (0, -1) honeycombRow322 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 648]) honeycomb_shift (3, -2) (0, -1) honeycombRow333 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75, 733]) honeycomb_shift (3, -1) (0, -1) honeycombRow332 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 84, 818]) honeycomb_shift (3, 0) (0, -1) honeycombRow331 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow122 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow684 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow692 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 261]) honeycomb_shift (0, -2) (0, -2) honeycombRow377 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37, 367]) honeycomb_shift (0, 1) (0, -1) honeycombRow311 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 46, 454]) honeycomb_shift (1, -2) (0, -1) honeycombRow321 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 558]) honeycomb_shift (2, 0) (0, -1) honeycombRow333 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 664]) honeycomb_shift (3, -3) (0, -1) honeycombRow344 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 766]) honeycomb_shift (3, -1) (0, -1) honeycombRow342 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (4, -2) (0, -1) honeycombRow345 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow123 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1)} [1, 9, 84, 818] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 85]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow685 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 170]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow691 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 255]) honeycomb_shift (0, -2) (0, -2) honeycombRow378 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37, 359]) honeycomb_shift (0, 1) (0, -1) honeycombRow310 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 46, 444]) honeycomb_shift (1, -2) (0, -1) honeycombRow320 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 55, 529]) honeycomb_shift (2, 0) (0, -1) honeycombRow332 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 65, 631]) honeycomb_shift (3, -2) (0, -1) honeycombRow342 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 74, 716]) honeycomb_shift (3, 0) (0, -1) honeycombRow341 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 84, 818]) honeycomb_shift (4, -1) (0, -1) honeycombRow343 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow124 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1)} [1, 9, 84, 818] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 85]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow686 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 170]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow683 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 272]) honeycomb_shift (0, -2) (0, -2) honeycombRow379 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37, 357]) honeycomb_shift (0, 1) (0, -1) honeycombRow302 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 46, 442]) honeycomb_shift (1, 1) (0, -1) honeycombRow315 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 544]) honeycomb_shift (2, -2) (0, -1) honeycombRow322 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 65, 629]) honeycomb_shift (3, -1) (0, -1) honeycombRow325 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 74, 714]) honeycomb_shift (3, 0) (0, -1) honeycombRow324 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 84, 818]) honeycomb_shift (3, 1) (0, -1) honeycombRow323 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow125 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1)} [1, 8, 69, 637] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 70]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow687 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 140]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow688 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 225]) honeycomb_shift (0, -2) (0, -2) honeycombRow380 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 310]) honeycomb_shift (0, 1) (0, -1) honeycombRow307 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 395]) honeycomb_shift (2, -2) (0, -1) honeycombRow332 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 480]) honeycomb_shift (2, 1) (0, -1) honeycombRow325 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 550]) honeycomb_shift (3, 0) (0, -1) honeycombRow334 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 637]) honeycomb_shift (4, -1) (0, -1) honeycombRow336 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow126 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, 0)} [1, 8, 69, 637] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 70]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow688 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 140]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow687 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 225]) honeycomb_shift (0, -2) (0, -2) honeycombRow381 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 310]) honeycomb_shift (0, 1) (0, -1) honeycombRow306 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 395]) honeycomb_shift (2, -2) (0, -1) honeycombRow331 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 480]) honeycomb_shift (2, 1) (0, -1) honeycombRow324 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 550]) honeycomb_shift (3, -1) (0, -1) honeycombRow334 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 637]) honeycomb_shift (4, 0) (0, -1) honeycombRow335 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow127 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 70]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow689 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 140]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow693 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 225]) honeycomb_shift (0, -2) (0, -2) honeycombRow382 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 312]) honeycomb_shift (0, 1) (0, -1) honeycombRow312 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 397]) honeycomb_shift (2, -2) (0, -1) honeycombRow341 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 467]) honeycomb_shift (2, 0) (0, -1) honeycombRow334 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (4, -1) (0, -1) honeycombRow347 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (4, 0) (0, -1) honeycombRow346 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow128 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (4, -1)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (4, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow690 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow694 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 278]) honeycomb_shift (0, -2) (0, -2) honeycombRow383 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 384]) honeycomb_shift (0, 1) (0, -1) honeycombRow313 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 486]) honeycomb_shift (2, -2) (0, -1) honeycombRow343 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 573]) honeycomb_shift (2, 0) (0, -1) honeycombRow336 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 660]) honeycomb_shift (3, 0) (0, -1) honeycombRow347 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 764]) honeycomb_shift (4, -2) (0, -1) honeycombRow348 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (5, -1) (0, -1) honeycombRow349 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow129 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0)} [1, 9, 84, 818] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 85]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow691 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 170]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow685 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 274]) honeycomb_shift (0, -2) (0, -2) honeycombRow384 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37, 359]) honeycomb_shift (0, 1) (0, -1) honeycombRow304 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 46, 444]) honeycomb_shift (1, 1) (0, -1) honeycombRow317 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 55, 529]) honeycomb_shift (2, -1) (0, -1) honeycombRow324 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 64, 614]) honeycomb_shift (3, -1) (0, -1) honeycombRow329 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 74, 716]) honeycomb_shift (3, 1) (0, -1) honeycombRow327 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 84, 818]) honeycomb_shift (4, 0) (0, -1) honeycombRow330 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow130 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow692 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow684 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 280]) honeycomb_shift (0, -2) (0, -2) honeycombRow385 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37, 367]) honeycomb_shift (0, 1) (0, -1) honeycombRow303 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 46, 454]) honeycomb_shift (1, 1) (0, -1) honeycombRow316 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 558]) honeycomb_shift (2, -1) (0, -1) honeycombRow323 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 660]) honeycomb_shift (3, 0) (0, -1) honeycombRow327 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 766]) honeycomb_shift (3, 2) (0, -1) honeycombRow326 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (4, 1) (0, -1) honeycombRow328 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow131 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 70]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow693 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 140]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow689 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 227]) honeycomb_shift (0, -2) (0, -2) honeycombRow386 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 312]) honeycomb_shift (0, 1) (0, -1) honeycombRow308 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 382]) honeycomb_shift (2, -1) (0, -1) honeycombRow334 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 467]) honeycomb_shift (2, 1) (0, -1) honeycombRow329 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (4, -1) (0, -1) honeycombRow338 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (4, 0) (0, -1) honeycombRow337 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow132 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow694 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow690 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 280]) honeycomb_shift (0, -2) (0, -2) honeycombRow387 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 384]) honeycomb_shift (0, 1) (0, -1) honeycombRow309 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47, 471]) honeycomb_shift (2, -1) (0, -1) honeycombRow335 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 573]) honeycomb_shift (2, 1) (0, -1) honeycombRow330 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 660]) honeycomb_shift (3, -1) (0, -1) honeycombRow337 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 764]) honeycomb_shift (4, 1) (0, -1) honeycombRow339 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (5, 0) (0, -1) honeycombRow340 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow133 : Row honeycomb {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2)} [1, 9, 86, 874] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow576 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 193]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow589 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 280]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow590 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 386]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow575 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 492]) honeycomb_shift (1, -1) (0, 0) honeycombRow350 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 596]) honeycomb_shift (1, 3) (0, 0) honeycombRow351 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67, 683]) honeycomb_shift (2, 0) (0, 0) honeycombRow352 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 770]) honeycomb_shift (2, 1) (0, 0) honeycombRow353 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 874]) honeycomb_shift (2, 2) (0, 0) honeycombRow354 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow134 : Row honeycomb {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3)} [1, 9, 86, 874] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow575 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 193]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow590 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 280]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow589 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 386]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow576 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 490]) honeycomb_shift (1, 0) (0, 0) honeycombRow351 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 596]) honeycomb_shift (1, 4) (0, 0) honeycombRow355 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 700]) honeycomb_shift (2, 1) (0, 0) honeycombRow356 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77, 787]) honeycomb_shift (2, 2) (0, 0) honeycombRow357 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 874]) honeycomb_shift (2, 3) (0, 0) honeycombRow358 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow135 : Row honeycomb {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow578 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 193]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow591 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 280]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow592 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 386]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow577 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47, 473]) honeycomb_shift (1, 0) (0, 0) honeycombRow353 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 577]) honeycomb_shift (1, 3) (0, 0) honeycombRow356 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 664]) honeycomb_shift (2, 0) (0, 0) honeycombRow359 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 766]) honeycomb_shift (2, 2) (0, 0) honeycombRow360 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (3, 1) (0, 0) honeycombRow361 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow136 : Row honeycomb {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 2)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (2, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow577 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 193]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow592 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 280]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow591 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 386]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow578 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 490]) honeycomb_shift (1, 0) (0, 0) honeycombRow354 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 577]) honeycomb_shift (1, 3) (0, 0) honeycombRow357 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67, 679]) honeycomb_shift (2, 1) (0, 0) honeycombRow360 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 766]) honeycomb_shift (2, 3) (0, 0) honeycombRow362 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (3, 2) (0, 0) honeycombRow363 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow137 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2)} [1, 9, 86, 874] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1), (1, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow579 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 191]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow593 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 278]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow672 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 382]) honeycomb_shift (0, -1) (0, -1) honeycombRow288 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 488]) honeycomb_shift (0, 3) (0, 0) honeycombRow350 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 594]) honeycomb_shift (2, -1) (0, 0) honeycombRow364 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67, 681]) honeycomb_shift (2, 0) (0, 0) honeycombRow365 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 768]) honeycomb_shift (2, 1) (0, 0) honeycombRow366 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 874]) honeycomb_shift (2, 2) (0, 0) honeycombRow367 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow138 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0)} [1, 8, 69, 645] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow582 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 157]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow594 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 227]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow675 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 314]) honeycomb_shift (0, 3) (0, 0) honeycombRow352 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 401]) honeycomb_shift (1, -1) (0, 0) honeycombRow365 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 471]) honeycomb_shift (2, 1) (0, 0) honeycombRow368 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 558]) honeycomb_shift (2, 2) (0, 0) honeycombRow369 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 645]) honeycomb_shift (3, 0) (0, 0) honeycombRow370 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow139 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow581 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 157]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow595 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 227]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow674 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 314]) honeycomb_shift (0, 3) (0, 0) honeycombRow353 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 401]) honeycomb_shift (1, -1) (0, 0) honeycombRow366 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 471]) honeycomb_shift (2, 0) (0, 0) honeycombRow368 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 556]) honeycomb_shift (2, 2) (0, 0) honeycombRow371 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (3, 1) (0, 0) honeycombRow372 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow140 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 2)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow580 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 193]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow596 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 280]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow673 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 384]) honeycomb_shift (0, 3) (0, 0) honeycombRow354 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 490]) honeycomb_shift (1, -1) (0, 0) honeycombRow367 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 577]) honeycomb_shift (2, 0) (0, 0) honeycombRow369 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 662]) honeycomb_shift (2, 1) (0, 0) honeycombRow371 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 766]) honeycomb_shift (2, 3) (0, 0) honeycombRow373 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (3, 2) (0, 0) honeycombRow374 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow141 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 1)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 0), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow586 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 157]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow597 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 227]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow679 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 314]) honeycomb_shift (0, 3) (0, 0) honeycombRow359 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 384]) honeycomb_shift (1, 0) (0, 0) honeycombRow368 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 469]) honeycomb_shift (2, 2) (0, 0) honeycombRow376 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 556]) honeycomb_shift (3, 0) (0, 0) honeycombRow377 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (3, 1) (0, 0) honeycombRow378 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow142 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)} [1, 9, 84, 818] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (2, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow584 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 189]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow598 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 274]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow677 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 376]) honeycomb_shift (0, 3) (0, 0) honeycombRow360 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47, 461]) honeycomb_shift (1, 0) (0, 0) honeycombRow371 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 546]) honeycomb_shift (2, 0) (0, 0) honeycombRow376 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 648]) honeycomb_shift (2, 3) (0, 0) honeycombRow379 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75, 733]) honeycomb_shift (3, 1) (0, 0) honeycombRow380 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 84, 818]) honeycomb_shift (3, 2) (0, 0) honeycombRow381 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow143 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (3, 1)} [1, 9, 84, 822] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow587 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 189]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow599 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 274]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow680 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 378]) honeycomb_shift (0, 3) (0, 0) honeycombRow361 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47, 463]) honeycomb_shift (1, 0) (0, 0) honeycombRow372 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 548]) honeycomb_shift (2, 0) (0, 0) honeycombRow378 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 65, 633]) honeycomb_shift (2, 2) (0, 0) honeycombRow380 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 74, 718]) honeycomb_shift (3, 2) (0, 0) honeycombRow382 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 84, 822]) honeycomb_shift (4, 1) (0, 0) honeycombRow383 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow144 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2), (2, 3)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2), (2, 3)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow583 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 193]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow600 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 280]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow676 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37, 367]) honeycomb_shift (0, 3) (0, 0) honeycombRow362 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47, 471]) honeycomb_shift (1, 0) (0, 0) honeycombRow373 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 558]) honeycomb_shift (1, 3) (0, 0) honeycombRow375 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 660]) honeycomb_shift (2, 1) (0, 0) honeycombRow379 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 764]) honeycomb_shift (3, 2) (0, 0) honeycombRow384 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (3, 3) (0, 0) honeycombRow385 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow145 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2), (3, 2)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2), (3, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow585 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 193]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow601 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 280]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow678 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 384]) honeycomb_shift (0, 3) (0, 0) honeycombRow363 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 488]) honeycomb_shift (1, 0) (0, 0) honeycombRow374 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 573]) honeycomb_shift (2, 1) (0, 0) honeycombRow381 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67, 677]) honeycomb_shift (2, 3) (0, 0) honeycombRow384 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 764]) honeycomb_shift (3, 1) (0, 0) honeycombRow386 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (4, 2) (0, 0) honeycombRow387 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow146 : Row honeycomb {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1)} [1, 9, 88, 922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow649 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 214]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow602 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 303]) honeycomb_shift (0, -2) (0, -2) honeycombRow570 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 390]) honeycomb_shift (0, -1) (0, -1) honeycombRow301 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 498]) honeycomb_shift (1, -3) (0, 0) honeycombRow389 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 604]) honeycomb_shift (1, 1) (0, 0) honeycombRow390 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 708]) honeycomb_shift (2, 0) (0, 0) honeycombRow391 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 816]) honeycomb_shift (3, -2) (0, 0) honeycombRow392 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 922]) honeycomb_shift (3, -1) (0, 0) honeycombRow393 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow147 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1)} [1, 9, 88, 922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow606 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 212]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow603 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 318]) honeycomb_shift (0, -1) (0, -1) honeycombRow293 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 424]) honeycomb_shift (0, 2) (0, 0) honeycombRow364 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50, 532]) honeycomb_shift (2, -2) (0, 0) honeycombRow394 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59, 619]) honeycomb_shift (2, 0) (0, 0) honeycombRow395 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 708]) honeycomb_shift (2, 1) (0, 0) honeycombRow396 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 816]) honeycomb_shift (2, 2) (0, 0) honeycombRow397 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 922]) honeycomb_shift (3, -1) (0, 0) honeycombRow398 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow148 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0)} [1, 8, 71, 683] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow605 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow604 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 261]) honeycomb_shift (0, -1) (0, -1) honeycombRow292 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 348]) honeycomb_shift (0, 2) (0, 0) honeycombRow365 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45, 435]) honeycomb_shift (2, -1) (0, 0) honeycombRow395 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 507]) honeycomb_shift (2, 1) (0, 0) honeycombRow399 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 596]) honeycomb_shift (2, 2) (0, 0) honeycombRow400 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 683]) honeycomb_shift (3, 0) (0, 0) honeycombRow401 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow149 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 1)} [1, 8, 71, 683] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow604 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow605 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 261]) honeycomb_shift (0, -1) (0, -1) honeycombRow291 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 348]) honeycomb_shift (0, 2) (0, 0) honeycombRow366 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45, 437]) honeycomb_shift (2, -1) (0, 0) honeycombRow396 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 509]) honeycomb_shift (2, 0) (0, 0) honeycombRow399 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 596]) honeycomb_shift (2, 2) (0, 0) honeycombRow402 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 683]) honeycomb_shift (3, 1) (0, 0) honeycombRow403 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow150 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 2)} [1, 9, 88, 922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2), (2, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow603 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 212]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow606 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 318]) honeycomb_shift (0, -1) (0, -1) honeycombRow290 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 424]) honeycomb_shift (0, 2) (0, 0) honeycombRow367 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50, 532]) honeycomb_shift (2, -1) (0, 0) honeycombRow397 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59, 621]) honeycomb_shift (2, 0) (0, 0) honeycombRow400 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 708]) honeycomb_shift (2, 1) (0, 0) honeycombRow402 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 816]) honeycomb_shift (2, 3) (0, 0) honeycombRow404 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 922]) honeycomb_shift (3, 2) (0, 0) honeycombRow405 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow151 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1)} [1, 9, 88, 922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow631 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 214]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow607 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 318]) honeycomb_shift (0, -1) (0, -1) honeycombRow299 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 424]) honeycomb_shift (1, -2) (0, 0) honeycombRow390 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50, 532]) honeycomb_shift (1, 2) (0, 0) honeycombRow394 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59, 619]) honeycomb_shift (2, 0) (0, 0) honeycombRow406 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 708]) honeycomb_shift (2, 1) (0, 0) honeycombRow407 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 816]) honeycomb_shift (3, -2) (0, 0) honeycombRow408 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 922]) honeycomb_shift (3, -1) (0, 0) honeycombRow409 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow152 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 85]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow629 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow608 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 257]) honeycomb_shift (0, -1) (0, -1) honeycombRow297 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 344]) honeycomb_shift (1, 2) (0, 0) honeycombRow395 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45, 431]) honeycomb_shift (2, -2) (0, 0) honeycombRow406 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 501]) honeycomb_shift (2, 1) (0, 0) honeycombRow410 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 571]) honeycomb_shift (3, -1) (0, 0) honeycombRow411 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (3, 0) (0, 0) honeycombRow412 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow153 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (2, 1)} [1, 8, 71, 687] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow627 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 176]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow609 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 263]) honeycomb_shift (0, -1) (0, -1) honeycombRow295 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 352]) honeycomb_shift (1, 2) (0, 0) honeycombRow396 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45, 441]) honeycomb_shift (2, -2) (0, 0) honeycombRow407 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 511]) honeycomb_shift (2, 0) (0, 0) honeycombRow410 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 598]) honeycomb_shift (3, -1) (0, 0) honeycombRow413 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 687]) honeycomb_shift (3, 1) (0, 0) honeycombRow414 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow154 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (3, -1)} [1, 9, 86, 876] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow632 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 210]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow610 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 314]) honeycomb_shift (0, -1) (0, -1) honeycombRow300 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 420]) honeycomb_shift (1, 2) (0, 0) honeycombRow398 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50, 526]) honeycomb_shift (2, -2) (0, 0) honeycombRow409 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 596]) honeycomb_shift (2, 0) (0, 0) honeycombRow411 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67, 683]) honeycomb_shift (2, 1) (0, 0) honeycombRow413 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 770]) honeycomb_shift (3, 0) (0, 0) honeycombRow415 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 876]) honeycomb_shift (4, -1) (0, 0) honeycombRow416 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow155 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1)} [1, 7, 56, 496] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 70]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow626 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 142]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow611 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 212]) honeycomb_shift (0, -1) (0, -1) honeycombRow294 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 284]) honeycomb_shift (1, 2) (0, 0) honeycombRow399 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 40, 354]) honeycomb_shift (2, -1) (0, 0) honeycombRow410 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 48, 424]) honeycomb_shift (3, 0) (0, 0) honeycombRow417 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 56, 496]) honeycomb_shift (3, 1) (0, 0) honeycombRow418 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow156 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 0), (3, 0)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 0), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 85]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow630 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow612 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 257]) honeycomb_shift (0, -1) (0, -1) honeycombRow298 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 344]) honeycomb_shift (1, 2) (0, 0) honeycombRow401 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 414]) honeycomb_shift (2, -1) (0, 0) honeycombRow412 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 484]) honeycomb_shift (2, 1) (0, 0) honeycombRow417 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (3, -1) (0, 0) honeycombRow419 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (4, 0) (0, 0) honeycombRow420 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow157 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 1), (3, 1)} [1, 8, 71, 687] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 1), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow628 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 176]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow613 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 263]) honeycomb_shift (0, -1) (0, -1) honeycombRow296 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 350]) honeycomb_shift (1, 2) (0, 0) honeycombRow403 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45, 439]) honeycomb_shift (2, -1) (0, 0) honeycombRow414 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 511]) honeycomb_shift (2, 0) (0, 0) honeycombRow418 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 598]) honeycomb_shift (3, 2) (0, 0) honeycombRow421 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 687]) honeycomb_shift (4, 1) (0, 0) honeycombRow422 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow158 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow653 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 210]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow614 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 312]) honeycomb_shift (0, -1) (0, -1) honeycombRow305 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 416]) honeycomb_shift (1, -2) (0, 0) honeycombRow391 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49, 503]) honeycomb_shift (1, 1) (0, 0) honeycombRow406 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 590]) honeycomb_shift (2, 1) (0, 0) honeycombRow423 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 696]) honeycomb_shift (3, -2) (0, 0) honeycombRow424 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77, 783]) honeycomb_shift (3, -1) (0, 0) honeycombRow425 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (3, 0) (0, 0) honeycombRow426 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow159 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2)} [1, 9, 90, 970] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 108]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow659 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 218]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow615 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 324]) honeycomb_shift (0, -1) (0, -1) honeycombRow311 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 432]) honeycomb_shift (1, -2) (0, 0) honeycombRow392 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50, 540]) honeycomb_shift (1, 1) (0, 0) honeycombRow408 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 60, 646]) honeycomb_shift (2, 0) (0, 0) honeycombRow424 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 70, 756]) honeycomb_shift (3, -3) (0, 0) honeycombRow427 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 80, 862]) honeycomb_shift (3, -1) (0, 0) honeycombRow428 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 90, 970]) honeycomb_shift (4, -2) (0, 0) honeycombRow429 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow160 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1)} [1, 9, 88, 918] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow658 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 214]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow616 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 318]) honeycomb_shift (0, -1) (0, -1) honeycombRow310 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 424]) honeycomb_shift (1, -2) (0, 0) honeycombRow393 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50, 530]) honeycomb_shift (1, 1) (0, 0) honeycombRow409 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59, 617]) honeycomb_shift (2, 0) (0, 0) honeycombRow425 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69, 723]) honeycomb_shift (3, -2) (0, 0) honeycombRow428 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 812]) honeycomb_shift (3, 0) (0, 0) honeycombRow430 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 918]) honeycomb_shift (4, -1) (0, 0) honeycombRow431 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow161 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 85]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow650 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow617 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 257]) honeycomb_shift (0, -1) (0, -1) honeycombRow302 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 327]) honeycomb_shift (1, 1) (0, 0) honeycombRow410 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 414]) honeycomb_shift (2, -2) (0, 0) honeycombRow423 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 484]) honeycomb_shift (3, -1) (0, 0) honeycombRow432 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (3, 0) (0, 0) honeycombRow433 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (3, 1) (0, 0) honeycombRow434 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow162 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 85]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow655 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow618 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 257]) honeycomb_shift (0, -1) (0, -1) honeycombRow307 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 327]) honeycomb_shift (1, 1) (0, 0) honeycombRow411 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 414]) honeycomb_shift (2, -2) (0, 0) honeycombRow425 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 484]) honeycomb_shift (2, 1) (0, 0) honeycombRow432 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (3, 0) (0, 0) honeycombRow435 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (4, -1) (0, 0) honeycombRow436 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow163 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0), (3, 0)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 85]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow654 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow619 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 257]) honeycomb_shift (0, -1) (0, -1) honeycombRow306 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 327]) honeycomb_shift (1, 1) (0, 0) honeycombRow412 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 414]) honeycomb_shift (2, -2) (0, 0) honeycombRow426 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 484]) honeycomb_shift (2, 1) (0, 0) honeycombRow433 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (3, -1) (0, 0) honeycombRow435 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (4, 0) (0, 0) honeycombRow437 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow164 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0)} [1, 8, 71, 687] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow660 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 176]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow620 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 263]) honeycomb_shift (0, -1) (0, -1) honeycombRow312 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 350]) honeycomb_shift (1, 1) (0, 0) honeycombRow415 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45, 439]) honeycomb_shift (2, -2) (0, 0) honeycombRow430 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 509]) honeycomb_shift (2, 0) (0, 0) honeycombRow435 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 598]) honeycomb_shift (4, -1) (0, 0) honeycombRow438 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 687]) honeycomb_shift (4, 0) (0, 0) honeycombRow439 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow165 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1), (4, -1)} [1, 9, 88, 922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1), (4, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow661 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 214]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow621 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 320]) honeycomb_shift (0, -1) (0, -1) honeycombRow313 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 426]) honeycomb_shift (1, 1) (0, 0) honeycombRow416 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50, 532]) honeycomb_shift (2, -2) (0, 0) honeycombRow431 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59, 619]) honeycomb_shift (2, 0) (0, 0) honeycombRow436 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 708]) honeycomb_shift (3, 0) (0, 0) honeycombRow438 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 814]) honeycomb_shift (4, -2) (0, 0) honeycombRow440 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 922]) honeycomb_shift (5, -1) (0, 0) honeycombRow441 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow166 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0)} [1, 8, 69, 637] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 85]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow652 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow622 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 257]) honeycomb_shift (0, -1) (0, -1) honeycombRow304 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 327]) honeycomb_shift (1, 1) (0, 0) honeycombRow417 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 397]) honeycomb_shift (2, -1) (0, 0) honeycombRow433 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 467]) honeycomb_shift (3, -1) (0, 0) honeycombRow442 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 552]) honeycomb_shift (3, 1) (0, 0) honeycombRow443 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 637]) honeycomb_shift (4, 0) (0, 0) honeycombRow444 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow167 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1)} [1, 8, 71, 683] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow651 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 176]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow623 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 263]) honeycomb_shift (0, -1) (0, -1) honeycombRow303 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 335]) honeycomb_shift (1, 1) (0, 0) honeycombRow418 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 422]) honeycomb_shift (2, -1) (0, 0) honeycombRow434 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 507]) honeycomb_shift (3, 0) (0, 0) honeycombRow443 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 596]) honeycomb_shift (3, 2) (0, 0) honeycombRow445 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 683]) honeycomb_shift (4, 1) (0, 0) honeycombRow446 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow168 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 85]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow656 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow624 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 257]) honeycomb_shift (0, -1) (0, -1) honeycombRow308 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 327]) honeycomb_shift (1, 1) (0, 0) honeycombRow419 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 397]) honeycomb_shift (2, -1) (0, 0) honeycombRow435 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 467]) honeycomb_shift (2, 1) (0, 0) honeycombRow442 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (4, -1) (0, 0) honeycombRow447 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (4, 0) (0, 0) honeycombRow448 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow169 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow657 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 210]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow625 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 314]) honeycomb_shift (0, -1) (0, -1) honeycombRow309 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39, 401]) honeycomb_shift (1, 1) (0, 0) honeycombRow420 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 488]) honeycomb_shift (2, -1) (0, 0) honeycombRow437 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 573]) honeycomb_shift (2, 1) (0, 0) honeycombRow444 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 660]) honeycomb_shift (3, -1) (0, 0) honeycombRow448 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 764]) honeycomb_shift (4, 1) (0, 0) honeycombRow449 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (5, 0) (0, 0) honeycombRow450 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow170 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} [1, 7, 56, 496] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 72]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow611 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 142]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow626 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 212]) honeycomb_shift (0, 2) (0, 0) honeycombRow368 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 284]) honeycomb_shift (1, -1) (0, 0) honeycombRow399 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 40, 354]) honeycomb_shift (2, 2) (0, 0) honeycombRow452 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 48, 426]) honeycomb_shift (3, 0) (0, 0) honeycombRow453 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 56, 496]) honeycomb_shift (3, 1) (0, 0) honeycombRow454 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow171 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)} [1, 8, 71, 687] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 89]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow609 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 176]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow627 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 263]) honeycomb_shift (0, 2) (0, 0) honeycombRow369 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 352]) honeycomb_shift (1, -1) (0, 0) honeycombRow400 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 422]) honeycomb_shift (2, 1) (0, 0) honeycombRow452 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 511]) honeycomb_shift (2, 3) (0, 0) honeycombRow455 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 600]) honeycomb_shift (3, 0) (0, 0) honeycombRow456 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 687]) honeycomb_shift (3, 2) (0, 0) honeycombRow457 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow172 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0)} [1, 8, 71, 687] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 89]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow613 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 176]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow628 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 263]) honeycomb_shift (0, 2) (0, 0) honeycombRow370 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 350]) honeycomb_shift (1, -1) (0, 0) honeycombRow401 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 422]) honeycomb_shift (2, 1) (0, 0) honeycombRow453 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 511]) honeycomb_shift (2, 2) (0, 0) honeycombRow456 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 598]) honeycomb_shift (3, -1) (0, 0) honeycombRow458 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 687]) honeycomb_shift (4, 0) (0, 0) honeycombRow459 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow173 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow608 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow629 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 257]) honeycomb_shift (0, 2) (0, 0) honeycombRow371 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 344]) honeycomb_shift (1, -1) (0, 0) honeycombRow402 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 414]) honeycomb_shift (2, 0) (0, 0) honeycombRow452 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 501]) honeycomb_shift (2, 3) (0, 0) honeycombRow460 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 571]) honeycomb_shift (3, 1) (0, 0) honeycombRow461 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (3, 2) (0, 0) honeycombRow462 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

end RsaMoments.Checked
