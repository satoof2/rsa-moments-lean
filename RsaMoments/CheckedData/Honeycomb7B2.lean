module
public import RsaMoments.CheckedData.Honeycomb7B1

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem honeycombRow238 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1), (4, -1)} [1, 8, 71, 683] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1), (4, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow726 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (0, -1) (0, -1) honeycombRow336 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 261]) honeycomb_shift (0, 1) (0, 0) honeycombRow436 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 348]) honeycomb_shift (2, -2) (0, 0) honeycombRow612 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45, 435]) honeycomb_shift (2, 1) (0, 0) honeycombRow628 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 507]) honeycomb_shift (3, 0) (0, 0) honeycombRow633 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 594]) honeycomb_shift (4, -2) (0, 0) honeycombRow635 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 683]) honeycomb_shift (5, -1) (0, 0) honeycombRow636 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow239 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, 0), (4, 0)} [1, 8, 71, 683] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, 0), (4, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow725 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (0, -1) (0, -1) honeycombRow335 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 261]) honeycomb_shift (0, 1) (0, 0) honeycombRow437 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 350]) honeycomb_shift (2, -2) (0, 0) honeycombRow613 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45, 435]) honeycomb_shift (2, 1) (0, 0) honeycombRow630 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 507]) honeycomb_shift (3, -1) (0, 0) honeycombRow634 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 594]) honeycomb_shift (4, 1) (0, 0) honeycombRow637 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 683]) honeycomb_shift (5, 0) (0, 0) honeycombRow638 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow240 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0), (4, -1)} [1, 8, 71, 683] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0), (4, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow737 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (0, -1) (0, -1) honeycombRow347 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 263]) honeycomb_shift (0, 1) (0, 0) honeycombRow438 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 350]) honeycomb_shift (2, -2) (0, 0) honeycombRow622 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 422]) honeycomb_shift (2, 0) (0, 0) honeycombRow633 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 509]) honeycomb_shift (4, -2) (0, 0) honeycombRow640 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 596]) honeycomb_shift (4, 0) (0, 0) honeycombRow641 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 683]) honeycomb_shift (5, -1) (0, 0) honeycombRow642 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow241 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0), (4, 0)} [1, 8, 71, 687] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0), (4, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow736 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (0, -1) (0, -1) honeycombRow346 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 263]) honeycomb_shift (0, 1) (0, 0) honeycombRow439 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 352]) honeycomb_shift (2, -2) (0, 0) honeycombRow623 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 424]) honeycomb_shift (2, 0) (0, 0) honeycombRow634 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 511]) honeycomb_shift (4, -1) (0, 0) honeycombRow641 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 600]) honeycomb_shift (4, 1) (0, 0) honeycombRow643 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 687]) honeycomb_shift (5, 0) (0, 0) honeycombRow644 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow242 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (4, -2), (4, -1)} [1, 9, 86, 874] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (4, -2), (4, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow738 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 208]) honeycomb_shift (0, -1) (0, -1) honeycombRow348 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 314]) honeycomb_shift (0, 1) (0, 0) honeycombRow440 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39, 401]) honeycomb_shift (2, -2) (0, 0) honeycombRow624 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 488]) honeycomb_shift (2, 0) (0, 0) honeycombRow635 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 575]) honeycomb_shift (3, -2) (0, 0) honeycombRow639 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 662]) honeycomb_shift (3, 0) (0, 0) honeycombRow640 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 768]) honeycomb_shift (5, -2) (0, 0) honeycombRow645 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 874]) honeycomb_shift (5, -1) (0, 0) honeycombRow646 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow243 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (4, -1), (5, -1)} [1, 9, 88, 922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (4, -1), (5, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow739 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 212]) honeycomb_shift (0, -1) (0, -1) honeycombRow349 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 320]) honeycomb_shift (0, 1) (0, 0) honeycombRow441 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 426]) honeycomb_shift (2, -2) (0, 0) honeycombRow625 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49, 515]) honeycomb_shift (2, 0) (0, 0) honeycombRow636 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 602]) honeycomb_shift (3, 0) (0, 0) honeycombRow642 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 708]) honeycomb_shift (4, -2) (0, 0) honeycombRow646 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 814]) honeycomb_shift (5, 0) (0, 0) honeycombRow647 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 922]) honeycomb_shift (6, -1) (0, 0) honeycombRow648 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow244 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0)} [1, 8, 69, 637] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 85]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow719 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 170]) honeycomb_shift (0, -1) (0, -1) honeycombRow329 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 240]) honeycomb_shift (0, 1) (0, 0) honeycombRow442 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 310]) honeycomb_shift (1, 1) (0, 0) honeycombRow597 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 380]) honeycomb_shift (2, -1) (0, 0) honeycombRow626 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 465]) honeycomb_shift (3, 1) (0, 0) honeycombRow650 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 552]) honeycomb_shift (4, -1) (0, 0) honeycombRow651 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 637]) honeycomb_shift (4, 0) (0, 0) honeycombRow652 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow245 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1)} [1, 9, 84, 818] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 102]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow717 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 204]) honeycomb_shift (0, -1) (0, -1) honeycombRow327 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 289]) honeycomb_shift (0, 1) (0, 0) honeycombRow443 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 374]) honeycomb_shift (1, 1) (0, 0) honeycombRow598 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47, 459]) honeycomb_shift (2, -1) (0, 0) honeycombRow629 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 544]) honeycomb_shift (3, -1) (0, 0) honeycombRow650 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 648]) honeycomb_shift (3, 2) (0, 0) honeycombRow653 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75, 733]) honeycomb_shift (4, 0) (0, 0) honeycombRow654 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 84, 818]) honeycomb_shift (4, 1) (0, 0) honeycombRow655 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow246 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0)} [1, 9, 84, 818] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 102]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow720 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 204]) honeycomb_shift (0, -1) (0, -1) honeycombRow330 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 289]) honeycomb_shift (0, 1) (0, 0) honeycombRow444 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 374]) honeycomb_shift (1, 1) (0, 0) honeycombRow599 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47, 459]) honeycomb_shift (2, -1) (0, 0) honeycombRow630 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 544]) honeycomb_shift (3, -1) (0, 0) honeycombRow652 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 65, 629]) honeycomb_shift (3, 1) (0, 0) honeycombRow654 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 74, 714]) honeycomb_shift (4, 1) (0, 0) honeycombRow656 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 84, 818]) honeycomb_shift (5, 0) (0, 0) honeycombRow657 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow247 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2)} [1, 9, 88, 918] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow716 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 212]) honeycomb_shift (0, -1) (0, -1) honeycombRow326 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 301]) honeycomb_shift (0, 1) (0, 0) honeycombRow445 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 388]) honeycomb_shift (1, 1) (0, 0) honeycombRow600 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 494]) honeycomb_shift (2, -1) (0, 0) honeycombRow631 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 600]) honeycomb_shift (2, 2) (0, 0) honeycombRow649 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 704]) honeycomb_shift (3, 0) (0, 0) honeycombRow653 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 810]) honeycomb_shift (4, 1) (0, 0) honeycombRow658 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 918]) honeycomb_shift (4, 2) (0, 0) honeycombRow659 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow248 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow718 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 208]) honeycomb_shift (0, -1) (0, -1) honeycombRow328 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 295]) honeycomb_shift (0, 1) (0, 0) honeycombRow446 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 382]) honeycomb_shift (1, 1) (0, 0) honeycombRow601 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 486]) honeycomb_shift (2, -1) (0, 0) honeycombRow632 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 571]) honeycomb_shift (3, 0) (0, 0) honeycombRow655 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67, 677]) honeycomb_shift (3, 2) (0, 0) honeycombRow658 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 764]) honeycomb_shift (4, 0) (0, 0) honeycombRow660 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (5, 1) (0, 0) honeycombRow661 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow249 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1)} [1, 8, 71, 683] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow728 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (0, -1) (0, -1) honeycombRow338 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 261]) honeycomb_shift (0, 1) (0, 0) honeycombRow447 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 333]) honeycomb_shift (2, -1) (0, 0) honeycombRow633 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 420]) honeycomb_shift (2, 1) (0, 0) honeycombRow651 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 509]) honeycomb_shift (4, -2) (0, 0) honeycombRow662 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 596]) honeycomb_shift (4, 0) (0, 0) honeycombRow663 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 683]) honeycomb_shift (5, -1) (0, 0) honeycombRow664 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow250 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0)} [1, 8, 71, 679] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow727 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (0, -1) (0, -1) honeycombRow337 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 261]) honeycomb_shift (0, 1) (0, 0) honeycombRow448 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 333]) honeycomb_shift (2, -1) (0, 0) honeycombRow634 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 418]) honeycomb_shift (2, 1) (0, 0) honeycombRow652 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 505]) honeycomb_shift (4, -1) (0, 0) honeycombRow663 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 592]) honeycomb_shift (4, 1) (0, 0) honeycombRow665 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 679]) honeycomb_shift (5, 0) (0, 0) honeycombRow666 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow251 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow729 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 208]) honeycomb_shift (0, -1) (0, -1) honeycombRow339 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 312]) honeycomb_shift (0, 1) (0, 0) honeycombRow449 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39, 399]) honeycomb_shift (2, -1) (0, 0) honeycombRow637 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 484]) honeycomb_shift (2, 1) (0, 0) honeycombRow656 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 571]) honeycomb_shift (3, -1) (0, 0) honeycombRow665 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 658]) honeycomb_shift (3, 1) (0, 0) honeycombRow667 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 764]) honeycomb_shift (5, 0) (0, 0) honeycombRow668 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (5, 1) (0, 0) honeycombRow669 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow252 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)} [1, 9, 88, 918] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow730 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 212]) honeycomb_shift (0, -1) (0, -1) honeycombRow340 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 318]) honeycomb_shift (0, 1) (0, 0) honeycombRow450 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39, 407]) honeycomb_shift (2, -1) (0, 0) honeycombRow638 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49, 511]) honeycomb_shift (2, 1) (0, 0) honeycombRow657 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 598]) honeycomb_shift (3, -1) (0, 0) honeycombRow666 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 704]) honeycomb_shift (4, 1) (0, 0) honeycombRow668 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 810]) honeycomb_shift (5, -1) (0, 0) honeycombRow670 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 918]) honeycomb_shift (6, 0) (0, 0) honeycombRow671 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow253 : Row honeycomb {(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)} [1, 8, 69, 645] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow697 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 157]) honeycomb_shift (0, 1) (0, 0) honeycombRow452 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 244]) honeycomb_shift (0, 2) (0, 0) honeycombRow572 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 331]) honeycomb_shift (1, -1) (0, 0) honeycombRow590 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 418]) honeycomb_shift (2, 3) (0, 0) honeycombRow672 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 505]) honeycomb_shift (3, 0) (0, 0) honeycombRow673 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 575]) honeycomb_shift (3, 1) (0, 0) honeycombRow674 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 645]) honeycomb_shift (3, 2) (0, 0) honeycombRow675 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow254 : Row honeycomb {(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)} [1, 8, 71, 683] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 89]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow699 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 161]) honeycomb_shift (0, 1) (0, 0) honeycombRow453 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 250]) honeycomb_shift (0, 2) (0, 0) honeycombRow573 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 337]) honeycomb_shift (1, -1) (0, 0) honeycombRow591 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 424]) honeycomb_shift (2, 2) (0, 0) honeycombRow673 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 511]) honeycomb_shift (3, -1) (0, 0) honeycombRow676 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 596]) honeycomb_shift (3, 1) (0, 0) honeycombRow677 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 683]) honeycomb_shift (4, 0) (0, 0) honeycombRow678 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow255 : Row honeycomb {(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 1)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow698 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 157]) honeycomb_shift (0, 1) (0, 0) honeycombRow454 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 244]) honeycomb_shift (0, 2) (0, 0) honeycombRow574 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 331]) honeycomb_shift (1, -1) (0, 0) honeycombRow592 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 401]) honeycomb_shift (2, 2) (0, 0) honeycombRow674 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 486]) honeycomb_shift (3, 0) (0, 0) honeycombRow677 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 556]) honeycomb_shift (3, 2) (0, 0) honeycombRow679 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (4, 1) (0, 0) honeycombRow680 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow256 : Row honeycomb {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, -1), (3, 0)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, -1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow706 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 157]) honeycomb_shift (0, 1) (0, 0) honeycombRow470 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 227]) honeycomb_shift (1, -1) (0, 0) honeycombRow597 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 314]) honeycomb_shift (1, 2) (0, 0) honeycombRow676 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 384]) honeycomb_shift (2, -1) (0, 0) honeycombRow681 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 469]) honeycomb_shift (3, 1) (0, 0) honeycombRow683 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 556]) honeycomb_shift (4, -1) (0, 0) honeycombRow684 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (4, 0) (0, 0) honeycombRow685 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow257 : Row honeycomb {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)} [1, 8, 69, 637] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow704 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 157]) honeycomb_shift (0, 1) (0, 0) honeycombRow471 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 242]) honeycomb_shift (1, -1) (0, 0) honeycombRow598 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 327]) honeycomb_shift (1, 2) (0, 0) honeycombRow677 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 412]) honeycomb_shift (3, -1) (0, 0) honeycombRow683 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 497]) honeycomb_shift (3, 2) (0, 0) honeycombRow686 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 567]) honeycomb_shift (4, 0) (0, 0) honeycombRow687 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 637]) honeycomb_shift (4, 1) (0, 0) honeycombRow688 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow258 : Row honeycomb {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (4, 0)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (4, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow707 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 157]) honeycomb_shift (0, 1) (0, 0) honeycombRow472 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 242]) honeycomb_shift (1, -1) (0, 0) honeycombRow599 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 329]) honeycomb_shift (1, 2) (0, 0) honeycombRow678 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 414]) honeycomb_shift (3, -1) (0, 0) honeycombRow685 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 484]) honeycomb_shift (3, 1) (0, 0) honeycombRow687 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (4, 1) (0, 0) honeycombRow689 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (5, 0) (0, 0) honeycombRow690 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow259 : Row honeycomb {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1), (3, 2)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1), (3, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow703 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 157]) honeycomb_shift (0, 1) (0, 0) honeycombRow473 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 244]) honeycomb_shift (1, -1) (0, 0) honeycombRow600 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 314]) honeycomb_shift (1, 2) (0, 0) honeycombRow679 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 384]) honeycomb_shift (2, 2) (0, 0) honeycombRow682 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 469]) honeycomb_shift (3, 0) (0, 0) honeycombRow686 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (4, 1) (0, 0) honeycombRow691 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (4, 2) (0, 0) honeycombRow692 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow260 : Row honeycomb {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1), (4, 1)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1), (4, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow705 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 157]) honeycomb_shift (0, 1) (0, 0) honeycombRow474 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 244]) honeycomb_shift (1, -1) (0, 0) honeycombRow601 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 329]) honeycomb_shift (1, 2) (0, 0) honeycombRow680 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 399]) honeycomb_shift (3, 0) (0, 0) honeycombRow688 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 484]) honeycomb_shift (3, 2) (0, 0) honeycombRow691 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (4, 0) (0, 0) honeycombRow693 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (5, 1) (0, 0) honeycombRow694 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow261 : Row honeycomb {(0, 0), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1), (3, 0)} [1, 8, 71, 687] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 89]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow754 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 176]) honeycomb_shift (0, 1) (0, 0) honeycombRow484 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 265]) honeycomb_shift (1, -2) (0, 0) honeycombRow588 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 337]) honeycomb_shift (1, -1) (0, 0) honeycombRow611 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 424]) honeycomb_shift (2, 1) (0, 0) honeycombRow696 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 511]) honeycomb_shift (3, -2) (0, 0) honeycombRow697 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 598]) honeycomb_shift (4, -1) (0, 0) honeycombRow698 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 687]) honeycomb_shift (4, 0) (0, 0) honeycombRow699 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow262 : Row honeycomb {(0, 0), (1, 0), (2, -1), (2, 0), (2, 1), (3, -1), (3, 0)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, -1), (2, 0), (2, 1), (3, -1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow741 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 157]) honeycomb_shift (0, 1) (0, 0) honeycombRow485 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 227]) honeycomb_shift (1, -1) (0, 0) honeycombRow626 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 33, 297]) honeycomb_shift (1, 1) (0, 0) honeycombRow681 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 384]) honeycomb_shift (2, -2) (0, 0) honeycombRow696 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 469]) honeycomb_shift (3, 1) (0, 0) honeycombRow700 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 556]) honeycomb_shift (4, -1) (0, 0) honeycombRow701 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (4, 0) (0, 0) honeycombRow702 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow263 : Row honeycomb {(0, 0), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0), (4, -1)} [1, 8, 71, 683] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0), (4, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 89]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow756 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 176]) honeycomb_shift (0, 1) (0, 0) honeycombRow486 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 248]) honeycomb_shift (1, -1) (0, 0) honeycombRow633 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 335]) honeycomb_shift (2, -2) (0, 0) honeycombRow698 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 422]) honeycomb_shift (2, 1) (0, 0) honeycombRow701 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 509]) honeycomb_shift (4, -2) (0, 0) honeycombRow703 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 596]) honeycomb_shift (4, 0) (0, 0) honeycombRow704 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 683]) honeycomb_shift (5, -1) (0, 0) honeycombRow705 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow264 : Row honeycomb {(0, 0), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0), (4, 0)} [1, 8, 71, 683] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0), (4, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 89]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow755 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 176]) honeycomb_shift (0, 1) (0, 0) honeycombRow487 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 248]) honeycomb_shift (1, -1) (0, 0) honeycombRow634 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 337]) honeycomb_shift (2, -2) (0, 0) honeycombRow699 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 422]) honeycomb_shift (2, 1) (0, 0) honeycombRow702 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 509]) honeycomb_shift (4, -1) (0, 0) honeycombRow704 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 596]) honeycomb_shift (4, 1) (0, 0) honeycombRow706 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 683]) honeycomb_shift (5, 0) (0, 0) honeycombRow707 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow265 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (3, 1), (3, 2)} [1, 9, 86, 876] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (3, 1), (3, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow740 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 193]) honeycomb_shift (0, 1) (0, 0) honeycombRow488 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 299]) honeycomb_shift (1, -1) (0, 0) honeycombRow649 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37, 369]) honeycomb_shift (1, 1) (0, 0) honeycombRow682 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 46, 456]) honeycomb_shift (1, 2) (0, 0) honeycombRow695 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 562]) honeycomb_shift (2, 3) (0, 0) honeycombRow708 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 666]) honeycomb_shift (3, 0) (0, 0) honeycombRow709 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 770]) honeycomb_shift (4, 1) (0, 0) honeycombRow710 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 876]) honeycomb_shift (4, 2) (0, 0) honeycombRow711 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow266 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0), (3, 1)} [1, 9, 84, 822] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow745 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 189]) honeycomb_shift (0, 1) (0, 0) honeycombRow489 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 274]) honeycomb_shift (1, -1) (0, 0) honeycombRow650 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37, 359]) honeycomb_shift (1, 1) (0, 0) honeycombRow683 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 46, 444]) honeycomb_shift (2, -1) (0, 0) honeycombRow700 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 548]) honeycomb_shift (3, 2) (0, 0) honeycombRow712 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 652]) honeycomb_shift (4, -1) (0, 0) honeycombRow713 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 75, 737]) honeycomb_shift (4, 0) (0, 0) honeycombRow714 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 84, 822]) honeycomb_shift (4, 1) (0, 0) honeycombRow715 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow267 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0), (4, -1)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0), (4, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow751 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 193]) honeycomb_shift (0, 1) (0, 0) honeycombRow490 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 280]) honeycomb_shift (1, -1) (0, 0) honeycombRow651 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37, 367]) honeycomb_shift (1, 1) (0, 0) honeycombRow684 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 46, 454]) honeycomb_shift (2, -1) (0, 0) honeycombRow701 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 558]) honeycomb_shift (3, 1) (0, 0) honeycombRow713 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 664]) honeycomb_shift (4, -2) (0, 0) honeycombRow716 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 766]) honeycomb_shift (4, 0) (0, 0) honeycombRow717 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (5, -1) (0, 0) honeycombRow718 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow268 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0), (4, 0)} [1, 9, 84, 818] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0), (4, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow750 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 189]) honeycomb_shift (0, 1) (0, 0) honeycombRow491 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 274]) honeycomb_shift (1, -1) (0, 0) honeycombRow652 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 37, 359]) honeycomb_shift (1, 1) (0, 0) honeycombRow685 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 46, 444]) honeycomb_shift (2, -1) (0, 0) honeycombRow702 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 55, 529]) honeycomb_shift (3, 1) (0, 0) honeycombRow714 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 65, 631]) honeycomb_shift (4, -1) (0, 0) honeycombRow717 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 74, 716]) honeycomb_shift (4, 1) (0, 0) honeycombRow719 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 84, 818]) honeycomb_shift (5, 0) (0, 0) honeycombRow720 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow269 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow742 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 193]) honeycomb_shift (0, 1) (0, 0) honeycombRow492 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 297]) honeycomb_shift (1, -1) (0, 0) honeycombRow653 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 382]) honeycomb_shift (1, 1) (0, 0) honeycombRow686 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 486]) honeycomb_shift (2, 2) (0, 0) honeycombRow709 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 590]) honeycomb_shift (3, -1) (0, 0) honeycombRow712 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67, 677]) honeycomb_shift (4, 0) (0, 0) honeycombRow721 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 764]) honeycomb_shift (4, 1) (0, 0) honeycombRow722 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (4, 2) (0, 0) honeycombRow723 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow270 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow747 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 157]) honeycomb_shift (0, 1) (0, 0) honeycombRow493 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 242]) honeycomb_shift (1, -1) (0, 0) honeycombRow654 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 312]) honeycomb_shift (1, 1) (0, 0) honeycombRow687 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 397]) honeycomb_shift (3, -1) (0, 0) honeycombRow714 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 484]) honeycomb_shift (3, 2) (0, 0) honeycombRow721 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (4, 1) (0, 0) honeycombRow724 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (5, 0) (0, 0) honeycombRow725 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow271 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (4, 1)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (4, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow746 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 157]) honeycomb_shift (0, 1) (0, 0) honeycombRow494 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 242]) honeycomb_shift (1, -1) (0, 0) honeycombRow655 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 312]) honeycomb_shift (1, 1) (0, 0) honeycombRow688 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 397]) honeycomb_shift (3, -1) (0, 0) honeycombRow715 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 484]) honeycomb_shift (3, 2) (0, 0) honeycombRow722 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (4, 0) (0, 0) honeycombRow724 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (5, 1) (0, 0) honeycombRow726 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow272 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0), (4, 1)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0), (4, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow752 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 157]) honeycomb_shift (0, 1) (0, 0) honeycombRow495 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 242]) honeycomb_shift (1, -1) (0, 0) honeycombRow656 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 312]) honeycomb_shift (1, 1) (0, 0) honeycombRow689 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 397]) honeycomb_shift (3, -1) (0, 0) honeycombRow719 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 467]) honeycomb_shift (3, 1) (0, 0) honeycombRow724 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (5, 0) (0, 0) honeycombRow727 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (5, 1) (0, 0) honeycombRow728 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow273 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0), (5, 0)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0), (5, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow753 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 193]) honeycomb_shift (0, 1) (0, 0) honeycombRow496 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 297]) honeycomb_shift (1, -1) (0, 0) honeycombRow657 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 384]) honeycomb_shift (1, 1) (0, 0) honeycombRow690 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 486]) honeycomb_shift (3, -1) (0, 0) honeycombRow720 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 573]) honeycomb_shift (3, 1) (0, 0) honeycombRow725 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 660]) honeycomb_shift (4, 1) (0, 0) honeycombRow727 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 764]) honeycomb_shift (5, -1) (0, 0) honeycombRow729 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (6, 0) (0, 0) honeycombRow730 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow274 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2), (4, 1)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2), (4, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow744 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 193]) honeycomb_shift (0, 1) (0, 0) honeycombRow497 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 299]) honeycomb_shift (1, -1) (0, 0) honeycombRow658 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 384]) honeycomb_shift (1, 1) (0, 0) honeycombRow691 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 488]) honeycomb_shift (2, 2) (0, 0) honeycombRow710 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 575]) honeycomb_shift (3, 0) (0, 0) honeycombRow722 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 662]) honeycomb_shift (4, 0) (0, 0) honeycombRow731 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 766]) honeycomb_shift (4, 2) (0, 0) honeycombRow732 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (5, 1) (0, 0) honeycombRow733 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow275 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2), (4, 2)} [1, 9, 88, 922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2), (4, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 108]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow743 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 197]) honeycomb_shift (0, 1) (0, 0) honeycombRow498 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 305]) honeycomb_shift (1, -1) (0, 0) honeycombRow659 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 392]) honeycomb_shift (1, 1) (0, 0) honeycombRow692 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 498]) honeycomb_shift (2, 2) (0, 0) honeycombRow711 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 604]) honeycomb_shift (3, 0) (0, 0) honeycombRow723 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 708]) honeycomb_shift (4, 1) (0, 0) honeycombRow732 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 816]) honeycomb_shift (4, 3) (0, 0) honeycombRow734 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 922]) honeycomb_shift (5, 2) (0, 0) honeycombRow735 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow276 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (4, 0), (4, 1)} [1, 8, 69, 645] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (4, 0), (4, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow748 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 157]) honeycomb_shift (0, 1) (0, 0) honeycombRow499 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 244]) honeycomb_shift (1, -1) (0, 0) honeycombRow660 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 314]) honeycomb_shift (1, 1) (0, 0) honeycombRow693 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 384]) honeycomb_shift (3, 0) (0, 0) honeycombRow724 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 471]) honeycomb_shift (3, 2) (0, 0) honeycombRow731 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 558]) honeycomb_shift (5, 0) (0, 0) honeycombRow736 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 645]) honeycomb_shift (5, 1) (0, 0) honeycombRow737 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow277 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1), (5, 1)} [1, 9, 86, 874] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1), (5, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow749 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 193]) honeycomb_shift (0, 1) (0, 0) honeycombRow500 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 299]) honeycomb_shift (1, -1) (0, 0) honeycombRow661 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 386]) honeycomb_shift (1, 1) (0, 0) honeycombRow694 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47, 473]) honeycomb_shift (3, 0) (0, 0) honeycombRow726 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 577]) honeycomb_shift (3, 2) (0, 0) honeycombRow733 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 664]) honeycomb_shift (4, 0) (0, 0) honeycombRow737 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 768]) honeycomb_shift (5, 2) (0, 0) honeycombRow738 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 874]) honeycomb_shift (6, 1) (0, 0) honeycombRow739 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow278 : Row honeycomb {(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (4, -2), (4, -1)} [1, 9, 88, 922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (4, -2), (4, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 108]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow761 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 214]) honeycomb_shift (0, 1) (0, 0) honeycombRow501 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 303]) honeycomb_shift (1, -1) (0, 0) honeycombRow662 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 390]) honeycomb_shift (2, -1) (0, 0) honeycombRow703 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 496]) honeycomb_shift (2, 1) (0, 0) honeycombRow716 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 602]) honeycomb_shift (3, -2) (0, 0) honeycombRow740 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 708]) honeycomb_shift (4, 0) (0, 0) honeycombRow742 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 816]) honeycomb_shift (5, -2) (0, 0) honeycombRow743 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 922]) honeycomb_shift (5, -1) (0, 0) honeycombRow744 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow279 : Row honeycomb {(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1), (4, 0)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1), (4, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow759 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 210]) honeycomb_shift (0, 1) (0, 0) honeycombRow502 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 297]) honeycomb_shift (1, -1) (0, 0) honeycombRow663 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 384]) honeycomb_shift (2, -1) (0, 0) honeycombRow704 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 486]) honeycomb_shift (2, 1) (0, 0) honeycombRow717 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 592]) honeycomb_shift (4, -2) (0, 0) honeycombRow742 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 696]) honeycomb_shift (4, 1) (0, 0) honeycombRow745 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77, 783]) honeycomb_shift (5, -1) (0, 0) honeycombRow746 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (5, 0) (0, 0) honeycombRow747 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow280 : Row honeycomb {(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1), (5, -1)} [1, 9, 86, 874] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1), (5, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow762 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 210]) honeycomb_shift (0, 1) (0, 0) honeycombRow503 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 297]) honeycomb_shift (1, -1) (0, 0) honeycombRow664 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 384]) honeycomb_shift (2, -1) (0, 0) honeycombRow705 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 488]) honeycomb_shift (2, 1) (0, 0) honeycombRow718 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 594]) honeycomb_shift (4, -2) (0, 0) honeycombRow744 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67, 681]) honeycomb_shift (4, 0) (0, 0) honeycombRow746 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 768]) honeycomb_shift (5, 0) (0, 0) honeycombRow748 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 874]) honeycomb_shift (6, -1) (0, 0) honeycombRow749 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow281 : Row honeycomb {(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0), (4, 1)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0), (4, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow758 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 210]) honeycomb_shift (0, 1) (0, 0) honeycombRow504 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 297]) honeycomb_shift (1, -1) (0, 0) honeycombRow665 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 384]) honeycomb_shift (2, -1) (0, 0) honeycombRow706 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47, 469]) honeycomb_shift (2, 1) (0, 0) honeycombRow719 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 556]) honeycomb_shift (3, 1) (0, 0) honeycombRow741 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 660]) honeycomb_shift (4, -1) (0, 0) honeycombRow745 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 764]) honeycomb_shift (5, 0) (0, 0) honeycombRow750 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (5, 1) (0, 0) honeycombRow751 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow282 : Row honeycomb {(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0), (5, 0)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0), (5, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow760 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 210]) honeycomb_shift (0, 1) (0, 0) honeycombRow505 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 297]) honeycomb_shift (1, -1) (0, 0) honeycombRow666 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 384]) honeycomb_shift (2, -1) (0, 0) honeycombRow707 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 486]) honeycomb_shift (2, 1) (0, 0) honeycombRow720 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 573]) honeycomb_shift (4, -1) (0, 0) honeycombRow747 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67, 677]) honeycomb_shift (4, 1) (0, 0) honeycombRow750 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 764]) honeycomb_shift (5, -1) (0, 0) honeycombRow752 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (6, 0) (0, 0) honeycombRow753 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow283 : Row honeycomb {(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (4, 0), (4, 1)} [1, 8, 71, 687] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (4, 0), (4, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 89]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow757 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 176]) honeycomb_shift (0, 1) (0, 0) honeycombRow506 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 263]) honeycomb_shift (1, -1) (0, 0) honeycombRow667 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 333]) honeycomb_shift (2, 1) (0, 0) honeycombRow724 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 420]) honeycomb_shift (3, -1) (0, 0) honeycombRow741 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 509]) honeycomb_shift (3, 2) (0, 0) honeycombRow754 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 598]) honeycomb_shift (5, 0) (0, 0) honeycombRow755 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 687]) honeycomb_shift (5, 1) (0, 0) honeycombRow756 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow284 : Row honeycomb {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (5, 0)} [1, 9, 88, 918] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (5, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 108]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow764 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 214]) honeycomb_shift (0, 1) (0, 0) honeycombRow507 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 320]) honeycomb_shift (1, -1) (0, 0) honeycombRow668 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39, 407]) honeycomb_shift (2, 1) (0, 0) honeycombRow727 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49, 511]) honeycomb_shift (3, -1) (0, 0) honeycombRow750 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 600]) honeycomb_shift (3, 1) (0, 0) honeycombRow755 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 706]) honeycomb_shift (5, -1) (0, 0) honeycombRow758 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 812]) honeycomb_shift (5, 1) (0, 0) honeycombRow759 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 918]) honeycomb_shift (6, 0) (0, 0) honeycombRow760 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow285 : Row honeycomb {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (5, 1)} [1, 9, 88, 922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1), (5, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 108]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow763 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 214]) honeycomb_shift (0, 1) (0, 0) honeycombRow508 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 320]) honeycomb_shift (1, -1) (0, 0) honeycombRow669 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39, 407]) honeycomb_shift (2, 1) (0, 0) honeycombRow728 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49, 513]) honeycomb_shift (3, -1) (0, 0) honeycombRow751 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 602]) honeycomb_shift (3, 1) (0, 0) honeycombRow756 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 708]) honeycomb_shift (5, 0) (0, 0) honeycombRow759 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 816]) honeycomb_shift (5, 2) (0, 0) honeycombRow761 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 922]) honeycomb_shift (6, 1) (0, 0) honeycombRow762 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow286 : Row honeycomb {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, -1), (5, 0)} [1, 9, 88, 922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, -1), (5, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 108]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow765 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 214]) honeycomb_shift (0, 1) (0, 0) honeycombRow509 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 320]) honeycomb_shift (1, -1) (0, 0) honeycombRow670 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 424]) honeycomb_shift (2, 1) (0, 0) honeycombRow729 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49, 511]) honeycomb_shift (3, -1) (0, 0) honeycombRow752 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 600]) honeycomb_shift (4, -1) (0, 0) honeycombRow757 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 706]) honeycomb_shift (4, 1) (0, 0) honeycombRow758 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 814]) honeycomb_shift (6, -1) (0, 0) honeycombRow763 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 922]) honeycomb_shift (6, 0) (0, 0) honeycombRow764 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow287 : Row honeycomb {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)} [1, 9, 90, 970] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 110]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow766 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 218]) honeycomb_shift (0, 1) (0, 0) honeycombRow510 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 326]) honeycomb_shift (1, -1) (0, 0) honeycombRow671 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 432]) honeycomb_shift (2, 1) (0, 0) honeycombRow730 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50, 538]) honeycomb_shift (3, -1) (0, 0) honeycombRow753 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 60, 644]) honeycomb_shift (4, 1) (0, 0) honeycombRow760 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 70, 752]) honeycomb_shift (5, -1) (0, 0) honeycombRow764 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 80, 860]) honeycomb_shift (6, 1) (0, 0) honeycombRow765 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 90, 970]) honeycomb_shift (7, 0) (0, 0) honeycombRow766 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

end RsaMoments.Checked
