module
public import RsaMoments.CheckedData.Honeycomb7B0

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem honeycombRow174 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (3, 1)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow612 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow630 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 257]) honeycomb_shift (0, 2) (0, 0) honeycombRow372 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 344]) honeycomb_shift (1, -1) (0, 0) honeycombRow403 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 414]) honeycomb_shift (2, 0) (0, 0) honeycombRow454 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 484]) honeycomb_shift (2, 2) (0, 0) honeycombRow461 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (3, 2) (0, 0) honeycombRow463 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (4, 1) (0, 0) honeycombRow464 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow175 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 2), (2, 3)} [1, 9, 88, 922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 2), (2, 3)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 108]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow607 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 214]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow631 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 318]) honeycomb_shift (0, 2) (0, 0) honeycombRow373 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 426]) honeycomb_shift (1, -1) (0, 0) honeycombRow404 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50, 532]) honeycomb_shift (1, 3) (0, 0) honeycombRow451 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59, 621]) honeycomb_shift (2, 0) (0, 0) honeycombRow455 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 708]) honeycomb_shift (2, 1) (0, 0) honeycombRow460 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 814]) honeycomb_shift (3, 2) (0, 0) honeycombRow465 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 922]) honeycomb_shift (3, 3) (0, 0) honeycombRow466 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow176 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 2), (3, 2)} [1, 9, 86, 876] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 2), (3, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow610 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 210]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow632 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 314]) honeycomb_shift (0, 2) (0, 0) honeycombRow374 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 420]) honeycomb_shift (1, -1) (0, 0) honeycombRow405 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49, 507]) honeycomb_shift (2, 0) (0, 0) honeycombRow457 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 577]) honeycomb_shift (2, 1) (0, 0) honeycombRow462 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67, 683]) honeycomb_shift (2, 3) (0, 0) honeycombRow465 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 770]) honeycomb_shift (3, 1) (0, 0) honeycombRow467 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 876]) honeycomb_shift (4, 2) (0, 0) honeycombRow468 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow177 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)} [1, 7, 56, 496] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 72]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow634 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 144]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow633 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 214]) honeycomb_shift (1, -1) (0, 0) honeycombRow417 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 286]) honeycomb_shift (1, 2) (0, 0) honeycombRow453 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 40, 356]) honeycomb_shift (3, -1) (0, 0) honeycombRow470 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 48, 426]) honeycomb_shift (3, 1) (0, 0) honeycombRow471 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 56, 496]) honeycomb_shift (4, 0) (0, 0) honeycombRow472 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow178 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1)} [1, 7, 56, 496] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 72]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow633 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 144]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow634 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 216]) honeycomb_shift (1, -1) (0, 0) honeycombRow418 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 286]) honeycomb_shift (1, 2) (0, 0) honeycombRow454 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 40, 356]) honeycomb_shift (3, 0) (0, 0) honeycombRow471 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 48, 426]) honeycomb_shift (3, 2) (0, 0) honeycombRow473 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 56, 496]) honeycomb_shift (4, 1) (0, 0) honeycombRow474 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow179 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, -1), (3, 0)} [1, 8, 69, 645] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, -1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow637 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow635 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 244]) honeycomb_shift (1, -1) (0, 0) honeycombRow419 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 331]) honeycomb_shift (1, 2) (0, 0) honeycombRow458 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 401]) honeycomb_shift (2, -1) (0, 0) honeycombRow469 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 471]) honeycomb_shift (2, 1) (0, 0) honeycombRow470 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 558]) honeycomb_shift (4, -1) (0, 0) honeycombRow475 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 645]) honeycomb_shift (4, 0) (0, 0) honeycombRow476 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow180 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, 0), (4, 0)} [1, 8, 71, 687] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, 0), (4, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 89]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow638 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 178]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow636 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 265]) honeycomb_shift (1, -1) (0, 0) honeycombRow420 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 354]) honeycomb_shift (1, 2) (0, 0) honeycombRow459 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 424]) honeycomb_shift (2, 1) (0, 0) honeycombRow472 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 511]) honeycomb_shift (3, -1) (0, 0) honeycombRow476 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 598]) honeycomb_shift (4, 1) (0, 0) honeycombRow477 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 687]) honeycomb_shift (5, 0) (0, 0) honeycombRow478 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow181 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (3, 1), (3, 2)} [1, 8, 69, 645] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (3, 1), (3, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow635 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow637 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 261]) honeycomb_shift (1, -1) (0, 0) honeycombRow421 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 331]) honeycomb_shift (1, 2) (0, 0) honeycombRow463 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 401]) honeycomb_shift (2, 0) (0, 0) honeycombRow473 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 471]) honeycomb_shift (2, 2) (0, 0) honeycombRow479 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 558]) honeycomb_shift (4, 1) (0, 0) honeycombRow480 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 645]) honeycomb_shift (4, 2) (0, 0) honeycombRow481 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow182 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (3, 1), (4, 1)} [1, 8, 71, 687] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (3, 1), (4, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 89]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow636 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 178]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow638 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 267]) honeycomb_shift (1, -1) (0, 0) honeycombRow422 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 354]) honeycomb_shift (1, 2) (0, 0) honeycombRow464 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 424]) honeycomb_shift (2, 0) (0, 0) honeycombRow474 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 511]) honeycomb_shift (3, 2) (0, 0) honeycombRow480 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 598]) honeycomb_shift (4, 0) (0, 0) honeycombRow482 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 687]) honeycomb_shift (5, 1) (0, 0) honeycombRow483 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow183 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0)} [1, 8, 69, 645] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow667 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow639 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 244]) honeycomb_shift (1, -1) (0, 0) honeycombRow435 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 314]) honeycomb_shift (1, 1) (0, 0) honeycombRow469 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 401]) honeycomb_shift (2, -2) (0, 0) honeycombRow484 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 471]) honeycomb_shift (2, 1) (0, 0) honeycombRow485 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 558]) honeycomb_shift (4, -1) (0, 0) honeycombRow486 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 645]) honeycomb_shift (4, 0) (0, 0) honeycombRow487 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow184 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow665 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow640 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 244]) honeycomb_shift (1, -1) (0, 0) honeycombRow442 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 314]) honeycomb_shift (1, 1) (0, 0) honeycombRow470 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 384]) honeycomb_shift (2, -1) (0, 0) honeycombRow485 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 469]) honeycomb_shift (3, 1) (0, 0) honeycombRow489 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 556]) honeycomb_shift (4, -1) (0, 0) honeycombRow490 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (4, 0) (0, 0) honeycombRow491 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow185 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow663 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow641 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 259]) honeycomb_shift (1, -1) (0, 0) honeycombRow443 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 329]) honeycomb_shift (1, 1) (0, 0) honeycombRow471 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 414]) honeycomb_shift (3, -1) (0, 0) honeycombRow489 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 501]) honeycomb_shift (3, 2) (0, 0) honeycombRow492 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 571]) honeycomb_shift (4, 0) (0, 0) honeycombRow493 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (4, 1) (0, 0) honeycombRow494 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow186 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow666 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow642 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 259]) honeycomb_shift (1, -1) (0, 0) honeycombRow444 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 329]) honeycomb_shift (1, 1) (0, 0) honeycombRow472 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 414]) honeycomb_shift (3, -1) (0, 0) honeycombRow491 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 484]) honeycomb_shift (3, 1) (0, 0) honeycombRow493 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (4, 1) (0, 0) honeycombRow495 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (5, 0) (0, 0) honeycombRow496 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow187 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2)} [1, 8, 71, 687] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 89]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow662 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 178]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow643 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 267]) honeycomb_shift (1, -1) (0, 0) honeycombRow445 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 337]) honeycomb_shift (1, 1) (0, 0) honeycombRow473 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 424]) honeycomb_shift (2, 2) (0, 0) honeycombRow488 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 511]) honeycomb_shift (3, 0) (0, 0) honeycombRow492 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 598]) honeycomb_shift (4, 1) (0, 0) honeycombRow497 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 687]) honeycomb_shift (4, 2) (0, 0) honeycombRow498 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow188 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1)} [1, 8, 69, 645] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow664 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow644 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 261]) honeycomb_shift (1, -1) (0, 0) honeycombRow446 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 331]) honeycomb_shift (1, 1) (0, 0) honeycombRow474 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 401]) honeycomb_shift (3, 0) (0, 0) honeycombRow494 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 488]) honeycomb_shift (3, 2) (0, 0) honeycombRow497 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 558]) honeycomb_shift (4, 0) (0, 0) honeycombRow499 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 645]) honeycomb_shift (5, 1) (0, 0) honeycombRow500 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow189 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1)} [1, 9, 86, 874] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow669 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 212]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow645 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 299]) honeycomb_shift (1, -1) (0, 0) honeycombRow447 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 386]) honeycomb_shift (1, 1) (0, 0) honeycombRow475 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47, 473]) honeycomb_shift (2, -1) (0, 0) honeycombRow486 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 560]) honeycomb_shift (2, 1) (0, 0) honeycombRow490 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 666]) honeycomb_shift (4, -2) (0, 0) honeycombRow501 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 770]) honeycomb_shift (4, 0) (0, 0) honeycombRow502 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 874]) honeycomb_shift (5, -1) (0, 0) honeycombRow503 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow190 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow668 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 212]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow646 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 299]) honeycomb_shift (1, -1) (0, 0) honeycombRow448 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 386]) honeycomb_shift (1, 1) (0, 0) honeycombRow476 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47, 473]) honeycomb_shift (2, -1) (0, 0) honeycombRow487 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 558]) honeycomb_shift (2, 1) (0, 0) honeycombRow491 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 662]) honeycomb_shift (4, -1) (0, 0) honeycombRow502 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 766]) honeycomb_shift (4, 1) (0, 0) honeycombRow504 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (5, 0) (0, 0) honeycombRow505 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow191 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1)} [1, 9, 86, 876] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow670 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 212]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow647 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 316]) honeycomb_shift (1, -1) (0, 0) honeycombRow449 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39, 403]) honeycomb_shift (1, 1) (0, 0) honeycombRow477 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47, 473]) honeycomb_shift (2, 1) (0, 0) honeycombRow495 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 577]) honeycomb_shift (3, -1) (0, 0) honeycombRow504 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 664]) honeycomb_shift (3, 1) (0, 0) honeycombRow506 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 770]) honeycomb_shift (5, 0) (0, 0) honeycombRow507 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 876]) honeycomb_shift (5, 1) (0, 0) honeycombRow508 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow192 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)} [1, 9, 88, 922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 108]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow671 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 216]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow648 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 322]) honeycomb_shift (1, -1) (0, 0) honeycombRow450 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39, 411]) honeycomb_shift (1, 1) (0, 0) honeycombRow478 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 498]) honeycomb_shift (2, 1) (0, 0) honeycombRow496 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 602]) honeycomb_shift (3, -1) (0, 0) honeycombRow505 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 708]) honeycomb_shift (4, 1) (0, 0) honeycombRow507 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 814]) honeycomb_shift (5, -1) (0, 0) honeycombRow509 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 922]) honeycomb_shift (6, 0) (0, 0) honeycombRow510 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow193 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3)} [1, 9, 88, 922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 108]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow602 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 214]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow649 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 301]) honeycomb_shift (0, 2) (0, 0) honeycombRow375 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 390]) honeycomb_shift (0, 3) (0, 0) honeycombRow388 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 496]) honeycomb_shift (1, 0) (0, 0) honeycombRow451 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 604]) honeycomb_shift (1, 4) (0, 0) honeycombRow511 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 708]) honeycomb_shift (2, 1) (0, 0) honeycombRow512 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 814]) honeycomb_shift (3, 2) (0, 0) honeycombRow513 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 922]) honeycomb_shift (3, 3) (0, 0) honeycombRow514 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow194 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow617 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow650 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 257]) honeycomb_shift (0, 2) (0, 0) honeycombRow376 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 327]) honeycomb_shift (1, 0) (0, 0) honeycombRow452 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 414]) honeycomb_shift (2, 3) (0, 0) honeycombRow515 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 501]) honeycomb_shift (3, 0) (0, 0) honeycombRow516 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 571]) honeycomb_shift (3, 1) (0, 0) honeycombRow517 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (3, 2) (0, 0) honeycombRow518 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow195 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)} [1, 8, 71, 683] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 89]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow623 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 176]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow651 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 263]) honeycomb_shift (0, 2) (0, 0) honeycombRow377 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 335]) honeycomb_shift (1, 0) (0, 0) honeycombRow453 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 422]) honeycomb_shift (2, 2) (0, 0) honeycombRow516 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 511]) honeycomb_shift (3, -1) (0, 0) honeycombRow519 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 596]) honeycomb_shift (3, 1) (0, 0) honeycombRow520 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 683]) honeycomb_shift (4, 0) (0, 0) honeycombRow521 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow196 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (3, 1)} [1, 8, 69, 637] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow622 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow652 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 257]) honeycomb_shift (0, 2) (0, 0) honeycombRow378 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 327]) honeycomb_shift (1, 0) (0, 0) honeycombRow454 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 397]) honeycomb_shift (2, 2) (0, 0) honeycombRow517 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 482]) honeycomb_shift (3, 0) (0, 0) honeycombRow520 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 552]) honeycomb_shift (3, 2) (0, 0) honeycombRow522 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 637]) honeycomb_shift (4, 1) (0, 0) honeycombRow523 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow197 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (2, 3)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (2, 3)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow614 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 210]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow653 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 312]) honeycomb_shift (0, 2) (0, 0) honeycombRow379 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39, 399]) honeycomb_shift (1, 0) (0, 0) honeycombRow460 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49, 503]) honeycomb_shift (1, 3) (0, 0) honeycombRow512 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 590]) honeycomb_shift (2, 0) (0, 0) honeycombRow515 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67, 677]) honeycomb_shift (3, 1) (0, 0) honeycombRow524 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 764]) honeycomb_shift (3, 2) (0, 0) honeycombRow525 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (3, 3) (0, 0) honeycombRow526 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow198 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow619 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow654 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 257]) honeycomb_shift (0, 2) (0, 0) honeycombRow380 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 327]) honeycomb_shift (1, 0) (0, 0) honeycombRow461 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 397]) honeycomb_shift (2, 0) (0, 0) honeycombRow517 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 484]) honeycomb_shift (2, 3) (0, 0) honeycombRow524 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (3, 2) (0, 0) honeycombRow527 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (4, 1) (0, 0) honeycombRow528 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow199 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (3, 2)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2), (3, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow618 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow655 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 257]) honeycomb_shift (0, 2) (0, 0) honeycombRow381 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 327]) honeycomb_shift (1, 0) (0, 0) honeycombRow462 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 397]) honeycomb_shift (2, 0) (0, 0) honeycombRow518 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 484]) honeycomb_shift (2, 3) (0, 0) honeycombRow525 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (3, 1) (0, 0) honeycombRow527 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (4, 2) (0, 0) honeycombRow529 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow200 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1), (3, 2)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1), (3, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow624 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow656 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 257]) honeycomb_shift (0, 2) (0, 0) honeycombRow382 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 327]) honeycomb_shift (1, 0) (0, 0) honeycombRow463 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 397]) honeycomb_shift (2, 0) (0, 0) honeycombRow522 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 467]) honeycomb_shift (2, 2) (0, 0) honeycombRow527 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (4, 1) (0, 0) honeycombRow530 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (4, 2) (0, 0) honeycombRow531 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow201 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1), (4, 1)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1), (4, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow625 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 210]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow657 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 314]) honeycomb_shift (0, 2) (0, 0) honeycombRow383 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39, 401]) honeycomb_shift (1, 0) (0, 0) honeycombRow464 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 486]) honeycomb_shift (2, 0) (0, 0) honeycombRow523 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 573]) honeycomb_shift (2, 2) (0, 0) honeycombRow528 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 660]) honeycomb_shift (3, 2) (0, 0) honeycombRow530 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 764]) honeycomb_shift (4, 0) (0, 0) honeycombRow532 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (5, 1) (0, 0) honeycombRow533 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow202 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 2)} [1, 9, 88, 918] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 108]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow616 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 214]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow658 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 318]) honeycomb_shift (0, 2) (0, 0) honeycombRow384 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 424]) honeycomb_shift (1, 0) (0, 0) honeycombRow465 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50, 530]) honeycomb_shift (1, 3) (0, 0) honeycombRow513 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59, 617]) honeycomb_shift (2, 1) (0, 0) honeycombRow525 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 706]) honeycomb_shift (3, 1) (0, 0) honeycombRow534 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 812]) honeycomb_shift (3, 3) (0, 0) honeycombRow535 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 918]) honeycomb_shift (4, 2) (0, 0) honeycombRow536 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow203 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3)} [1, 9, 90, 970] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3), (3, 3)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 110]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow615 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 218]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow659 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 324]) honeycomb_shift (0, 2) (0, 0) honeycombRow385 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 432]) honeycomb_shift (1, 0) (0, 0) honeycombRow466 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50, 540]) honeycomb_shift (1, 3) (0, 0) honeycombRow514 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 60, 646]) honeycomb_shift (2, 1) (0, 0) honeycombRow526 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 70, 752]) honeycomb_shift (3, 2) (0, 0) honeycombRow535 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 80, 862]) honeycomb_shift (3, 4) (0, 0) honeycombRow537 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 90, 970]) honeycomb_shift (4, 3) (0, 0) honeycombRow538 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow204 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 1), (3, 2)} [1, 8, 71, 687] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 1), (3, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 89]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow620 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 176]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow660 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 263]) honeycomb_shift (0, 2) (0, 0) honeycombRow386 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 350]) honeycomb_shift (1, 0) (0, 0) honeycombRow467 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 420]) honeycomb_shift (2, 1) (0, 0) honeycombRow527 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 509]) honeycomb_shift (2, 3) (0, 0) honeycombRow534 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 598]) honeycomb_shift (4, 1) (0, 0) honeycombRow539 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 687]) honeycomb_shift (4, 2) (0, 0) honeycombRow540 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow205 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 2), (4, 2)} [1, 9, 88, 922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 2), (4, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 108]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow621 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 214]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow661 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 320]) honeycomb_shift (0, 2) (0, 0) honeycombRow387 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 426]) honeycomb_shift (1, 0) (0, 0) honeycombRow468 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49, 513]) honeycomb_shift (2, 1) (0, 0) honeycombRow529 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59, 619]) honeycomb_shift (2, 3) (0, 0) honeycombRow536 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 708]) honeycomb_shift (3, 1) (0, 0) honeycombRow540 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 814]) honeycomb_shift (4, 3) (0, 0) honeycombRow541 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 922]) honeycomb_shift (5, 2) (0, 0) honeycombRow542 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow206 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, -1), (3, 0)} [1, 8, 71, 687] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, -1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 89]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow643 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 178]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow662 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 248]) honeycomb_shift (1, 0) (0, 0) honeycombRow470 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 337]) honeycomb_shift (1, 2) (0, 0) honeycombRow519 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 424]) honeycomb_shift (2, -1) (0, 0) honeycombRow543 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 511]) honeycomb_shift (3, 1) (0, 0) honeycombRow545 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 600]) honeycomb_shift (4, -1) (0, 0) honeycombRow546 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 687]) honeycomb_shift (4, 0) (0, 0) honeycombRow547 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow207 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow641 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow663 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 244]) honeycomb_shift (1, 0) (0, 0) honeycombRow471 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 329]) honeycomb_shift (1, 2) (0, 0) honeycombRow520 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 416]) honeycomb_shift (3, -1) (0, 0) honeycombRow545 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 501]) honeycomb_shift (3, 2) (0, 0) honeycombRow548 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 571]) honeycomb_shift (4, 0) (0, 0) honeycombRow549 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (4, 1) (0, 0) honeycombRow550 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow208 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 0), (4, 0)} [1, 8, 69, 645] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 0), (4, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow644 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow664 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 244]) honeycomb_shift (1, 0) (0, 0) honeycombRow472 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 331]) honeycomb_shift (1, 2) (0, 0) honeycombRow521 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 418]) honeycomb_shift (3, -1) (0, 0) honeycombRow547 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 488]) honeycomb_shift (3, 1) (0, 0) honeycombRow549 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 558]) honeycomb_shift (4, 1) (0, 0) honeycombRow551 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 645]) honeycomb_shift (5, 0) (0, 0) honeycombRow552 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow209 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 1), (3, 2)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 1), (3, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow640 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow665 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 244]) honeycomb_shift (1, 0) (0, 0) honeycombRow473 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 314]) honeycomb_shift (1, 2) (0, 0) honeycombRow522 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 384]) honeycomb_shift (2, 2) (0, 0) honeycombRow544 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 469]) honeycomb_shift (3, 0) (0, 0) honeycombRow548 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (4, 1) (0, 0) honeycombRow553 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (4, 2) (0, 0) honeycombRow554 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow210 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 1), (4, 1)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 1), (4, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow642 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow666 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 244]) honeycomb_shift (1, 0) (0, 0) honeycombRow474 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 329]) honeycomb_shift (1, 2) (0, 0) honeycombRow523 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 399]) honeycomb_shift (3, 0) (0, 0) honeycombRow550 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 484]) honeycomb_shift (3, 2) (0, 0) honeycombRow553 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (4, 0) (0, 0) honeycombRow555 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (5, 1) (0, 0) honeycombRow556 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow211 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (3, 1), (3, 2)} [1, 8, 69, 645] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (2, 2), (3, 1), (3, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow639 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow667 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 244]) honeycomb_shift (1, 0) (0, 0) honeycombRow479 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 314]) honeycomb_shift (1, 2) (0, 0) honeycombRow527 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 384]) honeycomb_shift (2, 0) (0, 0) honeycombRow544 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 471]) honeycomb_shift (2, 3) (0, 0) honeycombRow557 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 558]) honeycomb_shift (4, 1) (0, 0) honeycombRow558 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 645]) honeycomb_shift (4, 2) (0, 0) honeycombRow559 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow212 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (4, 1)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (4, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow646 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 212]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow668 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 299]) honeycomb_shift (1, 0) (0, 0) honeycombRow480 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 386]) honeycomb_shift (1, 2) (0, 0) honeycombRow530 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47, 471]) honeycomb_shift (2, 0) (0, 0) honeycombRow553 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 558]) honeycomb_shift (2, 2) (0, 0) honeycombRow558 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 662]) honeycomb_shift (4, 0) (0, 0) honeycombRow561 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 766]) honeycomb_shift (4, 2) (0, 0) honeycombRow562 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (5, 1) (0, 0) honeycombRow563 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow213 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (4, 2)} [1, 9, 86, 874] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (4, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow645 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 212]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow669 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 299]) honeycomb_shift (1, 0) (0, 0) honeycombRow481 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 386]) honeycomb_shift (1, 2) (0, 0) honeycombRow531 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47, 473]) honeycomb_shift (2, 0) (0, 0) honeycombRow554 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 560]) honeycomb_shift (2, 2) (0, 0) honeycombRow559 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 664]) honeycomb_shift (4, 1) (0, 0) honeycombRow562 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 770]) honeycomb_shift (4, 3) (0, 0) honeycombRow564 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 874]) honeycomb_shift (5, 2) (0, 0) honeycombRow565 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow214 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 0), (4, 1)} [1, 9, 86, 876] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 0), (4, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow647 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 212]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow670 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 299]) honeycomb_shift (1, 0) (0, 0) honeycombRow482 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39, 403]) honeycomb_shift (1, 2) (0, 0) honeycombRow532 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 47, 473]) honeycomb_shift (2, 0) (0, 0) honeycombRow555 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 56, 560]) honeycomb_shift (3, 0) (0, 0) honeycombRow560 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 664]) honeycomb_shift (3, 2) (0, 0) honeycombRow561 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 770]) honeycomb_shift (5, 0) (0, 0) honeycombRow566 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 876]) honeycomb_shift (5, 1) (0, 0) honeycombRow567 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow215 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)} [1, 9, 88, 922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 108]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow648 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 216]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow671 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 305]) honeycomb_shift (1, 0) (0, 0) honeycombRow483 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39, 411]) honeycomb_shift (1, 2) (0, 0) honeycombRow533 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 498]) honeycomb_shift (2, 0) (0, 0) honeycombRow556 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 602]) honeycomb_shift (3, 2) (0, 0) honeycombRow563 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 708]) honeycomb_shift (4, 0) (0, 0) honeycombRow567 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 814]) honeycomb_shift (5, 2) (0, 0) honeycombRow568 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 922]) honeycomb_shift (6, 1) (0, 0) honeycombRow569 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow216 : Row honeycomb {(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} [1, 8, 71, 687] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 89]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow588 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 176]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow695 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 246]) honeycomb_shift (0, 1) (0, 0) honeycombRow368 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 335]) honeycomb_shift (0, 3) (0, 0) honeycombRow570 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 424]) honeycomb_shift (1, -1) (0, 0) honeycombRow571 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 511]) honeycomb_shift (2, 2) (0, 0) honeycombRow572 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 600]) honeycomb_shift (3, 0) (0, 0) honeycombRow573 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 687]) honeycomb_shift (3, 1) (0, 0) honeycombRow574 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow217 : Row honeycomb {(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1)} [1, 9, 88, 922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -3), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow708 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 214]) honeycomb_shift (0, -3) (0, -3) honeycombRow289 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 303]) honeycomb_shift (0, -2) (0, -2) honeycombRow571 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 390]) honeycomb_shift (0, -1) (0, -1) honeycombRow318 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 498]) honeycomb_shift (0, 1) (0, 0) honeycombRow389 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 604]) honeycomb_shift (2, -3) (0, 0) honeycombRow575 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 710]) honeycomb_shift (2, 0) (0, 0) honeycombRow576 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 816]) honeycomb_shift (3, -2) (0, 0) honeycombRow577 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 922]) honeycomb_shift (3, -1) (0, 0) honeycombRow578 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow218 : Row honeycomb {(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow709 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 191]) honeycomb_shift (0, -2) (0, -2) honeycombRow572 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 276]) honeycomb_shift (0, -1) (0, -1) honeycombRow319 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 380]) honeycomb_shift (0, 1) (0, 0) honeycombRow391 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 486]) honeycomb_shift (1, -3) (0, 0) honeycombRow576 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 590]) honeycomb_shift (2, 1) (0, 0) honeycombRow579 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 696]) honeycomb_shift (3, -2) (0, 0) honeycombRow580 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77, 783]) honeycomb_shift (3, -1) (0, 0) honeycombRow581 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (3, 0) (0, 0) honeycombRow582 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow219 : Row honeycomb {(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2)} [1, 9, 88, 918] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow711 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 195]) honeycomb_shift (0, -2) (0, -2) honeycombRow573 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 282]) honeycomb_shift (0, -1) (0, -1) honeycombRow321 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 390]) honeycomb_shift (0, 1) (0, 0) honeycombRow392 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 496]) honeycomb_shift (1, -3) (0, 0) honeycombRow577 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 602]) honeycomb_shift (2, 0) (0, 0) honeycombRow580 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 708]) honeycomb_shift (3, -3) (0, 0) honeycombRow583 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 812]) honeycomb_shift (3, -1) (0, 0) honeycombRow584 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 918]) honeycomb_shift (4, -2) (0, 0) honeycombRow585 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow220 : Row honeycomb {(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow710 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 19, 191]) honeycomb_shift (0, -2) (0, -2) honeycombRow574 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 28, 276]) honeycomb_shift (0, -1) (0, -1) honeycombRow320 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 382]) honeycomb_shift (0, 1) (0, 0) honeycombRow393 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 488]) honeycomb_shift (1, -3) (0, 0) honeycombRow578 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 575]) honeycomb_shift (2, 0) (0, 0) honeycombRow581 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67, 679]) honeycomb_shift (3, -2) (0, 0) honeycombRow584 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 766]) honeycomb_shift (3, 0) (0, 0) honeycombRow586 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (4, -1) (0, 0) honeycombRow587 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow221 : Row honeycomb {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} [1, 8, 71, 683] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow696 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (0, -1) (0, -1) honeycombRow314 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 246]) honeycomb_shift (0, 1) (0, 0) honeycombRow399 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 335]) honeycomb_shift (0, 2) (0, 0) honeycombRow571 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 422]) honeycomb_shift (2, -1) (0, 0) honeycombRow589 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 509]) honeycomb_shift (2, 2) (0, 0) honeycombRow590 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 596]) honeycomb_shift (3, 0) (0, 0) honeycombRow591 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 683]) honeycomb_shift (3, 1) (0, 0) honeycombRow592 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow222 : Row honeycomb {(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 85]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow700 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 170]) honeycomb_shift (0, -1) (0, -1) honeycombRow315 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 240]) honeycomb_shift (0, 1) (0, 0) honeycombRow410 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 327]) honeycomb_shift (1, 2) (0, 0) honeycombRow589 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 414]) honeycomb_shift (2, -2) (0, 0) honeycombRow593 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 484]) honeycomb_shift (3, -1) (0, 0) honeycombRow594 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (3, 0) (0, 0) honeycombRow595 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (3, 1) (0, 0) honeycombRow596 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow223 : Row honeycomb {(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)} [1, 8, 69, 637] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 85]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow702 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 170]) honeycomb_shift (0, -1) (0, -1) honeycombRow317 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 240]) honeycomb_shift (0, 1) (0, 0) honeycombRow417 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 327]) honeycomb_shift (1, 2) (0, 0) honeycombRow591 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 397]) honeycomb_shift (2, -1) (0, 0) honeycombRow595 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 467]) honeycomb_shift (3, -1) (0, 0) honeycombRow597 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 552]) honeycomb_shift (3, 1) (0, 0) honeycombRow598 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 637]) honeycomb_shift (4, 0) (0, 0) honeycombRow599 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow224 : Row honeycomb {(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1)} [1, 8, 71, 679] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow701 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174]) honeycomb_shift (0, -1) (0, -1) honeycombRow316 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 246]) honeycomb_shift (0, 1) (0, 0) honeycombRow418 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 333]) honeycomb_shift (1, 2) (0, 0) honeycombRow592 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 420]) honeycomb_shift (2, -1) (0, 0) honeycombRow596 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 505]) honeycomb_shift (3, 0) (0, 0) honeycombRow598 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 592]) honeycomb_shift (3, 2) (0, 0) honeycombRow600 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 679]) honeycomb_shift (4, 1) (0, 0) honeycombRow601 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow225 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow712 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 206]) honeycomb_shift (0, -1) (0, -1) honeycombRow322 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 293]) honeycomb_shift (0, 1) (0, 0) honeycombRow423 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 39, 397]) honeycomb_shift (1, -2) (0, 0) honeycombRow579 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 484]) honeycomb_shift (1, 1) (0, 0) honeycombRow593 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 590]) honeycomb_shift (3, -2) (0, 0) honeycombRow603 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67, 677]) honeycomb_shift (3, -1) (0, 0) honeycombRow604 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 764]) honeycomb_shift (3, 0) (0, 0) honeycombRow605 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (3, 1) (0, 0) honeycombRow606 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow226 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -2)} [1, 9, 88, 918] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow723 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 210]) honeycomb_shift (0, -1) (0, -1) honeycombRow333 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 316]) honeycomb_shift (0, 1) (0, 0) honeycombRow424 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 422]) honeycomb_shift (1, -2) (0, 0) honeycombRow580 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50, 528]) honeycomb_shift (2, 1) (0, 0) honeycombRow603 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 60, 636]) honeycomb_shift (3, -3) (0, 0) honeycombRow607 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69, 723]) honeycomb_shift (3, -1) (0, 0) honeycombRow608 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 812]) honeycomb_shift (3, 0) (0, 0) honeycombRow609 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 918]) honeycomb_shift (4, -2) (0, 0) honeycombRow610 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow227 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1)} [1, 8, 71, 679] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow722 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172]) honeycomb_shift (0, -1) (0, -1) honeycombRow332 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 259]) honeycomb_shift (0, 1) (0, 0) honeycombRow425 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 346]) honeycomb_shift (1, -2) (0, 0) honeycombRow581 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45, 433]) honeycomb_shift (2, 1) (0, 0) honeycombRow604 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 54, 520]) honeycomb_shift (3, -2) (0, 0) honeycombRow608 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 592]) honeycomb_shift (3, 0) (0, 0) honeycombRow611 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 679]) honeycomb_shift (4, -1) (0, 0) honeycombRow612 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow228 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, 0)} [1, 8, 71, 683] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow721 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172]) honeycomb_shift (0, -1) (0, -1) honeycombRow331 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 259]) honeycomb_shift (0, 1) (0, 0) honeycombRow426 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 346]) honeycomb_shift (1, -2) (0, 0) honeycombRow582 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45, 433]) honeycomb_shift (2, 1) (0, 0) honeycombRow605 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 54, 522]) honeycomb_shift (3, -2) (0, 0) honeycombRow609 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 594]) honeycomb_shift (3, -1) (0, 0) honeycombRow611 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 683]) honeycomb_shift (4, 0) (0, 0) honeycombRow613 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow229 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -3), (3, -2)} [1, 9, 90, 970] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -3), (3, -2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 108]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow734 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 214]) honeycomb_shift (0, -1) (0, -1) honeycombRow344 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 324]) honeycomb_shift (0, 1) (0, 0) honeycombRow427 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 430]) honeycomb_shift (1, -2) (0, 0) honeycombRow583 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50, 538]) honeycomb_shift (2, -3) (0, 0) honeycombRow602 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 60, 646]) honeycomb_shift (2, 0) (0, 0) honeycombRow607 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 70, 752]) honeycomb_shift (3, -1) (0, 0) honeycombRow614 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 80, 862]) honeycomb_shift (4, -3) (0, 0) honeycombRow615 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 90, 970]) honeycomb_shift (4, -2) (0, 0) honeycombRow616 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow230 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (3, -1)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow732 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 206]) honeycomb_shift (0, -1) (0, -1) honeycombRow342 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 312]) honeycomb_shift (0, 1) (0, 0) honeycombRow428 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 416]) honeycomb_shift (1, -2) (0, 0) honeycombRow584 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49, 503]) honeycomb_shift (2, 0) (0, 0) honeycombRow608 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 59, 609]) honeycomb_shift (3, -3) (0, 0) honeycombRow614 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 68, 696]) honeycomb_shift (3, 0) (0, 0) honeycombRow617 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 77, 783]) honeycomb_shift (4, -2) (0, 0) honeycombRow618 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (4, -1) (0, 0) honeycombRow619 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow231 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (4, -2)} [1, 9, 88, 922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (4, -2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 106]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow735 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 210]) honeycomb_shift (0, -1) (0, -1) honeycombRow345 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 318]) honeycomb_shift (0, 1) (0, 0) honeycombRow429 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 424]) honeycomb_shift (1, -2) (0, 0) honeycombRow585 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 50, 530]) honeycomb_shift (2, 0) (0, 0) honeycombRow610 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 60, 638]) honeycomb_shift (3, -3) (0, 0) honeycombRow616 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 69, 725]) honeycomb_shift (3, -1) (0, 0) honeycombRow618 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 78, 814]) honeycomb_shift (4, -1) (0, 0) honeycombRow620 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 88, 922]) honeycomb_shift (5, -2) (0, 0) honeycombRow621 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow232 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (3, 0)} [1, 8, 71, 683] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 87]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow731 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172]) honeycomb_shift (0, -1) (0, -1) honeycombRow341 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 261]) honeycomb_shift (0, 1) (0, 0) honeycombRow430 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 348]) honeycomb_shift (1, -2) (0, 0) honeycombRow586 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 420]) honeycomb_shift (2, 0) (0, 0) honeycombRow611 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 507]) honeycomb_shift (3, -2) (0, 0) honeycombRow617 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 594]) honeycomb_shift (4, -1) (0, 0) honeycombRow622 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 71, 683]) honeycomb_shift (4, 0) (0, 0) honeycombRow623 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow233 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (4, -1)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (4, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow733 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 206]) honeycomb_shift (0, -1) (0, -1) honeycombRow343 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 30, 312]) honeycomb_shift (0, 1) (0, 0) honeycombRow431 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 40, 416]) honeycomb_shift (1, -2) (0, 0) honeycombRow587 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 49, 503]) honeycomb_shift (2, 0) (0, 0) honeycombRow612 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 58, 590]) honeycomb_shift (3, -2) (0, 0) honeycombRow619 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 67, 677]) honeycomb_shift (3, 0) (0, 0) honeycombRow622 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 764]) honeycomb_shift (4, -2) (0, 0) honeycombRow624 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (5, -1) (0, 0) honeycombRow625 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow234 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, -1)} [1, 8, 69, 641] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 85]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow715 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 170]) honeycomb_shift (0, -1) (0, -1) honeycombRow325 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 240]) honeycomb_shift (0, 1) (0, 0) honeycombRow432 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 310]) honeycomb_shift (1, 1) (0, 0) honeycombRow594 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 397]) honeycomb_shift (2, -2) (0, 0) honeycombRow604 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 467]) honeycomb_shift (3, 0) (0, 0) honeycombRow626 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 554]) honeycomb_shift (3, 1) (0, 0) honeycombRow627 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 641]) honeycomb_shift (4, -1) (0, 0) honeycombRow628 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow235 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, 0)} [1, 8, 69, 637] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 85]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow714 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 170]) honeycomb_shift (0, -1) (0, -1) honeycombRow324 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 240]) honeycomb_shift (0, 1) (0, 0) honeycombRow433 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 310]) honeycomb_shift (1, 1) (0, 0) honeycombRow595 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 397]) honeycomb_shift (2, -2) (0, 0) honeycombRow605 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 467]) honeycomb_shift (3, -1) (0, 0) honeycombRow626 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 552]) honeycomb_shift (3, 1) (0, 0) honeycombRow629 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 69, 637]) honeycomb_shift (4, 0) (0, 0) honeycombRow630 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow236 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, 1)} [1, 9, 86, 870] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 10, 104]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow713 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 20, 208]) honeycomb_shift (0, -1) (0, -1) honeycombRow323 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 29, 295]) honeycomb_shift (0, 1) (0, 0) honeycombRow434 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 38, 382]) honeycomb_shift (1, 1) (0, 0) honeycombRow596 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 48, 488]) honeycomb_shift (2, -2) (0, 0) honeycombRow606 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 57, 575]) honeycomb_shift (3, -1) (0, 0) honeycombRow627 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 66, 660]) honeycomb_shift (3, 0) (0, 0) honeycombRow629 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 76, 766]) honeycomb_shift (3, 2) (0, 0) honeycombRow631 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [9, 86, 870]) honeycomb_shift (4, 1) (0, 0) honeycombRow632 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem honeycombRow237 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0)} [1, 7, 56, 496] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 70]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow724 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 140]) honeycomb_shift (0, -1) (0, -1) honeycombRow334 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 210]) honeycomb_shift (0, 1) (0, 0) honeycombRow435 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 282]) honeycomb_shift (2, -2) (0, 0) honeycombRow611 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 40, 352]) honeycomb_shift (2, 1) (0, 0) honeycombRow626 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 48, 424]) honeycomb_shift (4, -1) (0, 0) honeycombRow633 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 56, 496]) honeycomb_shift (4, 0) (0, 0) honeycombRow634 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

end RsaMoments.Checked
