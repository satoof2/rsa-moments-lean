module
public import RsaMoments.CheckedData.Square7B6

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem squareRow755 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (1, 3), (2, -1)} [1, 13, 180, 2652] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (1, 3), (2, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 15, 236]) square_shift (-1, 0) (-1, 0) squareRow3480 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 29, 442]) square_shift (0, -1) (0, -1) squareRow1819 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 42, 622]) square_shift (0, 1) (0, 0) squareRow1716 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 55, 804]) square_shift (0, 2) (0, 0) squareRow2286 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 69, 1012]) square_shift (0, 3) (0, 0) squareRow2363 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 83, 1220]) square_shift (1, -2) (0, 0) squareRow2521 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 98, 1456]) square_shift (1, 4) (0, 0) squareRow2698 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 112, 1664]) square_shift (2, -2) (0, 0) squareRow2704 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 125, 1844]) square_shift (2, 0) (0, 0) squareRow2705 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 138, 2026]) square_shift (2, 1) (0, 0) squareRow2706 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 151, 2208]) square_shift (2, 2) (0, 0) squareRow2707 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 165, 2416]) square_shift (2, 3) (0, 0) squareRow2708 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 180, 2652]) square_shift (3, -1) (0, 0) squareRow2709 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow756 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0)} [1, 12, 156, 2184] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 208]) square_shift (-1, 0) (-1, 0) squareRow3481 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 388]) square_shift (0, -1) (0, -1) squareRow1820 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 544]) square_shift (0, 1) (0, 0) squareRow1717 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 51, 702]) square_shift (0, 2) (0, 0) squareRow2287 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 884]) square_shift (0, 3) (0, 0) squareRow2364 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1092]) square_shift (1, -2) (0, 0) squareRow2522 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 92, 1300]) square_shift (1, 4) (0, 0) squareRow2699 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 105, 1480]) square_shift (2, -1) (0, 0) squareRow2705 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 117, 1636]) square_shift (2, 1) (0, 0) squareRow2710 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1794]) square_shift (2, 2) (0, 0) squareRow2711 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 142, 1976]) square_shift (2, 3) (0, 0) squareRow2712 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 156, 2184]) square_shift (3, 0) (0, 0) squareRow2713 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow757 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 1)} [1, 12, 156, 2184] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 208]) square_shift (-1, 0) (-1, 0) squareRow3482 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 388]) square_shift (0, -1) (0, -1) squareRow1821 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 544]) square_shift (0, 1) (0, 0) squareRow1718 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 51, 702]) square_shift (0, 2) (0, 0) squareRow2288 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 884]) square_shift (0, 3) (0, 0) squareRow2365 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1092]) square_shift (1, -2) (0, 0) squareRow2523 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 92, 1300]) square_shift (1, 4) (0, 0) squareRow2700 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 105, 1482]) square_shift (2, -1) (0, 0) squareRow2706 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 117, 1638]) square_shift (2, 0) (0, 0) squareRow2710 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1794]) square_shift (2, 2) (0, 0) squareRow2714 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 142, 1976]) square_shift (2, 3) (0, 0) squareRow2715 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 156, 2184]) square_shift (3, 1) (0, 0) squareRow2716 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow758 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 2)} [1, 12, 156, 2184] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 208]) square_shift (-1, 0) (-1, 0) squareRow3483 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 388]) square_shift (0, -1) (0, -1) squareRow1822 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 544]) square_shift (0, 1) (0, 0) squareRow1719 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 51, 702]) square_shift (0, 2) (0, 0) squareRow2289 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 884]) square_shift (0, 3) (0, 0) squareRow2366 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1092]) square_shift (1, -2) (0, 0) squareRow2524 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 92, 1300]) square_shift (1, 4) (0, 0) squareRow2701 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 105, 1482]) square_shift (2, -1) (0, 0) squareRow2707 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 117, 1640]) square_shift (2, 0) (0, 0) squareRow2711 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1796]) square_shift (2, 1) (0, 0) squareRow2714 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 142, 1976]) square_shift (2, 3) (0, 0) squareRow2717 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 156, 2184]) square_shift (3, 2) (0, 0) squareRow2718 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow759 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 3)} [1, 13, 180, 2652] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (1, 3), (2, 3)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 15, 236]) square_shift (-1, 0) (-1, 0) squareRow3484 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 29, 442]) square_shift (0, -1) (0, -1) squareRow1823 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 42, 622]) square_shift (0, 1) (0, 0) squareRow1720 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 55, 804]) square_shift (0, 2) (0, 0) squareRow2290 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 69, 1012]) square_shift (0, 3) (0, 0) squareRow2367 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 84, 1248]) square_shift (1, -2) (0, 0) squareRow2525 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 98, 1456]) square_shift (1, 4) (0, 0) squareRow2702 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 112, 1664]) square_shift (2, -1) (0, 0) squareRow2708 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 125, 1846]) square_shift (2, 0) (0, 0) squareRow2712 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 138, 2028]) square_shift (2, 1) (0, 0) squareRow2715 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 151, 2208]) square_shift (2, 2) (0, 0) squareRow2717 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 165, 2416]) square_shift (2, 4) (0, 0) squareRow2719 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 180, 2652]) square_shift (3, 3) (0, 0) squareRow2720 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow760 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, -2), (2, -1)} [1, 12, 156, 2182] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, -2), (2, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 208]) square_shift (-1, 0) (-1, 0) squareRow3485 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 388]) square_shift (0, -1) (0, -1) squareRow1824 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 544]) square_shift (0, 1) (0, 0) squareRow1721 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 726]) square_shift (0, 2) (0, 0) squareRow2291 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 65, 906]) square_shift (1, -2) (0, 0) squareRow2527 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 79, 1114]) square_shift (1, 3) (0, 0) squareRow2704 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 93, 1322]) square_shift (2, -3) (0, 0) squareRow2721 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 105, 1478]) square_shift (2, 0) (0, 0) squareRow2722 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 117, 1636]) square_shift (2, 1) (0, 0) squareRow2723 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 130, 1818]) square_shift (2, 2) (0, 0) squareRow2724 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 143, 2000]) square_shift (3, -2) (0, 0) squareRow2725 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 156, 2182]) square_shift (3, -1) (0, 0) squareRow2726 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow761 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 0)} [1, 11, 132, 1714] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180]) square_shift (-1, 0) (-1, 0) squareRow3486 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334]) square_shift (0, -1) (0, -1) squareRow1825 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 466]) square_shift (0, 1) (0, 0) squareRow1722 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 622]) square_shift (0, 2) (0, 0) squareRow2292 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 778]) square_shift (1, -2) (0, 0) squareRow2532 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 958]) square_shift (1, 3) (0, 0) squareRow2705 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1114]) square_shift (2, -2) (0, 0) squareRow2722 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1246]) square_shift (2, 1) (0, 0) squareRow2727 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1402]) square_shift (2, 2) (0, 0) squareRow2728 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1558]) square_shift (3, -1) (0, 0) squareRow2729 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714]) square_shift (3, 0) (0, 0) squareRow2730 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow762 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 1)} [1, 11, 134, 1776] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 182]) square_shift (-1, 0) (-1, 0) squareRow3487 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 338]) square_shift (0, -1) (0, -1) squareRow1826 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 472]) square_shift (0, 1) (0, 0) squareRow1723 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 630]) square_shift (0, 2) (0, 0) squareRow2293 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 788]) square_shift (1, -2) (0, 0) squareRow2533 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 970]) square_shift (1, 3) (0, 0) squareRow2706 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1128]) square_shift (2, -2) (0, 0) squareRow2723 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1260]) square_shift (2, 0) (0, 0) squareRow2727 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1416]) square_shift (2, 2) (0, 0) squareRow2731 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 121, 1596]) square_shift (3, -1) (0, 0) squareRow2732 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 134, 1776]) square_shift (3, 1) (0, 0) squareRow2733 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow763 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 2)} [1, 12, 156, 2182] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (2, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 208]) square_shift (-1, 0) (-1, 0) squareRow3488 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 388]) square_shift (0, -1) (0, -1) squareRow1827 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 544]) square_shift (0, 1) (0, 0) squareRow1724 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 726]) square_shift (0, 2) (0, 0) squareRow2294 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 65, 908]) square_shift (1, -2) (0, 0) squareRow2534 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1090]) square_shift (1, 3) (0, 0) squareRow2707 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 91, 1272]) square_shift (2, -2) (0, 0) squareRow2724 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 103, 1428]) square_shift (2, 0) (0, 0) squareRow2728 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1584]) square_shift (2, 1) (0, 0) squareRow2731 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 128, 1766]) square_shift (2, 3) (0, 0) squareRow2734 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 142, 1974]) square_shift (3, -1) (0, 0) squareRow2735 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 156, 2182]) square_shift (3, 2) (0, 0) squareRow2736 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow764 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (3, -1)} [1, 13, 180, 2650] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, -1), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 15, 236]) square_shift (-1, 0) (-1, 0) squareRow3489 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 29, 442]) square_shift (0, -1) (0, -1) squareRow1828 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 42, 622]) square_shift (0, 1) (0, 0) squareRow1725 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 56, 830]) square_shift (0, 2) (0, 0) squareRow2295 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 70, 1038]) square_shift (1, -2) (0, 0) squareRow2535 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 85, 1274]) square_shift (1, 3) (0, 0) squareRow2709 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 98, 1456]) square_shift (2, -2) (0, 0) squareRow2726 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 110, 1612]) square_shift (2, 0) (0, 0) squareRow2729 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 123, 1792]) square_shift (2, 1) (0, 0) squareRow2732 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 137, 2000]) square_shift (2, 2) (0, 0) squareRow2735 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 151, 2208]) square_shift (3, -2) (0, 0) squareRow2737 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 165, 2414]) square_shift (3, 0) (0, 0) squareRow2738 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 180, 2650]) square_shift (4, -1) (0, 0) squareRow2739 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow765 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} [1, 10, 112, 1378] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156]) square_shift (-1, 0) (-1, 0) squareRow3490 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 288]) square_shift (0, -1) (0, -1) squareRow1829 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 400]) square_shift (0, 1) (0, 0) squareRow1726 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 534]) square_shift (0, 2) (0, 0) squareRow2296 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 690]) square_shift (1, -2) (0, 0) squareRow2536 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 68, 846]) square_shift (1, 3) (0, 0) squareRow2710 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 79, 978]) square_shift (2, -1) (0, 0) squareRow2727 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 90, 1110]) square_shift (2, 2) (0, 0) squareRow2740 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 101, 1244]) square_shift (3, 0) (0, 0) squareRow2741 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1378]) square_shift (3, 1) (0, 0) squareRow2742 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow766 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)} [1, 11, 134, 1776] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 182]) square_shift (-1, 0) (-1, 0) squareRow3491 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 338]) square_shift (0, -1) (0, -1) squareRow1830 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 472]) square_shift (0, 1) (0, 0) squareRow1727 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 630]) square_shift (0, 2) (0, 0) squareRow2297 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 812]) square_shift (1, -2) (0, 0) squareRow2537 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 970]) square_shift (1, 3) (0, 0) squareRow2711 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1126]) square_shift (2, -1) (0, 0) squareRow2728 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1258]) square_shift (2, 1) (0, 0) squareRow2740 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1416]) square_shift (2, 3) (0, 0) squareRow2743 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 121, 1596]) square_shift (3, 0) (0, 0) squareRow2744 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 134, 1776]) square_shift (3, 2) (0, 0) squareRow2745 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow767 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0)} [1, 12, 156, 2182] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 208]) square_shift (-1, 0) (-1, 0) squareRow3492 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 388]) square_shift (0, -1) (0, -1) squareRow1831 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 544]) square_shift (0, 1) (0, 0) squareRow1728 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 726]) square_shift (0, 2) (0, 0) squareRow2298 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 66, 934]) square_shift (1, -2) (0, 0) squareRow2538 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 80, 1142]) square_shift (1, 3) (0, 0) squareRow2713 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 92, 1298]) square_shift (2, -1) (0, 0) squareRow2730 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 103, 1432]) square_shift (2, 1) (0, 0) squareRow2741 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 116, 1612]) square_shift (2, 2) (0, 0) squareRow2744 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1794]) square_shift (3, -1) (0, 0) squareRow2746 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 142, 1974]) square_shift (3, 1) (0, 0) squareRow2747 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 156, 2182]) square_shift (4, 0) (0, 0) squareRow2748 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow768 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)} [1, 11, 132, 1714] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180]) square_shift (-1, 0) (-1, 0) squareRow3493 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334]) square_shift (0, -1) (0, -1) squareRow1832 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 466]) square_shift (0, 1) (0, 0) squareRow1729 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 622]) square_shift (0, 2) (0, 0) squareRow2299 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 802]) square_shift (1, -2) (0, 0) squareRow2539 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 958]) square_shift (1, 3) (0, 0) squareRow2714 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1114]) square_shift (2, -1) (0, 0) squareRow2731 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1246]) square_shift (2, 0) (0, 0) squareRow2740 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1402]) square_shift (2, 3) (0, 0) squareRow2749 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1558]) square_shift (3, 1) (0, 0) squareRow2750 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714]) square_shift (3, 2) (0, 0) squareRow2751 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow769 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 1), (3, 1)} [1, 12, 156, 2182] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 1), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 208]) square_shift (-1, 0) (-1, 0) squareRow3494 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 388]) square_shift (0, -1) (0, -1) squareRow1833 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 544]) square_shift (0, 1) (0, 0) squareRow1730 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 726]) square_shift (0, 2) (0, 0) squareRow2300 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 66, 934]) square_shift (1, -2) (0, 0) squareRow2540 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 80, 1142]) square_shift (1, 3) (0, 0) squareRow2716 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 93, 1322]) square_shift (2, -1) (0, 0) squareRow2733 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 104, 1456]) square_shift (2, 0) (0, 0) squareRow2742 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 116, 1612]) square_shift (2, 2) (0, 0) squareRow2750 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1792]) square_shift (3, 0) (0, 0) squareRow2752 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 142, 1974]) square_shift (3, 2) (0, 0) squareRow2753 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 156, 2182]) square_shift (4, 1) (0, 0) squareRow2754 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow770 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 2), (2, 3)} [1, 12, 156, 2182] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 2), (2, 3)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 208]) square_shift (-1, 0) (-1, 0) squareRow3495 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 388]) square_shift (0, -1) (0, -1) squareRow1834 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 544]) square_shift (0, 1) (0, 0) squareRow1731 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 726]) square_shift (0, 2) (0, 0) squareRow2301 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 66, 934]) square_shift (1, -2) (0, 0) squareRow2541 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 79, 1114]) square_shift (1, 3) (0, 0) squareRow2717 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 92, 1296]) square_shift (2, -1) (0, 0) squareRow2734 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 104, 1454]) square_shift (2, 0) (0, 0) squareRow2743 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 116, 1610]) square_shift (2, 1) (0, 0) squareRow2749 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 130, 1818]) square_shift (2, 4) (0, 0) squareRow2755 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 143, 2000]) square_shift (3, 2) (0, 0) squareRow2756 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 156, 2182]) square_shift (3, 3) (0, 0) squareRow2757 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow771 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 2), (3, 2)} [1, 13, 180, 2650] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 2), (3, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 15, 236]) square_shift (-1, 0) (-1, 0) squareRow3496 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 29, 442]) square_shift (0, -1) (0, -1) squareRow1835 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 42, 622]) square_shift (0, 1) (0, 0) squareRow1732 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 56, 830]) square_shift (0, 2) (0, 0) squareRow2302 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 71, 1066]) square_shift (1, -2) (0, 0) squareRow2542 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 85, 1274]) square_shift (1, 3) (0, 0) squareRow2718 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 99, 1482]) square_shift (2, -1) (0, 0) squareRow2736 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 112, 1662]) square_shift (2, 0) (0, 0) squareRow2745 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 124, 1818]) square_shift (2, 1) (0, 0) squareRow2751 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 137, 2000]) square_shift (2, 3) (0, 0) squareRow2756 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 151, 2206]) square_shift (3, 1) (0, 0) squareRow2758 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 165, 2414]) square_shift (3, 3) (0, 0) squareRow2759 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 180, 2650]) square_shift (4, 2) (0, 0) squareRow2760 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow772 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, -3), (2, -2), (2, -1)} [1, 12, 156, 2182] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -3), (2, -2), (2, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 208]) square_shift (-1, 0) (-1, 0) squareRow3497 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 388]) square_shift (0, -1) (0, -1) squareRow1836 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 568]) square_shift (0, 1) (0, 0) squareRow1733 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 750]) square_shift (1, -3) (0, 0) squareRow2506 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 65, 906]) square_shift (1, -2) (0, 0) squareRow2544 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 79, 1114]) square_shift (1, 2) (0, 0) squareRow2721 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 93, 1322]) square_shift (2, -4) (0, 0) squareRow2762 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 105, 1478]) square_shift (2, 0) (0, 0) squareRow2763 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 118, 1660]) square_shift (2, 1) (0, 0) squareRow2764 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 131, 1842]) square_shift (3, -3) (0, 0) squareRow2765 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 143, 2000]) square_shift (3, -2) (0, 0) squareRow2766 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 156, 2182]) square_shift (3, -1) (0, 0) squareRow2767 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow773 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (2, 0)} [1, 10, 112, 1378] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (2, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156]) square_shift (-1, 0) (-1, 0) squareRow3498 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 288]) square_shift (0, -1) (0, -1) squareRow1837 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 420]) square_shift (0, 1) (0, 0) squareRow1734 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 552]) square_shift (1, -2) (0, 0) squareRow2549 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 57, 708]) square_shift (1, 2) (0, 0) squareRow2722 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 69, 864]) square_shift (2, -3) (0, 0) squareRow2763 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 80, 996]) square_shift (2, 1) (0, 0) squareRow2768 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 91, 1130]) square_shift (3, -2) (0, 0) squareRow2769 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 101, 1244]) square_shift (3, -1) (0, 0) squareRow2770 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1378]) square_shift (3, 0) (0, 0) squareRow2771 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow774 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (2, 1)} [1, 11, 134, 1774] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 182]) square_shift (-1, 0) (-1, 0) squareRow3499 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 338]) square_shift (0, -1) (0, -1) squareRow1838 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 494]) square_shift (0, 1) (0, 0) squareRow1735 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 650]) square_shift (1, -2) (0, 0) squareRow2550 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 808]) square_shift (1, 2) (0, 0) squareRow2723 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 74, 990]) square_shift (2, -3) (0, 0) squareRow2764 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1122]) square_shift (2, 0) (0, 0) squareRow2768 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 97, 1280]) square_shift (2, 2) (0, 0) squareRow2772 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 109, 1438]) square_shift (3, -2) (0, 0) squareRow2773 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 121, 1594]) square_shift (3, -1) (0, 0) squareRow2774 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 134, 1774]) square_shift (3, 1) (0, 0) squareRow2775 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow775 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (3, -2)} [1, 11, 134, 1778] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (3, -2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 182]) square_shift (-1, 0) (-1, 0) squareRow3500 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 338]) square_shift (0, -1) (0, -1) squareRow1839 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 494]) square_shift (0, 1) (0, 0) squareRow1736 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 650]) square_shift (1, -2) (0, 0) squareRow2551 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 62, 832]) square_shift (1, 2) (0, 0) squareRow2725 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 74, 990]) square_shift (2, -3) (0, 0) squareRow2766 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1124]) square_shift (2, 0) (0, 0) squareRow2769 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 97, 1282]) square_shift (2, 1) (0, 0) squareRow2773 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 109, 1440]) square_shift (3, -3) (0, 0) squareRow2776 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 121, 1596]) square_shift (3, -1) (0, 0) squareRow2777 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 134, 1778]) square_shift (4, -2) (0, 0) squareRow2778 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow776 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (3, -1)} [1, 11, 134, 1778] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 182]) square_shift (-1, 0) (-1, 0) squareRow3501 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 338]) square_shift (0, -1) (0, -1) squareRow1840 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 494]) square_shift (0, 1) (0, 0) squareRow1737 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 650]) square_shift (1, -2) (0, 0) squareRow2552 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 62, 832]) square_shift (1, 2) (0, 0) squareRow2726 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 75, 1014]) square_shift (2, -3) (0, 0) squareRow2767 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1128]) square_shift (2, 0) (0, 0) squareRow2770 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 97, 1284]) square_shift (2, 1) (0, 0) squareRow2774 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 109, 1440]) square_shift (3, -2) (0, 0) squareRow2777 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 121, 1596]) square_shift (3, 0) (0, 0) squareRow2779 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 134, 1778]) square_shift (4, -1) (0, 0) squareRow2780 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow777 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1)} [1, 10, 110, 1318] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154]) square_shift (-1, 0) (-1, 0) squareRow3502 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 284]) square_shift (0, -1) (0, -1) squareRow1841 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 414]) square_shift (0, 1) (0, 0) squareRow1738 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 546]) square_shift (1, -2) (0, 0) squareRow2562 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 678]) square_shift (1, 2) (0, 0) squareRow2727 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 810]) square_shift (2, -2) (0, 0) squareRow2768 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 942]) square_shift (2, 2) (0, 0) squareRow2781 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1074]) square_shift (3, -1) (0, 0) squareRow2782 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1186]) square_shift (3, 0) (0, 0) squareRow2783 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1318]) square_shift (3, 1) (0, 0) squareRow2784 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow778 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (3, -1)} [1, 10, 112, 1378] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156]) square_shift (-1, 0) (-1, 0) squareRow3503 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 288]) square_shift (0, -1) (0, -1) squareRow1842 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 420]) square_shift (0, 1) (0, 0) squareRow1739 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 554]) square_shift (1, -2) (0, 0) squareRow2563 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 57, 710]) square_shift (1, 2) (0, 0) squareRow2729 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 824]) square_shift (2, -2) (0, 0) squareRow2770 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 956]) square_shift (2, 1) (0, 0) squareRow2782 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1090]) square_shift (3, -2) (0, 0) squareRow2785 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1222]) square_shift (3, 0) (0, 0) squareRow2786 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1378]) square_shift (4, -1) (0, 0) squareRow2787 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow779 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (3, 0)} [1, 10, 112, 1378] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156]) square_shift (-1, 0) (-1, 0) squareRow3504 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 288]) square_shift (0, -1) (0, -1) squareRow1843 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 420]) square_shift (0, 1) (0, 0) squareRow1740 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 554]) square_shift (1, -2) (0, 0) squareRow2564 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 57, 710]) square_shift (1, 2) (0, 0) squareRow2730 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 68, 844]) square_shift (2, -2) (0, 0) squareRow2771 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 956]) square_shift (2, 1) (0, 0) squareRow2783 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1088]) square_shift (3, -1) (0, 0) squareRow2786 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1222]) square_shift (3, 1) (0, 0) squareRow2788 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1378]) square_shift (4, 0) (0, 0) squareRow2789 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow780 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 1), (2, 2)} [1, 11, 134, 1774] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 1), (2, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 182]) square_shift (-1, 0) (-1, 0) squareRow3505 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 338]) square_shift (0, -1) (0, -1) squareRow1844 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 494]) square_shift (0, 1) (0, 0) squareRow1741 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 652]) square_shift (1, -2) (0, 0) squareRow2565 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 808]) square_shift (1, 2) (0, 0) squareRow2731 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 966]) square_shift (2, -2) (0, 0) squareRow2772 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1098]) square_shift (2, 0) (0, 0) squareRow2781 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 97, 1280]) square_shift (2, 3) (0, 0) squareRow2790 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 110, 1460]) square_shift (3, -1) (0, 0) squareRow2791 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 122, 1616]) square_shift (3, 1) (0, 0) squareRow2792 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 134, 1774]) square_shift (3, 2) (0, 0) squareRow2793 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow781 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 1), (3, -1)} [1, 12, 154, 2110] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 1), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206]) square_shift (-1, 0) (-1, 0) squareRow3506 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 384]) square_shift (0, -1) (0, -1) squareRow1845 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 562]) square_shift (0, 1) (0, 0) squareRow1742 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 742]) square_shift (1, -2) (0, 0) squareRow2566 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 66, 922]) square_shift (1, 2) (0, 0) squareRow2732 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1078]) square_shift (2, -2) (0, 0) squareRow2774 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 89, 1210]) square_shift (2, 0) (0, 0) squareRow2782 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1390]) square_shift (2, 2) (0, 0) squareRow2791 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1570]) square_shift (3, -2) (0, 0) squareRow2794 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1724]) square_shift (3, 0) (0, 0) squareRow2795 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1904]) square_shift (3, 1) (0, 0) squareRow2796 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2110]) square_shift (4, -1) (0, 0) squareRow2797 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow782 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 1), (3, 1)} [1, 12, 154, 2110] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 1), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206]) square_shift (-1, 0) (-1, 0) squareRow3507 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 384]) square_shift (0, -1) (0, -1) squareRow1846 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 562]) square_shift (0, 1) (0, 0) squareRow1743 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 742]) square_shift (1, -2) (0, 0) squareRow2567 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 66, 922]) square_shift (1, 2) (0, 0) squareRow2733 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 79, 1102]) square_shift (2, -2) (0, 0) squareRow2775 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1234]) square_shift (2, 0) (0, 0) squareRow2784 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1390]) square_shift (2, 2) (0, 0) squareRow2792 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1570]) square_shift (3, -1) (0, 0) squareRow2796 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1724]) square_shift (3, 0) (0, 0) squareRow2798 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1904]) square_shift (3, 2) (0, 0) squareRow2799 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2110]) square_shift (4, 1) (0, 0) squareRow2800 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow783 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (3, -2), (3, -1)} [1, 12, 156, 2180] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (3, -2), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 208]) square_shift (-1, 0) (-1, 0) squareRow3508 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 388]) square_shift (0, -1) (0, -1) squareRow1847 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 568]) square_shift (0, 1) (0, 0) squareRow1744 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 750]) square_shift (1, -2) (0, 0) squareRow2568 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 67, 958]) square_shift (1, 2) (0, 0) squareRow2737 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 79, 1114]) square_shift (2, -2) (0, 0) squareRow2777 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1248]) square_shift (2, 0) (0, 0) squareRow2785 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 103, 1428]) square_shift (2, 1) (0, 0) squareRow2794 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 117, 1636]) square_shift (3, -3) (0, 0) squareRow2801 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 130, 1816]) square_shift (3, 0) (0, 0) squareRow2802 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 143, 1998]) square_shift (4, -2) (0, 0) squareRow2803 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 156, 2180]) square_shift (4, -1) (0, 0) squareRow2804 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow784 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (3, -1), (3, 0)} [1, 12, 154, 2110] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (3, -1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206]) square_shift (-1, 0) (-1, 0) squareRow3509 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 384]) square_shift (0, -1) (0, -1) squareRow1848 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 562]) square_shift (0, 1) (0, 0) squareRow1745 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 742]) square_shift (1, -2) (0, 0) squareRow2569 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 67, 948]) square_shift (1, 2) (0, 0) squareRow2738 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 79, 1104]) square_shift (2, -2) (0, 0) squareRow2779 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1236]) square_shift (2, 0) (0, 0) squareRow2786 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1390]) square_shift (2, 1) (0, 0) squareRow2795 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1570]) square_shift (3, -2) (0, 0) squareRow2802 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 128, 1750]) square_shift (3, 1) (0, 0) squareRow2805 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1930]) square_shift (4, -1) (0, 0) squareRow2806 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2110]) square_shift (4, 0) (0, 0) squareRow2807 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow785 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (3, -1), (4, -1)} [1, 13, 180, 2650] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (3, -1), (4, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 15, 236]) square_shift (-1, 0) (-1, 0) squareRow3510 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 29, 442]) square_shift (0, -1) (0, -1) squareRow1849 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 43, 648]) square_shift (0, 1) (0, 0) squareRow1746 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 57, 856]) square_shift (1, -2) (0, 0) squareRow2570 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 72, 1092]) square_shift (1, 2) (0, 0) squareRow2739 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 85, 1274]) square_shift (2, -2) (0, 0) squareRow2780 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 97, 1430]) square_shift (2, 0) (0, 0) squareRow2787 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 111, 1636]) square_shift (2, 1) (0, 0) squareRow2797 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 124, 1818]) square_shift (3, -2) (0, 0) squareRow2804 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 137, 1998]) square_shift (3, 0) (0, 0) squareRow2806 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 151, 2206]) square_shift (4, -2) (0, 0) squareRow2808 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 165, 2414]) square_shift (4, 0) (0, 0) squareRow2809 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 180, 2650]) square_shift (5, -1) (0, 0) squareRow2810 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow786 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)} [1, 10, 112, 1378] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156]) square_shift (-1, 0) (-1, 0) squareRow3511 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 288]) square_shift (0, -1) (0, -1) squareRow1850 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 420]) square_shift (0, 1) (0, 0) squareRow1747 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 46, 576]) square_shift (1, -2) (0, 0) squareRow2571 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 57, 708]) square_shift (1, 2) (0, 0) squareRow2740 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 68, 840]) square_shift (2, -1) (0, 0) squareRow2781 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 80, 996]) square_shift (2, 3) (0, 0) squareRow2811 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 91, 1130]) square_shift (3, 0) (0, 0) squareRow2812 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 101, 1244]) square_shift (3, 1) (0, 0) squareRow2813 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1378]) square_shift (3, 2) (0, 0) squareRow2814 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow787 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)} [1, 10, 112, 1378] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156]) square_shift (-1, 0) (-1, 0) squareRow3512 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 288]) square_shift (0, -1) (0, -1) squareRow1851 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 420]) square_shift (0, 1) (0, 0) squareRow1748 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 46, 576]) square_shift (1, -2) (0, 0) squareRow2572 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 57, 710]) square_shift (1, 2) (0, 0) squareRow2741 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 822]) square_shift (2, -1) (0, 0) squareRow2783 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 956]) square_shift (2, 2) (0, 0) squareRow2812 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1090]) square_shift (3, -1) (0, 0) squareRow2815 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1222]) square_shift (3, 1) (0, 0) squareRow2816 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1378]) square_shift (4, 0) (0, 0) squareRow2817 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow788 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1)} [1, 10, 112, 1378] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156]) square_shift (-1, 0) (-1, 0) squareRow3513 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 288]) square_shift (0, -1) (0, -1) squareRow1852 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 420]) square_shift (0, 1) (0, 0) squareRow1749 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 46, 576]) square_shift (1, -2) (0, 0) squareRow2573 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 57, 710]) square_shift (1, 2) (0, 0) squareRow2742 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 68, 842]) square_shift (2, -1) (0, 0) squareRow2784 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 956]) square_shift (2, 2) (0, 0) squareRow2813 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1088]) square_shift (3, 0) (0, 0) squareRow2816 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1222]) square_shift (3, 2) (0, 0) squareRow2818 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1378]) square_shift (4, 1) (0, 0) squareRow2819 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow789 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (3, -1), (3, 0)} [1, 11, 134, 1776] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (3, -1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 182]) square_shift (-1, 0) (-1, 0) squareRow3514 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 338]) square_shift (0, -1) (0, -1) squareRow1853 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 494]) square_shift (0, 1) (0, 0) squareRow1750 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 50, 674]) square_shift (1, -2) (0, 0) squareRow2574 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 63, 856]) square_shift (1, 2) (0, 0) squareRow2746 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 74, 988]) square_shift (2, -1) (0, 0) squareRow2786 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1122]) square_shift (2, 1) (0, 0) squareRow2815 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 98, 1302]) square_shift (3, -2) (0, 0) squareRow2820 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 110, 1460]) square_shift (3, 1) (0, 0) squareRow2821 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 122, 1618]) square_shift (4, -1) (0, 0) squareRow2822 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 134, 1776]) square_shift (4, 0) (0, 0) squareRow2823 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow790 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (3, 0), (3, 1)} [1, 11, 134, 1776] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (3, 0), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 182]) square_shift (-1, 0) (-1, 0) squareRow3515 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 338]) square_shift (0, -1) (0, -1) squareRow1854 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 494]) square_shift (0, 1) (0, 0) squareRow1751 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 50, 676]) square_shift (1, -2) (0, 0) squareRow2575 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 63, 856]) square_shift (1, 2) (0, 0) squareRow2747 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 74, 990]) square_shift (2, -1) (0, 0) squareRow2788 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1122]) square_shift (2, 1) (0, 0) squareRow2816 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 97, 1280]) square_shift (3, -1) (0, 0) squareRow2821 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 110, 1460]) square_shift (3, 2) (0, 0) squareRow2824 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 122, 1618]) square_shift (4, 0) (0, 0) squareRow2825 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 134, 1776]) square_shift (4, 1) (0, 0) squareRow2826 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow791 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (3, 0), (4, 0)} [1, 12, 156, 2184] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (3, 0), (4, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 208]) square_shift (-1, 0) (-1, 0) squareRow3516 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 388]) square_shift (0, -1) (0, -1) squareRow1855 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 568]) square_shift (0, 1) (0, 0) squareRow1752 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 54, 776]) square_shift (1, -2) (0, 0) squareRow2576 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 68, 984]) square_shift (1, 2) (0, 0) squareRow2748 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 80, 1140]) square_shift (2, -1) (0, 0) squareRow2789 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 92, 1296]) square_shift (2, 1) (0, 0) squareRow2817 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 104, 1454]) square_shift (3, -1) (0, 0) squareRow2823 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 116, 1612]) square_shift (3, 1) (0, 0) squareRow2825 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1794]) square_shift (4, -1) (0, 0) squareRow2827 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 142, 1976]) square_shift (4, 1) (0, 0) squareRow2828 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 156, 2184]) square_shift (5, 0) (0, 0) squareRow2829 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow792 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, 1), (2, 2), (2, 3)} [1, 12, 156, 2182] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 1), (2, 2), (2, 3)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 208]) square_shift (-1, 0) (-1, 0) squareRow3517 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 388]) square_shift (0, -1) (0, -1) squareRow1856 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 568]) square_shift (0, 1) (0, 0) squareRow1753 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 54, 776]) square_shift (1, -2) (0, 0) squareRow2577 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 66, 932]) square_shift (1, 2) (0, 0) squareRow2749 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 79, 1114]) square_shift (1, 3) (0, 0) squareRow2761 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 92, 1296]) square_shift (2, -1) (0, 0) squareRow2790 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 104, 1452]) square_shift (2, 0) (0, 0) squareRow2811 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 118, 1660]) square_shift (2, 4) (0, 0) squareRow2830 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 131, 1842]) square_shift (3, 1) (0, 0) squareRow2831 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 143, 2000]) square_shift (3, 2) (0, 0) squareRow2832 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 156, 2182]) square_shift (3, 3) (0, 0) squareRow2833 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow793 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, 1), (2, 2), (3, 1)} [1, 11, 134, 1778] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 1), (2, 2), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 182]) square_shift (-1, 0) (-1, 0) squareRow3518 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 338]) square_shift (0, -1) (0, -1) squareRow1857 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 494]) square_shift (0, 1) (0, 0) squareRow1754 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 50, 676]) square_shift (1, -2) (0, 0) squareRow2578 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 62, 832]) square_shift (1, 2) (0, 0) squareRow2750 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 74, 988]) square_shift (2, -1) (0, 0) squareRow2792 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1102]) square_shift (2, 0) (0, 0) squareRow2813 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 97, 1284]) square_shift (2, 3) (0, 0) squareRow2831 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 109, 1440]) square_shift (3, 0) (0, 0) squareRow2834 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 121, 1596]) square_shift (3, 2) (0, 0) squareRow2835 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 134, 1778]) square_shift (4, 1) (0, 0) squareRow2836 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow794 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, 1), (2, 2), (3, 2)} [1, 11, 134, 1778] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 1), (2, 2), (3, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 182]) square_shift (-1, 0) (-1, 0) squareRow3519 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 338]) square_shift (0, -1) (0, -1) squareRow1858 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 494]) square_shift (0, 1) (0, 0) squareRow1755 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 50, 676]) square_shift (1, -2) (0, 0) squareRow2579 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 62, 832]) square_shift (1, 2) (0, 0) squareRow2751 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 74, 990]) square_shift (2, -1) (0, 0) squareRow2793 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1124]) square_shift (2, 0) (0, 0) squareRow2814 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 97, 1282]) square_shift (2, 3) (0, 0) squareRow2832 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 109, 1438]) square_shift (3, 1) (0, 0) squareRow2835 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 121, 1596]) square_shift (3, 3) (0, 0) squareRow2837 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 134, 1778]) square_shift (4, 2) (0, 0) squareRow2838 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow795 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, 1), (3, 0), (3, 1)} [1, 12, 154, 2110] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 1), (3, 0), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206]) square_shift (-1, 0) (-1, 0) squareRow3520 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 384]) square_shift (0, -1) (0, -1) squareRow1859 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 562]) square_shift (0, 1) (0, 0) squareRow1756 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 54, 768]) square_shift (1, -2) (0, 0) squareRow2580 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 67, 948]) square_shift (1, 2) (0, 0) squareRow2752 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 79, 1102]) square_shift (2, -1) (0, 0) squareRow2798 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1234]) square_shift (2, 0) (0, 0) squareRow2816 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1390]) square_shift (2, 2) (0, 0) squareRow2834 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1570]) square_shift (3, -1) (0, 0) squareRow2839 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 128, 1750]) square_shift (3, 2) (0, 0) squareRow2840 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1930]) square_shift (4, 0) (0, 0) squareRow2841 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2110]) square_shift (4, 1) (0, 0) squareRow2842 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow796 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, 1), (3, 1), (3, 2)} [1, 12, 156, 2180] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 1), (3, 1), (3, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 208]) square_shift (-1, 0) (-1, 0) squareRow3521 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 388]) square_shift (0, -1) (0, -1) squareRow1860 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 568]) square_shift (0, 1) (0, 0) squareRow1757 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 54, 776]) square_shift (1, -2) (0, 0) squareRow2581 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 67, 958]) square_shift (1, 2) (0, 0) squareRow2753 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 80, 1138]) square_shift (2, -1) (0, 0) squareRow2799 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 91, 1272]) square_shift (2, 0) (0, 0) squareRow2818 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 103, 1428]) square_shift (2, 2) (0, 0) squareRow2835 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 116, 1608]) square_shift (3, 0) (0, 0) squareRow2840 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 130, 1816]) square_shift (3, 3) (0, 0) squareRow2843 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 143, 1998]) square_shift (4, 1) (0, 0) squareRow2844 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 156, 2180]) square_shift (4, 2) (0, 0) squareRow2845 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow797 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, 1), (3, 1), (4, 1)} [1, 13, 180, 2650] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 1), (3, 1), (4, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 15, 236]) square_shift (-1, 0) (-1, 0) squareRow3522 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 29, 442]) square_shift (0, -1) (0, -1) squareRow1861 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 43, 648]) square_shift (0, 1) (0, 0) squareRow1758 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 58, 884]) square_shift (1, -2) (0, 0) squareRow2582 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 72, 1092]) square_shift (1, 2) (0, 0) squareRow2754 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 86, 1298]) square_shift (2, -1) (0, 0) squareRow2800 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 98, 1454]) square_shift (2, 0) (0, 0) squareRow2819 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 111, 1636]) square_shift (2, 2) (0, 0) squareRow2836 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 124, 1816]) square_shift (3, 0) (0, 0) squareRow2842 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 137, 1998]) square_shift (3, 2) (0, 0) squareRow2844 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 151, 2206]) square_shift (4, 0) (0, 0) squareRow2846 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 165, 2414]) square_shift (4, 2) (0, 0) squareRow2847 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 180, 2650]) square_shift (5, 1) (0, 0) squareRow2848 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow798 : Row square {(0, 0), (1, -1), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)} [1, 12, 154, 2110] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206]) square_shift (-1, 0) (-1, 0) squareRow3523 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 384]) square_shift (0, -1) (0, -1) squareRow1862 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 538]) square_shift (0, 1) (0, 0) squareRow1759 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 718]) square_shift (0, 2) (0, 0) squareRow2303 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 66, 924]) square_shift (1, -2) (0, 0) squareRow2583 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1056]) square_shift (1, 1) (0, 0) squareRow2740 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1236]) square_shift (1, 3) (0, 0) squareRow2849 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 103, 1414]) square_shift (2, -1) (0, 0) squareRow2850 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 116, 1594]) square_shift (2, 3) (0, 0) squareRow2851 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1774]) square_shift (3, 0) (0, 0) squareRow2852 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1930]) square_shift (3, 1) (0, 0) squareRow2853 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2110]) square_shift (3, 2) (0, 0) squareRow2854 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow799 : Row square {(0, 0), (1, -1), (1, 0), (2, -4), (2, -3), (2, -2), (2, -1)} [1, 13, 180, 2650] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -4), (2, -3), (2, -2), (2, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 15, 236]) square_shift (-1, 0) (-1, 0) squareRow3524 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 29, 442]) square_shift (0, -1) (0, -1) squareRow1863 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 43, 650]) square_shift (0, 1) (0, 0) squareRow1760 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 57, 858]) square_shift (1, -4) (0, 0) squareRow2434 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 70, 1040]) square_shift (1, -3) (0, 0) squareRow2507 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 83, 1220]) square_shift (1, -2) (0, 0) squareRow2585 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 97, 1428]) square_shift (1, 1) (0, 0) squareRow2762 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 112, 1664]) square_shift (2, -5) (0, 0) squareRow2856 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 126, 1870]) square_shift (2, 0) (0, 0) squareRow2857 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 140, 2078]) square_shift (3, -4) (0, 0) squareRow2858 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 153, 2260]) square_shift (3, -3) (0, 0) squareRow2859 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 166, 2442]) square_shift (3, -2) (0, 0) squareRow2860 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 180, 2650]) square_shift (3, -1) (0, 0) squareRow2861 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow800 : Row square {(0, 0), (1, -1), (1, 0), (2, -3), (2, -2), (2, -1), (2, 0)} [1, 12, 154, 2112] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -3), (2, -2), (2, -1), (2, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206]) square_shift (-1, 0) (-1, 0) squareRow3525 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 384]) square_shift (0, -1) (0, -1) squareRow1864 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 564]) square_shift (0, 1) (0, 0) squareRow1761 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 744]) square_shift (1, -3) (0, 0) squareRow2508 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 65, 898]) square_shift (1, -2) (0, 0) squareRow2590 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1054]) square_shift (1, 1) (0, 0) squareRow2763 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 91, 1260]) square_shift (2, -4) (0, 0) squareRow2857 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 104, 1440]) square_shift (2, 1) (0, 0) squareRow2862 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 117, 1620]) square_shift (3, -3) (0, 0) squareRow2863 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1776]) square_shift (3, -2) (0, 0) squareRow2864 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1932]) square_shift (3, -1) (0, 0) squareRow2865 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112]) square_shift (3, 0) (0, 0) squareRow2866 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow801 : Row square {(0, 0), (1, -1), (1, 0), (2, -3), (2, -2), (2, -1), (3, -3)} [1, 12, 156, 2180] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -3), (2, -2), (2, -1), (3, -3)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 208]) square_shift (-1, 0) (-1, 0) squareRow3526 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 388]) square_shift (0, -1) (0, -1) squareRow1865 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 570]) square_shift (0, 1) (0, 0) squareRow1762 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 752]) square_shift (1, -3) (0, 0) squareRow2509 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 65, 908]) square_shift (1, -2) (0, 0) squareRow2591 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1090]) square_shift (1, 1) (0, 0) squareRow2765 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 91, 1272]) square_shift (2, -4) (0, 0) squareRow2859 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 104, 1452]) square_shift (2, 0) (0, 0) squareRow2863 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 117, 1634]) square_shift (3, -4) (0, 0) squareRow2867 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1790]) square_shift (3, -2) (0, 0) squareRow2868 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 142, 1972]) square_shift (3, -1) (0, 0) squareRow2869 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 156, 2180]) square_shift (4, -3) (0, 0) squareRow2870 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow802 : Row square {(0, 0), (1, -1), (1, 0), (2, -3), (2, -2), (2, -1), (3, -2)} [1, 11, 134, 1778] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -3), (2, -2), (2, -1), (3, -2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 182]) square_shift (-1, 0) (-1, 0) squareRow3527 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 338]) square_shift (0, -1) (0, -1) squareRow1866 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 496]) square_shift (0, 1) (0, 0) squareRow1763 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 654]) square_shift (1, -3) (0, 0) squareRow2510 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 788]) square_shift (1, -2) (0, 0) squareRow2592 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 946]) square_shift (1, 1) (0, 0) squareRow2766 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1128]) square_shift (2, -4) (0, 0) squareRow2860 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 97, 1284]) square_shift (2, 0) (0, 0) squareRow2864 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 109, 1440]) square_shift (3, -3) (0, 0) squareRow2868 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 121, 1596]) square_shift (3, -1) (0, 0) squareRow2871 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 134, 1778]) square_shift (4, -2) (0, 0) squareRow2872 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow803 : Row square {(0, 0), (1, -1), (1, 0), (2, -3), (2, -2), (2, -1), (3, -1)} [1, 12, 156, 2182] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -3), (2, -2), (2, -1), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 208]) square_shift (-1, 0) (-1, 0) squareRow3528 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 388]) square_shift (0, -1) (0, -1) squareRow1867 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 570]) square_shift (0, 1) (0, 0) squareRow1764 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 752]) square_shift (1, -3) (0, 0) squareRow2511 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 65, 908]) square_shift (1, -2) (0, 0) squareRow2593 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1090]) square_shift (1, 1) (0, 0) squareRow2767 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 92, 1298]) square_shift (2, -4) (0, 0) squareRow2861 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 104, 1454]) square_shift (2, 0) (0, 0) squareRow2865 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 117, 1636]) square_shift (3, -3) (0, 0) squareRow2869 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1792]) square_shift (3, -2) (0, 0) squareRow2871 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 142, 1974]) square_shift (3, 0) (0, 0) squareRow2873 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 156, 2182]) square_shift (4, -1) (0, 0) squareRow2874 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow804 : Row square {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1)} [1, 11, 132, 1716] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180]) square_shift (-1, 0) (-1, 0) squareRow3529 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334]) square_shift (0, -1) (0, -1) squareRow1868 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490]) square_shift (0, 1) (0, 0) squareRow1765 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 644]) square_shift (1, -2) (0, 0) squareRow2603 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 776]) square_shift (1, 1) (0, 0) squareRow2768 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 956]) square_shift (2, -3) (0, 0) squareRow2862 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 86, 1136]) square_shift (2, 2) (0, 0) squareRow2876 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 98, 1292]) square_shift (3, -2) (0, 0) squareRow2877 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 109, 1426]) square_shift (3, -1) (0, 0) squareRow2878 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1560]) square_shift (3, 0) (0, 0) squareRow2879 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716]) square_shift (3, 1) (0, 0) squareRow2880 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow805 : Row square {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -2)} [1, 11, 132, 1714] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180]) square_shift (-1, 0) (-1, 0) squareRow3530 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334]) square_shift (0, -1) (0, -1) squareRow1869 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490]) square_shift (0, 1) (0, 0) squareRow1766 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 644]) square_shift (1, -2) (0, 0) squareRow2604 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 778]) square_shift (1, 1) (0, 0) squareRow2769 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 934]) square_shift (2, -3) (0, 0) squareRow2864 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1090]) square_shift (2, 1) (0, 0) squareRow2877 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1246]) square_shift (3, -3) (0, 0) squareRow2881 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1378]) square_shift (3, -1) (0, 0) squareRow2882 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534]) square_shift (3, 0) (0, 0) squareRow2883 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714]) square_shift (4, -2) (0, 0) squareRow2884 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow806 : Row square {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1)} [1, 10, 112, 1378] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156]) square_shift (-1, 0) (-1, 0) squareRow3531 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 288]) square_shift (0, -1) (0, -1) squareRow1870 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 422]) square_shift (0, 1) (0, 0) squareRow1767 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 554]) square_shift (1, -2) (0, 0) squareRow2605 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 668]) square_shift (1, 1) (0, 0) squareRow2770 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 824]) square_shift (2, -3) (0, 0) squareRow2865 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 958]) square_shift (2, 1) (0, 0) squareRow2878 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1090]) square_shift (3, -2) (0, 0) squareRow2882 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1222]) square_shift (3, 0) (0, 0) squareRow2885 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1378]) square_shift (4, -1) (0, 0) squareRow2886 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow807 : Row square {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, 0)} [1, 11, 132, 1716] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180]) square_shift (-1, 0) (-1, 0) squareRow3532 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334]) square_shift (0, -1) (0, -1) squareRow1871 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490]) square_shift (0, 1) (0, 0) squareRow1768 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 644]) square_shift (1, -2) (0, 0) squareRow2606 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 778]) square_shift (1, 1) (0, 0) squareRow2771 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 958]) square_shift (2, -3) (0, 0) squareRow2866 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1092]) square_shift (2, 1) (0, 0) squareRow2879 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1248]) square_shift (3, -2) (0, 0) squareRow2883 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380]) square_shift (3, -1) (0, 0) squareRow2885 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536]) square_shift (3, 1) (0, 0) squareRow2887 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716]) square_shift (4, 0) (0, 0) squareRow2888 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow808 : Row square {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -3), (3, -2)} [1, 11, 134, 1776] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -3), (3, -2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 182]) square_shift (-1, 0) (-1, 0) squareRow3533 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 338]) square_shift (0, -1) (0, -1) squareRow1872 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 496]) square_shift (0, 1) (0, 0) squareRow1769 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 652]) square_shift (1, -2) (0, 0) squareRow2607 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 810]) square_shift (1, 1) (0, 0) squareRow2776 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 966]) square_shift (2, -3) (0, 0) squareRow2868 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1122]) square_shift (2, 0) (0, 0) squareRow2881 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 98, 1304]) square_shift (3, -4) (0, 0) squareRow2889 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 110, 1460]) square_shift (3, -1) (0, 0) squareRow2890 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 122, 1618]) square_shift (4, -3) (0, 0) squareRow2891 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 134, 1776]) square_shift (4, -2) (0, 0) squareRow2892 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow809 : Row square {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (3, -1)} [1, 11, 132, 1712] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180]) square_shift (-1, 0) (-1, 0) squareRow3534 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334]) square_shift (0, -1) (0, -1) squareRow1873 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490]) square_shift (0, 1) (0, 0) squareRow1770 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 644]) square_shift (1, -2) (0, 0) squareRow2608 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 800]) square_shift (1, 1) (0, 0) squareRow2777 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 956]) square_shift (2, -3) (0, 0) squareRow2871 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1088]) square_shift (2, 0) (0, 0) squareRow2882 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1244]) square_shift (3, -3) (0, 0) squareRow2890 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1400]) square_shift (3, 0) (0, 0) squareRow2893 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1556]) square_shift (4, -2) (0, 0) squareRow2894 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1712]) square_shift (4, -1) (0, 0) squareRow2895 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow810 : Row square {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (4, -2)} [1, 12, 156, 2180] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2), (4, -2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 208]) square_shift (-1, 0) (-1, 0) squareRow3535 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 388]) square_shift (0, -1) (0, -1) squareRow1874 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 570]) square_shift (0, 1) (0, 0) squareRow1771 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 750]) square_shift (1, -2) (0, 0) squareRow2609 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 66, 932]) square_shift (1, 1) (0, 0) squareRow2778 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 79, 1114]) square_shift (2, -3) (0, 0) squareRow2872 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 92, 1294]) square_shift (2, 0) (0, 0) squareRow2884 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 104, 1452]) square_shift (3, -3) (0, 0) squareRow2892 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 116, 1608]) square_shift (3, -1) (0, 0) squareRow2894 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1790]) square_shift (4, -3) (0, 0) squareRow2896 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 142, 1972]) square_shift (4, -1) (0, 0) squareRow2897 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 156, 2180]) square_shift (5, -2) (0, 0) squareRow2898 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow811 : Row square {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (3, 0)} [1, 11, 134, 1774] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 182]) square_shift (-1, 0) (-1, 0) squareRow3536 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 338]) square_shift (0, -1) (0, -1) squareRow1875 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 496]) square_shift (0, 1) (0, 0) squareRow1772 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 652]) square_shift (1, -2) (0, 0) squareRow2610 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 808]) square_shift (1, 1) (0, 0) squareRow2779 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 74, 990]) square_shift (2, -3) (0, 0) squareRow2873 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1122]) square_shift (2, 0) (0, 0) squareRow2885 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 97, 1278]) square_shift (3, -2) (0, 0) squareRow2893 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 110, 1458]) square_shift (3, 1) (0, 0) squareRow2899 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 122, 1616]) square_shift (4, -1) (0, 0) squareRow2900 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 134, 1774]) square_shift (4, 0) (0, 0) squareRow2901 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow812 : Row square {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (4, -1)} [1, 12, 156, 2182] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1), (4, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 208]) square_shift (-1, 0) (-1, 0) squareRow3537 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 388]) square_shift (0, -1) (0, -1) squareRow1876 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 570]) square_shift (0, 1) (0, 0) squareRow1773 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 750]) square_shift (1, -2) (0, 0) squareRow2611 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 66, 932]) square_shift (1, 1) (0, 0) squareRow2780 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 80, 1140]) square_shift (2, -3) (0, 0) squareRow2874 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 92, 1296]) square_shift (2, 0) (0, 0) squareRow2886 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 104, 1452]) square_shift (3, -2) (0, 0) squareRow2895 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 116, 1610]) square_shift (3, 0) (0, 0) squareRow2900 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1792]) square_shift (4, -2) (0, 0) squareRow2902 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 142, 1974]) square_shift (4, 0) (0, 0) squareRow2903 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 156, 2182]) square_shift (5, -1) (0, 0) squareRow2904 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow813 : Row square {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (2, 2)} [1, 12, 154, 2110] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (2, 2)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206]) square_shift (-1, 0) (-1, 0) squareRow3538 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 384]) square_shift (0, -1) (0, -1) squareRow1877 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 562]) square_shift (0, 1) (0, 0) squareRow1774 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 742]) square_shift (1, -2) (0, 0) squareRow2633 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 874]) square_shift (1, 1) (0, 0) squareRow2781 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1052]) square_shift (1, 2) (0, 0) squareRow2850 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1232]) square_shift (2, -2) (0, 0) squareRow2876 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 104, 1438]) square_shift (2, 3) (0, 0) squareRow2906 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 117, 1618]) square_shift (3, -1) (0, 0) squareRow2907 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1774]) square_shift (3, 0) (0, 0) squareRow2908 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1930]) square_shift (3, 1) (0, 0) squareRow2909 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2110]) square_shift (3, 2) (0, 0) squareRow2910 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow814 : Row square {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, -1)} [1, 11, 132, 1716] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180]) square_shift (-1, 0) (-1, 0) squareRow3539 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334]) square_shift (0, -1) (0, -1) squareRow1878 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490]) square_shift (0, 1) (0, 0) squareRow1775 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 646]) square_shift (1, -2) (0, 0) squareRow2634 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 778]) square_shift (1, 1) (0, 0) squareRow2782 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 912]) square_shift (2, -2) (0, 0) squareRow2878 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1092]) square_shift (2, 2) (0, 0) squareRow2907 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1248]) square_shift (3, -2) (0, 0) squareRow2911 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380]) square_shift (3, 0) (0, 0) squareRow2912 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536]) square_shift (3, 1) (0, 0) squareRow2913 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716]) square_shift (4, -1) (0, 0) squareRow2914 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow815 : Row square {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, 0)} [1, 10, 112, 1378] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156]) square_shift (-1, 0) (-1, 0) squareRow3540 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 288]) square_shift (0, -1) (0, -1) squareRow1879 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 422]) square_shift (0, 1) (0, 0) squareRow1776 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 556]) square_shift (1, -2) (0, 0) squareRow2635 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 668]) square_shift (1, 1) (0, 0) squareRow2783 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 802]) square_shift (2, -2) (0, 0) squareRow2879 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 958]) square_shift (2, 2) (0, 0) squareRow2908 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1090]) square_shift (3, -1) (0, 0) squareRow2912 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1222]) square_shift (3, 1) (0, 0) squareRow2915 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1378]) square_shift (4, 0) (0, 0) squareRow2916 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow816 : Row square {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, 1)} [1, 11, 132, 1714] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1), (3, 1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180]) square_shift (-1, 0) (-1, 0) squareRow3541 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334]) square_shift (0, -1) (0, -1) squareRow1880 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490]) square_shift (0, 1) (0, 0) squareRow1777 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 646]) square_shift (1, -2) (0, 0) squareRow2636 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 778]) square_shift (1, 1) (0, 0) squareRow2784 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 934]) square_shift (2, -2) (0, 0) squareRow2880 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1090]) square_shift (2, 2) (0, 0) squareRow2909 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1246]) square_shift (3, -1) (0, 0) squareRow2913 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1378]) square_shift (3, 0) (0, 0) squareRow2915 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534]) square_shift (3, 2) (0, 0) squareRow2917 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714]) square_shift (4, 1) (0, 0) squareRow2918 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow817 : Row square {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -2), (3, -1)} [1, 11, 132, 1714] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -2), (3, -1)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180]) square_shift (-1, 0) (-1, 0) squareRow3542 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334]) square_shift (0, -1) (0, -1) squareRow1881 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490]) square_shift (0, 1) (0, 0) squareRow1778 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 646]) square_shift (1, -2) (0, 0) squareRow2637 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 780]) square_shift (1, 1) (0, 0) squareRow2785 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 912]) square_shift (2, -2) (0, 0) squareRow2882 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1068]) square_shift (2, 1) (0, 0) squareRow2911 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1248]) square_shift (3, -3) (0, 0) squareRow2919 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1402]) square_shift (3, 0) (0, 0) squareRow2920 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1558]) square_shift (4, -2) (0, 0) squareRow2921 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714]) square_shift (4, -1) (0, 0) squareRow2922 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow818 : Row square {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0)} [1, 11, 130, 1650] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0)} : Shape)) 3
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178]) square_shift (-1, 0) (-1, 0) squareRow3543 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 330]) square_shift (0, -1) (0, -1) squareRow1882 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 484]) square_shift (0, 1) (0, 0) squareRow1779 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 638]) square_shift (1, -2) (0, 0) squareRow2638 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 770]) square_shift (1, 1) (0, 0) squareRow2786 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 902]) square_shift (2, -2) (0, 0) squareRow2885 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 82, 1034]) square_shift (2, 1) (0, 0) squareRow2912 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 94, 1188]) square_shift (3, -2) (0, 0) squareRow2920 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 106, 1342]) square_shift (3, 1) (0, 0) squareRow2923 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 118, 1496]) square_shift (4, -1) (0, 0) squareRow2924 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1650]) square_shift (4, 0) (0, 0) squareRow2925 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

end RsaMoments.Checked
