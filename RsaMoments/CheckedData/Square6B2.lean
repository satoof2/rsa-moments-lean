module
public import RsaMoments.CheckedData.Square6B1

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem squareRow219 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 2)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (1, 2), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow979 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334, 4760]) square_shift (0, -1) (0, -1) squareRow520 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 466, 6474]) square_shift (0, 1) (0, 0) squareRow490 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 622, 8654]) square_shift (0, 2) (0, 0) squareRow653 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 802, 11306]) square_shift (1, -2) (0, 0) squareRow709 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 958, 13490]) square_shift (1, 3) (0, 0) squareRow758 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1114, 15672]) square_shift (2, -1) (0, 0) squareRow763 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1248, 17448]) square_shift (2, 0) (0, 0) squareRow766 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19162]) square_shift (2, 1) (0, 0) squareRow768 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536, 21344]) square_shift (2, 3) (0, 0) squareRow770 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (3, 2) (0, 0) squareRow771 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow220 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1)} [1, 10, 112, 1378, 18394] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -2), (2, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2182]) square_shift (-1, 0) (-1, 0) squareRow980 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 288, 3896]) square_shift (0, -1) (0, -1) squareRow521 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 420, 5608]) square_shift (0, 1) (0, 0) squareRow491 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 552, 7322]) square_shift (1, -2) (0, 0) squareRow711 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 57, 708, 9504]) square_shift (1, 2) (0, 0) squareRow760 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 69, 864, 11686]) square_shift (2, -3) (0, 0) squareRow772 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 79, 976, 13064]) square_shift (2, 0) (0, 0) squareRow773 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 90, 1110, 14838]) square_shift (2, 1) (0, 0) squareRow774 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 101, 1244, 16616]) square_shift (3, -2) (0, 0) squareRow775 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1378, 18394]) square_shift (3, -1) (0, 0) squareRow776 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow221 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0)} [1, 9, 92, 1042, 12892] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1714]) square_shift (-1, 0) (-1, 0) squareRow981 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 242, 3032]) square_shift (0, -1) (0, -1) squareRow522 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 31, 352, 4348]) square_shift (0, 1) (0, 0) squareRow492 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 41, 464, 5726]) square_shift (1, -2) (0, 0) squareRow715 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 52, 596, 7440]) square_shift (1, 2) (0, 0) squareRow761 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 62, 708, 8818]) square_shift (2, -2) (0, 0) squareRow773 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 72, 818, 10136]) square_shift (2, 1) (0, 0) squareRow777 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 82, 930, 11514]) square_shift (3, -1) (0, 0) squareRow778 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 92, 1042, 12892]) square_shift (3, 0) (0, 0) squareRow779 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow222 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 1)} [1, 10, 112, 1374, 18236] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2178]) square_shift (-1, 0) (-1, 0) squareRow982 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 288, 3888]) square_shift (0, -1) (0, -1) squareRow523 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 420, 5598]) square_shift (0, 1) (0, 0) squareRow493 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 554, 7374]) square_shift (1, -2) (0, 0) squareRow716 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 688, 9150]) square_shift (1, 2) (0, 0) squareRow762 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 822, 10924]) square_shift (2, -2) (0, 0) squareRow774 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 932, 12242]) square_shift (2, 0) (0, 0) squareRow777 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 88, 1066, 14016]) square_shift (2, 2) (0, 0) squareRow780 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1220, 16126]) square_shift (3, -1) (0, 0) squareRow781 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1374, 18236]) square_shift (3, 1) (0, 0) squareRow782 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow223 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (3, -1)} [1, 11, 132, 1714, 23906] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, -1), (3, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow983 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334, 4760]) square_shift (0, -1) (0, -1) squareRow524 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 488, 6868]) square_shift (0, 1) (0, 0) squareRow494 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 644, 9050]) square_shift (1, -2) (0, 0) squareRow717 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 62, 824, 11700]) square_shift (1, 2) (0, 0) squareRow764 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 958, 13478]) square_shift (2, -2) (0, 0) squareRow776 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1070, 14856]) square_shift (2, 0) (0, 0) squareRow778 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1224, 16966]) square_shift (2, 1) (0, 0) squareRow781 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19146]) square_shift (3, -2) (0, 0) squareRow783 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534, 21256]) square_shift (3, 0) (0, 0) squareRow784 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23906]) square_shift (4, -1) (0, 0) squareRow785 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow224 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1)} [1, 9, 92, 1042, 12892] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1714]) square_shift (-1, 0) (-1, 0) squareRow984 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 242, 3030]) square_shift (0, -1) (0, -1) squareRow525 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 31, 352, 4348]) square_shift (0, 1) (0, 0) squareRow495 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 42, 484, 6062]) square_shift (1, -2) (0, 0) squareRow718 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 52, 596, 7440]) square_shift (1, 2) (0, 0) squareRow765 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 62, 706, 8758]) square_shift (2, -1) (0, 0) squareRow777 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 72, 818, 10136]) square_shift (2, 2) (0, 0) squareRow786 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 82, 930, 11514]) square_shift (3, 0) (0, 0) squareRow787 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 92, 1042, 12892]) square_shift (3, 1) (0, 0) squareRow788 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow225 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (3, 0)} [1, 10, 112, 1380, 18468] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2184]) square_shift (-1, 0) (-1, 0) squareRow985 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 288, 3898]) square_shift (0, -1) (0, -1) squareRow526 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 420, 5612]) square_shift (0, 1) (0, 0) squareRow496 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 46, 576, 7794]) square_shift (1, -2) (0, 0) squareRow719 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 58, 732, 9976]) square_shift (1, 2) (0, 0) squareRow767 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 68, 844, 11354]) square_shift (2, -1) (0, 0) squareRow779 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 956, 12732]) square_shift (2, 1) (0, 0) squareRow787 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1090, 14508]) square_shift (3, -1) (0, 0) squareRow789 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1224, 16284]) square_shift (3, 1) (0, 0) squareRow790 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1380, 18468]) square_shift (4, 0) (0, 0) squareRow791 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow226 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, 1), (2, 2)} [1, 10, 112, 1378, 18394] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 1), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2182]) square_shift (-1, 0) (-1, 0) squareRow986 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 288, 3894]) square_shift (0, -1) (0, -1) squareRow527 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 420, 5608]) square_shift (0, 1) (0, 0) squareRow497 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 46, 576, 7790]) square_shift (1, -2) (0, 0) squareRow720 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 57, 708, 9504]) square_shift (1, 2) (0, 0) squareRow768 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 68, 842, 11278]) square_shift (2, -1) (0, 0) squareRow780 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 954, 12656]) square_shift (2, 0) (0, 0) squareRow786 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 90, 1110, 14838]) square_shift (2, 3) (0, 0) squareRow792 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 101, 1244, 16616]) square_shift (3, 1) (0, 0) squareRow793 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1378, 18394]) square_shift (3, 2) (0, 0) squareRow794 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow227 : Row square {(0, 0), (1, -1), (1, 0), (1, 1), (2, 1), (3, 1)} [1, 11, 132, 1714, 23906] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 1), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow987 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334, 4758]) square_shift (0, -1) (0, -1) squareRow528 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 488, 6868]) square_shift (0, 1) (0, 0) squareRow498 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 50, 668, 9518]) square_shift (1, -2) (0, 0) squareRow721 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 62, 824, 11700]) square_shift (1, 2) (0, 0) squareRow769 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 74, 978, 13810]) square_shift (2, -1) (0, 0) squareRow782 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1090, 15188]) square_shift (2, 0) (0, 0) squareRow788 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1224, 16966]) square_shift (2, 2) (0, 0) squareRow793 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1378, 19076]) square_shift (3, 0) (0, 0) squareRow795 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534, 21256]) square_shift (3, 2) (0, 0) squareRow796 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23906]) square_shift (4, 1) (0, 0) squareRow797 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow228 : Row square {(0, 0), (1, -1), (1, 0), (2, -3), (2, -2), (2, -1)} [1, 11, 132, 1714, 23912] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -3), (2, -2), (2, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow988 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334, 4758]) square_shift (0, -1) (0, -1) squareRow529 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490, 6938]) square_shift (0, 1) (0, 0) squareRow499 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 646, 9114]) square_shift (1, -3) (0, 0) squareRow702 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 778, 10828]) square_shift (1, -2) (0, 0) squareRow723 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 934, 13010]) square_shift (1, 1) (0, 0) squareRow772 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1114, 15660]) square_shift (2, -4) (0, 0) squareRow799 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 97, 1268, 17772]) square_shift (2, 0) (0, 0) squareRow800 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 109, 1424, 19952]) square_shift (3, -3) (0, 0) squareRow801 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1558, 21730]) square_shift (3, -2) (0, 0) squareRow802 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23912]) square_shift (3, -1) (0, 0) squareRow803 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow229 : Row square {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112]) square_shift (-1, 0) (-1, 0) squareRow989 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 284, 3762]) square_shift (0, -1) (0, -1) squareRow530 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 416, 5476]) square_shift (0, 1) (0, 0) squareRow500 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 546, 7126]) square_shift (1, -2) (0, 0) squareRow727 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 658, 8504]) square_shift (1, 1) (0, 0) squareRow773 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 812, 10616]) square_shift (2, -3) (0, 0) squareRow800 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 944, 12332]) square_shift (2, 1) (0, 0) squareRow804 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1076, 14046]) square_shift (3, -2) (0, 0) squareRow805 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1188, 15424]) square_shift (3, -1) (0, 0) squareRow806 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (3, 0) (0, 0) squareRow807 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow230 : Row square {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2)} [1, 10, 112, 1376, 18320] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2180]) square_shift (-1, 0) (-1, 0) squareRow990 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 288, 3892]) square_shift (0, -1) (0, -1) squareRow531 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 422, 5668]) square_shift (0, 1) (0, 0) squareRow501 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 554, 7382]) square_shift (1, -2) (0, 0) squareRow728 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 688, 9160]) square_shift (1, 1) (0, 0) squareRow775 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 822, 10938]) square_shift (2, -3) (0, 0) squareRow802 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 954, 12652]) square_shift (2, 0) (0, 0) squareRow805 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1088, 14428]) square_shift (3, -3) (0, 0) squareRow808 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1220, 16140]) square_shift (3, -1) (0, 0) squareRow809 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1376, 18320]) square_shift (4, -2) (0, 0) squareRow810 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow231 : Row square {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1)} [1, 10, 112, 1378, 18394] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2182]) square_shift (-1, 0) (-1, 0) squareRow991 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 288, 3896]) square_shift (0, -1) (0, -1) squareRow532 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 422, 5674]) square_shift (0, 1) (0, 0) squareRow502 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 554, 7388]) square_shift (1, -2) (0, 0) squareRow729 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 688, 9166]) square_shift (1, 1) (0, 0) squareRow776 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 68, 844, 11348]) square_shift (2, -3) (0, 0) squareRow803 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 956, 12726]) square_shift (2, 0) (0, 0) squareRow806 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1088, 14438]) square_shift (3, -2) (0, 0) squareRow809 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1222, 16212]) square_shift (3, 0) (0, 0) squareRow811 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1378, 18394]) square_shift (4, -1) (0, 0) squareRow812 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow232 : Row square {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112]) square_shift (-1, 0) (-1, 0) squareRow992 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 284, 3762]) square_shift (0, -1) (0, -1) squareRow533 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 416, 5472]) square_shift (0, 1) (0, 0) squareRow503 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 548, 7188]) square_shift (1, -2) (0, 0) squareRow736 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 658, 8506]) square_shift (1, 1) (0, 0) squareRow777 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 790, 10222]) square_shift (2, -2) (0, 0) squareRow804 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 944, 12332]) square_shift (2, 2) (0, 0) squareRow813 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1076, 14048]) square_shift (3, -1) (0, 0) squareRow814 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1188, 15426]) square_shift (3, 0) (0, 0) squareRow815 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (3, 1) (0, 0) squareRow816 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow233 : Row square {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112]) square_shift (-1, 0) (-1, 0) squareRow993 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 284, 3762]) square_shift (0, -1) (0, -1) squareRow534 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 416, 5476]) square_shift (0, 1) (0, 0) squareRow504 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 548, 7192]) square_shift (1, -2) (0, 0) squareRow737 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 660, 8570]) square_shift (1, 1) (0, 0) squareRow778 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 65, 772, 9948]) square_shift (2, -2) (0, 0) squareRow806 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 904, 11664]) square_shift (2, 1) (0, 0) squareRow814 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1036, 13378]) square_shift (3, -2) (0, 0) squareRow817 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1166, 15028]) square_shift (3, 0) (0, 0) squareRow818 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (4, -1) (0, 0) squareRow819 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow234 : Row square {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, 0)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112]) square_shift (-1, 0) (-1, 0) squareRow994 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 284, 3762]) square_shift (0, -1) (0, -1) squareRow535 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 416, 5476]) square_shift (0, 1) (0, 0) squareRow505 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 548, 7192]) square_shift (1, -2) (0, 0) squareRow738 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 660, 8570]) square_shift (1, 1) (0, 0) squareRow779 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 792, 10286]) square_shift (2, -2) (0, 0) squareRow807 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 904, 11664]) square_shift (2, 1) (0, 0) squareRow815 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1034, 13314]) square_shift (3, -1) (0, 0) squareRow818 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1166, 15028]) square_shift (3, 1) (0, 0) squareRow820 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (4, 0) (0, 0) squareRow821 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow235 : Row square {(0, 0), (1, -1), (1, 0), (2, -1), (3, -2), (3, -1)} [1, 11, 132, 1714, 23912] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (3, -2), (3, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow995 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334, 4760]) square_shift (0, -1) (0, -1) squareRow536 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490, 6940]) square_shift (0, 1) (0, 0) squareRow506 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 646, 9118]) square_shift (1, -2) (0, 0) squareRow739 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 802, 11298]) square_shift (1, 1) (0, 0) squareRow783 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 934, 13010]) square_shift (2, -2) (0, 0) squareRow809 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1066, 14724]) square_shift (2, 0) (0, 0) squareRow817 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1246, 17372]) square_shift (3, -3) (0, 0) squareRow822 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1402, 19550]) square_shift (3, 0) (0, 0) squareRow823 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1558, 21730]) square_shift (4, -2) (0, 0) squareRow824 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23912]) square_shift (4, -1) (0, 0) squareRow825 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow236 : Row square {(0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0)} [1, 11, 132, 1710, 23746] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2646]) square_shift (-1, 0) (-1, 0) squareRow996 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334, 4752]) square_shift (0, -1) (0, -1) squareRow537 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490, 6928]) square_shift (0, 1) (0, 0) squareRow507 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 646, 9106]) square_shift (1, -2) (0, 0) squareRow740 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 800, 11216]) square_shift (1, 1) (0, 0) squareRow784 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 934, 12990]) square_shift (2, -2) (0, 0) squareRow811 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1064, 14640]) square_shift (2, 0) (0, 0) squareRow818 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1220, 16818]) square_shift (3, -2) (0, 0) squareRow823 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1398, 19392]) square_shift (3, 1) (0, 0) squareRow826 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1554, 21570]) square_shift (4, -1) (0, 0) squareRow827 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1710, 23746]) square_shift (4, 0) (0, 0) squareRow828 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow237 : Row square {(0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (4, -1)} [1, 12, 154, 2112, 30864] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (4, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3192]) square_shift (-1, 0) (-1, 0) squareRow997 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 384, 5766]) square_shift (0, -1) (0, -1) squareRow538 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 564, 8416]) square_shift (0, 1) (0, 0) squareRow508 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 744, 11068]) square_shift (1, -2) (0, 0) squareRow741 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 66, 924, 13718]) square_shift (1, 1) (0, 0) squareRow785 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1080, 15900]) square_shift (2, -2) (0, 0) squareRow812 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1234, 18012]) square_shift (2, 0) (0, 0) squareRow819 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1390, 20194]) square_shift (3, -2) (0, 0) squareRow825 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1546, 22372]) square_shift (3, 0) (0, 0) squareRow827 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1726, 25022]) square_shift (4, -2) (0, 0) squareRow829 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1906, 27672]) square_shift (4, 0) (0, 0) squareRow830 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30864]) square_shift (5, -1) (0, 0) squareRow831 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow238 : Row square {(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (2, 2)} [1, 11, 132, 1714, 23906] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow998 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334, 4758]) square_shift (0, -1) (0, -1) squareRow539 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 488, 6868]) square_shift (0, 1) (0, 0) squareRow509 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 50, 668, 9518]) square_shift (1, -2) (0, 0) squareRow742 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 780, 10896]) square_shift (1, 1) (0, 0) squareRow786 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 934, 13006]) square_shift (1, 2) (0, 0) squareRow798 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1088, 15116]) square_shift (2, -1) (0, 0) squareRow813 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 97, 1268, 17766]) square_shift (2, 3) (0, 0) squareRow832 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 109, 1424, 19948]) square_shift (3, 0) (0, 0) squareRow833 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1558, 21726]) square_shift (3, 1) (0, 0) squareRow834 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23906]) square_shift (3, 2) (0, 0) squareRow835 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow239 : Row square {(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0)} [1, 10, 112, 1380, 18468] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2184]) square_shift (-1, 0) (-1, 0) squareRow999 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 288, 3898]) square_shift (0, -1) (0, -1) squareRow540 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 422, 5674]) square_shift (0, 1) (0, 0) squareRow510 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 46, 578, 7856]) square_shift (1, -2) (0, 0) squareRow743 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 690, 9234]) square_shift (1, 1) (0, 0) squareRow787 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 802, 10612]) square_shift (2, -1) (0, 0) squareRow815 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 958, 12794]) square_shift (2, 2) (0, 0) squareRow833 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1092, 14570]) square_shift (3, -1) (0, 0) squareRow836 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1224, 16284]) square_shift (3, 1) (0, 0) squareRow837 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1380, 18468]) square_shift (4, 0) (0, 0) squareRow838 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow240 : Row square {(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1)} [1, 10, 112, 1378, 18394] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2182]) square_shift (-1, 0) (-1, 0) squareRow1000 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 288, 3894]) square_shift (0, -1) (0, -1) squareRow541 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 422, 5668]) square_shift (0, 1) (0, 0) squareRow511 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 46, 578, 7850]) square_shift (1, -2) (0, 0) squareRow744 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 690, 9228]) square_shift (1, 1) (0, 0) squareRow788 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 822, 10942]) square_shift (2, -1) (0, 0) squareRow816 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 956, 12720]) square_shift (2, 2) (0, 0) squareRow834 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1088, 14434]) square_shift (3, 0) (0, 0) squareRow837 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1222, 16212]) square_shift (3, 2) (0, 0) squareRow839 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1378, 18394]) square_shift (4, 1) (0, 0) squareRow840 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow241 : Row square {(0, 0), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0)} [1, 11, 132, 1712, 23820] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2648]) square_shift (-1, 0) (-1, 0) squareRow1001 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334, 4754]) square_shift (0, -1) (0, -1) squareRow542 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490, 6932]) square_shift (0, 1) (0, 0) squareRow512 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 50, 668, 9506]) square_shift (1, -2) (0, 0) squareRow745 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 802, 11282]) square_shift (1, 1) (0, 0) squareRow789 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 932, 12932]) square_shift (2, -1) (0, 0) squareRow818 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1066, 14708]) square_shift (2, 1) (0, 0) squareRow836 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1244, 17282]) square_shift (3, -2) (0, 0) squareRow841 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1400, 19462]) square_shift (3, 1) (0, 0) squareRow842 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1556, 21640]) square_shift (4, -1) (0, 0) squareRow843 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1712, 23820]) square_shift (4, 0) (0, 0) squareRow844 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow242 : Row square {(0, 0), (1, -1), (1, 0), (2, 0), (3, 0), (3, 1)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (3, 0), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2652]) square_shift (-1, 0) (-1, 0) squareRow1002 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334, 4762]) square_shift (0, -1) (0, -1) squareRow543 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490, 6944]) square_shift (0, 1) (0, 0) squareRow513 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 50, 670, 9594]) square_shift (1, -2) (0, 0) squareRow746 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 804, 11370]) square_shift (1, 1) (0, 0) squareRow790 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 936, 13084]) square_shift (2, -1) (0, 0) squareRow820 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1068, 14798]) square_shift (2, 1) (0, 0) squareRow837 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1224, 16978]) square_shift (3, -1) (0, 0) squareRow842 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1404, 19628]) square_shift (3, 2) (0, 0) squareRow845 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1560, 21812]) square_shift (4, 0) (0, 0) squareRow846 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (4, 1) (0, 0) squareRow847 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow243 : Row square {(0, 0), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0)} [1, 12, 154, 2114, 30954] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3194]) square_shift (-1, 0) (-1, 0) squareRow1003 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 384, 5768]) square_shift (0, -1) (0, -1) squareRow544 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 564, 8420]) square_shift (0, 1) (0, 0) squareRow514 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 54, 770, 11612]) square_shift (1, -2) (0, 0) squareRow747 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 66, 926, 13796]) square_shift (1, 1) (0, 0) squareRow791 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1080, 15908]) square_shift (2, -1) (0, 0) squareRow821 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1236, 18092]) square_shift (2, 1) (0, 0) squareRow838 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1392, 20272]) square_shift (3, -1) (0, 0) squareRow844 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1548, 22456]) square_shift (3, 1) (0, 0) squareRow846 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1728, 25108]) square_shift (4, -1) (0, 0) squareRow848 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1908, 27760]) square_shift (4, 1) (0, 0) squareRow849 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2114, 30954]) square_shift (5, 0) (0, 0) squareRow850 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow244 : Row square {(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4)} [1, 13, 178, 2576, 39416] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 15, 234, 3810]) square_shift (-1, 0) (-1, 0) squareRow1004 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 29, 440, 7002]) square_shift (0, -1) (0, -1) squareRow579 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 42, 618, 9576]) square_shift (0, 1) (0, 0) squareRow516 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 55, 798, 12224]) square_shift (0, 2) (0, 0) squareRow654 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 68, 978, 14876]) square_shift (0, 3) (0, 0) squareRow670 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 82, 1184, 18068]) square_shift (0, 4) (0, 0) squareRow675 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 96, 1390, 21262]) square_shift (1, -1) (0, 0) squareRow754 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 111, 1624, 25074]) square_shift (1, 5) (0, 0) squareRow851 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 125, 1830, 28268]) square_shift (2, 0) (0, 0) squareRow852 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 138, 2010, 30920]) square_shift (2, 1) (0, 0) squareRow853 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 151, 2190, 33572]) square_shift (2, 2) (0, 0) squareRow854 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 164, 2370, 36224]) square_shift (2, 3) (0, 0) squareRow855 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 178, 2576, 39416]) square_shift (2, 4) (0, 0) squareRow856 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow245 : Row square {(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0)} [1, 12, 154, 2114, 30954] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3192]) square_shift (-1, 0) (-1, 0) squareRow1005 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5844]) square_shift (0, -1) (0, -1) squareRow580 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 540, 7956]) square_shift (0, 1) (0, 0) squareRow517 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 51, 696, 10136]) square_shift (0, 2) (0, 0) squareRow655 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 876, 12788]) square_shift (0, 3) (0, 0) squareRow671 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1032, 14972]) square_shift (1, -1) (0, 0) squareRow756 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1238, 18166]) square_shift (1, 4) (0, 0) squareRow852 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 103, 1418, 20818]) square_shift (2, -1) (0, 0) squareRow857 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1572, 22930]) square_shift (2, 1) (0, 0) squareRow858 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1728, 25110]) square_shift (2, 2) (0, 0) squareRow859 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1908, 27762]) square_shift (2, 3) (0, 0) squareRow860 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2114, 30954]) square_shift (3, 0) (0, 0) squareRow861 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow246 : Row square {(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 1)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow1006 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4832]) square_shift (0, -1) (0, -1) squareRow581 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 468, 6546]) square_shift (0, 1) (0, 0) squareRow518 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 47, 602, 8322]) square_shift (0, 2) (0, 0) squareRow656 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 758, 10504]) square_shift (0, 3) (0, 0) squareRow672 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 914, 12688]) square_shift (1, -1) (0, 0) squareRow757 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1094, 15340]) square_shift (1, 4) (0, 0) squareRow853 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1248, 17452]) square_shift (2, 0) (0, 0) squareRow858 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19166]) square_shift (2, 2) (0, 0) squareRow862 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536, 21344]) square_shift (2, 3) (0, 0) squareRow863 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (3, 1) (0, 0) squareRow864 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow247 : Row square {(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 2)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow1007 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4832]) square_shift (0, -1) (0, -1) squareRow582 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 468, 6546]) square_shift (0, 1) (0, 0) squareRow519 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 47, 602, 8322]) square_shift (0, 2) (0, 0) squareRow657 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 758, 10504]) square_shift (0, 3) (0, 0) squareRow673 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 914, 12688]) square_shift (1, -1) (0, 0) squareRow758 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1094, 15340]) square_shift (1, 4) (0, 0) squareRow854 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1250, 17520]) square_shift (2, 0) (0, 0) squareRow859 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1382, 19234]) square_shift (2, 1) (0, 0) squareRow862 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536, 21344]) square_shift (2, 3) (0, 0) squareRow865 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (3, 2) (0, 0) squareRow866 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow248 : Row square {(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 3)} [1, 12, 154, 2112, 30864] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (2, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3190]) square_shift (-1, 0) (-1, 0) squareRow1008 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5840]) square_shift (0, -1) (0, -1) squareRow583 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 540, 7950]) square_shift (0, 1) (0, 0) squareRow520 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 51, 696, 10128]) square_shift (0, 2) (0, 0) squareRow658 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 876, 12780]) square_shift (0, 3) (0, 0) squareRow674 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1056, 15432]) square_shift (1, -1) (0, 0) squareRow759 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1236, 18084]) square_shift (1, 4) (0, 0) squareRow855 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 103, 1416, 20736]) square_shift (2, 0) (0, 0) squareRow860 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1572, 22914]) square_shift (2, 1) (0, 0) squareRow863 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1726, 25024]) square_shift (2, 2) (0, 0) squareRow865 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1906, 27674]) square_shift (2, 4) (0, 0) squareRow867 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30864]) square_shift (3, 3) (0, 0) squareRow868 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow249 : Row square {(0, 0), (1, 0), (1, 1), (1, 2), (2, -1), (2, 0)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (2, -1), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow1009 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4828]) square_shift (0, -1) (0, -1) squareRow584 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 468, 6542]) square_shift (0, 1) (0, 0) squareRow521 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 624, 8720]) square_shift (0, 2) (0, 0) squareRow659 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 756, 10434]) square_shift (1, -1) (0, 0) squareRow761 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 936, 13086]) square_shift (1, 3) (0, 0) squareRow857 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1116, 15736]) square_shift (2, -2) (0, 0) squareRow869 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1248, 17452]) square_shift (2, 1) (0, 0) squareRow870 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1404, 19630]) square_shift (2, 2) (0, 0) squareRow871 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1560, 21812]) square_shift (3, -1) (0, 0) squareRow872 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (3, 0) (0, 0) squareRow873 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow250 : Row square {(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2110]) square_shift (-1, 0) (-1, 0) squareRow1010 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3824]) square_shift (0, -1) (0, -1) squareRow585 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 396, 5142]) square_shift (0, 1) (0, 0) squareRow522 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 528, 6852]) square_shift (0, 2) (0, 0) squareRow660 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 54, 640, 8230]) square_shift (1, -1) (0, 0) squareRow765 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 794, 10342]) square_shift (1, 3) (0, 0) squareRow858 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 926, 12058]) square_shift (2, -1) (0, 0) squareRow870 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 88, 1056, 13708]) square_shift (2, 2) (0, 0) squareRow874 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1188, 15424]) square_shift (3, 0) (0, 0) squareRow875 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (3, 1) (0, 0) squareRow876 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow251 : Row square {(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)} [1, 11, 132, 1712, 23820] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2646]) square_shift (-1, 0) (-1, 0) squareRow1011 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4824]) square_shift (0, -1) (0, -1) squareRow586 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 468, 6534]) square_shift (0, 1) (0, 0) squareRow523 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 624, 8710]) square_shift (0, 2) (0, 0) squareRow661 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 758, 10486]) square_shift (1, -1) (0, 0) squareRow766 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 914, 12666]) square_shift (1, 3) (0, 0) squareRow859 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1070, 14844]) square_shift (2, -1) (0, 0) squareRow871 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 94, 1200, 16494]) square_shift (2, 1) (0, 0) squareRow874 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 106, 1356, 18672]) square_shift (2, 3) (0, 0) squareRow877 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534, 21246]) square_shift (3, 0) (0, 0) squareRow878 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1712, 23820]) square_shift (3, 2) (0, 0) squareRow879 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow252 : Row square {(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0)} [1, 12, 154, 2112, 30858] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3190]) square_shift (-1, 0) (-1, 0) squareRow1012 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5840]) square_shift (0, -1) (0, -1) squareRow587 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 540, 7950]) square_shift (0, 1) (0, 0) squareRow524 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 720, 10596]) square_shift (0, 2) (0, 0) squareRow662 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 876, 12778]) square_shift (1, -1) (0, 0) squareRow767 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1082, 15970]) square_shift (1, 3) (0, 0) squareRow861 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1238, 18152]) square_shift (2, -1) (0, 0) squareRow873 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 101, 1370, 19868]) square_shift (2, 1) (0, 0) squareRow875 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1548, 22442]) square_shift (2, 2) (0, 0) squareRow878 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1728, 25092]) square_shift (3, -1) (0, 0) squareRow880 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1906, 27666]) square_shift (3, 1) (0, 0) squareRow881 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30858]) square_shift (4, 0) (0, 0) squareRow882 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow253 : Row square {(0, 0), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)} [1, 10, 110, 1318, 17066] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (2, 1), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2108]) square_shift (-1, 0) (-1, 0) squareRow1013 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3820]) square_shift (0, -1) (0, -1) squareRow588 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 396, 5136]) square_shift (0, 1) (0, 0) squareRow525 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 528, 6846]) square_shift (0, 2) (0, 0) squareRow663 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 660, 8560]) square_shift (1, -1) (0, 0) squareRow768 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 792, 10274]) square_shift (1, 3) (0, 0) squareRow862 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 922, 11924]) square_shift (2, 0) (0, 0) squareRow874 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 88, 1054, 13638]) square_shift (2, 3) (0, 0) squareRow883 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1186, 15352]) square_shift (3, 1) (0, 0) squareRow884 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1318, 17066]) square_shift (3, 2) (0, 0) squareRow885 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow254 : Row square {(0, 0), (1, 0), (1, 1), (1, 2), (2, 1), (3, 1)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (2, 1), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow1014 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4832]) square_shift (0, -1) (0, -1) squareRow589 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 468, 6546]) square_shift (0, 1) (0, 0) squareRow526 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 624, 8724]) square_shift (0, 2) (0, 0) squareRow664 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 780, 10906]) square_shift (1, -1) (0, 0) squareRow769 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 960, 13556]) square_shift (1, 3) (0, 0) squareRow864 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1092, 15272]) square_shift (2, 0) (0, 0) squareRow876 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1224, 16986]) square_shift (2, 2) (0, 0) squareRow884 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19164]) square_shift (3, 0) (0, 0) squareRow886 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536, 21342]) square_shift (3, 2) (0, 0) squareRow887 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (4, 1) (0, 0) squareRow888 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow255 : Row square {(0, 0), (1, 0), (1, 1), (1, 2), (2, 2), (2, 3)} [1, 11, 132, 1714, 23912] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (2, 2), (2, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2648]) square_shift (-1, 0) (-1, 0) squareRow1015 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4828]) square_shift (0, -1) (0, -1) squareRow590 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 468, 6540]) square_shift (0, 1) (0, 0) squareRow527 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 624, 8718]) square_shift (0, 2) (0, 0) squareRow665 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 780, 10900]) square_shift (1, -1) (0, 0) squareRow770 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 934, 13010]) square_shift (1, 3) (0, 0) squareRow865 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1090, 15188]) square_shift (2, 0) (0, 0) squareRow877 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1222, 16902]) square_shift (2, 1) (0, 0) squareRow883 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1402, 19552]) square_shift (2, 4) (0, 0) squareRow889 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1558, 21732]) square_shift (3, 2) (0, 0) squareRow890 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23912]) square_shift (3, 3) (0, 0) squareRow891 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow256 : Row square {(0, 0), (1, 0), (1, 1), (1, 2), (2, 2), (3, 2)} [1, 12, 154, 2110, 30768] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (2, 2), (3, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3188]) square_shift (-1, 0) (-1, 0) squareRow1016 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5836]) square_shift (0, -1) (0, -1) squareRow591 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 540, 7944]) square_shift (0, 1) (0, 0) squareRow528 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 720, 10590]) square_shift (0, 2) (0, 0) squareRow666 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 65, 900, 13240]) square_shift (1, -1) (0, 0) squareRow771 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1080, 15890]) square_shift (1, 3) (0, 0) squareRow866 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 91, 1258, 18464]) square_shift (2, 0) (0, 0) squareRow879 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1390, 20178]) square_shift (2, 1) (0, 0) squareRow885 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1546, 22358]) square_shift (2, 3) (0, 0) squareRow890 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1724, 24930]) square_shift (3, 1) (0, 0) squareRow892 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1904, 27578]) square_shift (3, 3) (0, 0) squareRow893 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2110, 30768]) square_shift (4, 2) (0, 0) squareRow894 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow257 : Row square {(0, 0), (1, 0), (1, 1), (2, -2), (2, -1), (2, 0)} [1, 11, 132, 1714, 23906] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, -2), (2, -1), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow1017 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334, 4760]) square_shift (0, -1) (0, -1) squareRow592 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 488, 6868]) square_shift (0, 1) (0, 0) squareRow529 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 642, 8978]) square_shift (1, -2) (0, 0) squareRow748 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 754, 10356]) square_shift (1, -1) (0, 0) squareRow773 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 934, 13006]) square_shift (1, 2) (0, 0) squareRow869 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1114, 15656]) square_shift (2, -3) (0, 0) squareRow896 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 97, 1268, 17766]) square_shift (2, 1) (0, 0) squareRow897 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 109, 1424, 19946]) square_shift (3, -2) (0, 0) squareRow898 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1558, 21724]) square_shift (3, -1) (0, 0) squareRow899 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23906]) square_shift (3, 0) (0, 0) squareRow900 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow258 : Row square {(0, 0), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, -1), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112]) square_shift (-1, 0) (-1, 0) squareRow1018 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3822]) square_shift (0, -1) (0, -1) squareRow593 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 416, 5472]) square_shift (0, 1) (0, 0) squareRow530 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 526, 6790]) square_shift (1, -1) (0, 0) squareRow777 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 658, 8506]) square_shift (1, 2) (0, 0) squareRow870 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 812, 10616]) square_shift (2, -2) (0, 0) squareRow897 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 944, 12332]) square_shift (2, 2) (0, 0) squareRow901 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1076, 14046]) square_shift (3, -1) (0, 0) squareRow902 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1188, 15424]) square_shift (3, 0) (0, 0) squareRow903 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (3, 1) (0, 0) squareRow904 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow259 : Row square {(0, 0), (1, 0), (1, 1), (2, -1), (2, 0), (3, -1)} [1, 10, 112, 1378, 18394] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, -1), (2, 0), (3, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2182]) square_shift (-1, 0) (-1, 0) squareRow1019 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 290, 3956]) square_shift (0, -1) (0, -1) squareRow594 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 422, 5668]) square_shift (0, 1) (0, 0) squareRow531 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 534, 7046]) square_shift (1, -1) (0, 0) squareRow778 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 690, 9228]) square_shift (1, 2) (0, 0) squareRow872 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 824, 11006]) square_shift (2, -2) (0, 0) squareRow899 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 956, 12720]) square_shift (2, 1) (0, 0) squareRow902 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1090, 14498]) square_shift (3, -2) (0, 0) squareRow905 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1222, 16212]) square_shift (3, 0) (0, 0) squareRow906 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1378, 18394]) square_shift (4, -1) (0, 0) squareRow907 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow260 : Row square {(0, 0), (1, 0), (1, 1), (2, -1), (2, 0), (3, 0)} [1, 10, 112, 1380, 18468] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, -1), (2, 0), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2184]) square_shift (-1, 0) (-1, 0) squareRow1020 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 290, 3960]) square_shift (0, -1) (0, -1) squareRow595 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 422, 5674]) square_shift (0, 1) (0, 0) squareRow532 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 534, 7052]) square_shift (1, -1) (0, 0) squareRow779 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 690, 9234]) square_shift (1, 2) (0, 0) squareRow873 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 68, 846, 11416]) square_shift (2, -2) (0, 0) squareRow900 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 958, 12794]) square_shift (2, 1) (0, 0) squareRow903 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1090, 14508]) square_shift (3, -1) (0, 0) squareRow906 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1224, 16284]) square_shift (3, 1) (0, 0) squareRow908 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1380, 18468]) square_shift (4, 0) (0, 0) squareRow909 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow261 : Row square {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112]) square_shift (-1, 0) (-1, 0) squareRow1021 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3826]) square_shift (0, -1) (0, -1) squareRow596 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 416, 5476]) square_shift (0, 1) (0, 0) squareRow533 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 528, 6854]) square_shift (1, -1) (0, 0) squareRow786 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 658, 8504]) square_shift (1, 2) (0, 0) squareRow874 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 790, 10220]) square_shift (2, -1) (0, 0) squareRow901 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 944, 12332]) square_shift (2, 3) (0, 0) squareRow910 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1076, 14048]) square_shift (3, 0) (0, 0) squareRow911 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1188, 15426]) square_shift (3, 1) (0, 0) squareRow912 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (3, 2) (0, 0) squareRow913 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow262 : Row square {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112]) square_shift (-1, 0) (-1, 0) squareRow1022 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3826]) square_shift (0, -1) (0, -1) squareRow597 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 416, 5476]) square_shift (0, 1) (0, 0) squareRow534 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 528, 6854]) square_shift (1, -1) (0, 0) squareRow787 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 660, 8570]) square_shift (1, 2) (0, 0) squareRow875 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 65, 772, 9948]) square_shift (2, -1) (0, 0) squareRow903 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 904, 11664]) square_shift (2, 2) (0, 0) squareRow911 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1036, 13378]) square_shift (3, -1) (0, 0) squareRow914 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1166, 15028]) square_shift (3, 1) (0, 0) squareRow915 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (4, 0) (0, 0) squareRow916 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow263 : Row square {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112]) square_shift (-1, 0) (-1, 0) squareRow1023 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3826]) square_shift (0, -1) (0, -1) squareRow598 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 416, 5476]) square_shift (0, 1) (0, 0) squareRow535 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 528, 6854]) square_shift (1, -1) (0, 0) squareRow788 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 660, 8570]) square_shift (1, 2) (0, 0) squareRow876 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 792, 10286]) square_shift (2, -1) (0, 0) squareRow904 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 904, 11664]) square_shift (2, 2) (0, 0) squareRow912 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1034, 13314]) square_shift (3, 0) (0, 0) squareRow915 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1166, 15028]) square_shift (3, 2) (0, 0) squareRow917 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (4, 1) (0, 0) squareRow918 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow264 : Row square {(0, 0), (1, 0), (1, 1), (2, 0), (3, -1), (3, 0)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, 0), (3, -1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2652]) square_shift (-1, 0) (-1, 0) squareRow1024 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4834]) square_shift (0, -1) (0, -1) squareRow599 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490, 6944]) square_shift (0, 1) (0, 0) squareRow536 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 624, 8720]) square_shift (1, -1) (0, 0) squareRow789 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 804, 11370]) square_shift (1, 2) (0, 0) squareRow880 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 936, 13084]) square_shift (2, -1) (0, 0) squareRow906 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1068, 14798]) square_shift (2, 1) (0, 0) squareRow914 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1248, 17448]) square_shift (3, -2) (0, 0) squareRow919 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1404, 19628]) square_shift (3, 1) (0, 0) squareRow920 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1560, 21810]) square_shift (4, -1) (0, 0) squareRow921 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (4, 0) (0, 0) squareRow922 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow265 : Row square {(0, 0), (1, 0), (1, 1), (2, 0), (3, 0), (3, 1)} [1, 11, 132, 1712, 23820] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, 0), (3, 0), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2648]) square_shift (-1, 0) (-1, 0) squareRow1025 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4826]) square_shift (0, -1) (0, -1) squareRow600 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490, 6932]) square_shift (0, 1) (0, 0) squareRow537 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 624, 8708]) square_shift (1, -1) (0, 0) squareRow790 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 802, 11282]) square_shift (1, 2) (0, 0) squareRow881 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 936, 13058]) square_shift (2, -1) (0, 0) squareRow908 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1066, 14708]) square_shift (2, 1) (0, 0) squareRow915 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1222, 16888]) square_shift (3, -1) (0, 0) squareRow920 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1400, 19462]) square_shift (3, 2) (0, 0) squareRow923 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1556, 21642]) square_shift (4, 0) (0, 0) squareRow924 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1712, 23820]) square_shift (4, 1) (0, 0) squareRow925 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow266 : Row square {(0, 0), (1, 0), (1, 1), (2, 0), (3, 0), (4, 0)} [1, 12, 154, 2114, 30954] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, 0), (3, 0), (4, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3194]) square_shift (-1, 0) (-1, 0) squareRow1026 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5846]) square_shift (0, -1) (0, -1) squareRow601 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 564, 8420]) square_shift (0, 1) (0, 0) squareRow538 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 720, 10604]) square_shift (1, -1) (0, 0) squareRow791 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 66, 926, 13796]) square_shift (1, 2) (0, 0) squareRow882 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1082, 15980]) square_shift (2, -1) (0, 0) squareRow909 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1236, 18092]) square_shift (2, 1) (0, 0) squareRow916 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1392, 20276]) square_shift (3, -1) (0, 0) squareRow922 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1548, 22456]) square_shift (3, 1) (0, 0) squareRow924 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1728, 25108]) square_shift (4, -1) (0, 0) squareRow926 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1908, 27760]) square_shift (4, 1) (0, 0) squareRow927 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2114, 30954]) square_shift (5, 0) (0, 0) squareRow928 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow267 : Row square {(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (2, 3)} [1, 11, 132, 1714, 23912] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (2, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow1027 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4830]) square_shift (0, -1) (0, -1) squareRow602 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490, 6938]) square_shift (0, 1) (0, 0) squareRow539 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 646, 9120]) square_shift (1, -1) (0, 0) squareRow792 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 778, 10834]) square_shift (1, 2) (0, 0) squareRow883 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 934, 13010]) square_shift (1, 3) (0, 0) squareRow895 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1088, 15122]) square_shift (2, 0) (0, 0) squareRow910 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 97, 1268, 17772]) square_shift (2, 4) (0, 0) squareRow929 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 109, 1424, 19954]) square_shift (3, 1) (0, 0) squareRow930 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1558, 21732]) square_shift (3, 2) (0, 0) squareRow931 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23912]) square_shift (3, 3) (0, 0) squareRow932 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow268 : Row square {(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (3, 1)} [1, 10, 112, 1378, 18394] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2182]) square_shift (-1, 0) (-1, 0) squareRow1028 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 290, 3960]) square_shift (0, -1) (0, -1) squareRow603 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 422, 5674]) square_shift (0, 1) (0, 0) squareRow540 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 556, 7452]) square_shift (1, -1) (0, 0) squareRow793 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 688, 9166]) square_shift (1, 2) (0, 0) squareRow884 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 800, 10544]) square_shift (2, 0) (0, 0) squareRow912 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 956, 12726]) square_shift (2, 3) (0, 0) squareRow930 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1090, 14500]) square_shift (3, 0) (0, 0) squareRow933 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1222, 16212]) square_shift (3, 2) (0, 0) squareRow934 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1378, 18394]) square_shift (4, 1) (0, 0) squareRow935 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow269 : Row square {(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (3, 2)} [1, 10, 112, 1376, 18320] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (3, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2180]) square_shift (-1, 0) (-1, 0) squareRow1029 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 290, 3956]) square_shift (0, -1) (0, -1) squareRow604 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 422, 5668]) square_shift (0, 1) (0, 0) squareRow541 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 556, 7446]) square_shift (1, -1) (0, 0) squareRow794 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 688, 9160]) square_shift (1, 2) (0, 0) squareRow885 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 820, 10874]) square_shift (2, 0) (0, 0) squareRow913 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 954, 12652]) square_shift (2, 3) (0, 0) squareRow931 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1086, 14364]) square_shift (3, 1) (0, 0) squareRow934 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1220, 16140]) square_shift (3, 3) (0, 0) squareRow936 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1376, 18320]) square_shift (4, 2) (0, 0) squareRow937 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow270 : Row square {(0, 0), (1, 0), (1, 1), (2, 1), (3, 0), (3, 1)} [1, 11, 132, 1710, 23746] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, 1), (3, 0), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2646]) square_shift (-1, 0) (-1, 0) squareRow1030 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4822]) square_shift (0, -1) (0, -1) squareRow605 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490, 6928]) square_shift (0, 1) (0, 0) squareRow542 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 644, 9038]) square_shift (1, -1) (0, 0) squareRow795 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 800, 11216]) square_shift (1, 2) (0, 0) squareRow886 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 930, 12866]) square_shift (2, 0) (0, 0) squareRow915 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1064, 14640]) square_shift (2, 2) (0, 0) squareRow933 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1242, 17214]) square_shift (3, -1) (0, 0) squareRow938 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1398, 19392]) square_shift (3, 2) (0, 0) squareRow939 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1554, 21568]) square_shift (4, 0) (0, 0) squareRow940 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1710, 23746]) square_shift (4, 1) (0, 0) squareRow941 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow271 : Row square {(0, 0), (1, 0), (1, 1), (2, 1), (3, 1), (3, 2)} [1, 11, 132, 1714, 23912] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, 1), (3, 1), (3, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow1031 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4830]) square_shift (0, -1) (0, -1) squareRow606 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490, 6940]) square_shift (0, 1) (0, 0) squareRow543 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 646, 9120]) square_shift (1, -1) (0, 0) squareRow796 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 802, 11298]) square_shift (1, 2) (0, 0) squareRow887 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 934, 13012]) square_shift (2, 0) (0, 0) squareRow917 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1066, 14724]) square_shift (2, 2) (0, 0) squareRow934 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1222, 16902]) square_shift (3, 0) (0, 0) squareRow939 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1402, 19550]) square_shift (3, 3) (0, 0) squareRow942 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1558, 21732]) square_shift (4, 1) (0, 0) squareRow943 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23912]) square_shift (4, 2) (0, 0) squareRow944 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow272 : Row square {(0, 0), (1, 0), (1, 1), (2, 1), (3, 1), (4, 1)} [1, 12, 154, 2112, 30864] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, 1), (3, 1), (4, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3192]) square_shift (-1, 0) (-1, 0) squareRow1032 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5842]) square_shift (0, -1) (0, -1) squareRow607 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 564, 8416]) square_shift (0, 1) (0, 0) squareRow544 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 744, 11066]) square_shift (1, -1) (0, 0) squareRow797 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 66, 924, 13718]) square_shift (1, 2) (0, 0) squareRow888 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1078, 15830]) square_shift (2, 0) (0, 0) squareRow918 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1234, 18012]) square_shift (2, 2) (0, 0) squareRow935 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1390, 20190]) square_shift (3, 0) (0, 0) squareRow941 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1546, 22372]) square_shift (3, 2) (0, 0) squareRow943 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1726, 25022]) square_shift (4, 0) (0, 0) squareRow945 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1906, 27672]) square_shift (4, 2) (0, 0) squareRow946 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30864]) square_shift (5, 1) (0, 0) squareRow947 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow273 : Row square {(0, 0), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)} [1, 12, 152, 2040, 29026] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 2), (2, 0), (2, 1), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 204, 3106]) square_shift (-1, 0) (-1, 0) squareRow1033 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 382, 5678]) square_shift (0, -1) (0, -1) squareRow608 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 534, 7716]) square_shift (0, 1) (0, 0) squareRow545 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 712, 10286]) square_shift (0, 2) (0, 0) squareRow667 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 866, 12396]) square_shift (1, -1) (0, 0) squareRow798 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 75, 996, 14046]) square_shift (1, 1) (0, 0) squareRow874 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 88, 1174, 16620]) square_shift (1, 3) (0, 0) squareRow948 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 101, 1352, 19194]) square_shift (2, -1) (0, 0) squareRow949 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1530, 21768]) square_shift (2, 3) (0, 0) squareRow950 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1708, 24342]) square_shift (3, 0) (0, 0) squareRow951 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 139, 1862, 26452]) square_shift (3, 1) (0, 0) squareRow952 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 152, 2040, 29026]) square_shift (3, 2) (0, 0) squareRow953 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow274 : Row square {(0, 0), (1, 0), (2, -3), (2, -2), (2, -1), (2, 0)} [1, 13, 178, 2574, 39312] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, -3), (2, -2), (2, -1), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 15, 234, 3810]) square_shift (-1, 0) (-1, 0) squareRow1034 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 29, 438, 6916]) square_shift (0, -1) (0, -1) squareRow609 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 43, 644, 10106]) square_shift (0, 1) (0, 0) squareRow546 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 57, 850, 13292]) square_shift (1, -3) (0, 0) squareRow703 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 70, 1028, 15866]) square_shift (1, -2) (0, 0) squareRow749 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 82, 1182, 17978]) square_shift (1, -1) (0, 0) squareRow800 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 95, 1362, 20628]) square_shift (1, 1) (0, 0) squareRow896 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 110, 1596, 24438]) square_shift (2, -4) (0, 0) squareRow955 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 124, 1802, 27630]) square_shift (2, 1) (0, 0) squareRow956 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 138, 2008, 30820]) square_shift (3, -3) (0, 0) squareRow957 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 151, 2188, 33470]) square_shift (3, -2) (0, 0) squareRow958 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 164, 2368, 36120]) square_shift (3, -1) (0, 0) squareRow959 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 178, 2574, 39312]) square_shift (3, 0) (0, 0) squareRow960 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow275 : Row square {(0, 0), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1)} [1, 12, 154, 2112, 30858] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, -2), (2, -1), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3192]) square_shift (-1, 0) (-1, 0) squareRow1035 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 384, 5766]) square_shift (0, -1) (0, -1) squareRow610 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 564, 8412]) square_shift (0, 1) (0, 0) squareRow547 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 742, 10986]) square_shift (1, -2) (0, 0) squareRow750 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 874, 12702]) square_shift (1, -1) (0, 0) squareRow804 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1028, 14812]) square_shift (1, 1) (0, 0) squareRow897 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1234, 18004]) square_shift (2, -3) (0, 0) squareRow956 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 104, 1440, 21194]) square_shift (2, 2) (0, 0) squareRow961 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 117, 1620, 23844]) square_shift (3, -2) (0, 0) squareRow962 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1776, 26026]) square_shift (3, -1) (0, 0) squareRow963 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1932, 28208]) square_shift (3, 0) (0, 0) squareRow964 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30858]) square_shift (3, 1) (0, 0) squareRow965 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow276 : Row square {(0, 0), (1, 0), (2, -2), (2, -1), (2, 0), (3, -2)} [1, 12, 154, 2110, 30768] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, -2), (2, -1), (2, 0), (3, -2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3190]) square_shift (-1, 0) (-1, 0) squareRow1036 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 384, 5762]) square_shift (0, -1) (0, -1) squareRow611 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 564, 8410]) square_shift (0, 1) (0, 0) squareRow548 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 742, 10984]) square_shift (1, -2) (0, 0) squareRow751 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 874, 12698]) square_shift (1, -1) (0, 0) squareRow805 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1030, 14878]) square_shift (1, 1) (0, 0) squareRow898 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 89, 1210, 17528]) square_shift (2, -3) (0, 0) squareRow958 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1390, 20178]) square_shift (2, 1) (0, 0) squareRow962 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1570, 22826]) square_shift (3, -3) (0, 0) squareRow966 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1724, 24934]) square_shift (3, -1) (0, 0) squareRow967 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1904, 27580]) square_shift (3, 0) (0, 0) squareRow968 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2110, 30768]) square_shift (4, -2) (0, 0) squareRow969 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow277 : Row square {(0, 0), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1)} [1, 11, 132, 1714, 23906] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, -2), (2, -1), (2, 0), (3, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow1037 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 334, 4760]) square_shift (0, -1) (0, -1) squareRow612 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490, 6940]) square_shift (0, 1) (0, 0) squareRow549 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 644, 9050]) square_shift (1, -2) (0, 0) squareRow752 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 756, 10428]) square_shift (1, -1) (0, 0) squareRow806 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 70, 890, 12206]) square_shift (1, 1) (0, 0) squareRow899 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1070, 14856]) square_shift (2, -3) (0, 0) squareRow959 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1226, 17038]) square_shift (2, 1) (0, 0) squareRow963 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19146]) square_shift (3, -2) (0, 0) squareRow967 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534, 21256]) square_shift (3, 0) (0, 0) squareRow970 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23906]) square_shift (4, -1) (0, 0) squareRow971 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow278 : Row square {(0, 0), (1, 0), (2, -2), (2, -1), (2, 0), (3, 0)} [1, 12, 154, 2112, 30858] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, -2), (2, -1), (2, 0), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3192]) square_shift (-1, 0) (-1, 0) squareRow1038 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 384, 5766]) square_shift (0, -1) (0, -1) squareRow613 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 564, 8416]) square_shift (0, 1) (0, 0) squareRow550 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 742, 10990]) square_shift (1, -2) (0, 0) squareRow753 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 874, 12706]) square_shift (1, -1) (0, 0) squareRow807 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1030, 14888]) square_shift (1, 1) (0, 0) squareRow900 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1236, 18080]) square_shift (2, -3) (0, 0) squareRow960 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1392, 20262]) square_shift (2, 1) (0, 0) squareRow964 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1572, 22908]) square_shift (3, -2) (0, 0) squareRow968 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1726, 25018]) square_shift (3, -1) (0, 0) squareRow970 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1906, 27668]) square_shift (3, 1) (0, 0) squareRow972 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30858]) square_shift (4, 0) (0, 0) squareRow973 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow279 : Row square {(0, 0), (1, 0), (2, -1), (2, 0), (2, 1), (2, 2)} [1, 12, 154, 2112, 30858] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, -1), (2, 0), (2, 1), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3192]) square_shift (-1, 0) (-1, 0) squareRow1039 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5838]) square_shift (0, -1) (0, -1) squareRow614 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 564, 8412]) square_shift (0, 1) (0, 0) squareRow551 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 718, 10522]) square_shift (1, -1) (0, 0) squareRow813 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 63, 850, 12238]) square_shift (1, 1) (0, 0) squareRow901 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1028, 14812]) square_shift (1, 2) (0, 0) squareRow949 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1234, 18002]) square_shift (2, -2) (0, 0) squareRow961 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 104, 1440, 21194]) square_shift (2, 3) (0, 0) squareRow975 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 117, 1620, 23844]) square_shift (3, -1) (0, 0) squareRow976 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1776, 26026]) square_shift (3, 0) (0, 0) squareRow977 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1932, 28208]) square_shift (3, 1) (0, 0) squareRow978 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30858]) square_shift (3, 2) (0, 0) squareRow979 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow280 : Row square {(0, 0), (1, 0), (2, -1), (2, 0), (2, 1), (3, -1)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, -1), (2, 0), (2, 1), (3, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2652]) square_shift (-1, 0) (-1, 0) squareRow1040 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4830]) square_shift (0, -1) (0, -1) squareRow615 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7008]) square_shift (0, 1) (0, 0) squareRow552 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 624, 8724]) square_shift (1, -1) (0, 0) squareRow814 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 756, 10438]) square_shift (1, 1) (0, 0) squareRow902 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 912, 12620]) square_shift (2, -2) (0, 0) squareRow963 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1092, 15270]) square_shift (2, 2) (0, 0) squareRow976 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1248, 17452]) square_shift (3, -2) (0, 0) squareRow980 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19166]) square_shift (3, 0) (0, 0) squareRow981 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536, 21344]) square_shift (3, 1) (0, 0) squareRow982 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (4, -1) (0, 0) squareRow983 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow281 : Row square {(0, 0), (1, 0), (2, -1), (2, 0), (2, 1), (3, 0)} [1, 10, 112, 1380, 18468] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, -1), (2, 0), (2, 1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2184]) square_shift (-1, 0) (-1, 0) squareRow1041 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 290, 3960]) square_shift (0, -1) (0, -1) squareRow616 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 424, 5736]) square_shift (0, 1) (0, 0) squareRow553 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 536, 7114]) square_shift (1, -1) (0, 0) squareRow815 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 54, 648, 8492]) square_shift (1, 1) (0, 0) squareRow903 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 804, 10674]) square_shift (2, -2) (0, 0) squareRow964 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 960, 12856]) square_shift (2, 2) (0, 0) squareRow977 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1092, 14570]) square_shift (3, -1) (0, 0) squareRow981 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1224, 16284]) square_shift (3, 1) (0, 0) squareRow984 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1380, 18468]) square_shift (4, 0) (0, 0) squareRow985 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow282 : Row square {(0, 0), (1, 0), (2, -1), (2, 0), (2, 1), (3, 1)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, -1), (2, 0), (2, 1), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2652]) square_shift (-1, 0) (-1, 0) squareRow1042 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4830]) square_shift (0, -1) (0, -1) squareRow617 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7008]) square_shift (0, 1) (0, 0) squareRow554 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 624, 8722]) square_shift (1, -1) (0, 0) squareRow816 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 756, 10438]) square_shift (1, 1) (0, 0) squareRow904 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 936, 13088]) square_shift (2, -2) (0, 0) squareRow965 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1092, 15270]) square_shift (2, 2) (0, 0) squareRow978 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1248, 17448]) square_shift (3, -1) (0, 0) squareRow982 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19162]) square_shift (3, 0) (0, 0) squareRow984 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536, 21344]) square_shift (3, 2) (0, 0) squareRow986 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (4, 1) (0, 0) squareRow987 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

end RsaMoments.Checked
