module
public import RsaMoments.CheckedData.Square7B11

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem squareRow91 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)} [1, 14, 204, 3112, 49832] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 15, 234, 3812]) square_shift (-1, 0) (-1, 0) squareRow851 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 29, 440, 7006]) square_shift (-1, 1) (-1, 1) squareRow754 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 43, 646, 10200]) square_shift (-1, 2) (-1, 2) squareRow704 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 57, 852, 13394]) square_shift (-1, 3) (-1, 3) squareRow683 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 71, 1058, 16588]) square_shift (-1, 4) (-1, 4) squareRow677 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 86, 1292, 20400]) square_shift (-1, 5) (-1, 5) squareRow676 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 102, 1556, 24916]) square_shift (0, -1) (0, -1) squareRow307 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 118, 1820, 29432]) square_shift (0, 6) (0, 0) squareRow307 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 133, 2054, 33244]) square_shift (1, 0) (0, 0) squareRow308 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 147, 2260, 36438]) square_shift (1, 1) (0, 0) squareRow309 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 161, 2466, 39632]) square_shift (1, 2) (0, 0) squareRow310 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 175, 2672, 42826]) square_shift (1, 3) (0, 0) squareRow311 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 189, 2878, 46020]) square_shift (1, 4) (0, 0) squareRow312 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14 := push (shift := fun a => shiftShape a false) (zs := [14, 204, 3112, 49832]) square_shift (1, 5) (0, 0) squareRow313 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p14 (by decide +kernel)

theorem squareRow92 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0)} [1, 13, 178, 2576, 39416] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3194]) square_shift (-1, 0) (-1, 0) squareRow852 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5846]) square_shift (-1, 1) (-1, 1) squareRow755 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 566, 8498]) square_shift (-1, 2) (-1, 2) squareRow705 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 746, 11150]) square_shift (-1, 3) (-1, 3) squareRow684 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 67, 952, 14342]) square_shift (-1, 4) (-1, 4) squareRow678 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 81, 1158, 17536]) square_shift (0, -1) (0, -1) squareRow309 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 96, 1392, 21348]) square_shift (0, 5) (0, 0) squareRow308 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 110, 1598, 24540]) square_shift (1, -1) (0, 0) squareRow314 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 123, 1776, 27114]) square_shift (1, 1) (0, 0) squareRow315 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 136, 1956, 29762]) square_shift (1, 2) (0, 0) squareRow316 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 149, 2136, 32414]) square_shift (1, 3) (0, 0) squareRow317 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 163, 2342, 35606]) square_shift (1, 4) (0, 0) squareRow318 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 178, 2576, 39416]) square_shift (2, 0) (0, 0) squareRow319 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow93 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1)} [1, 12, 154, 2114, 30954] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2652]) square_shift (-1, 0) (-1, 0) squareRow853 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4836]) square_shift (-1, 1) (-1, 1) squareRow756 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7020]) square_shift (-1, 2) (-1, 2) squareRow706 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 648, 9204]) square_shift (-1, 3) (-1, 3) squareRow685 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 62, 828, 11856]) square_shift (-1, 4) (-1, 4) squareRow679 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1034, 15050]) square_shift (0, -1) (0, -1) squareRow310 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1240, 18244]) square_shift (0, 5) (0, 0) squareRow309 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 103, 1418, 20818]) square_shift (1, 0) (0, 0) squareRow315 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1572, 22930]) square_shift (1, 2) (0, 0) squareRow320 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1728, 25110]) square_shift (1, 3) (0, 0) squareRow321 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1908, 27762]) square_shift (1, 4) (0, 0) squareRow322 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2114, 30954]) square_shift (2, 1) (0, 0) squareRow323 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow94 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 2)} [1, 12, 154, 2114, 30954] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2652]) square_shift (-1, 0) (-1, 0) squareRow854 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4836]) square_shift (-1, 1) (-1, 1) squareRow757 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7020]) square_shift (-1, 2) (-1, 2) squareRow707 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 648, 9204]) square_shift (-1, 3) (-1, 3) squareRow686 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 62, 828, 11856]) square_shift (-1, 4) (-1, 4) squareRow680 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1034, 15050]) square_shift (0, -1) (0, -1) squareRow311 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1240, 18244]) square_shift (0, 5) (0, 0) squareRow310 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 103, 1420, 20892]) square_shift (1, 0) (0, 0) squareRow316 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1574, 23004]) square_shift (1, 1) (0, 0) squareRow320 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1728, 25116]) square_shift (1, 3) (0, 0) squareRow324 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1908, 27764]) square_shift (1, 4) (0, 0) squareRow325 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2114, 30954]) square_shift (2, 2) (0, 0) squareRow326 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow95 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 3)} [1, 12, 154, 2114, 30954] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2652]) square_shift (-1, 0) (-1, 0) squareRow855 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4836]) square_shift (-1, 1) (-1, 1) squareRow758 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7020]) square_shift (-1, 2) (-1, 2) squareRow708 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 648, 9204]) square_shift (-1, 3) (-1, 3) squareRow687 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 62, 828, 11856]) square_shift (-1, 4) (-1, 4) squareRow681 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1034, 15050]) square_shift (0, -1) (0, -1) squareRow312 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1240, 18244]) square_shift (0, 5) (0, 0) squareRow311 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 103, 1420, 20896]) square_shift (1, 0) (0, 0) squareRow317 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1576, 23076]) square_shift (1, 1) (0, 0) squareRow321 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1730, 25188]) square_shift (1, 2) (0, 0) squareRow324 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1908, 27762]) square_shift (1, 4) (0, 0) squareRow327 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2114, 30954]) square_shift (2, 3) (0, 0) squareRow328 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow96 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 4)} [1, 13, 178, 2576, 39416] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 4)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3192]) square_shift (-1, 0) (-1, 0) squareRow856 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5844]) square_shift (-1, 1) (-1, 1) squareRow759 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 566, 8496]) square_shift (-1, 2) (-1, 2) squareRow709 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 53, 746, 11148]) square_shift (-1, 3) (-1, 3) squareRow688 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 67, 952, 14342]) square_shift (-1, 4) (-1, 4) squareRow682 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 82, 1186, 18154]) square_shift (0, -1) (0, -1) squareRow313 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 96, 1392, 21348]) square_shift (0, 5) (0, 0) squareRow312 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 110, 1598, 24540]) square_shift (1, 0) (0, 0) squareRow318 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 123, 1778, 27192]) square_shift (1, 1) (0, 0) squareRow322 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 136, 1958, 29840]) square_shift (1, 2) (0, 0) squareRow325 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 149, 2136, 32414]) square_shift (1, 3) (0, 0) squareRow327 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 163, 2342, 35606]) square_shift (1, 5) (0, 0) squareRow329 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 178, 2576, 39416]) square_shift (2, 4) (0, 0) squareRow330 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow97 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (1, -1), (1, 0)} [1, 12, 154, 2112, 30864] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, -1), (1, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2652]) square_shift (-1, 0) (-1, 0) squareRow857 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4834]) square_shift (-1, 1) (-1, 1) squareRow760 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7016]) square_shift (-1, 2) (-1, 2) squareRow710 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 50, 672, 9666]) square_shift (-1, 3) (-1, 3) squareRow689 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 63, 850, 12240]) square_shift (0, -1) (0, -1) squareRow315 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1056, 15432]) square_shift (0, 4) (0, 0) squareRow314 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 91, 1262, 18624]) square_shift (1, -2) (0, 0) squareRow331 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 103, 1416, 20736]) square_shift (1, 1) (0, 0) squareRow332 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1572, 22914]) square_shift (1, 2) (0, 0) squareRow333 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 128, 1752, 25564]) square_shift (1, 3) (0, 0) squareRow334 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1932, 28214]) square_shift (2, -1) (0, 0) squareRow335 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30864]) square_shift (2, 0) (0, 0) squareRow336 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow98 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)} [1, 11, 130, 1650, 22426] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112]) square_shift (-1, 0) (-1, 0) squareRow858 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3826]) square_shift (-1, 1) (-1, 1) squareRow761 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 418, 5540]) square_shift (-1, 2) (-1, 2) squareRow711 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 46, 572, 7650]) square_shift (-1, 3) (-1, 3) squareRow690 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 58, 726, 9762]) square_shift (0, -1) (0, -1) squareRow320 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 904, 12336]) square_shift (0, 4) (0, 0) squareRow315 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1058, 14448]) square_shift (1, -1) (0, 0) squareRow332 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 94, 1188, 16098]) square_shift (1, 2) (0, 0) squareRow337 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 106, 1342, 18204]) square_shift (1, 3) (0, 0) squareRow338 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 118, 1496, 20316]) square_shift (2, 0) (0, 0) squareRow339 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1650, 22426]) square_shift (2, 1) (0, 0) squareRow340 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow99 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 2)} [1, 11, 132, 1712, 23820] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2180]) square_shift (-1, 0) (-1, 0) squareRow859 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 290, 3956]) square_shift (-1, 1) (-1, 1) squareRow762 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 424, 5732]) square_shift (-1, 2) (-1, 2) squareRow712 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 46, 580, 7910]) square_shift (-1, 3) (-1, 3) squareRow691 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 58, 736, 10090]) square_shift (0, -1) (0, -1) squareRow321 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 916, 12738]) square_shift (0, 4) (0, 0) squareRow316 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1072, 14916]) square_shift (1, -1) (0, 0) squareRow333 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 94, 1202, 16566]) square_shift (1, 1) (0, 0) squareRow337 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 106, 1356, 18672]) square_shift (1, 3) (0, 0) squareRow341 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534, 21246]) square_shift (2, 0) (0, 0) squareRow342 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1712, 23820]) square_shift (2, 2) (0, 0) squareRow343 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow100 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 3)} [1, 12, 154, 2112, 30856] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2652]) square_shift (-1, 0) (-1, 0) squareRow860 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4834]) square_shift (-1, 1) (-1, 1) squareRow763 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7016]) square_shift (-1, 2) (-1, 2) squareRow713 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 50, 672, 9668]) square_shift (-1, 3) (-1, 3) squareRow692 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 63, 852, 12320]) square_shift (0, -1) (0, -1) squareRow322 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1032, 14972]) square_shift (0, 4) (0, 0) squareRow317 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 89, 1212, 17622]) square_shift (1, -1) (0, 0) squareRow334 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 101, 1366, 19728]) square_shift (1, 1) (0, 0) squareRow338 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 113, 1520, 21834]) square_shift (1, 2) (0, 0) squareRow341 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 126, 1700, 24484]) square_shift (1, 4) (0, 0) squareRow344 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1906, 27670]) square_shift (2, 0) (0, 0) squareRow345 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30856]) square_shift (2, 3) (0, 0) squareRow346 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow101 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0)} [1, 13, 178, 2574, 39312] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3192]) square_shift (-1, 0) (-1, 0) squareRow861 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5842]) square_shift (-1, 1) (-1, 1) squareRow764 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 566, 8492]) square_shift (-1, 2) (-1, 2) squareRow714 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 54, 772, 11682]) square_shift (-1, 3) (-1, 3) squareRow693 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 68, 978, 14874]) square_shift (0, -1) (0, -1) squareRow323 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 83, 1212, 18684]) square_shift (0, 4) (0, 0) squareRow319 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 96, 1392, 21334]) square_shift (1, -1) (0, 0) squareRow336 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 108, 1546, 23446]) square_shift (1, 1) (0, 0) squareRow339 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 121, 1724, 26020]) square_shift (1, 2) (0, 0) squareRow342 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 135, 1930, 29206]) square_shift (1, 3) (0, 0) squareRow345 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 149, 2136, 32396]) square_shift (2, -1) (0, 0) squareRow347 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 163, 2340, 35502]) square_shift (2, 1) (0, 0) squareRow348 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 178, 2574, 39312]) square_shift (3, 0) (0, 0) squareRow349 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow102 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1714]) square_shift (-1, 0) (-1, 0) squareRow862 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 244, 3092]) square_shift (-1, 1) (-1, 1) squareRow765 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 31, 356, 4470]) square_shift (-1, 2) (-1, 2) squareRow715 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 42, 488, 6184]) square_shift (-1, 3) (-1, 3) squareRow694 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 54, 642, 8296]) square_shift (0, -1) (0, -1) squareRow324 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 796, 10408]) square_shift (0, 4) (0, 0) squareRow320 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 926, 12058]) square_shift (1, 0) (0, 0) squareRow337 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 88, 1056, 13708]) square_shift (1, 3) (0, 0) squareRow350 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1188, 15424]) square_shift (2, 1) (0, 0) squareRow351 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (2, 2) (0, 0) squareRow352 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow103 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 3)} [1, 11, 132, 1712, 23820] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2178]) square_shift (-1, 0) (-1, 0) squareRow863 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 290, 3954]) square_shift (-1, 1) (-1, 1) squareRow766 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 424, 5730]) square_shift (-1, 2) (-1, 2) squareRow716 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 46, 580, 7910]) square_shift (-1, 3) (-1, 3) squareRow695 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 760, 10558]) square_shift (0, -1) (0, -1) squareRow325 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 916, 12738]) square_shift (0, 4) (0, 0) squareRow321 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1070, 14844]) square_shift (1, 0) (0, 0) squareRow338 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 94, 1200, 16494]) square_shift (1, 2) (0, 0) squareRow350 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 106, 1356, 18672]) square_shift (1, 4) (0, 0) squareRow353 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534, 21246]) square_shift (2, 1) (0, 0) squareRow354 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1712, 23820]) square_shift (2, 3) (0, 0) squareRow355 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow104 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (2, 1)} [1, 12, 154, 2112, 30858] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow864 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4832]) square_shift (-1, 1) (-1, 1) squareRow767 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7014]) square_shift (-1, 2) (-1, 2) squareRow717 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 50, 672, 9664]) square_shift (-1, 3) (-1, 3) squareRow696 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 878, 12854]) square_shift (0, -1) (0, -1) squareRow326 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1084, 16046]) square_shift (0, 4) (0, 0) squareRow323 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1238, 18156]) square_shift (1, 0) (0, 0) squareRow340 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 101, 1370, 19872]) square_shift (1, 2) (0, 0) squareRow351 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1548, 22446]) square_shift (1, 3) (0, 0) squareRow354 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1728, 25092]) square_shift (2, 0) (0, 0) squareRow356 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1906, 27666]) square_shift (2, 2) (0, 0) squareRow357 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30858]) square_shift (3, 1) (0, 0) squareRow358 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow105 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (1, 2), (1, 3)} [1, 11, 130, 1650, 22426] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 2), (1, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2110]) square_shift (-1, 0) (-1, 0) squareRow865 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 286, 3824]) square_shift (-1, 1) (-1, 1) squareRow768 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 418, 5538]) square_shift (-1, 2) (-1, 2) squareRow718 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 46, 572, 7650]) square_shift (-1, 3) (-1, 3) squareRow697 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 750, 10224]) square_shift (0, -1) (0, -1) squareRow327 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 904, 12336]) square_shift (0, 4) (0, 0) squareRow324 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1058, 14442]) square_shift (1, 0) (0, 0) squareRow341 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 94, 1188, 16092]) square_shift (1, 1) (0, 0) squareRow350 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 106, 1342, 18204]) square_shift (1, 4) (0, 0) squareRow359 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 118, 1496, 20314]) square_shift (2, 2) (0, 0) squareRow360 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1650, 22426]) square_shift (2, 3) (0, 0) squareRow361 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow106 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (1, 2), (2, 2)} [1, 12, 154, 2112, 30858] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 2), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow866 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4832]) square_shift (-1, 1) (-1, 1) squareRow769 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7014]) square_shift (-1, 2) (-1, 2) squareRow719 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 50, 672, 9664]) square_shift (-1, 3) (-1, 3) squareRow698 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 878, 12856]) square_shift (0, -1) (0, -1) squareRow328 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1084, 16046]) square_shift (0, 4) (0, 0) squareRow326 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 91, 1262, 18620]) square_shift (1, 0) (0, 0) squareRow343 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1394, 20336]) square_shift (1, 1) (0, 0) squareRow352 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1548, 22446]) square_shift (1, 3) (0, 0) squareRow360 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1726, 25020]) square_shift (2, 1) (0, 0) squareRow362 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1906, 27666]) square_shift (2, 3) (0, 0) squareRow363 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30858]) square_shift (3, 2) (0, 0) squareRow364 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow107 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (1, 3), (1, 4)} [1, 12, 154, 2112, 30864] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 3), (1, 4)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow867 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4832]) square_shift (-1, 1) (-1, 1) squareRow770 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7014]) square_shift (-1, 2) (-1, 2) squareRow720 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 50, 672, 9666]) square_shift (-1, 3) (-1, 3) squareRow699 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 878, 12858]) square_shift (0, -1) (0, -1) squareRow329 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1056, 15432]) square_shift (0, 4) (0, 0) squareRow327 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1236, 18082]) square_shift (1, 0) (0, 0) squareRow344 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1392, 20260]) square_shift (1, 1) (0, 0) squareRow353 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1546, 22372]) square_shift (1, 2) (0, 0) squareRow359 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 128, 1752, 25564]) square_shift (1, 5) (0, 0) squareRow365 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1932, 28214]) square_shift (2, 3) (0, 0) squareRow366 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30864]) square_shift (2, 4) (0, 0) squareRow367 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow108 : Row square {(0, 0), (0, 1), (0, 2), (0, 3), (1, 3), (2, 3)} [1, 13, 178, 2574, 39312] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 3), (2, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3190]) square_shift (-1, 0) (-1, 0) squareRow868 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5840]) square_shift (-1, 1) (-1, 1) squareRow771 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 566, 8490]) square_shift (-1, 2) (-1, 2) squareRow721 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 54, 772, 11682]) square_shift (-1, 3) (-1, 3) squareRow700 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 69, 1006, 15492]) square_shift (0, -1) (0, -1) squareRow330 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 83, 1212, 18684]) square_shift (0, 4) (0, 0) squareRow328 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 97, 1418, 21870]) square_shift (1, 0) (0, 0) squareRow346 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 110, 1596, 24444]) square_shift (1, 1) (0, 0) squareRow355 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 122, 1750, 26556]) square_shift (1, 2) (0, 0) squareRow361 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 135, 1930, 29206]) square_shift (1, 4) (0, 0) squareRow366 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 149, 2134, 32312]) square_shift (2, 2) (0, 0) squareRow368 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 163, 2340, 35502]) square_shift (2, 4) (0, 0) squareRow369 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 178, 2574, 39312]) square_shift (3, 3) (0, 0) squareRow370 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow109 : Row square {(0, 0), (0, 1), (0, 2), (1, -2), (1, -1), (1, 0)} [1, 12, 154, 2112, 30864] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, -2), (1, -1), (1, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow869 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4832]) square_shift (-1, 1) (-1, 1) squareRow772 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 38, 516, 7482]) square_shift (-1, 2) (-1, 2) squareRow722 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 51, 696, 10128]) square_shift (0, -2) (0, -2) squareRow642 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 63, 850, 12240]) square_shift (0, -1) (0, -1) squareRow332 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1056, 15432]) square_shift (0, 3) (0, 0) squareRow331 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 91, 1262, 18624]) square_shift (1, -3) (0, 0) squareRow372 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 103, 1416, 20736]) square_shift (1, 1) (0, 0) squareRow373 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 116, 1596, 23382]) square_shift (1, 2) (0, 0) squareRow374 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1776, 26032]) square_shift (2, -2) (0, 0) squareRow375 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1932, 28214]) square_shift (2, -1) (0, 0) squareRow376 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30864]) square_shift (2, 0) (0, 0) squareRow377 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow110 : Row square {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1716]) square_shift (-1, 0) (-1, 0) squareRow870 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 244, 3094]) square_shift (-1, 1) (-1, 1) squareRow773 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 32, 376, 4808]) square_shift (-1, 2) (-1, 2) squareRow723 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 43, 506, 6458]) square_shift (0, -1) (0, -1) squareRow337 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 660, 8570]) square_shift (0, 3) (0, 0) squareRow332 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 814, 10682]) square_shift (1, -2) (0, 0) squareRow373 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 944, 12332]) square_shift (1, 2) (0, 0) squareRow378 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1076, 14046]) square_shift (2, -1) (0, 0) squareRow379 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1188, 15424]) square_shift (2, 0) (0, 0) squareRow380 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (2, 1) (0, 0) squareRow381 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow111 : Row square {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 2)} [1, 11, 132, 1710, 23746] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (1, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2178]) square_shift (-1, 0) (-1, 0) squareRow871 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 290, 3952]) square_shift (-1, 1) (-1, 1) squareRow774 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 35, 446, 6130]) square_shift (-1, 2) (-1, 2) squareRow724 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 47, 600, 8236]) square_shift (0, -1) (0, -1) squareRow338 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 756, 10414]) square_shift (0, 3) (0, 0) squareRow333 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 936, 13060]) square_shift (1, -2) (0, 0) squareRow374 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1066, 14710]) square_shift (1, 1) (0, 0) squareRow378 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1222, 16886]) square_shift (1, 3) (0, 0) squareRow382 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1378, 19062]) square_shift (2, -1) (0, 0) squareRow383 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1532, 21172]) square_shift (2, 0) (0, 0) squareRow384 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1710, 23746]) square_shift (2, 2) (0, 0) squareRow385 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow112 : Row square {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (2, -1)} [1, 11, 132, 1714, 23912] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (2, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2182]) square_shift (-1, 0) (-1, 0) squareRow872 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 290, 3960]) square_shift (-1, 1) (-1, 1) squareRow775 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 35, 446, 6140]) square_shift (-1, 2) (-1, 2) squareRow725 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 47, 600, 8252]) square_shift (0, -1) (0, -1) squareRow339 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 780, 10902]) square_shift (0, 3) (0, 0) squareRow335 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 936, 13084]) square_shift (1, -2) (0, 0) squareRow376 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1068, 14798]) square_shift (1, 1) (0, 0) squareRow379 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1224, 16974]) square_shift (1, 2) (0, 0) squareRow383 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19154]) square_shift (2, -2) (0, 0) squareRow386 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534, 21262]) square_shift (2, 0) (0, 0) squareRow387 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23912]) square_shift (3, -1) (0, 0) squareRow388 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow113 : Row square {(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (2, 0)} [1, 11, 132, 1714, 23906] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, -1), (1, 0), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2182]) square_shift (-1, 0) (-1, 0) squareRow873 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 290, 3960]) square_shift (-1, 1) (-1, 1) squareRow776 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 35, 446, 6140]) square_shift (-1, 2) (-1, 2) squareRow726 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 47, 600, 8250]) square_shift (0, -1) (0, -1) squareRow340 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 780, 10900]) square_shift (0, 3) (0, 0) squareRow336 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 960, 13550]) square_shift (1, -2) (0, 0) squareRow377 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1072, 14928]) square_shift (1, 1) (0, 0) squareRow380 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1226, 17038]) square_shift (1, 2) (0, 0) squareRow384 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19146]) square_shift (2, -1) (0, 0) squareRow387 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534, 21256]) square_shift (2, 1) (0, 0) squareRow389 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23906]) square_shift (3, 0) (0, 0) squareRow390 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow114 : Row square {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)} [1, 10, 108, 1260, 15836] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 130, 1650]) square_shift (-1, 0) (-1, 0) squareRow874 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 240, 2968]) square_shift (-1, 1) (-1, 1) squareRow777 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 32, 370, 4618]) square_shift (-1, 2) (-1, 2) squareRow727 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 43, 500, 6268]) square_shift (0, -1) (0, -1) squareRow350 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 54, 630, 7918]) square_shift (0, 3) (0, 0) squareRow337 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 65, 760, 9568]) square_shift (1, -1) (0, 0) squareRow378 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 890, 11218]) square_shift (1, 3) (0, 0) squareRow391 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1020, 12868]) square_shift (2, 0) (0, 0) squareRow392 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 97, 1130, 14186]) square_shift (2, 1) (0, 0) squareRow393 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 108, 1260, 15836]) square_shift (2, 2) (0, 0) squareRow394 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow115 : Row square {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1716]) square_shift (-1, 0) (-1, 0) squareRow875 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 244, 3094]) square_shift (-1, 1) (-1, 1) squareRow778 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 32, 376, 4808]) square_shift (-1, 2) (-1, 2) squareRow728 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 43, 508, 6524]) square_shift (0, -1) (0, -1) squareRow351 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 662, 8636]) square_shift (0, 3) (0, 0) squareRow339 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 65, 774, 10014]) square_shift (1, -1) (0, 0) squareRow380 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 904, 11664]) square_shift (1, 2) (0, 0) squareRow392 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1036, 13378]) square_shift (2, -1) (0, 0) squareRow395 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1166, 15028]) square_shift (2, 1) (0, 0) squareRow396 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (3, 0) (0, 0) squareRow397 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow116 : Row square {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 1)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1716]) square_shift (-1, 0) (-1, 0) squareRow876 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 244, 3094]) square_shift (-1, 1) (-1, 1) squareRow779 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 32, 376, 4808]) square_shift (-1, 2) (-1, 2) squareRow729 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 43, 508, 6524]) square_shift (0, -1) (0, -1) squareRow352 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 662, 8634]) square_shift (0, 3) (0, 0) squareRow340 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 794, 10350]) square_shift (1, -1) (0, 0) squareRow381 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 904, 11668]) square_shift (1, 2) (0, 0) squareRow393 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1034, 13318]) square_shift (2, 0) (0, 0) squareRow396 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1166, 15028]) square_shift (2, 2) (0, 0) squareRow398 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (3, 1) (0, 0) squareRow399 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow117 : Row square {(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (1, 3)} [1, 11, 132, 1710, 23746] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (1, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2178]) square_shift (-1, 0) (-1, 0) squareRow877 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 290, 3952]) square_shift (-1, 1) (-1, 1) squareRow780 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 35, 446, 6130]) square_shift (-1, 2) (-1, 2) squareRow730 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 47, 602, 8308]) square_shift (0, -1) (0, -1) squareRow353 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 756, 10414]) square_shift (0, 3) (0, 0) squareRow341 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 912, 12590]) square_shift (1, -1) (0, 0) squareRow382 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 82, 1042, 14240]) square_shift (1, 1) (0, 0) squareRow391 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1222, 16886]) square_shift (1, 4) (0, 0) squareRow400 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1400, 19460]) square_shift (2, 0) (0, 0) squareRow401 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1554, 21570]) square_shift (2, 2) (0, 0) squareRow402 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1710, 23746]) square_shift (2, 3) (0, 0) squareRow403 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow118 : Row square {(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0)} [1, 12, 152, 2040, 29026] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2574]) square_shift (-1, 0) (-1, 0) squareRow878 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 332, 4684]) square_shift (-1, 1) (-1, 1) squareRow781 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 38, 510, 7258]) square_shift (-1, 2) (-1, 2) squareRow731 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 51, 688, 9832]) square_shift (0, -1) (0, -1) squareRow354 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 866, 12406]) square_shift (0, 3) (0, 0) squareRow342 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1020, 14516]) square_shift (1, -1) (0, 0) squareRow384 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 87, 1150, 16166]) square_shift (1, 1) (0, 0) squareRow392 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 100, 1328, 18740]) square_shift (1, 3) (0, 0) squareRow401 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 113, 1506, 21312]) square_shift (2, -1) (0, 0) squareRow404 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 125, 1658, 23350]) square_shift (2, 1) (0, 0) squareRow405 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 138, 1836, 25920]) square_shift (2, 2) (0, 0) squareRow406 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 152, 2040, 29026]) square_shift (3, 0) (0, 0) squareRow407 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow119 : Row square {(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 2)} [1, 12, 152, 2040, 29026] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 2), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2574]) square_shift (-1, 0) (-1, 0) squareRow879 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 332, 4684]) square_shift (-1, 1) (-1, 1) squareRow782 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 38, 510, 7258]) square_shift (-1, 2) (-1, 2) squareRow732 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 51, 688, 9832]) square_shift (0, -1) (0, -1) squareRow355 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 866, 12406]) square_shift (0, 3) (0, 0) squareRow343 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1044, 14980]) square_shift (1, -1) (0, 0) squareRow385 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 88, 1174, 16630]) square_shift (1, 1) (0, 0) squareRow394 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 100, 1328, 18740]) square_shift (1, 3) (0, 0) squareRow402 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 113, 1506, 21310]) square_shift (2, 0) (0, 0) squareRow406 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 125, 1658, 23348]) square_shift (2, 1) (0, 0) squareRow408 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 138, 1836, 25920]) square_shift (2, 3) (0, 0) squareRow409 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 152, 2040, 29026]) square_shift (3, 2) (0, 0) squareRow410 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow120 : Row square {(0, 0), (0, 1), (0, 2), (1, 0), (2, -1), (2, 0)} [1, 12, 154, 2110, 30768] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (2, -1), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow880 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4830]) square_shift (-1, 1) (-1, 1) squareRow783 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 38, 516, 7478]) square_shift (-1, 2) (-1, 2) squareRow733 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 51, 696, 10124]) square_shift (0, -1) (0, -1) squareRow356 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 65, 902, 13314]) square_shift (0, 3) (0, 0) squareRow347 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1056, 15422]) square_shift (1, -1) (0, 0) squareRow387 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 88, 1188, 17136]) square_shift (1, 1) (0, 0) squareRow395 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 101, 1366, 19708]) square_shift (1, 2) (0, 0) squareRow404 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1572, 22896]) square_shift (2, -2) (0, 0) squareRow411 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 128, 1750, 25470]) square_shift (2, 1) (0, 0) squareRow412 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1930, 28118]) square_shift (3, -1) (0, 0) squareRow413 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2110, 30768]) square_shift (3, 0) (0, 0) squareRow414 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow121 : Row square {(0, 0), (0, 1), (0, 2), (1, 0), (2, 0), (2, 1)} [1, 12, 152, 2040, 29026] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2574]) square_shift (-1, 0) (-1, 0) squareRow881 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 332, 4684]) square_shift (-1, 1) (-1, 1) squareRow784 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 38, 510, 7256]) square_shift (-1, 2) (-1, 2) squareRow734 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 51, 688, 9830]) square_shift (0, -1) (0, -1) squareRow357 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 65, 892, 12936]) square_shift (0, 3) (0, 0) squareRow348 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1046, 15046]) square_shift (1, -1) (0, 0) squareRow389 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 88, 1176, 16696]) square_shift (1, 1) (0, 0) squareRow396 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 100, 1328, 18734]) square_shift (1, 2) (0, 0) squareRow405 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 113, 1506, 21308]) square_shift (2, -1) (0, 0) squareRow412 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 126, 1684, 23878]) square_shift (2, 2) (0, 0) squareRow415 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 139, 1862, 26452]) square_shift (3, 0) (0, 0) squareRow416 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 152, 2040, 29026]) square_shift (3, 1) (0, 0) squareRow417 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow122 : Row square {(0, 0), (0, 1), (0, 2), (1, 0), (2, 0), (3, 0)} [1, 13, 178, 2574, 39312] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (2, 0), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3192]) square_shift (-1, 0) (-1, 0) squareRow882 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5842]) square_shift (-1, 1) (-1, 1) squareRow785 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 41, 592, 9032]) square_shift (-1, 2) (-1, 2) squareRow735 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 55, 798, 12224]) square_shift (0, -1) (0, -1) squareRow358 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 70, 1032, 16034]) square_shift (0, 3) (0, 0) squareRow349 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 83, 1212, 18684]) square_shift (1, -1) (0, 0) squareRow390 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 95, 1366, 20796]) square_shift (1, 1) (0, 0) squareRow397 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 109, 1570, 23902]) square_shift (1, 2) (0, 0) squareRow407 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 122, 1750, 26552]) square_shift (2, -1) (0, 0) squareRow414 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 135, 1928, 29126]) square_shift (2, 1) (0, 0) squareRow416 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 149, 2134, 32316]) square_shift (3, -1) (0, 0) squareRow418 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 163, 2340, 35502]) square_shift (3, 1) (0, 0) squareRow419 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 178, 2574, 39312]) square_shift (4, 0) (0, 0) squareRow420 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow123 : Row square {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (1, 3)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (1, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1714]) square_shift (-1, 0) (-1, 0) squareRow883 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 244, 3092]) square_shift (-1, 1) (-1, 1) squareRow786 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 32, 376, 4808]) square_shift (-1, 2) (-1, 2) squareRow736 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 530, 6920]) square_shift (0, -1) (0, -1) squareRow359 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 660, 8570]) square_shift (0, 3) (0, 0) squareRow350 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 790, 10220]) square_shift (1, 0) (0, 0) squareRow391 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 944, 12332]) square_shift (1, 4) (0, 0) squareRow421 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1076, 14048]) square_shift (2, 1) (0, 0) squareRow422 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1188, 15426]) square_shift (2, 2) (0, 0) squareRow423 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (2, 3) (0, 0) squareRow424 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow124 : Row square {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1714]) square_shift (-1, 0) (-1, 0) squareRow884 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 244, 3092]) square_shift (-1, 1) (-1, 1) squareRow787 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 32, 376, 4808]) square_shift (-1, 2) (-1, 2) squareRow737 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 530, 6918]) square_shift (0, -1) (0, -1) squareRow360 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 662, 8634]) square_shift (0, 3) (0, 0) squareRow351 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 65, 772, 9952]) square_shift (1, 0) (0, 0) squareRow393 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 904, 11668]) square_shift (1, 3) (0, 0) squareRow422 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1036, 13378]) square_shift (2, 0) (0, 0) squareRow425 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1166, 15028]) square_shift (2, 2) (0, 0) squareRow426 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (3, 1) (0, 0) squareRow427 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow125 : Row square {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1714]) square_shift (-1, 0) (-1, 0) squareRow885 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 244, 3092]) square_shift (-1, 1) (-1, 1) squareRow788 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 32, 376, 4808]) square_shift (-1, 2) (-1, 2) squareRow738 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 530, 6920]) square_shift (0, -1) (0, -1) squareRow361 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 662, 8636]) square_shift (0, 3) (0, 0) squareRow352 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 792, 10286]) square_shift (1, 0) (0, 0) squareRow394 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 76, 904, 11664]) square_shift (1, 3) (0, 0) squareRow423 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1034, 13314]) square_shift (2, 1) (0, 0) squareRow426 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1166, 15028]) square_shift (2, 3) (0, 0) squareRow428 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (3, 2) (0, 0) squareRow429 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow126 : Row square {(0, 0), (0, 1), (0, 2), (1, 1), (2, 0), (2, 1)} [1, 11, 132, 1712, 23820] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2178]) square_shift (-1, 0) (-1, 0) squareRow886 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 290, 3954]) square_shift (-1, 1) (-1, 1) squareRow789 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 35, 446, 6132]) square_shift (-1, 2) (-1, 2) squareRow739 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 624, 8706]) square_shift (0, -1) (0, -1) squareRow362 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 804, 11352]) square_shift (0, 3) (0, 0) squareRow356 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 934, 13002]) square_shift (1, 0) (0, 0) squareRow396 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1066, 14712]) square_shift (1, 2) (0, 0) squareRow425 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1244, 17286]) square_shift (2, -1) (0, 0) squareRow430 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1400, 19462]) square_shift (2, 2) (0, 0) squareRow431 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1556, 21640]) square_shift (3, 0) (0, 0) squareRow432 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1712, 23820]) square_shift (3, 1) (0, 0) squareRow433 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow127 : Row square {(0, 0), (0, 1), (0, 2), (1, 1), (2, 1), (2, 2)} [1, 11, 132, 1712, 23820] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (2, 1), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2178]) square_shift (-1, 0) (-1, 0) squareRow887 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 290, 3954]) square_shift (-1, 1) (-1, 1) squareRow790 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 35, 446, 6132]) square_shift (-1, 2) (-1, 2) squareRow740 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 626, 8778]) square_shift (0, -1) (0, -1) squareRow363 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 804, 11352]) square_shift (0, 3) (0, 0) squareRow357 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 936, 13062]) square_shift (1, 0) (0, 0) squareRow398 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1066, 14712]) square_shift (1, 2) (0, 0) squareRow426 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1222, 16888]) square_shift (2, 0) (0, 0) squareRow431 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1400, 19462]) square_shift (2, 3) (0, 0) squareRow434 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1556, 21642]) square_shift (3, 1) (0, 0) squareRow435 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1712, 23820]) square_shift (3, 2) (0, 0) squareRow436 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow128 : Row square {(0, 0), (0, 1), (0, 2), (1, 1), (2, 1), (3, 1)} [1, 12, 154, 2114, 30954] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (2, 1), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2652]) square_shift (-1, 0) (-1, 0) squareRow888 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4836]) square_shift (-1, 1) (-1, 1) squareRow791 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 38, 516, 7488]) square_shift (-1, 2) (-1, 2) squareRow741 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 722, 10680]) square_shift (0, -1) (0, -1) squareRow364 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 66, 928, 13872]) square_shift (0, 3) (0, 0) squareRow358 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1082, 15984]) square_shift (1, 0) (0, 0) squareRow399 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1236, 18096]) square_shift (1, 2) (0, 0) squareRow427 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1392, 20276]) square_shift (2, 0) (0, 0) squareRow433 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1548, 22456]) square_shift (2, 2) (0, 0) squareRow435 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1728, 25108]) square_shift (3, 0) (0, 0) squareRow437 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1908, 27760]) square_shift (3, 2) (0, 0) squareRow438 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2114, 30954]) square_shift (4, 1) (0, 0) squareRow439 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow129 : Row square {(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (1, 4)} [1, 12, 154, 2112, 30864] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (1, 4)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow889 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4832]) square_shift (-1, 1) (-1, 1) squareRow792 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 38, 516, 7482]) square_shift (-1, 2) (-1, 2) squareRow742 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 722, 10674]) square_shift (0, -1) (0, -1) squareRow365 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 876, 12786]) square_shift (0, 3) (0, 0) squareRow359 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1056, 15432]) square_shift (0, 4) (0, 0) squareRow371 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1236, 18078]) square_shift (1, 0) (0, 0) squareRow400 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1390, 20190]) square_shift (1, 1) (0, 0) squareRow421 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 116, 1596, 23382]) square_shift (1, 5) (0, 0) squareRow440 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1776, 26032]) square_shift (2, 2) (0, 0) squareRow441 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1932, 28214]) square_shift (2, 3) (0, 0) squareRow442 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30864]) square_shift (2, 4) (0, 0) squareRow443 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow130 : Row square {(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (2, 2)} [1, 11, 132, 1714, 23906] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2180]) square_shift (-1, 0) (-1, 0) squareRow890 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 290, 3958]) square_shift (-1, 1) (-1, 1) squareRow793 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 35, 446, 6140]) square_shift (-1, 2) (-1, 2) squareRow743 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 626, 8790]) square_shift (0, -1) (0, -1) squareRow366 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 780, 10900]) square_shift (0, 3) (0, 0) squareRow360 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 934, 13010]) square_shift (1, 0) (0, 0) squareRow402 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 82, 1046, 14388]) square_shift (1, 1) (0, 0) squareRow423 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1226, 17038]) square_shift (1, 4) (0, 0) squareRow441 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19148]) square_shift (2, 1) (0, 0) squareRow444 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534, 21256]) square_shift (2, 3) (0, 0) squareRow445 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23906]) square_shift (3, 2) (0, 0) squareRow446 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow131 : Row square {(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (2, 3)} [1, 11, 132, 1714, 23912] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 2), (1, 3), (2, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2180]) square_shift (-1, 0) (-1, 0) squareRow891 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 290, 3958]) square_shift (-1, 1) (-1, 1) squareRow794 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 35, 446, 6140]) square_shift (-1, 2) (-1, 2) squareRow744 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 626, 8790]) square_shift (0, -1) (0, -1) squareRow367 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 780, 10902]) square_shift (0, 3) (0, 0) squareRow361 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 936, 13078]) square_shift (1, 0) (0, 0) squareRow403 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1068, 14792]) square_shift (1, 1) (0, 0) squareRow424 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1224, 16974]) square_shift (1, 4) (0, 0) squareRow442 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1378, 19082]) square_shift (2, 2) (0, 0) squareRow445 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534, 21262]) square_shift (2, 4) (0, 0) squareRow447 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23912]) square_shift (3, 3) (0, 0) squareRow448 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow132 : Row square {(0, 0), (0, 1), (0, 2), (1, 2), (2, 1), (2, 2)} [1, 12, 152, 2040, 29026] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 2), (2, 1), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2572]) square_shift (-1, 0) (-1, 0) squareRow892 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 332, 4682]) square_shift (-1, 1) (-1, 1) squareRow795 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 38, 510, 7256]) square_shift (-1, 2) (-1, 2) squareRow745 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 714, 10362]) square_shift (0, -1) (0, -1) squareRow368 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 65, 892, 12936]) square_shift (0, 3) (0, 0) squareRow362 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1044, 14974]) square_shift (1, 0) (0, 0) squareRow408 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 88, 1174, 16624]) square_shift (1, 1) (0, 0) squareRow426 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 100, 1328, 18734]) square_shift (1, 3) (0, 0) squareRow444 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 113, 1506, 21304]) square_shift (2, 0) (0, 0) squareRow449 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 126, 1684, 23878]) square_shift (2, 3) (0, 0) squareRow450 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 139, 1862, 26452]) square_shift (3, 1) (0, 0) squareRow451 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 152, 2040, 29026]) square_shift (3, 2) (0, 0) squareRow452 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow133 : Row square {(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 3)} [1, 12, 154, 2110, 30768] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2648]) square_shift (-1, 0) (-1, 0) squareRow893 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4828]) square_shift (-1, 1) (-1, 1) squareRow796 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 38, 516, 7478]) square_shift (-1, 2) (-1, 2) squareRow746 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 722, 10668]) square_shift (0, -1) (0, -1) squareRow369 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 65, 902, 13314]) square_shift (0, 3) (0, 0) squareRow363 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1080, 15886]) square_shift (1, 0) (0, 0) squareRow409 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 89, 1212, 17600]) square_shift (1, 1) (0, 0) squareRow428 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 101, 1366, 19708]) square_shift (1, 3) (0, 0) squareRow445 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1544, 22282]) square_shift (2, 1) (0, 0) squareRow450 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 128, 1750, 25470]) square_shift (2, 4) (0, 0) squareRow453 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1930, 28120]) square_shift (3, 2) (0, 0) squareRow454 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2110, 30768]) square_shift (3, 3) (0, 0) squareRow455 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow134 : Row square {(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (3, 2)} [1, 13, 178, 2574, 39312] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (3, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3190]) square_shift (-1, 0) (-1, 0) squareRow894 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5840]) square_shift (-1, 1) (-1, 1) squareRow797 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 41, 592, 9032]) square_shift (-1, 2) (-1, 2) squareRow747 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 56, 826, 12842]) square_shift (0, -1) (0, -1) squareRow370 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 70, 1032, 16034]) square_shift (0, 3) (0, 0) squareRow364 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 84, 1236, 19140]) square_shift (1, 0) (0, 0) squareRow410 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 96, 1390, 21252]) square_shift (1, 1) (0, 0) squareRow429 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 109, 1570, 23902]) square_shift (1, 3) (0, 0) squareRow446 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 122, 1748, 26476]) square_shift (2, 1) (0, 0) squareRow452 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 135, 1928, 29126]) square_shift (2, 3) (0, 0) squareRow454 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 149, 2134, 32312]) square_shift (3, 1) (0, 0) squareRow456 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 163, 2340, 35502]) square_shift (3, 3) (0, 0) squareRow457 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 178, 2574, 39312]) square_shift (4, 2) (0, 0) squareRow458 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow135 : Row square {(0, 0), (0, 1), (0, 3), (1, 1), (1, 2), (1, 3)} [1, 11, 132, 1710, 23746] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 3), (1, 1), (1, 2), (1, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2176]) square_shift (-1, 0) (-1, 0) squareRow895 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 310, 4286]) square_shift (-1, 1) (-1, 1) squareRow798 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 488, 6860]) square_shift (-1, 3) (-1, 3) squareRow701 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 50, 668, 9506]) square_shift (0, -1) (0, -1) squareRow371 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 798, 11156]) square_shift (0, 2) (0, 0) squareRow350 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 954, 13332]) square_shift (0, 4) (0, 0) squareRow459 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 85, 1108, 15438]) square_shift (1, 0) (0, 0) squareRow460 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 97, 1264, 17616]) square_shift (1, 4) (0, 0) squareRow461 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 109, 1420, 19794]) square_shift (2, 1) (0, 0) squareRow462 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1554, 21568]) square_shift (2, 2) (0, 0) squareRow463 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1710, 23746]) square_shift (2, 3) (0, 0) squareRow464 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow136 : Row square {(0, 0), (0, 1), (1, -3), (1, -2), (1, -1), (1, 0)} [1, 12, 154, 2112, 30864] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, -3), (1, -2), (1, -1), (1, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow896 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 26, 360, 5300]) square_shift (-1, 1) (-1, 1) squareRow799 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 39, 540, 7950]) square_shift (0, -3) (0, -3) squareRow668 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 51, 696, 10128]) square_shift (0, -2) (0, -2) squareRow643 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 63, 850, 12240]) square_shift (0, -1) (0, -1) squareRow373 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1056, 15432]) square_shift (0, 2) (0, 0) squareRow372 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 91, 1262, 18624]) square_shift (1, -4) (0, 0) squareRow466 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 104, 1440, 21198]) square_shift (1, 1) (0, 0) squareRow467 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 117, 1620, 23848]) square_shift (2, -3) (0, 0) squareRow468 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1776, 26030]) square_shift (2, -2) (0, 0) squareRow469 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1932, 28212]) square_shift (2, -1) (0, 0) squareRow470 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30864]) square_shift (2, 0) (0, 0) squareRow471 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow137 : Row square {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (1, 1)} [1, 11, 130, 1650, 22426] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (1, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2110]) square_shift (-1, 0) (-1, 0) squareRow897 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 308, 4222]) square_shift (-1, 1) (-1, 1) squareRow800 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 462, 6328]) square_shift (0, -2) (0, -2) squareRow644 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 47, 592, 7978]) square_shift (0, -1) (0, -1) squareRow378 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 746, 10090]) square_shift (0, 2) (0, 0) squareRow373 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 924, 12664]) square_shift (1, -3) (0, 0) squareRow467 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1078, 14776]) square_shift (1, 2) (0, 0) squareRow472 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1232, 16886]) square_shift (2, -2) (0, 0) squareRow473 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1364, 18600]) square_shift (2, -1) (0, 0) squareRow474 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 118, 1496, 20314]) square_shift (2, 0) (0, 0) squareRow475 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1650, 22426]) square_shift (2, 1) (0, 0) squareRow476 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow138 : Row square {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2)} [1, 11, 132, 1714, 23912] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2180]) square_shift (-1, 0) (-1, 0) squareRow898 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 312, 4360]) square_shift (-1, 1) (-1, 1) squareRow801 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 468, 6538]) square_shift (0, -2) (0, -2) squareRow645 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 47, 600, 8252]) square_shift (0, -1) (0, -1) squareRow379 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 780, 10902]) square_shift (0, 2) (0, 0) squareRow375 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 936, 13084]) square_shift (1, -3) (0, 0) squareRow469 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1090, 15194]) square_shift (1, 1) (0, 0) squareRow473 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1246, 17374]) square_shift (2, -3) (0, 0) squareRow477 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1378, 19086]) square_shift (2, -1) (0, 0) squareRow478 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534, 21264]) square_shift (2, 0) (0, 0) squareRow479 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23912]) square_shift (3, -2) (0, 0) squareRow480 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow139 : Row square {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -1)} [1, 10, 112, 1378, 18394] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 134, 1778]) square_shift (-1, 0) (-1, 0) squareRow899 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 268, 3556]) square_shift (-1, 1) (-1, 1) squareRow802 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 402, 5330]) square_shift (0, -2) (0, -2) squareRow646 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 43, 514, 6708]) square_shift (0, -1) (0, -1) squareRow380 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 670, 8890]) square_shift (0, 2) (0, 0) squareRow376 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 826, 11072]) square_shift (1, -3) (0, 0) squareRow470 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 958, 12786]) square_shift (1, 1) (0, 0) squareRow474 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1090, 14498]) square_shift (2, -2) (0, 0) squareRow478 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 100, 1222, 16212]) square_shift (2, 0) (0, 0) squareRow481 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1378, 18394]) square_shift (3, -1) (0, 0) squareRow482 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow140 : Row square {(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, 0)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, -2), (1, -1), (1, 0), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2182]) square_shift (-1, 0) (-1, 0) squareRow900 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 312, 4364]) square_shift (-1, 1) (-1, 1) squareRow803 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 468, 6542]) square_shift (0, -2) (0, -2) squareRow647 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 47, 600, 8258]) square_shift (0, -1) (0, -1) squareRow381 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 60, 780, 10908]) square_shift (0, 2) (0, 0) squareRow377 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 960, 13560]) square_shift (1, -3) (0, 0) squareRow471 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1092, 15274]) square_shift (1, 1) (0, 0) squareRow475 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1248, 17452]) square_shift (2, -2) (0, 0) squareRow479 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19166]) square_shift (2, -1) (0, 0) squareRow481 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536, 21344]) square_shift (2, 1) (0, 0) squareRow483 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (3, 0) (0, 0) squareRow484 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow141 : Row square {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1716]) square_shift (-1, 0) (-1, 0) squareRow901 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 264, 3432]) square_shift (-1, 1) (-1, 1) squareRow804 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 394, 5082]) square_shift (0, -1) (0, -1) squareRow391 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 524, 6732]) square_shift (0, 2) (0, 0) squareRow378 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 678, 8844]) square_shift (1, -2) (0, 0) squareRow472 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 68, 832, 10956]) square_shift (1, 3) (0, 0) squareRow486 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 79, 964, 12670]) square_shift (2, -1) (0, 0) squareRow487 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 89, 1076, 14048]) square_shift (2, 0) (0, 0) squareRow488 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1188, 15426]) square_shift (2, 1) (0, 0) squareRow489 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (2, 2) (0, 0) squareRow490 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow142 : Row square {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1)} [1, 10, 110, 1318, 17066] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1714]) square_shift (-1, 0) (-1, 0) squareRow902 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 264, 3428]) square_shift (-1, 1) (-1, 1) squareRow805 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 394, 5078]) square_shift (0, -1) (0, -1) squareRow392 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 526, 6792]) square_shift (0, 2) (0, 0) squareRow379 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 658, 8506]) square_shift (1, -2) (0, 0) squareRow474 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 790, 10220]) square_shift (1, 2) (0, 0) squareRow487 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 922, 11932]) square_shift (2, -2) (0, 0) squareRow491 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1032, 13248]) square_shift (2, 0) (0, 0) squareRow492 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1164, 14958]) square_shift (2, 1) (0, 0) squareRow493 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1318, 17066]) square_shift (3, -1) (0, 0) squareRow494 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow143 : Row square {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 0)} [1, 9, 92, 1042, 12892] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 112, 1378]) square_shift (-1, 0) (-1, 0) squareRow903 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 20, 224, 2756]) square_shift (-1, 1) (-1, 1) squareRow806 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 30, 334, 4074]) square_shift (0, -1) (0, -1) squareRow393 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 40, 446, 5452]) square_shift (0, 2) (0, 0) squareRow380 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 51, 578, 7166]) square_shift (1, -2) (0, 0) squareRow475 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 61, 690, 8544]) square_shift (1, 2) (0, 0) squareRow488 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 71, 800, 9860]) square_shift (2, -1) (0, 0) squareRow492 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 81, 910, 11178]) square_shift (2, 1) (0, 0) squareRow495 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 92, 1042, 12892]) square_shift (3, 0) (0, 0) squareRow496 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow144 : Row square {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 1)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1716]) square_shift (-1, 0) (-1, 0) squareRow904 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 264, 3432]) square_shift (-1, 1) (-1, 1) squareRow807 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 394, 5082]) square_shift (0, -1) (0, -1) squareRow394 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 526, 6798]) square_shift (0, 2) (0, 0) squareRow381 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 680, 8910]) square_shift (1, -2) (0, 0) squareRow476 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 792, 10288]) square_shift (1, 2) (0, 0) squareRow489 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 924, 11998]) square_shift (2, -1) (0, 0) squareRow493 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1034, 13316]) square_shift (2, 0) (0, 0) squareRow495 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1166, 15030]) square_shift (2, 2) (0, 0) squareRow497 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (3, 1) (0, 0) squareRow498 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow145 : Row square {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1)} [1, 10, 112, 1376, 18320] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 134, 1778]) square_shift (-1, 0) (-1, 0) squareRow905 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 268, 3554]) square_shift (-1, 1) (-1, 1) squareRow808 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 400, 5268]) square_shift (0, -1) (0, -1) squareRow395 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 556, 7448]) square_shift (0, 2) (0, 0) squareRow386 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 688, 9160]) square_shift (1, -2) (0, 0) squareRow478 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 820, 10872]) square_shift (1, 1) (0, 0) squareRow491 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 79, 976, 13052]) square_shift (2, -3) (0, 0) squareRow499 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 90, 1108, 14766]) square_shift (2, 0) (0, 0) squareRow500 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 101, 1242, 16542]) square_shift (3, -2) (0, 0) squareRow501 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1376, 18320]) square_shift (3, -1) (0, 0) squareRow502 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow146 : Row square {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0)} [1, 10, 110, 1318, 17066] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1714]) square_shift (-1, 0) (-1, 0) squareRow906 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 264, 3426]) square_shift (-1, 1) (-1, 1) squareRow809 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 394, 5076]) square_shift (0, -1) (0, -1) squareRow396 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 548, 7184]) square_shift (0, 2) (0, 0) squareRow387 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 56, 680, 8898]) square_shift (1, -2) (0, 0) squareRow481 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 790, 10214]) square_shift (1, 1) (0, 0) squareRow492 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 922, 11928]) square_shift (2, -2) (0, 0) squareRow500 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 88, 1054, 13638]) square_shift (2, 1) (0, 0) squareRow503 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1186, 15352]) square_shift (3, -1) (0, 0) squareRow504 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1318, 17066]) square_shift (3, 0) (0, 0) squareRow505 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow147 : Row square {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1)} [1, 11, 132, 1714, 23912] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2182]) square_shift (-1, 0) (-1, 0) squareRow907 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 312, 4362]) square_shift (-1, 1) (-1, 1) squareRow810 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 466, 6474]) square_shift (0, -1) (0, -1) squareRow397 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 646, 9124]) square_shift (0, 2) (0, 0) squareRow388 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 61, 802, 11306]) square_shift (1, -2) (0, 0) squareRow482 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 956, 13414]) square_shift (1, 1) (0, 0) squareRow494 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1090, 15192]) square_shift (2, -2) (0, 0) squareRow502 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1222, 16906]) square_shift (2, 0) (0, 0) squareRow504 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1378, 19086]) square_shift (3, -2) (0, 0) squareRow506 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534, 21262]) square_shift (3, 0) (0, 0) squareRow507 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23912]) square_shift (4, -1) (0, 0) squareRow508 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow148 : Row square {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (2, 1)} [1, 10, 112, 1374, 18236] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 134, 1776]) square_shift (-1, 0) (-1, 0) squareRow908 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 268, 3550]) square_shift (-1, 1) (-1, 1) squareRow811 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 400, 5260]) square_shift (0, -1) (0, -1) squareRow398 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 45, 554, 7370]) square_shift (0, 2) (0, 0) squareRow389 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 57, 710, 9548]) square_shift (1, -2) (0, 0) squareRow483 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 67, 820, 10866]) square_shift (1, 1) (0, 0) squareRow495 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 78, 952, 12576]) square_shift (2, -1) (0, 0) squareRow503 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 90, 1106, 14686]) square_shift (2, 2) (0, 0) squareRow509 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 101, 1240, 16462]) square_shift (3, 0) (0, 0) squareRow510 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 112, 1374, 18236]) square_shift (3, 1) (0, 0) squareRow511 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow149 : Row square {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (3, 0)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 156, 2184]) square_shift (-1, 0) (-1, 0) squareRow909 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 312, 4366]) square_shift (-1, 1) (-1, 1) squareRow812 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 466, 6478]) square_shift (0, -1) (0, -1) squareRow399 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 49, 646, 9128]) square_shift (0, 2) (0, 0) squareRow390 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 62, 826, 11778]) square_shift (1, -2) (0, 0) squareRow484 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 73, 958, 13492]) square_shift (1, 1) (0, 0) squareRow496 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1090, 15206]) square_shift (2, -1) (0, 0) squareRow505 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1224, 16982]) square_shift (2, 1) (0, 0) squareRow510 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19160]) square_shift (3, -1) (0, 0) squareRow512 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1536, 21342]) square_shift (3, 1) (0, 0) squareRow513 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (4, 0) (0, 0) squareRow514 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow150 : Row square {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3)} [1, 11, 130, 1650, 22426] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (1, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 154, 2112]) square_shift (-1, 0) (-1, 0) squareRow910 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 24, 308, 4222]) square_shift (-1, 1) (-1, 1) squareRow813 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 36, 462, 6334]) square_shift (0, -1) (0, -1) squareRow421 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 47, 592, 7984]) square_shift (0, 2) (0, 0) squareRow391 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 746, 10090]) square_shift (0, 3) (0, 0) squareRow460 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 900, 12202]) square_shift (1, -1) (0, 0) squareRow486 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 84, 1078, 14776]) square_shift (1, 4) (0, 0) squareRow516 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1232, 16888]) square_shift (2, 0) (0, 0) squareRow517 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1364, 18602]) square_shift (2, 1) (0, 0) squareRow518 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 118, 1496, 20316]) square_shift (2, 2) (0, 0) squareRow519 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1650, 22426]) square_shift (2, 3) (0, 0) squareRow520 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow151 : Row square {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0)} [1, 10, 110, 1320, 17140] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1716]) square_shift (-1, 0) (-1, 0) squareRow911 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 264, 3432]) square_shift (-1, 1) (-1, 1) squareRow814 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 396, 5148]) square_shift (0, -1) (0, -1) squareRow422 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 526, 6798]) square_shift (0, 2) (0, 0) squareRow392 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 54, 638, 8176]) square_shift (1, -1) (0, 0) squareRow488 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 792, 10288]) square_shift (1, 3) (0, 0) squareRow517 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 924, 12002]) square_shift (2, -1) (0, 0) squareRow521 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1034, 13320]) square_shift (2, 1) (0, 0) squareRow522 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1166, 15030]) square_shift (2, 2) (0, 0) squareRow523 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1320, 17140]) square_shift (3, 0) (0, 0) squareRow524 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow152 : Row square {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1)} [1, 9, 92, 1042, 12892] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 112, 1378]) square_shift (-1, 0) (-1, 0) squareRow912 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 20, 224, 2756]) square_shift (-1, 1) (-1, 1) squareRow815 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 30, 336, 4134]) square_shift (0, -1) (0, -1) squareRow423 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 40, 446, 5452]) square_shift (0, 2) (0, 0) squareRow393 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 50, 558, 6830]) square_shift (1, -1) (0, 0) squareRow489 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 61, 690, 8544]) square_shift (1, 3) (0, 0) squareRow518 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 71, 800, 9862]) square_shift (2, 0) (0, 0) squareRow522 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 81, 910, 11178]) square_shift (2, 2) (0, 0) squareRow525 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 92, 1042, 12892]) square_shift (3, 1) (0, 0) squareRow526 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow153 : Row square {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 2)} [1, 10, 110, 1318, 17066] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1714]) square_shift (-1, 0) (-1, 0) squareRow913 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 264, 3428]) square_shift (-1, 1) (-1, 1) squareRow816 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 396, 5142]) square_shift (0, -1) (0, -1) squareRow424 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 526, 6792]) square_shift (0, 2) (0, 0) squareRow394 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 55, 658, 8506]) square_shift (1, -1) (0, 0) squareRow490 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 790, 10220]) square_shift (1, 3) (0, 0) squareRow519 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 922, 11930]) square_shift (2, 0) (0, 0) squareRow523 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1032, 13246]) square_shift (2, 1) (0, 0) squareRow525 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 98, 1164, 14958]) square_shift (2, 3) (0, 0) squareRow527 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1318, 17066]) square_shift (3, 2) (0, 0) squareRow528 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow154 : Row square {(0, 0), (0, 1), (1, 0), (1, 1), (2, -1), (2, 0)} [1, 10, 110, 1318, 17066] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, -1), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 132, 1714]) square_shift (-1, 0) (-1, 0) squareRow914 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 22, 264, 3428]) square_shift (-1, 1) (-1, 1) squareRow817 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 33, 396, 5138]) square_shift (0, -1) (0, -1) squareRow425 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 528, 6852]) square_shift (0, 2) (0, 0) squareRow395 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 54, 638, 8168]) square_shift (1, -1) (0, 0) squareRow492 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 65, 770, 9882]) square_shift (1, 2) (0, 0) squareRow521 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 924, 11990]) square_shift (2, -2) (0, 0) squareRow529 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 88, 1054, 13640]) square_shift (2, 1) (0, 0) squareRow530 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 99, 1186, 15352]) square_shift (3, -1) (0, 0) squareRow531 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 110, 1318, 17066]) square_shift (3, 0) (0, 0) squareRow532 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

end RsaMoments.Checked
