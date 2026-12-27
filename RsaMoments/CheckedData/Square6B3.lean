module
public import RsaMoments.CheckedData.Square6B2

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem squareRow283 : Row square {(0, 0), (1, 0), (2, -1), (2, 0), (3, -2), (3, -1)} [1, 11, 132, 1714, 23912] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, -1), (2, 0), (3, -2), (3, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow1043 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4826]) square_shift (0, -1) (0, -1) squareRow618 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7006]) square_shift (0, 1) (0, 0) squareRow555 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 624, 8720]) square_shift (1, -1) (0, 0) squareRow817 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 758, 10498]) square_shift (1, 1) (0, 0) squareRow905 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 912, 12606]) square_shift (2, -2) (0, 0) squareRow967 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1068, 14788]) square_shift (2, 1) (0, 0) squareRow980 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1248, 17438]) square_shift (3, -3) (0, 0) squareRow988 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1402, 19550]) square_shift (3, 0) (0, 0) squareRow989 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1558, 21730]) square_shift (4, -2) (0, 0) squareRow990 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23912]) square_shift (4, -1) (0, 0) squareRow991 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow284 : Row square {(0, 0), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0)} [1, 11, 130, 1650, 22426] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2574]) square_shift (-1, 0) (-1, 0) squareRow1044 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 332, 4680]) square_shift (0, -1) (0, -1) squareRow619 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 486, 6790]) square_shift (0, 1) (0, 0) squareRow556 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 616, 8440]) square_shift (1, -1) (0, 0) squareRow818 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 748, 10154]) square_shift (1, 1) (0, 0) squareRow906 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 902, 12264]) square_shift (2, -2) (0, 0) squareRow970 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 82, 1034, 13978]) square_shift (2, 1) (0, 0) squareRow981 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 94, 1188, 16090]) square_shift (3, -2) (0, 0) squareRow989 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 106, 1342, 18202]) square_shift (3, 1) (0, 0) squareRow992 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 118, 1496, 20314]) square_shift (4, -1) (0, 0) squareRow993 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1650, 22426]) square_shift (4, 0) (0, 0) squareRow994 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow285 : Row square {(0, 0), (1, 0), (2, -1), (2, 0), (3, -1), (4, -1)} [1, 12, 154, 2112, 30864] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, -1), (2, 0), (3, -1), (4, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3192]) square_shift (-1, 0) (-1, 0) squareRow1045 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5838]) square_shift (0, -1) (0, -1) squareRow620 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 566, 8488]) square_shift (0, 1) (0, 0) squareRow557 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 720, 10600]) square_shift (1, -1) (0, 0) squareRow819 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 876, 12782]) square_shift (1, 1) (0, 0) squareRow907 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1056, 15432]) square_shift (2, -2) (0, 0) squareRow971 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1236, 18082]) square_shift (2, 1) (0, 0) squareRow983 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1392, 20264]) square_shift (3, -2) (0, 0) squareRow991 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1546, 22376]) square_shift (3, 0) (0, 0) squareRow993 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1726, 25026]) square_shift (4, -2) (0, 0) squareRow995 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1906, 27672]) square_shift (4, 0) (0, 0) squareRow996 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30864]) square_shift (5, -1) (0, 0) squareRow997 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow286 : Row square {(0, 0), (1, 0), (2, -1), (2, 0), (3, 0), (3, 1)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, -1), (2, 0), (3, 0), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2652]) square_shift (-1, 0) (-1, 0) squareRow1046 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4830]) square_shift (0, -1) (0, -1) squareRow621 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7012]) square_shift (0, 1) (0, 0) squareRow558 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 624, 8726]) square_shift (1, -1) (0, 0) squareRow820 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 758, 10502]) square_shift (1, 1) (0, 0) squareRow908 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 72, 938, 13152]) square_shift (2, -2) (0, 0) squareRow972 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1070, 14866]) square_shift (2, 1) (0, 0) squareRow984 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1224, 16978]) square_shift (3, -1) (0, 0) squareRow992 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1404, 19628]) square_shift (3, 2) (0, 0) squareRow998 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1560, 21812]) square_shift (4, 0) (0, 0) squareRow999 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (4, 1) (0, 0) squareRow1000 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow287 : Row square {(0, 0), (1, 0), (2, -1), (2, 0), (3, 0), (4, 0)} [1, 12, 154, 2114, 30954] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, -1), (2, 0), (3, 0), (4, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3194]) square_shift (-1, 0) (-1, 0) squareRow1047 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5842]) square_shift (0, -1) (0, -1) squareRow622 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 566, 8494]) square_shift (0, 1) (0, 0) squareRow559 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 720, 10606]) square_shift (1, -1) (0, 0) squareRow821 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 876, 12790]) square_shift (1, 1) (0, 0) squareRow909 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 78, 1082, 15980]) square_shift (2, -2) (0, 0) squareRow973 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1238, 18164]) square_shift (2, 1) (0, 0) squareRow985 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1392, 20276]) square_shift (3, -1) (0, 0) squareRow994 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1548, 22460]) square_shift (3, 1) (0, 0) squareRow999 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1728, 25108]) square_shift (4, -1) (0, 0) squareRow1001 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1908, 27760]) square_shift (4, 1) (0, 0) squareRow1002 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2114, 30954]) square_shift (5, 0) (0, 0) squareRow1003 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow288 : Row square {(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3)} [1, 13, 178, 2574, 39312] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (2, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 15, 234, 3810]) square_shift (-1, 0) (-1, 0) squareRow1048 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 29, 440, 7000]) square_shift (0, -1) (0, -1) squareRow623 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 43, 644, 10106]) square_shift (0, 1) (0, 0) squareRow560 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 56, 824, 12756]) square_shift (1, -1) (0, 0) squareRow832 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 68, 978, 14868]) square_shift (1, 1) (0, 0) squareRow910 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 81, 1156, 17442]) square_shift (1, 2) (0, 0) squareRow950 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 95, 1362, 20628]) square_shift (1, 3) (0, 0) squareRow954 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 109, 1568, 23820]) square_shift (2, -1) (0, 0) squareRow975 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 124, 1802, 27630]) square_shift (2, 4) (0, 0) squareRow1004 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 138, 2008, 30822]) square_shift (3, 0) (0, 0) squareRow1005 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 151, 2188, 33472]) square_shift (3, 1) (0, 0) squareRow1006 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 164, 2368, 36122]) square_shift (3, 2) (0, 0) squareRow1007 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 178, 2574, 39312]) square_shift (3, 3) (0, 0) squareRow1008 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow289 : Row square {(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (3, 0)} [1, 12, 154, 2112, 30858] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3192]) square_shift (-1, 0) (-1, 0) squareRow1049 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5842]) square_shift (0, -1) (0, -1) squareRow624 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 564, 8416]) square_shift (0, 1) (0, 0) squareRow561 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 720, 10598]) square_shift (1, -1) (0, 0) squareRow833 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 63, 852, 12314]) square_shift (1, 1) (0, 0) squareRow911 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1030, 14888]) square_shift (1, 2) (0, 0) squareRow951 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 88, 1186, 17070]) square_shift (2, -1) (0, 0) squareRow977 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1392, 20262]) square_shift (2, 3) (0, 0) squareRow1005 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1572, 22912]) square_shift (3, -1) (0, 0) squareRow1009 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1726, 25022]) square_shift (3, 1) (0, 0) squareRow1010 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1906, 27668]) square_shift (3, 2) (0, 0) squareRow1011 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30858]) square_shift (4, 0) (0, 0) squareRow1012 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow290 : Row square {(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (3, 1)} [1, 11, 132, 1714, 23906] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow1050 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4830]) square_shift (0, -1) (0, -1) squareRow625 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 490, 6940]) square_shift (0, 1) (0, 0) squareRow562 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 624, 8718]) square_shift (1, -1) (0, 0) squareRow834 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 58, 736, 10096]) square_shift (1, 1) (0, 0) squareRow912 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 70, 890, 12206]) square_shift (1, 2) (0, 0) squareRow952 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 82, 1046, 14388]) square_shift (2, -1) (0, 0) squareRow978 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1226, 17038]) square_shift (2, 3) (0, 0) squareRow1006 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 107, 1380, 19148]) square_shift (3, 0) (0, 0) squareRow1010 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 119, 1534, 21256]) square_shift (3, 2) (0, 0) squareRow1013 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23906]) square_shift (4, 1) (0, 0) squareRow1014 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow291 : Row square {(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (3, 2)} [1, 12, 154, 2110, 30768] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (3, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3190]) square_shift (-1, 0) (-1, 0) squareRow1051 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5838]) square_shift (0, -1) (0, -1) squareRow626 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 564, 8410]) square_shift (0, 1) (0, 0) squareRow563 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 720, 10590]) square_shift (1, -1) (0, 0) squareRow835 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 63, 852, 12304]) square_shift (1, 1) (0, 0) squareRow913 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1030, 14878]) square_shift (1, 2) (0, 0) squareRow953 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 89, 1210, 17528]) square_shift (2, -1) (0, 0) squareRow979 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1390, 20178]) square_shift (2, 3) (0, 0) squareRow1007 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 115, 1570, 22824]) square_shift (3, 0) (0, 0) squareRow1011 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1724, 24932]) square_shift (3, 1) (0, 0) squareRow1013 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1904, 27580]) square_shift (3, 3) (0, 0) squareRow1015 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2110, 30768]) square_shift (4, 2) (0, 0) squareRow1016 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow292 : Row square {(0, 0), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0)} [1, 11, 132, 1716, 23994] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2652]) square_shift (-1, 0) (-1, 0) squareRow1052 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4834]) square_shift (0, -1) (0, -1) squareRow627 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7012]) square_shift (0, 1) (0, 0) squareRow564 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 626, 8788]) square_shift (1, -1) (0, 0) squareRow836 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 758, 10502]) square_shift (1, 1) (0, 0) squareRow914 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 70, 890, 12216]) square_shift (2, -1) (0, 0) squareRow981 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1070, 14866]) square_shift (2, 2) (0, 0) squareRow1009 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 96, 1250, 17516]) square_shift (3, -2) (0, 0) squareRow1017 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1404, 19628]) square_shift (3, 1) (0, 0) squareRow1018 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1560, 21810]) square_shift (4, -1) (0, 0) squareRow1019 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1716, 23994]) square_shift (4, 0) (0, 0) squareRow1020 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow293 : Row square {(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1)} [1, 11, 130, 1650, 22426] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 178, 2574]) square_shift (-1, 0) (-1, 0) squareRow1053 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 332, 4684]) square_shift (0, -1) (0, -1) squareRow628 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 486, 6790]) square_shift (0, 1) (0, 0) squareRow565 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 618, 8504]) square_shift (1, -1) (0, 0) squareRow837 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 748, 10154]) square_shift (1, 1) (0, 0) squareRow915 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 70, 880, 11868]) square_shift (2, -1) (0, 0) squareRow984 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 82, 1034, 13978]) square_shift (2, 2) (0, 0) squareRow1010 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 94, 1188, 16090]) square_shift (3, -1) (0, 0) squareRow1018 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 106, 1342, 18202]) square_shift (3, 2) (0, 0) squareRow1021 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 118, 1496, 20314]) square_shift (4, 0) (0, 0) squareRow1022 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 130, 1650, 22426]) square_shift (4, 1) (0, 0) squareRow1023 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow294 : Row square {(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0)} [1, 12, 154, 2114, 30954] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3194]) square_shift (-1, 0) (-1, 0) squareRow1054 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5846]) square_shift (0, -1) (0, -1) squareRow629 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 566, 8494]) square_shift (0, 1) (0, 0) squareRow566 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 722, 10678]) square_shift (1, -1) (0, 0) squareRow838 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 876, 12790]) square_shift (1, 1) (0, 0) squareRow916 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1032, 14974]) square_shift (2, -1) (0, 0) squareRow985 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1238, 18164]) square_shift (2, 2) (0, 0) squareRow1012 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1394, 20348]) square_shift (3, -1) (0, 0) squareRow1020 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1548, 22460]) square_shift (3, 1) (0, 0) squareRow1022 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1728, 25112]) square_shift (4, -1) (0, 0) squareRow1024 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1908, 27760]) square_shift (4, 1) (0, 0) squareRow1025 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2114, 30954]) square_shift (5, 0) (0, 0) squareRow1026 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow295 : Row square {(0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2)} [1, 11, 132, 1714, 23912] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 13, 180, 2650]) square_shift (-1, 0) (-1, 0) squareRow1055 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 25, 336, 4830]) square_shift (0, -1) (0, -1) squareRow630 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 37, 492, 7006]) square_shift (0, 1) (0, 0) squareRow567 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 48, 626, 8784]) square_shift (1, -1) (0, 0) squareRow839 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 59, 758, 10498]) square_shift (1, 1) (0, 0) squareRow917 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 71, 914, 12680]) square_shift (2, -1) (0, 0) squareRow986 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 83, 1068, 14788]) square_shift (2, 2) (0, 0) squareRow1013 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 95, 1222, 16900]) square_shift (3, 0) (0, 0) squareRow1021 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 108, 1402, 19550]) square_shift (3, 3) (0, 0) squareRow1027 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 120, 1558, 21732]) square_shift (4, 1) (0, 0) squareRow1028 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 132, 1714, 23912]) square_shift (4, 2) (0, 0) squareRow1029 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p11 (by decide +kernel)

theorem squareRow296 : Row square {(0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1)} [1, 12, 154, 2112, 30864] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3192]) square_shift (-1, 0) (-1, 0) squareRow1056 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5842]) square_shift (0, -1) (0, -1) squareRow631 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 566, 8488]) square_shift (0, 1) (0, 0) squareRow568 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 722, 10670]) square_shift (1, -1) (0, 0) squareRow840 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 876, 12782]) square_shift (1, 1) (0, 0) squareRow918 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 77, 1056, 15432]) square_shift (2, -1) (0, 0) squareRow987 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 90, 1236, 18082]) square_shift (2, 2) (0, 0) squareRow1014 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1390, 20194]) square_shift (3, 0) (0, 0) squareRow1023 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1546, 22376]) square_shift (3, 2) (0, 0) squareRow1028 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1726, 25022]) square_shift (4, 0) (0, 0) squareRow1030 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1906, 27672]) square_shift (4, 2) (0, 0) squareRow1031 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30864]) square_shift (5, 1) (0, 0) squareRow1032 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow297 : Row square {(0, 0), (1, 0), (2, 0), (3, -2), (3, -1), (3, 0)} [1, 13, 178, 2574, 39312] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (3, -2), (3, -1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 15, 234, 3810]) square_shift (-1, 0) (-1, 0) squareRow1057 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 29, 440, 6996]) square_shift (0, -1) (0, -1) squareRow632 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 43, 646, 10186]) square_shift (0, 1) (0, 0) squareRow569 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 56, 824, 12760]) square_shift (1, -1) (0, 0) squareRow841 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 69, 1004, 15410]) square_shift (1, 1) (0, 0) squareRow919 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 83, 1208, 18516]) square_shift (2, -2) (0, 0) squareRow974 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 95, 1362, 20628]) square_shift (2, -1) (0, 0) squareRow989 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 108, 1542, 23278]) square_shift (2, 1) (0, 0) squareRow1017 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 123, 1776, 27088]) square_shift (3, -3) (0, 0) squareRow1034 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 137, 1982, 30280]) square_shift (3, 1) (0, 0) squareRow1035 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 151, 2188, 33470]) square_shift (4, -2) (0, 0) squareRow1036 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 164, 2368, 36120]) square_shift (4, -1) (0, 0) squareRow1037 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 178, 2574, 39312]) square_shift (4, 0) (0, 0) squareRow1038 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow298 : Row square {(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (3, 1)} [1, 12, 154, 2114, 30954] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3194]) square_shift (-1, 0) (-1, 0) squareRow1058 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5846]) square_shift (0, -1) (0, -1) squareRow633 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 566, 8498]) square_shift (0, 1) (0, 0) squareRow570 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 722, 10678]) square_shift (1, -1) (0, 0) squareRow842 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 878, 12858]) square_shift (1, 1) (0, 0) squareRow920 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1032, 14970]) square_shift (2, -1) (0, 0) squareRow992 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 88, 1186, 17082]) square_shift (2, 1) (0, 0) squareRow1018 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1392, 20274]) square_shift (3, -2) (0, 0) squareRow1035 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 116, 1598, 23466]) square_shift (3, 2) (0, 0) squareRow1039 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 129, 1778, 26118]) square_shift (4, -1) (0, 0) squareRow1040 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 141, 1934, 28302]) square_shift (4, 0) (0, 0) squareRow1041 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2114, 30954]) square_shift (4, 1) (0, 0) squareRow1042 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow299 : Row square {(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1)} [1, 12, 154, 2112, 30864] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3192]) square_shift (-1, 0) (-1, 0) squareRow1059 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5842]) square_shift (0, -1) (0, -1) squareRow634 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 566, 8492]) square_shift (0, 1) (0, 0) squareRow571 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 722, 10670]) square_shift (1, -1) (0, 0) squareRow843 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 878, 12852]) square_shift (1, 1) (0, 0) squareRow921 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1032, 14964]) square_shift (2, -1) (0, 0) squareRow993 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 88, 1188, 17146]) square_shift (2, 1) (0, 0) squareRow1019 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 101, 1368, 19796]) square_shift (3, -2) (0, 0) squareRow1037 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1548, 22448]) square_shift (3, 1) (0, 0) squareRow1040 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1728, 25098]) square_shift (4, -2) (0, 0) squareRow1043 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1906, 27672]) square_shift (4, 0) (0, 0) squareRow1044 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30864]) square_shift (5, -1) (0, 0) squareRow1045 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow300 : Row square {(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0)} [1, 12, 154, 2114, 30954] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3194]) square_shift (-1, 0) (-1, 0) squareRow1060 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5846]) square_shift (0, -1) (0, -1) squareRow635 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 566, 8498]) square_shift (0, 1) (0, 0) squareRow572 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 722, 10678]) square_shift (1, -1) (0, 0) squareRow844 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 878, 12862]) square_shift (1, 1) (0, 0) squareRow922 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1032, 14974]) square_shift (2, -1) (0, 0) squareRow994 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 88, 1188, 17158]) square_shift (2, 1) (0, 0) squareRow1020 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 102, 1394, 20350]) square_shift (3, -2) (0, 0) squareRow1038 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1550, 22534]) square_shift (3, 1) (0, 0) squareRow1041 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1728, 25108]) square_shift (4, -1) (0, 0) squareRow1044 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1908, 27760]) square_shift (4, 1) (0, 0) squareRow1046 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2114, 30954]) square_shift (5, 0) (0, 0) squareRow1047 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow301 : Row square {(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2)} [1, 13, 178, 2574, 39312] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 15, 234, 3810]) square_shift (-1, 0) (-1, 0) squareRow1061 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 29, 440, 7000]) square_shift (0, -1) (0, -1) squareRow636 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 43, 646, 10186]) square_shift (0, 1) (0, 0) squareRow573 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 56, 826, 12836]) square_shift (1, -1) (0, 0) squareRow845 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 69, 1004, 15410]) square_shift (1, 1) (0, 0) squareRow923 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 82, 1184, 18060]) square_shift (2, -1) (0, 0) squareRow998 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 94, 1338, 20172]) square_shift (2, 1) (0, 0) squareRow1021 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 108, 1542, 23278]) square_shift (2, 2) (0, 0) squareRow1033 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 122, 1748, 26470]) square_shift (3, -1) (0, 0) squareRow1039 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 137, 1982, 30280]) square_shift (3, 3) (0, 0) squareRow1048 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 151, 2188, 33472]) square_shift (4, 0) (0, 0) squareRow1049 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 164, 2368, 36122]) square_shift (4, 1) (0, 0) squareRow1050 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 178, 2574, 39312]) square_shift (4, 2) (0, 0) squareRow1051 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow302 : Row square {(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (4, 0)} [1, 12, 154, 2114, 30954] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (4, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3194]) square_shift (-1, 0) (-1, 0) squareRow1062 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5846]) square_shift (0, -1) (0, -1) squareRow637 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 566, 8498]) square_shift (0, 1) (0, 0) squareRow574 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 722, 10682]) square_shift (1, -1) (0, 0) squareRow846 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 878, 12862]) square_shift (1, 1) (0, 0) squareRow924 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1034, 15046]) square_shift (2, -1) (0, 0) squareRow999 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 88, 1188, 17158]) square_shift (2, 1) (0, 0) squareRow1022 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 100, 1344, 19342]) square_shift (3, -1) (0, 0) squareRow1041 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1550, 22534]) square_shift (3, 2) (0, 0) squareRow1049 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1730, 25186]) square_shift (4, -1) (0, 0) squareRow1052 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1908, 27760]) square_shift (4, 1) (0, 0) squareRow1053 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2114, 30954]) square_shift (5, 0) (0, 0) squareRow1054 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow303 : Row square {(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (4, 1)} [1, 12, 154, 2112, 30864] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (4, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 14, 206, 3192]) square_shift (-1, 0) (-1, 0) squareRow1063 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 27, 386, 5842]) square_shift (0, -1) (0, -1) squareRow638 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 40, 566, 8492]) square_shift (0, 1) (0, 0) squareRow575 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 52, 722, 10674]) square_shift (1, -1) (0, 0) squareRow847 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 64, 878, 12852]) square_shift (1, 1) (0, 0) squareRow925 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 76, 1034, 15034]) square_shift (2, -1) (0, 0) squareRow1000 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 88, 1188, 17146]) square_shift (2, 1) (0, 0) squareRow1023 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 101, 1368, 19798]) square_shift (3, -1) (0, 0) squareRow1042 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 114, 1548, 22448]) square_shift (3, 2) (0, 0) squareRow1050 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 127, 1726, 25022]) square_shift (4, 0) (0, 0) squareRow1053 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 140, 1906, 27672]) square_shift (4, 2) (0, 0) squareRow1055 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 154, 2112, 30864]) square_shift (5, 1) (0, 0) squareRow1056 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p12 (by decide +kernel)

theorem squareRow304 : Row square {(0, 0), (1, 0), (2, 0), (3, 0), (4, -1), (4, 0)} [1, 13, 178, 2576, 39416] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (3, 0), (4, -1), (4, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 15, 234, 3812]) square_shift (-1, 0) (-1, 0) squareRow1064 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 29, 440, 7004]) square_shift (0, -1) (0, -1) squareRow639 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 43, 646, 10196]) square_shift (0, 1) (0, 0) squareRow576 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 56, 826, 12848]) square_shift (1, -1) (0, 0) squareRow848 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 69, 1006, 15500]) square_shift (1, 1) (0, 0) squareRow926 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 82, 1186, 18148]) square_shift (2, -1) (0, 0) squareRow1001 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 95, 1366, 20800]) square_shift (2, 1) (0, 0) squareRow1024 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 108, 1544, 23374]) square_shift (3, -1) (0, 0) squareRow1044 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 121, 1724, 26026]) square_shift (3, 1) (0, 0) squareRow1052 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 136, 1958, 29836]) square_shift (4, -2) (0, 0) squareRow1057 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 150, 2164, 33030]) square_shift (4, 1) (0, 0) squareRow1058 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 164, 2370, 36222]) square_shift (5, -1) (0, 0) squareRow1059 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 178, 2576, 39416]) square_shift (5, 0) (0, 0) squareRow1060 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow305 : Row square {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1)} [1, 13, 178, 2576, 39416] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 15, 234, 3812]) square_shift (-1, 0) (-1, 0) squareRow1065 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 29, 440, 7004]) square_shift (0, -1) (0, -1) squareRow640 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 43, 646, 10196]) square_shift (0, 1) (0, 0) squareRow577 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 56, 826, 12848]) square_shift (1, -1) (0, 0) squareRow849 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 69, 1006, 15500]) square_shift (1, 1) (0, 0) squareRow927 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 82, 1186, 18152]) square_shift (2, -1) (0, 0) squareRow1002 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 95, 1366, 20800]) square_shift (2, 1) (0, 0) squareRow1025 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 108, 1546, 23452]) square_shift (3, -1) (0, 0) squareRow1046 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 121, 1724, 26026]) square_shift (3, 1) (0, 0) squareRow1053 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 135, 1930, 29220]) square_shift (4, -1) (0, 0) squareRow1058 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 150, 2164, 33030]) square_shift (4, 2) (0, 0) squareRow1061 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 164, 2370, 36224]) square_shift (5, 0) (0, 0) squareRow1062 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 178, 2576, 39416]) square_shift (5, 1) (0, 0) squareRow1063 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p13 (by decide +kernel)

theorem squareRow306 : Row square {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)} [1, 14, 204, 3112, 49832] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 16, 264, 4516]) square_shift (-1, 0) (-1, 0) squareRow1066 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 31, 498, 8328]) square_shift (0, -1) (0, -1) squareRow641 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 46, 732, 12140]) square_shift (0, 1) (0, 0) squareRow578 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 60, 938, 15334]) square_shift (1, -1) (0, 0) squareRow850 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 74, 1144, 18528]) square_shift (1, 1) (0, 0) squareRow928 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 88, 1350, 21722]) square_shift (2, -1) (0, 0) squareRow1003 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 102, 1556, 24916]) square_shift (2, 1) (0, 0) squareRow1026 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 116, 1762, 28110]) square_shift (3, -1) (0, 0) squareRow1047 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 130, 1968, 31304]) square_shift (3, 1) (0, 0) squareRow1054 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 144, 2174, 34498]) square_shift (4, -1) (0, 0) squareRow1060 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p11 := push (shift := fun a => shiftShape a false) (zs := [11, 158, 2380, 37692]) square_shift (4, 1) (0, 0) squareRow1062 p10 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p12 := push (shift := fun a => shiftShape a false) (zs := [12, 173, 2614, 41504]) square_shift (5, -1) (0, 0) squareRow1064 p11 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p13 := push (shift := fun a => shiftShape a false) (zs := [13, 188, 2848, 45316]) square_shift (5, 1) (0, 0) squareRow1065 p12 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p14 := push (shift := fun a => shiftShape a false) (zs := [14, 204, 3112, 49832]) square_shift (6, 0) (0, 0) squareRow1066 p13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p14 (by decide +kernel)

end RsaMoments.Checked
