module
public import RsaMoments.CheckedData.Square5B0

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem squareRow9 : Row square {(0, 0), (0, 1), (0, 2), (0, 3)} [1, 10, 108, 1264, 15984, 217312, 3160224] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (0, 3)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 130, 1652, 22508, 327454]) square_shift (-1, 0) (-1, 0) squareRow72 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 240, 2974, 39722, 568530]) square_shift (-1, 1) (-1, 1) squareRow63 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 31, 350, 4296, 56936, 809606]) square_shift (-1, 2) (-1, 2) squareRow59 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 42, 480, 5948, 79444, 1137060]) square_shift (-1, 3) (-1, 3) squareRow58 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 54, 632, 7992, 108656, 1580112]) square_shift (0, -1) (0, -1) squareRow28 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 66, 784, 10036, 137868, 2023164]) square_shift (0, 4) (0, 0) squareRow28 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 77, 914, 11688, 160376, 2350618]) square_shift (1, 0) (0, 0) squareRow29 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 87, 1024, 13010, 177590, 2591694]) square_shift (1, 1) (0, 0) squareRow30 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 97, 1134, 14332, 194804, 2832770]) square_shift (1, 2) (0, 0) squareRow31 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 108, 1264, 15984, 217312, 3160224]) square_shift (1, 3) (0, 0) squareRow32 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

theorem squareRow10 : Row square {(0, 0), (0, 1), (0, 2), (1, 0)} [1, 9, 90, 992, 11936, 155446, 2175640] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 0)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 110, 1322, 17214, 241046]) square_shift (-1, 0) (-1, 0) squareRow73 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 19, 202, 2366, 30172, 415136]) square_shift (-1, 1) (-1, 1) squareRow64 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 29, 312, 3686, 47312, 654256]) square_shift (-1, 2) (-1, 2) squareRow60 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 39, 422, 5008, 64526, 895332]) square_shift (0, -1) (0, -1) squareRow30 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 50, 552, 6660, 87034, 1222786]) square_shift (0, 3) (0, 0) squareRow29 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 60, 662, 7980, 104174, 1461944]) square_shift (1, -1) (0, 0) squareRow33 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 69, 752, 8970, 116044, 1615864]) square_shift (1, 1) (0, 0) squareRow34 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 79, 862, 10286, 133026, 1850760]) square_shift (1, 2) (0, 0) squareRow35 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 90, 992, 11936, 155446, 2175640]) square_shift (2, 0) (0, 0) squareRow36 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow11 : Row square {(0, 0), (0, 1), (0, 2), (1, 1)} [1, 8, 74, 770, 8850, 110986, 1504658] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 1)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 9, 92, 1044, 12958, 174090]) square_shift (-1, 0) (-1, 0) squareRow74 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 17, 168, 1860, 22646, 299530]) square_shift (-1, 1) (-1, 1) squareRow65 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 26, 260, 2904, 35604, 473620]) square_shift (-1, 2) (-1, 2) squareRow61 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 36, 370, 4226, 52818, 714696]) square_shift (0, -1) (0, -1) squareRow31 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 46, 480, 5548, 70032, 955772]) square_shift (0, 3) (0, 0) squareRow30 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 55, 570, 6538, 81902, 1109692]) square_shift (1, 0) (0, 0) squareRow34 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 64, 660, 7528, 93772, 1263612]) square_shift (1, 2) (0, 0) squareRow37 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 74, 770, 8850, 110986, 1504658]) square_shift (2, 1) (0, 0) squareRow38 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem squareRow12 : Row square {(0, 0), (0, 1), (0, 2), (1, 2)} [1, 9, 90, 992, 11936, 155446, 2175640] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2), (1, 2)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 110, 1320, 17140, 239120]) square_shift (-1, 0) (-1, 0) squareRow75 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 19, 202, 2364, 30098, 413210]) square_shift (-1, 1) (-1, 1) squareRow66 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 29, 312, 3686, 47312, 654256]) square_shift (-1, 2) (-1, 2) squareRow62 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 40, 442, 5338, 69820, 981710]) square_shift (0, -1) (0, -1) squareRow32 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 50, 552, 6660, 87034, 1222786]) square_shift (0, 3) (0, 0) squareRow31 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 60, 662, 7976, 104016, 1457682]) square_shift (1, 0) (0, 0) squareRow35 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 69, 752, 8966, 115886, 1611602]) square_shift (1, 1) (0, 0) squareRow37 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 79, 862, 10286, 133026, 1850760]) square_shift (1, 3) (0, 0) squareRow39 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 90, 992, 11936, 155446, 2175640]) square_shift (2, 2) (0, 0) squareRow40 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow13 : Row square {(0, 0), (0, 1), (1, -1), (1, 0)} [1, 8, 74, 768, 8792, 109720, 1479384] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, -1), (1, 0)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 9, 92, 1044, 12958, 174090]) square_shift (-1, 0) (-1, 0) squareRow76 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 18, 184, 2086, 25850, 346614]) square_shift (-1, 1) (-1, 1) squareRow67 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 27, 274, 3076, 37720, 500534]) square_shift (0, -1) (0, -1) squareRow34 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 37, 384, 4396, 54860, 739692]) square_shift (0, 2) (0, 0) squareRow33 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 47, 494, 5716, 72000, 978850]) square_shift (1, -2) (0, 0) squareRow41 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 56, 584, 6706, 83870, 1132770]) square_shift (1, 1) (0, 0) squareRow42 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 65, 676, 7748, 96762, 1305294]) square_shift (2, -1) (0, 0) squareRow43 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 74, 768, 8792, 109720, 1479384]) square_shift (2, 0) (0, 0) squareRow44 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem squareRow14 : Row square {(0, 0), (0, 1), (1, 0), (1, 1)} [1, 8, 72, 720, 7920, 94960, 1231360] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (1, 1)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 9, 90, 990, 11870, 153920]) square_shift (-1, 0) (-1, 0) squareRow77 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 18, 180, 1980, 23740, 307840]) square_shift (-1, 1) (-1, 1) squareRow68 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 27, 270, 2970, 35610, 461760]) square_shift (0, -1) (0, -1) squareRow37 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 36, 360, 3960, 47480, 615680]) square_shift (0, 2) (0, 0) squareRow34 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 45, 450, 4950, 59350, 769600]) square_shift (1, -1) (0, 0) squareRow42 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 54, 540, 5940, 71220, 923520]) square_shift (1, 2) (0, 0) squareRow45 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 63, 630, 6930, 83090, 1077440]) square_shift (2, 0) (0, 0) squareRow46 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 72, 720, 7920, 94960, 1231360]) square_shift (2, 1) (0, 0) squareRow47 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem squareRow15 : Row square {(0, 0), (0, 1), (1, 0), (2, 0)} [1, 9, 90, 992, 11936, 155446, 2175640] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0), (2, 0)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 110, 1322, 17214, 241076]) square_shift (-1, 0) (-1, 0) squareRow78 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 20, 220, 2642, 34354, 480234]) square_shift (-1, 1) (-1, 1) squareRow69 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 30, 330, 3964, 51568, 721280]) square_shift (0, -1) (0, -1) squareRow38 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 41, 460, 5614, 73988, 1046160]) square_shift (0, 2) (0, 0) squareRow36 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 50, 552, 6658, 86946, 1220250]) square_shift (1, -1) (0, 0) squareRow44 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 59, 642, 7648, 98816, 1374170]) square_shift (1, 1) (0, 0) squareRow46 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 69, 752, 8968, 115956, 1613290]) square_shift (2, -1) (0, 0) squareRow48 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 79, 862, 10284, 132938, 1848186]) square_shift (2, 1) (0, 0) squareRow49 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 90, 992, 11936, 155446, 2175640]) square_shift (3, 0) (0, 0) squareRow50 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow16 : Row square {(0, 0), (0, 1), (1, 1), (1, 2)} [1, 8, 74, 768, 8792, 109720, 1479384] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (1, 2)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 9, 92, 1042, 12892, 172524]) square_shift (-1, 0) (-1, 0) squareRow79 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 18, 184, 2086, 25850, 346614]) square_shift (-1, 1) (-1, 1) squareRow70 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 28, 294, 3406, 42990, 585772]) square_shift (0, -1) (0, -1) squareRow39 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 37, 384, 4396, 54860, 739692]) square_shift (0, 2) (0, 0) squareRow37 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 46, 474, 5386, 66730, 893612]) square_shift (1, 0) (0, 0) squareRow45 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 56, 584, 6706, 83870, 1132770]) square_shift (1, 3) (0, 0) squareRow51 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 65, 676, 7750, 96828, 1306860]) square_shift (2, 1) (0, 0) squareRow52 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 74, 768, 8792, 109720, 1479384]) square_shift (2, 2) (0, 0) squareRow53 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem squareRow17 : Row square {(0, 0), (0, 1), (1, 1), (2, 1)} [1, 9, 90, 992, 11936, 155446, 2175640] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1), (2, 1)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 110, 1320, 17140, 239158]) square_shift (-1, 0) (-1, 0) squareRow80 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 20, 220, 2642, 34354, 480234]) square_shift (-1, 1) (-1, 1) squareRow71 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 31, 350, 4292, 56774, 805114]) square_shift (0, -1) (0, -1) squareRow40 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 41, 460, 5614, 73988, 1046160]) square_shift (0, 2) (0, 0) squareRow38 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 50, 550, 6604, 85858, 1200080]) square_shift (1, 0) (0, 0) squareRow47 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 59, 642, 7648, 98816, 1374170]) square_shift (1, 2) (0, 0) squareRow52 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 69, 752, 8964, 115798, 1609066]) square_shift (2, 0) (0, 0) squareRow54 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 79, 862, 10284, 132938, 1848186]) square_shift (2, 2) (0, 0) squareRow55 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 90, 992, 11936, 155446, 2175640]) square_shift (3, 1) (0, 0) squareRow56 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow18 : Row square {(0, 0), (1, -2), (1, -1), (1, 0)} [1, 9, 90, 992, 11936, 155446, 2175640] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -2), (1, -1), (1, 0)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 130, 1650, 22420, 324880]) square_shift (-1, 0) (-1, 0) squareRow81 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 240, 2966, 39402, 559776]) square_shift (0, -2) (0, -2) squareRow57 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 30, 330, 3956, 51272, 713696]) square_shift (0, -1) (0, -1) squareRow42 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 40, 440, 5276, 68412, 952854]) square_shift (0, 1) (0, 0) squareRow41 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 51, 570, 6928, 90920, 1280308]) square_shift (1, -3) (0, 0) squareRow58 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 61, 680, 8250, 108134, 1521384]) square_shift (1, 1) (0, 0) squareRow59 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 71, 790, 9570, 125274, 1760504]) square_shift (2, -2) (0, 0) squareRow60 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 80, 882, 10614, 138232, 1934594]) square_shift (2, -1) (0, 0) squareRow61 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 90, 992, 11936, 155446, 2175640]) square_shift (2, 0) (0, 0) squareRow62 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow19 : Row square {(0, 0), (1, -1), (1, 0), (1, 1)} [1, 8, 74, 770, 8850, 110986, 1504658] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (1, 1)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 110, 1322, 17214, 241046]) square_shift (-1, 0) (-1, 0) squareRow82 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 19, 200, 2312, 29084, 394966]) square_shift (0, -1) (0, -1) squareRow45 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 28, 290, 3302, 40954, 548886]) square_shift (0, 1) (0, 0) squareRow42 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 38, 400, 4624, 58168, 789962]) square_shift (1, -2) (0, 0) squareRow59 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 48, 510, 5946, 75382, 1031038]) square_shift (1, 2) (0, 0) squareRow63 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 57, 602, 6990, 88340, 1205128]) square_shift (2, -1) (0, 0) squareRow64 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 65, 678, 7806, 98028, 1330568]) square_shift (2, 0) (0, 0) squareRow65 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 74, 770, 8850, 110986, 1504658]) square_shift (2, 1) (0, 0) squareRow66 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem squareRow20 : Row square {(0, 0), (1, -1), (1, 0), (2, -1)} [1, 8, 74, 768, 8792, 109720, 1479384] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, -1)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 110, 1320, 17140, 239158]) square_shift (-1, 0) (-1, 0) squareRow83 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 19, 200, 2310, 29010, 393078]) square_shift (0, -1) (0, -1) squareRow46 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 28, 292, 3352, 41902, 565602]) square_shift (0, 1) (0, 0) squareRow43 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 37, 384, 4396, 54860, 739692]) square_shift (1, -2) (0, 0) squareRow61 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 46, 476, 5440, 67818, 913782]) square_shift (1, 1) (0, 0) squareRow64 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 55, 568, 6482, 80710, 1086306]) square_shift (2, -2) (0, 0) squareRow67 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 64, 658, 7472, 92580, 1240226]) square_shift (2, 0) (0, 0) squareRow68 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 74, 768, 8792, 109720, 1479384]) square_shift (3, -1) (0, 0) squareRow69 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem squareRow21 : Row square {(0, 0), (1, -1), (1, 0), (2, 0)} [1, 8, 74, 770, 8850, 110986, 1504658] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0), (2, 0)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 110, 1322, 17214, 241076]) square_shift (-1, 0) (-1, 0) squareRow84 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 19, 200, 2312, 29084, 394996]) square_shift (0, -1) (0, -1) squareRow47 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 28, 292, 3356, 42042, 569086]) square_shift (0, 1) (0, 0) squareRow44 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 38, 402, 4678, 59256, 810132]) square_shift (1, -2) (0, 0) squareRow62 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 46, 478, 5494, 68944, 935572]) square_shift (1, 1) (0, 0) squareRow65 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 55, 568, 6484, 80814, 1089492]) square_shift (2, -1) (0, 0) squareRow68 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 64, 660, 7528, 93772, 1263582]) square_shift (2, 1) (0, 0) squareRow70 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 74, 770, 8850, 110986, 1504658]) square_shift (3, 0) (0, 0) squareRow71 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem squareRow22 : Row square {(0, 0), (1, 0), (1, 1), (1, 2)} [1, 9, 90, 992, 11936, 155446, 2175640] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (1, 2)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 130, 1650, 22420, 324880]) square_shift (-1, 0) (-1, 0) squareRow85 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 240, 2970, 39560, 564038]) square_shift (0, -1) (0, -1) squareRow51 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 30, 330, 3960, 51430, 717958]) square_shift (0, 1) (0, 0) squareRow45 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 40, 440, 5276, 68412, 952854]) square_shift (0, 2) (0, 0) squareRow57 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 50, 550, 6598, 85626, 1193930]) square_shift (1, -1) (0, 0) squareRow63 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 61, 680, 8250, 108134, 1521384]) square_shift (1, 3) (0, 0) squareRow72 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 71, 790, 9572, 125348, 1762430]) square_shift (2, 0) (0, 0) squareRow73 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 80, 882, 10616, 138306, 1936520]) square_shift (2, 1) (0, 0) squareRow74 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 90, 992, 11936, 155446, 2175640]) square_shift (2, 2) (0, 0) squareRow75 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow23 : Row square {(0, 0), (1, 0), (1, 1), (2, 0)} [1, 8, 74, 770, 8850, 110986, 1504658] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, 0)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 110, 1322, 17214, 241076]) square_shift (-1, 0) (-1, 0) squareRow86 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 19, 202, 2366, 30172, 415166]) square_shift (0, -1) (0, -1) squareRow52 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 28, 292, 3356, 42042, 569086]) square_shift (0, 1) (0, 0) squareRow46 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 36, 368, 4172, 51730, 694526]) square_shift (1, -1) (0, 0) squareRow65 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 46, 478, 5494, 68944, 935572]) square_shift (1, 2) (0, 0) squareRow73 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 55, 570, 6538, 81902, 1109662]) square_shift (2, -1) (0, 0) squareRow76 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 64, 660, 7528, 93772, 1263582]) square_shift (2, 1) (0, 0) squareRow77 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 74, 770, 8850, 110986, 1504658]) square_shift (3, 0) (0, 0) squareRow78 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem squareRow24 : Row square {(0, 0), (1, 0), (1, 1), (2, 1)} [1, 8, 74, 768, 8792, 109720, 1479384] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1), (2, 1)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 110, 1320, 17140, 239158]) square_shift (-1, 0) (-1, 0) squareRow87 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 19, 202, 2362, 30032, 411682]) square_shift (0, -1) (0, -1) squareRow53 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 28, 292, 3352, 41902, 565602]) square_shift (0, 1) (0, 0) squareRow47 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 37, 384, 4396, 54860, 739692]) square_shift (1, -1) (0, 0) squareRow66 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 46, 476, 5440, 67818, 913782]) square_shift (1, 2) (0, 0) squareRow74 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 55, 566, 6430, 79688, 1067702]) square_shift (2, 0) (0, 0) squareRow77 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 64, 658, 7472, 92580, 1240226]) square_shift (2, 2) (0, 0) squareRow79 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 74, 768, 8792, 109720, 1479384]) square_shift (3, 1) (0, 0) squareRow80 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem squareRow25 : Row square {(0, 0), (1, 0), (2, -1), (2, 0)} [1, 9, 90, 992, 11936, 155446, 2175640] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, -1), (2, 0)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 130, 1652, 22508, 327454]) square_shift (-1, 0) (-1, 0) squareRow88 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 240, 2968, 39490, 562350]) square_shift (0, -1) (0, -1) squareRow54 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 31, 350, 4288, 56630, 801470]) square_shift (0, 1) (0, 0) squareRow48 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 40, 440, 5278, 68500, 955390]) square_shift (1, -1) (0, 0) squareRow68 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 49, 532, 6322, 81458, 1129480]) square_shift (1, 1) (0, 0) squareRow76 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 60, 662, 7972, 103878, 1454360]) square_shift (2, -2) (0, 0) squareRow81 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 70, 772, 9294, 121092, 1695406]) square_shift (2, 1) (0, 0) squareRow82 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 80, 882, 10614, 138232, 1934564]) square_shift (3, -1) (0, 0) squareRow83 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 90, 992, 11936, 155446, 2175640]) square_shift (3, 0) (0, 0) squareRow84 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow26 : Row square {(0, 0), (1, 0), (2, 0), (2, 1)} [1, 9, 90, 992, 11936, 155446, 2175640] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (2, 1)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 11, 130, 1652, 22508, 327454]) square_shift (-1, 0) (-1, 0) squareRow89 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 21, 240, 2972, 39648, 566574]) square_shift (0, -1) (0, -1) squareRow55 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 31, 350, 4288, 56630, 801470]) square_shift (0, 1) (0, 0) squareRow49 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 40, 442, 5332, 69588, 975560]) square_shift (1, -1) (0, 0) squareRow70 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 49, 532, 6322, 81458, 1129480]) square_shift (1, 1) (0, 0) squareRow77 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 59, 642, 7644, 98672, 1370526]) square_shift (2, -1) (0, 0) squareRow82 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 70, 772, 9294, 121092, 1695406]) square_shift (2, 2) (0, 0) squareRow85 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 80, 882, 10616, 138306, 1936482]) square_shift (3, 0) (0, 0) squareRow86 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 90, 992, 11936, 155446, 2175640]) square_shift (3, 1) (0, 0) squareRow87 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p9 (by decide +kernel)

theorem squareRow27 : Row square {(0, 0), (1, 0), (2, 0), (3, 0)} [1, 10, 108, 1264, 15984, 217312, 3160224] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0), (3, 0)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 12, 152, 2044, 29212, 443052]) square_shift (-1, 0) (-1, 0) squareRow90 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 23, 282, 3696, 51720, 770506]) square_shift (0, -1) (0, -1) squareRow56 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 34, 412, 5348, 74228, 1097960]) square_shift (0, 1) (0, 0) squareRow50 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 44, 522, 6670, 91442, 1339036]) square_shift (1, -1) (0, 0) squareRow71 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 54, 632, 7992, 108656, 1580112]) square_shift (1, 1) (0, 0) squareRow78 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 64, 742, 9314, 125870, 1821188]) square_shift (2, -1) (0, 0) squareRow84 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 74, 852, 10636, 143084, 2062264]) square_shift (2, 1) (0, 0) squareRow86 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 85, 982, 12288, 165592, 2389718]) square_shift (3, -1) (0, 0) squareRow88 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p9 := push (shift := fun a => shiftShape a false) (zs := [9, 96, 1112, 13940, 188100, 2717172]) square_shift (3, 1) (0, 0) squareRow89 p8 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p10 := push (shift := fun a => shiftShape a false) (zs := [10, 108, 1264, 15984, 217312, 3160224]) square_shift (4, 0) (0, 0) squareRow90 p9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p10 (by decide +kernel)

end RsaMoments.Checked
