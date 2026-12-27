module
public import RsaMoments.CheckedData.Square4B0

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem squareRow3 : Row square {(0, 0), (0, 1), (0, 2)} [1, 8, 72, 724, 8036, 97412, 1278380, 18032324] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (0, 2)} : Shape)) 7
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 9, 90, 992, 11936, 155446, 2175640]) square_shift (-1, 0) (-1, 0) squareRow22 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 17, 164, 1762, 20786, 266432, 3680298]) square_shift (-1, 1) (-1, 1) squareRow19 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 26, 254, 2754, 32722, 421878, 5855938]) square_shift (-1, 2) (-1, 2) squareRow18 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 36, 362, 4018, 48706, 639190, 9016162]) square_shift (0, -1) (0, -1) squareRow9 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 46, 470, 5282, 64690, 856502, 12176386]) square_shift (0, 3) (0, 0) squareRow9 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 55, 560, 6274, 76626, 1011948, 14352026]) square_shift (1, 0) (0, 0) squareRow10 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 63, 634, 7044, 85476, 1122934, 15856684]) square_shift (1, 1) (0, 0) squareRow11 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 72, 724, 8036, 97412, 1278380, 18032324]) square_shift (1, 2) (0, 0) squareRow12 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem squareRow4 : Row square {(0, 0), (0, 1), (1, 0)} [1, 7, 58, 548, 5780, 67076, 847264, 11550724] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 0)} : Shape)) 7
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 8, 74, 770, 8850, 110986, 1504658]) square_shift (-1, 0) (-1, 0) squareRow23 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 16, 148, 1538, 17642, 220706, 2984042]) square_shift (-1, 1) (-1, 1) squareRow20 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 24, 222, 2308, 26492, 331692, 4488700]) square_shift (0, -1) (0, -1) squareRow11 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 33, 312, 3300, 38428, 487138, 6664340]) square_shift (0, 2) (0, 0) squareRow10 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 41, 386, 4068, 47220, 596858, 8143724]) square_shift (1, -1) (0, 0) squareRow13 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 49, 458, 4788, 55140, 691818, 9375084]) square_shift (1, 1) (0, 0) squareRow14 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 58, 548, 5780, 67076, 847264, 11550724]) square_shift (2, 0) (0, 0) squareRow15 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem squareRow5 : Row square {(0, 0), (0, 1), (1, 1)} [1, 7, 58, 548, 5780, 67076, 847264, 11550724] := by
  have p0 := start (g := square) (s := ({(0, 0), (0, 1), (1, 1)} : Shape)) 7
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 8, 74, 768, 8792, 109720, 1479384]) square_shift (-1, 0) (-1, 0) squareRow24 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 16, 148, 1538, 17642, 220706, 2984042]) square_shift (-1, 1) (-1, 1) squareRow21 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 25, 238, 2530, 29578, 376152, 5159682]) square_shift (0, -1) (0, -1) squareRow12 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 33, 312, 3300, 38428, 487138, 6664340]) square_shift (0, 2) (0, 0) squareRow11 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 41, 384, 4020, 46348, 582098, 7895700]) square_shift (1, 0) (0, 0) squareRow14 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 49, 458, 4788, 55140, 691818, 9375084]) square_shift (1, 2) (0, 0) squareRow16 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 58, 548, 5780, 67076, 847264, 11550724]) square_shift (2, 1) (0, 0) squareRow17 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem squareRow6 : Row square {(0, 0), (1, -1), (1, 0)} [1, 7, 58, 548, 5780, 67076, 847264, 11550724] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, -1), (1, 0)} : Shape)) 7
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 9, 90, 992, 11936, 155446, 2175640]) square_shift (-1, 0) (-1, 0) squareRow25 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 17, 162, 1712, 19856, 250406, 3407000]) square_shift (0, -1) (0, -1) squareRow14 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 25, 236, 2480, 28648, 360126, 4886384]) square_shift (0, 1) (0, 0) squareRow13 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 34, 326, 3472, 40584, 515572, 7062024]) square_shift (1, -2) (0, 0) squareRow18 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 42, 400, 4242, 49434, 626558, 8566682]) square_shift (1, 1) (0, 0) squareRow19 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 50, 474, 5010, 58226, 736278, 10046066]) square_shift (2, -1) (0, 0) squareRow20 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 58, 548, 5780, 67076, 847264, 11550724]) square_shift (2, 0) (0, 0) squareRow21 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem squareRow7 : Row square {(0, 0), (1, 0), (1, 1)} [1, 7, 58, 548, 5780, 67076, 847264, 11550724] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (1, 1)} : Shape)) 7
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 9, 90, 992, 11936, 155446, 2175640]) square_shift (-1, 0) (-1, 0) squareRow26 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 17, 164, 1760, 20728, 265166, 3655024]) square_shift (0, -1) (0, -1) squareRow16 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 25, 236, 2480, 28648, 360126, 4886384]) square_shift (0, 1) (0, 0) squareRow14 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 33, 310, 3250, 37498, 471112, 6391042]) square_shift (1, -1) (0, 0) squareRow19 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 42, 400, 4242, 49434, 626558, 8566682]) square_shift (1, 2) (0, 0) squareRow22 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 50, 474, 5012, 58284, 737544, 10071340]) square_shift (2, 0) (0, 0) squareRow23 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 58, 548, 5780, 67076, 847264, 11550724]) square_shift (2, 1) (0, 0) squareRow24 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem squareRow8 : Row square {(0, 0), (1, 0), (2, 0)} [1, 8, 72, 724, 8036, 97412, 1278380, 18032324] := by
  have p0 := start (g := square) (s := ({(0, 0), (1, 0), (2, 0)} : Shape)) 7
  have p1 := push (shift := fun a => shiftShape a false) (zs := [1, 10, 108, 1264, 15984, 217312, 3160224]) square_shift (-1, 0) (-1, 0) squareRow27 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a false) (zs := [2, 19, 198, 2256, 27920, 372758, 5335864]) square_shift (0, -1) (0, -1) squareRow17 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a false) (zs := [3, 28, 288, 3248, 39856, 528204, 7511504]) square_shift (0, 1) (0, 0) squareRow15 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a false) (zs := [4, 36, 362, 4018, 48706, 639190, 9016162]) square_shift (1, -1) (0, 0) squareRow21 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a false) (zs := [5, 44, 436, 4788, 57556, 750176, 10520820]) square_shift (1, 1) (0, 0) squareRow23 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a false) (zs := [6, 53, 526, 5780, 69492, 905622, 12696460]) square_shift (2, -1) (0, 0) squareRow25 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a false) (zs := [7, 62, 616, 6772, 81428, 1061068, 14872100]) square_shift (2, 1) (0, 0) squareRow26 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a false) (zs := [8, 72, 724, 8036, 97412, 1278380, 18032324]) square_shift (3, 0) (0, 0) squareRow27 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

end RsaMoments.Checked
