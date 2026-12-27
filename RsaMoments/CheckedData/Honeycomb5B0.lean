module
public import RsaMoments.CheckedData.Honeycomb6B1

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem honeycombRow17 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0)} [1, 7, 54, 456, 4170, 40922] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 70, 662, 6706]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow83 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 15, 125, 1136, 11124]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow84 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 22, 180, 1614, 15646]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow97 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 30, 250, 2276, 22344]) honeycomb_shift (0, 1) (0, -2) honeycombRow51 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 38, 318, 2896, 28404]) honeycomb_shift (1, -2) (0, -2) honeycombRow52 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 46, 386, 3512, 34344]) honeycomb_shift (2, -1) (0, -2) honeycombRow53 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 54, 456, 4170, 40922]) honeycomb_shift (2, 0) (0, -2) honeycombRow54 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow18 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -1)} [1, 7, 54, 452, 4066, 39054] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 7, 55, 474, 4418]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow98 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 14, 110, 948, 8836]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow99 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 22, 178, 1564, 14776]) honeycomb_shift (0, -2) (0, -2) honeycombRow53 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 30, 248, 2222, 21354]) honeycomb_shift (0, 1) (0, -1) honeycombRow45 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 38, 316, 2838, 27294]) honeycomb_shift (2, -2) (0, -1) honeycombRow49 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 46, 384, 3450, 33114]) honeycomb_shift (2, 0) (0, -1) honeycombRow47 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 54, 452, 4066, 39054]) honeycomb_shift (3, -1) (0, -1) honeycombRow50 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow19 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, 0)} [1, 7, 54, 452, 4066, 39054] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 7, 55, 474, 4418]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow99 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 14, 110, 948, 8836]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow98 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 22, 180, 1606, 15414]) honeycomb_shift (0, -2) (0, -2) honeycombRow54 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 30, 248, 2222, 21354]) honeycomb_shift (0, 1) (0, -1) honeycombRow44 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 38, 316, 2834, 27174]) honeycomb_shift (2, -1) (0, -1) honeycombRow47 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 46, 384, 3450, 33114]) honeycomb_shift (2, 1) (0, -1) honeycombRow46 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 54, 452, 4066, 39054]) honeycomb_shift (3, 0) (0, -1) honeycombRow48 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow20 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2)} [1, 7, 54, 456, 4170, 40922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 70, 662, 6706]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow83 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 15, 125, 1136, 11124]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow84 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 22, 180, 1614, 15646]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow97 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 30, 250, 2276, 22344]) honeycomb_shift (0, 3) (0, 0) honeycombRow51 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 38, 318, 2896, 28404]) honeycomb_shift (1, 0) (0, 0) honeycombRow52 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 46, 386, 3512, 34344]) honeycomb_shift (2, 1) (0, 0) honeycombRow53 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 54, 456, 4170, 40922]) honeycomb_shift (2, 2) (0, 0) honeycombRow54 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow21 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1)} [1, 7, 54, 456, 4170, 40922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 68, 616, 5940]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow88 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 138, 1274, 12518]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow85 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 206, 1894, 18578]) honeycomb_shift (0, -1) (0, -1) honeycombRow43 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 276, 2556, 25276]) honeycomb_shift (1, 2) (0, 0) honeycombRow55 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 40, 346, 3218, 31982]) honeycomb_shift (2, -1) (0, 0) honeycombRow56 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 401, 3692, 36400]) honeycomb_shift (2, 0) (0, 0) honeycombRow57 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 54, 456, 4170, 40922]) honeycomb_shift (2, 1) (0, 0) honeycombRow58 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow22 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1)} [1, 7, 56, 492, 4664, 47228] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 70, 658, 6578]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow94 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 142, 1362, 13938]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow86 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 212, 2020, 20516]) honeycomb_shift (0, -1) (0, -1) honeycombRow45 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 282, 2682, 27222]) honeycomb_shift (1, 1) (0, 0) honeycombRow56 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 40, 354, 3386, 34582]) honeycomb_shift (2, -2) (0, 0) honeycombRow59 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 48, 422, 4002, 40522]) honeycomb_shift (2, 0) (0, 0) honeycombRow60 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 56, 492, 4664, 47228]) honeycomb_shift (3, -1) (0, 0) honeycombRow61 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow23 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0)} [1, 7, 54, 452, 4066, 39054] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 68, 612, 5820]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow93 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 138, 1270, 12398]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow87 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 206, 1886, 18338]) honeycomb_shift (0, -1) (0, -1) honeycombRow44 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 31, 261, 2360, 22756]) honeycomb_shift (1, 1) (0, 0) honeycombRow57 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 329, 2976, 28696]) honeycomb_shift (2, -1) (0, 0) honeycombRow60 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 46, 384, 3450, 33114]) honeycomb_shift (2, 1) (0, 0) honeycombRow62 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 54, 452, 4066, 39054]) honeycomb_shift (3, 0) (0, 0) honeycombRow63 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow24 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)} [1, 7, 54, 456, 4170, 40922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 70, 658, 6578]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow85 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 138, 1274, 12518]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow88 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 206, 1894, 18578]) honeycomb_shift (0, 2) (0, 0) honeycombRow52 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 276, 2556, 25276]) honeycomb_shift (1, -1) (0, 0) honeycombRow55 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 331, 3034, 29798]) honeycomb_shift (2, 0) (0, 0) honeycombRow64 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 46, 386, 3508, 34216]) honeycomb_shift (2, 1) (0, 0) honeycombRow65 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 54, 456, 4170, 40922]) honeycomb_shift (2, 2) (0, 0) honeycombRow66 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow25 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)} [1, 6, 41, 317, 2714, 25274] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 7, 55, 474, 4418]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow90 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 14, 110, 948, 8836]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow89 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 21, 165, 1422, 13254]) honeycomb_shift (1, -1) (0, 0) honeycombRow57 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 28, 220, 1900, 17776]) honeycomb_shift (1, 2) (0, 0) honeycombRow64 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 34, 262, 2236, 20752]) honeycomb_shift (2, 1) (0, 0) honeycombRow67 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 41, 317, 2714, 25274]) honeycomb_shift (3, 0) (0, 0) honeycombRow68 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p6 (by decide +kernel)

theorem honeycombRow26 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 1)} [1, 6, 41, 317, 2714, 25274] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 7, 55, 474, 4418]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow89 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 14, 110, 948, 8836]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow90 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 21, 165, 1426, 13358]) honeycomb_shift (1, -1) (0, 0) honeycombRow58 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 28, 220, 1900, 17776]) honeycomb_shift (1, 2) (0, 0) honeycombRow65 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 34, 262, 2236, 20752]) honeycomb_shift (2, 0) (0, 0) honeycombRow67 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 41, 317, 2714, 25274]) honeycomb_shift (3, 1) (0, 0) honeycombRow69 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p6 (by decide +kernel)

theorem honeycombRow27 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)} [1, 6, 41, 317, 2714, 25274] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 7, 55, 474, 4418]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow95 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 14, 110, 952, 8940]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow91 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 21, 165, 1426, 13358]) honeycomb_shift (1, -1) (0, 0) honeycombRow62 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 27, 207, 1762, 16334]) honeycomb_shift (1, 1) (0, 0) honeycombRow67 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 34, 262, 2236, 20752]) honeycomb_shift (3, 0) (0, 0) honeycombRow70 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 41, 317, 2714, 25274]) honeycomb_shift (3, 1) (0, 0) honeycombRow71 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p6 (by decide +kernel)

theorem honeycombRow28 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0)} [1, 7, 54, 456, 4170, 40922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 70, 658, 6578]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow96 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 140, 1320, 13276]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow92 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 208, 1936, 19216]) honeycomb_shift (1, -1) (0, 0) honeycombRow63 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 31, 263, 2414, 23738]) honeycomb_shift (1, 1) (0, 0) honeycombRow68 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 38, 318, 2888, 28156]) honeycomb_shift (2, 1) (0, 0) honeycombRow70 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 46, 386, 3508, 34216]) honeycomb_shift (3, -1) (0, 0) honeycombRow72 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 54, 456, 4170, 40922]) honeycomb_shift (4, 0) (0, 0) honeycombRow73 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow29 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1)} [1, 7, 54, 452, 4066, 39054] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 70, 658, 6578]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow87 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 138, 1270, 12398]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow93 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 206, 1886, 18338]) honeycomb_shift (0, 2) (0, 0) honeycombRow53 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 31, 261, 2360, 22756]) honeycomb_shift (1, 0) (0, 0) honeycombRow65 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 38, 316, 2834, 27174]) honeycomb_shift (2, 0) (0, 0) honeycombRow74 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 46, 384, 3450, 33114]) honeycomb_shift (2, 2) (0, 0) honeycombRow75 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 54, 452, 4066, 39054]) honeycomb_shift (3, 1) (0, 0) honeycombRow76 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow30 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)} [1, 7, 56, 492, 4664, 47228] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 72, 704, 7360]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow86 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 142, 1362, 13938]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow94 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 212, 2020, 20516]) honeycomb_shift (0, 2) (0, 0) honeycombRow54 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 282, 2682, 27222]) honeycomb_shift (1, 0) (0, 0) honeycombRow66 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 40, 350, 3298, 33162]) honeycomb_shift (2, 1) (0, 0) honeycombRow75 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 48, 422, 4002, 40522]) honeycomb_shift (2, 3) (0, 0) honeycombRow77 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 56, 492, 4664, 47228]) honeycomb_shift (3, 2) (0, 0) honeycombRow78 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow31 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1)} [1, 6, 41, 317, 2714, 25274] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 7, 55, 478, 4522]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow91 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 14, 110, 952, 8940]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow95 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 20, 152, 1288, 11916]) honeycomb_shift (1, 0) (0, 0) honeycombRow67 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 27, 207, 1762, 16334]) honeycomb_shift (1, 2) (0, 0) honeycombRow74 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 34, 262, 2240, 20856]) honeycomb_shift (3, 0) (0, 0) honeycombRow79 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 41, 317, 2714, 25274]) honeycomb_shift (3, 1) (0, 0) honeycombRow80 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p6 (by decide +kernel)

theorem honeycombRow32 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1)} [1, 7, 54, 456, 4170, 40922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 70, 662, 6698]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow92 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 140, 1320, 13276]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow96 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 23, 195, 1798, 17798]) honeycomb_shift (1, 0) (0, 0) honeycombRow69 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 31, 263, 2414, 23738]) honeycomb_shift (1, 2) (0, 0) honeycombRow76 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 38, 318, 2888, 28156]) honeycomb_shift (2, 0) (0, 0) honeycombRow80 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 46, 386, 3508, 34216]) honeycomb_shift (3, 2) (0, 0) honeycombRow81 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 54, 456, 4170, 40922]) honeycomb_shift (4, 1) (0, 0) honeycombRow82 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow33 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1)} [1, 7, 56, 492, 4664, 47228] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 70, 662, 6706]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow104 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 138, 1278, 12646]) honeycomb_shift (0, -1) (0, -1) honeycombRow49 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 210, 1982, 20006]) honeycomb_shift (0, 1) (0, 0) honeycombRow59 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 280, 2644, 26712]) honeycomb_shift (1, -2) (0, 0) honeycombRow83 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 40, 350, 3302, 33290]) honeycomb_shift (2, 0) (0, 0) honeycombRow85 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 48, 422, 4006, 40650]) honeycomb_shift (3, -2) (0, 0) honeycombRow86 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 56, 492, 4664, 47228]) honeycomb_shift (3, -1) (0, 0) honeycombRow87 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow34 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0)} [1, 7, 54, 452, 4066, 39054] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 68, 616, 5940]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow102 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 136, 1228, 11760]) honeycomb_shift (0, -1) (0, -1) honeycombRow47 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 204, 1844, 17700]) honeycomb_shift (0, 1) (0, 0) honeycombRow60 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 274, 2502, 24278]) honeycomb_shift (2, -2) (0, 0) honeycombRow85 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 40, 342, 3118, 30218]) honeycomb_shift (2, 1) (0, 0) honeycombRow88 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 397, 3592, 34636]) honeycomb_shift (3, -1) (0, 0) honeycombRow89 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 54, 452, 4066, 39054]) honeycomb_shift (3, 0) (0, 0) honeycombRow90 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow35 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -1), (3, -1)} [1, 7, 54, 456, 4170, 40922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (3, -1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 68, 620, 6060]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow105 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 136, 1236, 12000]) honeycomb_shift (0, -1) (0, -1) honeycombRow50 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 206, 1898, 18706]) honeycomb_shift (0, 1) (0, 0) honeycombRow61 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 276, 2556, 25284]) honeycomb_shift (2, -2) (0, 0) honeycombRow87 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 331, 3030, 29702]) honeycomb_shift (2, 0) (0, 0) honeycombRow89 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 46, 386, 3508, 34224]) honeycomb_shift (3, 0) (0, 0) honeycombRow91 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 54, 456, 4170, 40922]) honeycomb_shift (4, -1) (0, 0) honeycombRow92 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow36 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, 0), (2, 1)} [1, 7, 54, 452, 4066, 39054] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (2, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 68, 616, 5940]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow101 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 136, 1232, 11880]) honeycomb_shift (0, -1) (0, -1) honeycombRow46 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 23, 191, 1706, 16298]) honeycomb_shift (0, 1) (0, 0) honeycombRow62 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 30, 246, 2180, 20716]) honeycomb_shift (1, 1) (0, 0) honeycombRow84 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 38, 314, 2796, 26656]) honeycomb_shift (2, -1) (0, 0) honeycombRow88 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 46, 382, 3408, 32476]) honeycomb_shift (3, 0) (0, 0) honeycombRow93 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 54, 452, 4066, 39054]) honeycomb_shift (3, 1) (0, 0) honeycombRow94 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow37 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, 0), (3, 0)} [1, 7, 54, 452, 4066, 39054] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (3, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 68, 616, 5940]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow103 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 136, 1232, 11880]) honeycomb_shift (0, -1) (0, -1) honeycombRow48 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 204, 1848, 17820]) honeycomb_shift (0, 1) (0, 0) honeycombRow63 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 31, 259, 2322, 22238]) honeycomb_shift (2, -1) (0, 0) honeycombRow90 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 327, 2934, 28058]) honeycomb_shift (2, 1) (0, 0) honeycombRow93 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 46, 382, 3408, 32476]) honeycomb_shift (3, -1) (0, 0) honeycombRow95 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 54, 452, 4066, 39054]) honeycomb_shift (4, 0) (0, 0) honeycombRow96 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow38 : Row honeycomb {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1)} [1, 6, 41, 317, 2714, 25274] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 7, 55, 478, 4522]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow100 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 13, 97, 814, 7498]) honeycomb_shift (0, 1) (0, 0) honeycombRow67 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 20, 152, 1288, 11916]) honeycomb_shift (1, -1) (0, 0) honeycombRow84 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 27, 207, 1766, 16438]) honeycomb_shift (1, 2) (0, 0) honeycombRow97 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 34, 262, 2240, 20856]) honeycomb_shift (3, 0) (0, 0) honeycombRow98 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 41, 317, 2714, 25274]) honeycomb_shift (3, 1) (0, 0) honeycombRow99 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p6 (by decide +kernel)

theorem honeycombRow39 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (3, 0)} [1, 7, 54, 452, 4066, 39054] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 70, 658, 6578]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow107 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 15, 125, 1132, 10996]) honeycomb_shift (0, 1) (0, 0) honeycombRow70 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 23, 193, 1744, 16816]) honeycomb_shift (1, -1) (0, 0) honeycombRow93 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 30, 248, 2218, 21234]) honeycomb_shift (1, 1) (0, 0) honeycombRow98 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 38, 316, 2834, 27174]) honeycomb_shift (3, -1) (0, 0) honeycombRow101 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 46, 384, 3450, 33114]) honeycomb_shift (3, 1) (0, 0) honeycombRow102 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 54, 452, 4066, 39054]) honeycomb_shift (4, 0) (0, 0) honeycombRow103 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow40 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (3, 1)} [1, 7, 54, 456, 4170, 40922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 1)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 70, 662, 6698]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow106 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 15, 125, 1140, 11220]) honeycomb_shift (0, 1) (0, 0) honeycombRow71 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 23, 195, 1798, 17798]) honeycomb_shift (1, -1) (0, 0) honeycombRow94 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 30, 250, 2272, 22216]) honeycomb_shift (1, 1) (0, 0) honeycombRow99 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 38, 318, 2888, 28156]) honeycomb_shift (3, 0) (0, 0) honeycombRow102 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 46, 388, 3550, 34862]) honeycomb_shift (3, 2) (0, 0) honeycombRow104 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 54, 456, 4170, 40922]) honeycomb_shift (4, 1) (0, 0) honeycombRow105 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow41 : Row honeycomb {(0, 0), (1, 0), (2, 0), (3, -1), (3, 0)} [1, 7, 54, 456, 4170, 40922] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (3, -1), (3, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 70, 662, 6706]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow108 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 138, 1282, 12766]) honeycomb_shift (0, 1) (0, 0) honeycombRow72 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 23, 193, 1756, 17184]) honeycomb_shift (1, -1) (0, 0) honeycombRow95 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 30, 248, 2234, 21706]) honeycomb_shift (2, -1) (0, 0) honeycombRow100 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 38, 316, 2850, 27646]) honeycomb_shift (2, 1) (0, 0) honeycombRow101 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 46, 386, 3512, 34344]) honeycomb_shift (4, -1) (0, 0) honeycombRow106 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 54, 456, 4170, 40922]) honeycomb_shift (4, 0) (0, 0) honeycombRow107 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow42 : Row honeycomb {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)} [1, 7, 56, 492, 4664, 47228] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)} : Shape)) 5
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 72, 704, 7360]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow109 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 142, 1366, 14066]) honeycomb_shift (0, 1) (0, 0) honeycombRow73 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 212, 2024, 20644]) honeycomb_shift (1, -1) (0, 0) honeycombRow96 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 280, 2640, 26584]) honeycomb_shift (2, 1) (0, 0) honeycombRow103 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 40, 350, 3298, 33162]) honeycomb_shift (3, -1) (0, 0) honeycombRow107 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 48, 420, 3960, 39868]) honeycomb_shift (4, 1) (0, 0) honeycombRow108 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 56, 492, 4664, 47228]) honeycomb_shift (5, 0) (0, 0) honeycombRow109 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

end RsaMoments.Checked
