module
public import RsaMoments.CheckedData.Honeycomb5B0

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem honeycombRow7 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0)} [1, 6, 40, 298, 2450, 21900, 210500] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 6, 41, 317, 2714, 25274]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow38 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 12, 82, 634, 5428, 50548]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow38 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 19, 136, 1090, 9598, 91470]) honeycomb_shift (0, -2) (0, -2) honeycombRow20 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 26, 190, 1546, 13768, 132392]) honeycomb_shift (0, 1) (0, -1) honeycombRow17 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 33, 244, 1998, 17834, 171446]) honeycomb_shift (2, -1) (0, -1) honeycombRow19 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 40, 298, 2450, 21900, 210500]) honeycomb_shift (2, 0) (0, -1) honeycombRow18 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p6 (by decide +kernel)

theorem honeycombRow8 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0)} [1, 6, 42, 328, 2800, 25800, 254408] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 7, 54, 452, 4066, 39054]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow36 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 14, 110, 944, 8730, 86282]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow33 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 21, 164, 1400, 12900, 127204]) honeycomb_shift (0, -1) (0, -1) honeycombRow17 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 28, 218, 1856, 17070, 168126]) honeycomb_shift (1, 1) (0, 0) honeycombRow21 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 35, 274, 2348, 21734, 215354]) honeycomb_shift (2, -1) (0, 0) honeycombRow22 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 42, 328, 2800, 25800, 254408]) honeycomb_shift (2, 0) (0, 0) honeycombRow23 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p6 (by decide +kernel)

theorem honeycombRow9 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1)} [1, 6, 40, 298, 2450, 21900, 210500] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 7, 54, 452, 4066, 39054]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow34 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 14, 108, 904, 8132, 78108]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow34 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 21, 162, 1360, 12302, 119030]) honeycomb_shift (1, -1) (0, 0) honeycombRow21 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 28, 216, 1816, 16472, 159952]) honeycomb_shift (1, 2) (0, 0) honeycombRow24 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 34, 257, 2133, 19186, 185226]) honeycomb_shift (2, 0) (0, 0) honeycombRow25 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 40, 298, 2450, 21900, 210500]) honeycomb_shift (2, 1) (0, 0) honeycombRow26 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p6 (by decide +kernel)

theorem honeycombRow10 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0)} [1, 6, 40, 298, 2450, 21900, 210500] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 7, 54, 452, 4066, 39054]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow37 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 14, 108, 908, 8236, 79976]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow35 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 21, 162, 1360, 12302, 119030]) honeycomb_shift (1, -1) (0, 0) honeycombRow23 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 27, 203, 1677, 15016, 144304]) honeycomb_shift (1, 1) (0, 0) honeycombRow25 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 33, 244, 1994, 17730, 169578]) honeycomb_shift (2, 1) (0, 0) honeycombRow27 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 40, 298, 2450, 21900, 210500]) honeycomb_shift (3, 0) (0, 0) honeycombRow28 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p6 (by decide +kernel)

theorem honeycombRow11 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2)} [1, 6, 42, 328, 2800, 25800, 254408] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 7, 56, 492, 4664, 47228]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow33 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 14, 110, 944, 8730, 86282]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow36 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 21, 164, 1400, 12900, 127204]) honeycomb_shift (0, 2) (0, 0) honeycombRow20 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 28, 218, 1856, 17070, 168126]) honeycomb_shift (1, 0) (0, 0) honeycombRow24 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 35, 272, 2308, 21136, 207180]) honeycomb_shift (2, 1) (0, 0) honeycombRow29 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 42, 328, 2800, 25800, 254408]) honeycomb_shift (2, 2) (0, 0) honeycombRow30 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p6 (by decide +kernel)

theorem honeycombRow12 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1)} [1, 6, 40, 298, 2450, 21900, 210500] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 7, 54, 456, 4170, 40922]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow35 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 14, 108, 908, 8236, 79976]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow37 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 20, 149, 1225, 10950, 105250]) honeycomb_shift (1, 0) (0, 0) honeycombRow26 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 27, 203, 1677, 15016, 144304]) honeycomb_shift (1, 2) (0, 0) honeycombRow29 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 33, 244, 1994, 17730, 169578]) honeycomb_shift (2, 0) (0, 0) honeycombRow31 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 40, 298, 2450, 21900, 210500]) honeycomb_shift (3, 1) (0, 0) honeycombRow32 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p6 (by decide +kernel)

theorem honeycombRow13 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -1)} [1, 6, 42, 328, 2800, 25800, 254408] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -1)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 7, 54, 456, 4170, 40922]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow40 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 14, 108, 908, 8236, 79976]) honeycomb_shift (0, -1) (0, -1) honeycombRow19 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 21, 164, 1400, 12900, 127204]) honeycomb_shift (0, 1) (0, 0) honeycombRow22 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 28, 220, 1892, 17564, 174432]) honeycomb_shift (2, -2) (0, 0) honeycombRow33 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 35, 274, 2344, 21630, 213486]) honeycomb_shift (2, 0) (0, 0) honeycombRow34 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 42, 328, 2800, 25800, 254408]) honeycomb_shift (3, -1) (0, 0) honeycombRow35 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p6 (by decide +kernel)

theorem honeycombRow14 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, 0)} [1, 6, 42, 324, 2712, 24396, 234324] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, 0)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 7, 54, 452, 4066, 39054]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow39 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 14, 108, 904, 8132, 78108]) honeycomb_shift (0, -1) (0, -1) honeycombRow18 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 21, 162, 1356, 12198, 117162]) honeycomb_shift (0, 1) (0, 0) honeycombRow23 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 28, 216, 1808, 16264, 156216]) honeycomb_shift (2, -1) (0, 0) honeycombRow34 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 35, 270, 2260, 20330, 195270]) honeycomb_shift (2, 1) (0, 0) honeycombRow36 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 42, 324, 2712, 24396, 234324]) honeycomb_shift (3, 0) (0, 0) honeycombRow37 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p6 (by decide +kernel)

theorem honeycombRow15 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1)} [1, 6, 40, 298, 2450, 21900, 210500] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 7, 54, 456, 4170, 40922]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow41 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 13, 95, 773, 6884, 66196]) honeycomb_shift (0, 1) (0, 0) honeycombRow27 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 20, 149, 1225, 10950, 105250]) honeycomb_shift (1, -1) (0, 0) honeycombRow36 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 26, 190, 1542, 13664, 130524]) honeycomb_shift (1, 1) (0, 0) honeycombRow38 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 33, 244, 1994, 17730, 169578]) honeycomb_shift (3, 0) (0, 0) honeycombRow39 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 40, 298, 2450, 21900, 210500]) honeycomb_shift (3, 1) (0, 0) honeycombRow40 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p6 (by decide +kernel)

theorem honeycombRow16 : Row honeycomb {(0, 0), (1, 0), (2, 0), (3, 0)} [1, 6, 42, 328, 2800, 25800, 254408] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (3, 0)} : Shape)) 6
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 7, 56, 492, 4664, 47228]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow42 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 14, 110, 948, 8834, 88150]) honeycomb_shift (0, 1) (0, 0) honeycombRow28 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 21, 164, 1400, 12900, 127204]) honeycomb_shift (1, -1) (0, 0) honeycombRow37 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 28, 218, 1852, 16966, 166258]) honeycomb_shift (2, 1) (0, 0) honeycombRow39 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 35, 272, 2308, 21136, 207180]) honeycomb_shift (3, -1) (0, 0) honeycombRow41 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 42, 328, 2800, 25800, 254408]) honeycomb_shift (4, 0) (0, 0) honeycombRow42 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p6 (by decide +kernel)

end RsaMoments.Checked
