module
public import RsaMoments.CheckedData.Honeycomb4B0

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem honeycombRow3 : Row honeycomb {(0, 0), (0, 1), (1, 0)} [1, 5, 30, 206, 1576, 13212, 119796, 1164140] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0)} : Shape)) 7
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 6, 42, 324, 2712, 24396, 234324]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow14 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 12, 84, 652, 5512, 50196, 488732]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow13 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 18, 126, 980, 8312, 75996, 743140]) honeycomb_shift (1, -1) (0, 0) honeycombRow8 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 24, 166, 1278, 10762, 97896, 953640]) honeycomb_shift (1, 1) (0, 0) honeycombRow9 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 30, 206, 1576, 13212, 119796, 1164140]) honeycomb_shift (2, 0) (0, 0) honeycombRow10 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p5 (by decide +kernel)

theorem honeycombRow4 : Row honeycomb {(0, 0), (0, 1), (1, 1)} [1, 5, 30, 206, 1576, 13212, 119796, 1164140] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1)} : Shape)) 7
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 6, 42, 328, 2800, 25800, 254408]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow13 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 12, 84, 652, 5512, 50196, 488732]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow14 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 18, 124, 950, 7962, 72096, 699232]) honeycomb_shift (1, 0) (0, 0) honeycombRow9 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 24, 166, 1278, 10762, 97896, 953640]) honeycomb_shift (1, 2) (0, 0) honeycombRow11 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 30, 206, 1576, 13212, 119796, 1164140]) honeycomb_shift (2, 1) (0, 0) honeycombRow12 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p5 (by decide +kernel)

theorem honeycombRow5 : Row honeycomb {(0, 0), (1, -1), (1, 0)} [1, 5, 30, 206, 1576, 13212, 119796, 1164140] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0)} : Shape)) 7
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 6, 40, 298, 2450, 21900, 210500]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow15 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 12, 80, 596, 4900, 43800, 421000]) honeycomb_shift (0, -1) (0, -1) honeycombRow7 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 18, 122, 924, 7700, 69600, 675408]) honeycomb_shift (0, 1) (0, 0) honeycombRow8 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 24, 164, 1252, 10500, 95400, 929816]) honeycomb_shift (2, -1) (0, 0) honeycombRow13 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 30, 206, 1576, 13212, 119796, 1164140]) honeycomb_shift (2, 0) (0, 0) honeycombRow14 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p5 (by decide +kernel)

theorem honeycombRow6 : Row honeycomb {(0, 0), (1, 0), (2, 0)} [1, 5, 30, 206, 1576, 13212, 119796, 1164140] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0)} : Shape)) 7
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 6, 42, 328, 2800, 25800, 254408]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow16 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 12, 82, 626, 5250, 47700, 464908]) honeycomb_shift (0, 1) (0, 0) honeycombRow10 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 18, 124, 950, 7962, 72096, 699232]) honeycomb_shift (1, -1) (0, 0) honeycombRow14 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 24, 164, 1248, 10412, 93996, 909732]) honeycomb_shift (2, 1) (0, 0) honeycombRow15 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 30, 206, 1576, 13212, 119796, 1164140]) honeycomb_shift (3, 0) (0, 0) honeycombRow16 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p5 (by decide +kernel)

end RsaMoments.Checked
