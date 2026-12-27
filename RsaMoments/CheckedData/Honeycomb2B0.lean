module
public import RsaMoments.CheckedData.Honeycomb3B0

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem honeycombRow1 : Row honeycomb {(0, 0), (0, 1)} [1, 4, 20, 120, 824, 6304, 52848, 479184, 4656560] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1)} : Shape)) 8
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 5, 30, 206, 1576, 13212, 119796, 1164140]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow5 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 10, 60, 412, 3152, 26424, 239592, 2328280]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow5 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 15, 90, 618, 4728, 39636, 359388, 3492420]) honeycomb_shift (1, 0) (0, 0) honeycombRow3 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 20, 120, 824, 6304, 52848, 479184, 4656560]) honeycomb_shift (1, 1) (0, 0) honeycombRow4 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p4 (by decide +kernel)

theorem honeycombRow2 : Row honeycomb {(0, 0), (1, 0)} [1, 4, 20, 120, 824, 6304, 52848, 479184, 4656560] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0)} : Shape)) 8
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 5, 30, 206, 1576, 13212, 119796, 1164140]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow6 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 10, 60, 412, 3152, 26424, 239592, 2328280]) honeycomb_shift (0, 1) (0, 0) honeycombRow3 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 15, 90, 618, 4728, 39636, 359388, 3492420]) honeycomb_shift (1, -1) (0, 0) honeycombRow5 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 20, 120, 824, 6304, 52848, 479184, 4656560]) honeycomb_shift (2, 0) (0, 0) honeycombRow6 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p4 (by decide +kernel)

end RsaMoments.Checked
