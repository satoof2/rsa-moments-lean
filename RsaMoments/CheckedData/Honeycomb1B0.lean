module
public import RsaMoments.CheckedData.Honeycomb2B0

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem honeycombRow0 : Row honeycomb {(0, 0)} [1, 3, 12, 60, 360, 2472, 18912, 158544, 1437552, 13969680] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0)} : Shape)) 9
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 4, 20, 120, 824, 6304, 52848, 479184, 4656560]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow2 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 8, 40, 240, 1648, 12608, 105696, 958368, 9313120]) honeycomb_shift (0, 1) (0, 0) honeycombRow1 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 12, 60, 360, 2472, 18912, 158544, 1437552, 13969680]) honeycomb_shift (1, 0) (0, 0) honeycombRow2 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p3 (by decide +kernel)

end RsaMoments.Checked
