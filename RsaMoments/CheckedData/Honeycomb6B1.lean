module
public import RsaMoments.CheckedData.Honeycomb6B0

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem honeycombRow107 : Row honeycomb {(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0)} [1, 8, 70, 658, 6578] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (4, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 88, 918]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow284 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174, 1788]) honeycomb_shift (0, 1) (0, 0) honeycombRow190 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 245, 2467]) honeycomb_shift (1, -1) (0, 0) honeycombRow250 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 316, 3150]) honeycomb_shift (2, -1) (0, 0) honeycombRow264 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 400, 3968]) honeycomb_shift (2, 1) (0, 0) honeycombRow268 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 486, 4838]) honeycomb_shift (4, -1) (0, 0) honeycombRow279 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 572, 5708]) honeycomb_shift (4, 1) (0, 0) honeycombRow281 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 658, 6578]) honeycomb_shift (5, 0) (0, 0) honeycombRow282 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow108 : Row honeycomb {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1)} [1, 8, 70, 662, 6706] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (4, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 88, 922]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow286 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174, 1798]) honeycomb_shift (0, 1) (0, 0) honeycombRow191 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 260, 2668]) honeycomb_shift (1, -1) (0, 0) honeycombRow251 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 329, 3309]) honeycomb_shift (2, 1) (0, 0) honeycombRow272 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 415, 4179]) honeycomb_shift (3, -1) (0, 0) honeycombRow281 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 486, 4866]) honeycomb_shift (3, 1) (0, 0) honeycombRow283 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 574, 5784]) honeycomb_shift (5, 0) (0, 0) honeycombRow284 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 662, 6706]) honeycomb_shift (5, 1) (0, 0) honeycombRow285 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow109 : Row honeycomb {(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)} [1, 8, 72, 704, 7360] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 90, 970]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow287 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 178, 1892]) honeycomb_shift (0, 1) (0, 0) honeycombRow192 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 266, 2810]) honeycomb_shift (1, -1) (0, 0) honeycombRow252 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 352, 3680]) honeycomb_shift (2, 1) (0, 0) honeycombRow273 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45, 438, 4550]) honeycomb_shift (3, -1) (0, 0) honeycombRow282 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 54, 526, 5468]) honeycomb_shift (4, 1) (0, 0) honeycombRow284 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 63, 614, 6390]) honeycomb_shift (5, -1) (0, 0) honeycombRow286 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 72, 704, 7360]) honeycomb_shift (6, 0) (0, 0) honeycombRow287 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

end RsaMoments.Checked
