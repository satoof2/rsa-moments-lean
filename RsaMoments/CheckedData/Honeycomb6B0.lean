module
public import RsaMoments.CheckedData.Honeycomb7B2

public section
namespace RsaMoments.Checked
set_option Elab.async false

theorem honeycombRow43 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0)} [1, 8, 68, 620, 6060] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -2), (1, -1), (1, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 870]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow218 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 155, 1511]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow222 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 224, 2156]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow253 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 310, 3030]) honeycomb_shift (0, 1) (0, -2) honeycombRow133 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 396, 3904]) honeycomb_shift (1, -3) (0, -2) honeycombRow137 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 465, 4549]) honeycomb_shift (2, -2) (0, -2) honeycombRow138 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 59, 534, 5190]) honeycomb_shift (2, -1) (0, -2) honeycombRow139 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 620, 6060]) honeycomb_shift (2, 0) (0, -2) honeycombRow140 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow44 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -1)} [1, 8, 68, 616, 5940] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 870]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow220 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 155, 1507]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow223 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 224, 2148]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow255 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 310, 3018]) honeycomb_shift (0, 1) (0, -2) honeycombRow135 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 379, 3659]) honeycomb_shift (1, -2) (0, -2) honeycombRow139 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 50, 448, 4300]) honeycomb_shift (2, -2) (0, -2) honeycombRow141 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 59, 532, 5118]) honeycomb_shift (2, 0) (0, -2) honeycombRow142 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 616, 5940]) honeycomb_shift (3, -1) (0, -2) honeycombRow143 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow45 : Row honeycomb {(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, 0)} [1, 8, 70, 658, 6578] := by
  have p0 := start (g := honeycomb) (s := ({(0, -2), (0, -1), (0, 0), (1, -1), (1, 0), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 88, 918]) honeycomb_shift (-1, -2) (-1, -2) honeycombRow219 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 159, 1597]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow224 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 230, 2280]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow254 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 316, 3150]) honeycomb_shift (0, 1) (0, -2) honeycombRow136 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 402, 4020]) honeycomb_shift (1, -2) (0, -2) honeycombRow140 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 486, 4838]) honeycomb_shift (2, -1) (0, -2) honeycombRow142 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 572, 5708]) honeycomb_shift (2, 1) (0, -2) honeycombRow144 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 658, 6578]) honeycomb_shift (3, 0) (0, -2) honeycombRow145 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow46 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1)} [1, 8, 68, 616, 5940] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -2), (2, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 69, 641]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow256 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 138, 1282]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow259 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 207, 1923]) honeycomb_shift (0, -2) (0, -2) honeycombRow141 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 33, 293, 2793]) honeycomb_shift (0, 1) (0, -1) honeycombRow117 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 41, 362, 3434]) honeycomb_shift (1, -2) (0, -1) honeycombRow120 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 50, 446, 4252]) honeycomb_shift (2, 0) (0, -1) honeycombRow124 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 59, 532, 5122]) honeycomb_shift (3, -2) (0, -1) honeycombRow130 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 616, 5940]) honeycomb_shift (3, -1) (0, -1) honeycombRow129 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow47 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0)} [1, 8, 68, 612, 5820] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 69, 637]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow257 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 138, 1274]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow257 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 222, 2092]) honeycomb_shift (0, -2) (0, -2) honeycombRow142 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 306, 2910]) honeycomb_shift (0, 1) (0, -1) honeycombRow115 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 390, 3728]) honeycomb_shift (2, -2) (0, -1) honeycombRow124 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 474, 4546]) honeycomb_shift (2, 1) (0, -1) honeycombRow121 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 543, 5183]) honeycomb_shift (3, -1) (0, -1) honeycombRow126 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 612, 5820]) honeycomb_shift (3, 0) (0, -1) honeycombRow125 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow48 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1)} [1, 8, 68, 616, 5940] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, -1), (3, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 69, 641]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow258 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 138, 1282]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow260 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 222, 2104]) honeycomb_shift (0, -2) (0, -2) honeycombRow143 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 308, 2974]) honeycomb_shift (0, 1) (0, -1) honeycombRow118 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 392, 3792]) honeycomb_shift (2, -2) (0, -1) honeycombRow129 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 461, 4429]) honeycomb_shift (2, 0) (0, -1) honeycombRow126 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 59, 530, 5070]) honeycomb_shift (3, 0) (0, -1) honeycombRow131 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 616, 5940]) honeycomb_shift (4, -1) (0, -1) honeycombRow132 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow49 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1)} [1, 8, 68, 616, 5940] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 69, 641]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow259 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 138, 1282]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow256 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 224, 2152]) honeycomb_shift (0, -2) (0, -2) honeycombRow144 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 33, 293, 2793]) honeycomb_shift (0, 1) (0, -1) honeycombRow114 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 41, 362, 3434]) honeycomb_shift (1, 1) (0, -1) honeycombRow119 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 50, 446, 4252]) honeycomb_shift (2, -1) (0, -1) honeycombRow121 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 59, 530, 5070]) honeycomb_shift (3, 0) (0, -1) honeycombRow123 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 616, 5940]) honeycomb_shift (3, 1) (0, -1) honeycombRow122 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow50 : Row honeycomb {(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, 0)} [1, 8, 68, 616, 5940] := by
  have p0 := start (g := honeycomb) (s := ({(0, -1), (0, 0), (1, -1), (1, 0), (2, 0), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 69, 641]) honeycomb_shift (-1, -1) (-1, -1) honeycombRow260 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 138, 1282]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow258 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 224, 2152]) honeycomb_shift (0, -2) (0, -2) honeycombRow145 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 308, 2974]) honeycomb_shift (0, 1) (0, -1) honeycombRow116 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 377, 3611]) honeycomb_shift (2, -1) (0, -1) honeycombRow125 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 461, 4429]) honeycomb_shift (2, 1) (0, -1) honeycombRow123 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 59, 530, 5070]) honeycomb_shift (3, -1) (0, -1) honeycombRow127 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 616, 5940]) honeycomb_shift (4, 0) (0, -1) honeycombRow128 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow51 : Row honeycomb {(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2)} [1, 8, 70, 662, 6698] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 88, 922]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow217 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 159, 1605]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow221 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 230, 2288]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow221 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 318, 3210]) honeycomb_shift (-1, 3) (-1, 3) honeycombRow217 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 404, 4084]) honeycomb_shift (1, 0) (0, 0) honeycombRow133 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 490, 4958]) honeycomb_shift (1, 3) (0, 0) honeycombRow134 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 576, 5828]) honeycomb_shift (2, 1) (0, 0) honeycombRow135 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 662, 6698]) honeycomb_shift (2, 2) (0, 0) honeycombRow136 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow52 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)} [1, 8, 68, 620, 6060] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 870]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow218 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 155, 1511]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow222 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 224, 2156]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow253 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 310, 3030]) honeycomb_shift (0, 3) (0, 0) honeycombRow133 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 396, 3904]) honeycomb_shift (1, -1) (0, 0) honeycombRow137 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 465, 4549]) honeycomb_shift (2, 0) (0, 0) honeycombRow138 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 59, 534, 5190]) honeycomb_shift (2, 1) (0, 0) honeycombRow139 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 620, 6060]) honeycomb_shift (2, 2) (0, 0) honeycombRow140 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow53 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1)} [1, 8, 68, 616, 5940] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 870]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow220 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 155, 1507]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow223 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 224, 2148]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow255 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 310, 3018]) honeycomb_shift (0, 3) (0, 0) honeycombRow135 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 379, 3659]) honeycomb_shift (1, 0) (0, 0) honeycombRow139 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 50, 448, 4300]) honeycomb_shift (2, 0) (0, 0) honeycombRow141 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 59, 532, 5118]) honeycomb_shift (2, 2) (0, 0) honeycombRow142 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 616, 5940]) honeycomb_shift (3, 1) (0, 0) honeycombRow143 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow54 : Row honeycomb {(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)} [1, 8, 70, 658, 6578] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 88, 918]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow219 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 159, 1597]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow224 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 230, 2280]) honeycomb_shift (-1, 2) (-1, 2) honeycombRow254 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 316, 3150]) honeycomb_shift (0, 3) (0, 0) honeycombRow136 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 402, 4020]) honeycomb_shift (1, 0) (0, 0) honeycombRow140 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 486, 4838]) honeycomb_shift (2, 1) (0, 0) honeycombRow142 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 572, 5708]) honeycomb_shift (2, 3) (0, 0) honeycombRow144 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 658, 6578]) honeycomb_shift (3, 2) (0, 0) honeycombRow145 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow55 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2)} [1, 8, 70, 662, 6698] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (1, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 870]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow225 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172, 1740]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow225 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 258, 2614]) honeycomb_shift (0, -1) (0, -1) honeycombRow110 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 344, 3488]) honeycomb_shift (0, 2) (0, 0) honeycombRow137 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45, 432, 4410]) honeycomb_shift (2, -1) (0, 0) honeycombRow147 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 503, 5093]) honeycomb_shift (2, 0) (0, 0) honeycombRow148 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 574, 5776]) honeycomb_shift (2, 1) (0, 0) honeycombRow149 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 662, 6698]) honeycomb_shift (2, 2) (0, 0) honeycombRow150 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow56 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1)} [1, 8, 70, 662, 6706] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 870]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow236 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174, 1788]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow226 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 260, 2658]) honeycomb_shift (0, -1) (0, -1) honeycombRow113 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 348, 3580]) honeycomb_shift (1, 2) (0, 0) honeycombRow147 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45, 436, 4502]) honeycomb_shift (2, -2) (0, 0) honeycombRow151 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 505, 5143]) honeycomb_shift (2, 0) (0, 0) honeycombRow152 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 576, 5830]) honeycomb_shift (2, 1) (0, 0) honeycombRow153 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 662, 6706]) honeycomb_shift (3, -1) (0, 0) honeycombRow154 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow57 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 0)} [1, 7, 55, 474, 4418] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 69, 637]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow235 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 140, 1316]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow227 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 209, 1957]) honeycomb_shift (0, -1) (0, -1) honeycombRow112 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 280, 2640]) honeycomb_shift (1, 2) (0, 0) honeycombRow148 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 40, 349, 3281]) honeycomb_shift (2, -1) (0, 0) honeycombRow152 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 405, 3777]) honeycomb_shift (2, 1) (0, 0) honeycombRow155 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 474, 4418]) honeycomb_shift (3, 0) (0, 0) honeycombRow156 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow58 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 1)} [1, 7, 55, 478, 4522] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (1, 1), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 69, 641]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow234 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 140, 1324]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow228 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 209, 1969]) honeycomb_shift (0, -1) (0, -1) honeycombRow111 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 280, 2652]) honeycomb_shift (1, 2) (0, 0) honeycombRow149 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 40, 351, 3339]) honeycomb_shift (2, -1) (0, 0) honeycombRow153 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 407, 3835]) honeycomb_shift (2, 0) (0, 0) honeycombRow155 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 478, 4522]) honeycomb_shift (3, 1) (0, 0) honeycombRow157 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow59 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1)} [1, 8, 72, 704, 7360] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -2), (2, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 88, 918]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow247 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 178, 1888]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow229 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 264, 2758]) honeycomb_shift (0, -1) (0, -1) honeycombRow117 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 352, 3680]) honeycomb_shift (1, -2) (0, 0) honeycombRow146 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45, 440, 4602]) honeycomb_shift (1, 1) (0, 0) honeycombRow151 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 54, 526, 5472]) honeycomb_shift (2, 0) (0, 0) honeycombRow158 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 63, 616, 6442]) honeycomb_shift (3, -2) (0, 0) honeycombRow159 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 72, 704, 7360]) honeycomb_shift (3, -1) (0, 0) honeycombRow160 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow60 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0)} [1, 8, 68, 616, 5940] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 84, 818]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow245 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 170, 1688]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow230 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 254, 2506]) honeycomb_shift (0, -1) (0, -1) honeycombRow115 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 323, 3147]) honeycomb_shift (1, 1) (0, 0) honeycombRow152 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 409, 4017]) honeycomb_shift (2, -2) (0, 0) honeycombRow158 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 478, 4658]) honeycomb_shift (2, 1) (0, 0) honeycombRow161 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 547, 5299]) honeycomb_shift (3, -1) (0, 0) honeycombRow162 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 616, 5940]) honeycomb_shift (3, 0) (0, 0) honeycombRow163 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow61 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1)} [1, 8, 70, 662, 6706] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, -1), (3, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 870]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow248 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174, 1792]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow231 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 260, 2662]) honeycomb_shift (0, -1) (0, -1) honeycombRow118 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 346, 3538]) honeycomb_shift (1, 1) (0, 0) honeycombRow154 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45, 434, 4456]) honeycomb_shift (2, -2) (0, 0) honeycombRow160 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 503, 5097]) honeycomb_shift (2, 0) (0, 0) honeycombRow162 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 574, 5784]) honeycomb_shift (3, 0) (0, 0) honeycombRow164 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 662, 6706]) honeycomb_shift (4, -1) (0, 0) honeycombRow165 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow62 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (2, 1)} [1, 7, 55, 474, 4418] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 69, 637]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow244 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 140, 1320]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow232 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 209, 1961]) honeycomb_shift (0, -1) (0, -1) honeycombRow114 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 31, 265, 2457]) honeycomb_shift (1, 1) (0, 0) honeycombRow155 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 334, 3098]) honeycomb_shift (2, -1) (0, 0) honeycombRow161 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 403, 3735]) honeycomb_shift (3, 0) (0, 0) honeycombRow166 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 474, 4418]) honeycomb_shift (3, 1) (0, 0) honeycombRow167 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow63 : Row honeycomb {(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (3, 0)} [1, 8, 68, 616, 5940] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, -1), (1, 0), (2, 0), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 84, 818]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow246 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 170, 1688]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow233 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 254, 2510]) honeycomb_shift (0, -1) (0, -1) honeycombRow116 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 323, 3151]) honeycomb_shift (1, 1) (0, 0) honeycombRow156 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 392, 3792]) honeycomb_shift (2, -1) (0, 0) honeycombRow163 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 461, 4429]) honeycomb_shift (2, 1) (0, 0) honeycombRow166 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 59, 530, 5070]) honeycomb_shift (3, -1) (0, 0) honeycombRow168 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 616, 5940]) honeycomb_shift (4, 0) (0, 0) honeycombRow169 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow64 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0)} [1, 7, 55, 478, 4522] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 71, 683]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow228 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 140, 1324]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow234 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 209, 1969]) honeycomb_shift (0, 2) (0, 0) honeycombRow138 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 280, 2652]) honeycomb_shift (1, -1) (0, 0) honeycombRow148 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 336, 3148]) honeycomb_shift (2, 1) (0, 0) honeycombRow170 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 407, 3835]) honeycomb_shift (2, 2) (0, 0) honeycombRow171 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 478, 4522]) honeycomb_shift (3, 0) (0, 0) honeycombRow172 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow65 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1)} [1, 7, 55, 474, 4418] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 71, 679]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow227 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 140, 1316]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow235 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 209, 1957]) honeycomb_shift (0, 2) (0, 0) honeycombRow139 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 280, 2640]) honeycomb_shift (1, -1) (0, 0) honeycombRow149 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 336, 3136]) honeycomb_shift (2, 0) (0, 0) honeycombRow170 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 405, 3777]) honeycomb_shift (2, 2) (0, 0) honeycombRow173 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 474, 4418]) honeycomb_shift (3, 1) (0, 0) honeycombRow174 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow66 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 2)} [1, 8, 70, 662, 6706] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 88, 918]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow226 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174, 1788]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow236 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 260, 2658]) honeycomb_shift (0, 2) (0, 0) honeycombRow140 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 348, 3580]) honeycomb_shift (1, -1) (0, 0) honeycombRow150 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 419, 4267]) honeycomb_shift (2, 0) (0, 0) honeycombRow171 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 488, 4908]) honeycomb_shift (2, 1) (0, 0) honeycombRow173 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 576, 5830]) honeycomb_shift (2, 3) (0, 0) honeycombRow175 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 662, 6706]) honeycomb_shift (3, 2) (0, 0) honeycombRow176 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow67 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)} [1, 6, 42, 336, 2976] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 7, 56, 496]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow237 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 14, 112, 992]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow237 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 21, 168, 1488]) honeycomb_shift (1, -1) (0, 0) honeycombRow155 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 28, 224, 1984]) honeycomb_shift (1, 2) (0, 0) honeycombRow170 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 35, 280, 2480]) honeycomb_shift (3, 0) (0, 0) honeycombRow177 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 42, 336, 2976]) honeycomb_shift (3, 1) (0, 0) honeycombRow178 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p6 (by decide +kernel)

theorem honeycombRow68 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, 0)} [1, 7, 55, 478, 4522] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 71, 683]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow239 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 142, 1366]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow238 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 211, 2007]) honeycomb_shift (1, -1) (0, 0) honeycombRow156 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 282, 2694]) honeycomb_shift (1, 2) (0, 0) honeycombRow172 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 338, 3190]) honeycomb_shift (2, 1) (0, 0) honeycombRow177 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 407, 3835]) honeycomb_shift (3, -1) (0, 0) honeycombRow179 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 478, 4522]) honeycomb_shift (4, 0) (0, 0) honeycombRow180 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow69 : Row honeycomb {(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (3, 1)} [1, 7, 55, 478, 4522] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 71, 683]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow238 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 142, 1366]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow239 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 213, 2053]) honeycomb_shift (1, -1) (0, 0) honeycombRow157 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 282, 2694]) honeycomb_shift (1, 2) (0, 0) honeycombRow174 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 338, 3190]) honeycomb_shift (2, 0) (0, 0) honeycombRow178 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 407, 3835]) honeycomb_shift (3, 2) (0, 0) honeycombRow181 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 478, 4522]) honeycomb_shift (4, 1) (0, 0) honeycombRow182 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow70 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0)} [1, 7, 55, 474, 4418] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 71, 679]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow250 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 142, 1362]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow240 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 211, 1999]) honeycomb_shift (1, -1) (0, 0) honeycombRow166 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 31, 267, 2495]) honeycomb_shift (1, 1) (0, 0) honeycombRow177 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 336, 3136]) honeycomb_shift (3, -1) (0, 0) honeycombRow184 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 405, 3777]) honeycomb_shift (3, 1) (0, 0) honeycombRow185 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 474, 4418]) honeycomb_shift (4, 0) (0, 0) honeycombRow186 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow71 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 1)} [1, 7, 55, 478, 4522] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (2, 1), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 71, 683]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow249 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 142, 1370]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow241 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 213, 2053]) honeycomb_shift (1, -1) (0, 0) honeycombRow167 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 31, 269, 2549]) honeycomb_shift (1, 1) (0, 0) honeycombRow178 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 338, 3190]) honeycomb_shift (3, 0) (0, 0) honeycombRow185 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 409, 3877]) honeycomb_shift (3, 2) (0, 0) honeycombRow187 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 478, 4522]) honeycomb_shift (4, 1) (0, 0) honeycombRow188 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow72 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (3, -1), (3, 0)} [1, 8, 68, 620, 6060] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, -1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 870]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow251 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172, 1744]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow242 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 241, 2385]) honeycomb_shift (1, -1) (0, 0) honeycombRow168 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 310, 3030]) honeycomb_shift (1, 1) (0, 0) honeycombRow179 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 379, 3675]) honeycomb_shift (2, -1) (0, 0) honeycombRow183 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 50, 448, 4316]) honeycomb_shift (2, 1) (0, 0) honeycombRow184 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 59, 534, 5190]) honeycomb_shift (4, -1) (0, 0) honeycombRow189 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 620, 6060]) honeycomb_shift (4, 0) (0, 0) honeycombRow190 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow73 : Row honeycomb {(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (4, 0)} [1, 8, 70, 662, 6706] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 0), (2, 0), (3, 0), (4, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 88, 918]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow252 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 176, 1840]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow243 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 262, 2710]) honeycomb_shift (1, -1) (0, 0) honeycombRow169 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 333, 3397]) honeycomb_shift (1, 1) (0, 0) honeycombRow180 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 402, 4038]) honeycomb_shift (2, 1) (0, 0) honeycombRow186 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 488, 4908]) honeycomb_shift (3, -1) (0, 0) honeycombRow190 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 574, 5784]) honeycomb_shift (4, 1) (0, 0) honeycombRow191 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 662, 6706]) honeycomb_shift (5, 0) (0, 0) honeycombRow192 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow74 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1)} [1, 7, 55, 474, 4418] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 71, 683]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow232 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 140, 1320]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow244 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 209, 1961]) honeycomb_shift (0, 2) (0, 0) honeycombRow141 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 31, 265, 2457]) honeycomb_shift (1, 0) (0, 0) honeycombRow170 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 334, 3098]) honeycomb_shift (2, 2) (0, 0) honeycombRow194 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 405, 3781]) honeycomb_shift (3, 0) (0, 0) honeycombRow195 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 474, 4418]) honeycomb_shift (3, 1) (0, 0) honeycombRow196 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow75 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2)} [1, 8, 68, 616, 5940] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (2, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 870]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow230 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 170, 1688]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow245 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 254, 2506]) honeycomb_shift (0, 2) (0, 0) honeycombRow142 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 323, 3147]) honeycomb_shift (1, 0) (0, 0) honeycombRow173 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 392, 3788]) honeycomb_shift (2, 0) (0, 0) honeycombRow194 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 478, 4658]) honeycomb_shift (2, 3) (0, 0) honeycombRow197 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 547, 5299]) honeycomb_shift (3, 1) (0, 0) honeycombRow198 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 616, 5940]) honeycomb_shift (3, 2) (0, 0) honeycombRow199 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow76 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1)} [1, 8, 68, 616, 5940] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 1), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 870]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow233 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 170, 1688]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow246 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 254, 2510]) honeycomb_shift (0, 2) (0, 0) honeycombRow143 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 323, 3151]) honeycomb_shift (1, 0) (0, 0) honeycombRow174 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 392, 3788]) honeycomb_shift (2, 0) (0, 0) honeycombRow196 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 461, 4429]) honeycomb_shift (2, 2) (0, 0) honeycombRow198 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 59, 530, 5070]) honeycomb_shift (3, 2) (0, 0) honeycombRow200 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 616, 5940]) honeycomb_shift (4, 1) (0, 0) honeycombRow201 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow77 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3)} [1, 8, 72, 704, 7360] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (2, 3)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 90, 970]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow229 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 178, 1888]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow247 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 264, 2758]) honeycomb_shift (0, 2) (0, 0) honeycombRow144 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 352, 3680]) honeycomb_shift (1, 0) (0, 0) honeycombRow175 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45, 440, 4602]) honeycomb_shift (1, 3) (0, 0) honeycombRow193 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 54, 526, 5472]) honeycomb_shift (2, 1) (0, 0) honeycombRow197 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 63, 614, 6390]) honeycomb_shift (3, 2) (0, 0) honeycombRow202 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 72, 704, 7360]) honeycomb_shift (3, 3) (0, 0) honeycombRow203 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow78 : Row honeycomb {(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 2)} [1, 8, 70, 662, 6706] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (1, 2), (2, 2), (3, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 88, 922]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow231 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174, 1792]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow248 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 260, 2662]) honeycomb_shift (0, 2) (0, 0) honeycombRow145 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 346, 3538]) honeycomb_shift (1, 0) (0, 0) honeycombRow176 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 415, 4179]) honeycomb_shift (2, 1) (0, 0) honeycombRow199 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 503, 5097]) honeycomb_shift (2, 3) (0, 0) honeycombRow202 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 574, 5784]) honeycomb_shift (3, 1) (0, 0) honeycombRow204 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 662, 6706]) honeycomb_shift (4, 2) (0, 0) honeycombRow205 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow79 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 0)} [1, 7, 55, 478, 4522] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 71, 687]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow241 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 142, 1370]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow249 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 23, 198, 1866]) honeycomb_shift (1, 0) (0, 0) honeycombRow177 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 31, 269, 2549]) honeycomb_shift (1, 2) (0, 0) honeycombRow195 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 340, 3236]) honeycomb_shift (3, -1) (0, 0) honeycombRow206 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 409, 3877]) honeycomb_shift (3, 1) (0, 0) honeycombRow207 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 478, 4522]) honeycomb_shift (4, 0) (0, 0) honeycombRow208 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow80 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 1)} [1, 7, 55, 474, 4418] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 0), (2, 1), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 71, 683]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow240 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 142, 1362]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow250 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 23, 198, 1858]) honeycomb_shift (1, 0) (0, 0) honeycombRow178 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 31, 267, 2495]) honeycomb_shift (1, 2) (0, 0) honeycombRow196 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 336, 3136]) honeycomb_shift (3, 0) (0, 0) honeycombRow207 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 405, 3777]) honeycomb_shift (3, 2) (0, 0) honeycombRow209 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 474, 4418]) honeycomb_shift (4, 1) (0, 0) honeycombRow210 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow81 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)} [1, 8, 68, 620, 6060] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 874]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow242 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172, 1744]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow251 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 241, 2389]) honeycomb_shift (1, 0) (0, 0) honeycombRow181 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 310, 3030]) honeycomb_shift (1, 2) (0, 0) honeycombRow200 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 379, 3671]) honeycomb_shift (2, 0) (0, 0) honeycombRow209 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 50, 448, 4316]) honeycomb_shift (2, 2) (0, 0) honeycombRow211 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 59, 534, 5186]) honeycomb_shift (4, 1) (0, 0) honeycombRow212 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 620, 6060]) honeycomb_shift (4, 2) (0, 0) honeycombRow213 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow82 : Row honeycomb {(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)} [1, 8, 70, 662, 6706] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 88, 922]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow243 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 176, 1840]) honeycomb_shift (-1, 1) (-1, 1) honeycombRow252 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 247, 2527]) honeycomb_shift (1, 0) (0, 0) honeycombRow182 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 333, 3397]) honeycomb_shift (1, 2) (0, 0) honeycombRow201 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 402, 4038]) honeycomb_shift (2, 0) (0, 0) honeycombRow210 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 488, 4908]) honeycomb_shift (3, 2) (0, 0) honeycombRow212 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 574, 5784]) honeycomb_shift (4, 0) (0, 0) honeycombRow214 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 662, 6706]) honeycomb_shift (5, 1) (0, 0) honeycombRow215 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow83 : Row honeycomb {(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1)} [1, 8, 70, 662, 6706] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -2), (1, -1), (1, 0), (2, -2), (2, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 876]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow265 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 157, 1563]) honeycomb_shift (0, -2) (0, -2) honeycombRow216 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 226, 2204]) honeycomb_shift (0, -1) (0, -1) honeycombRow120 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 314, 3126]) honeycomb_shift (0, 1) (0, 0) honeycombRow146 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 402, 4048]) honeycomb_shift (1, -3) (0, 0) honeycombRow217 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 488, 4918]) honeycomb_shift (2, 0) (0, 0) honeycombRow218 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 576, 5836]) honeycomb_shift (3, -2) (0, 0) honeycombRow219 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 662, 6706]) honeycomb_shift (3, -1) (0, 0) honeycombRow220 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow84 : Row honeycomb {(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1)} [1, 7, 55, 474, 4418] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (1, 1), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 69, 641]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow262 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 138, 1282]) honeycomb_shift (0, -1) (0, -1) honeycombRow119 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 23, 194, 1778]) honeycomb_shift (0, 1) (0, 0) honeycombRow155 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 31, 265, 2461]) honeycomb_shift (1, 2) (0, 0) honeycombRow221 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 334, 3102]) honeycomb_shift (2, -1) (0, 0) honeycombRow222 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 403, 3739]) honeycomb_shift (3, 0) (0, 0) honeycombRow223 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 474, 4418]) honeycomb_shift (3, 1) (0, 0) honeycombRow224 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow85 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0)} [1, 8, 70, 658, 6578] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (2, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 870]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow269 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 170, 1688]) honeycomb_shift (0, -1) (0, -1) honeycombRow124 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 256, 2558]) honeycomb_shift (0, 1) (0, 0) honeycombRow158 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 342, 3428]) honeycomb_shift (1, -2) (0, 0) honeycombRow218 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45, 428, 4298]) honeycomb_shift (2, 1) (0, 0) honeycombRow225 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 54, 516, 5216]) honeycomb_shift (3, -2) (0, 0) honeycombRow226 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 62, 587, 5895]) honeycomb_shift (3, -1) (0, 0) honeycombRow227 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 658, 6578]) honeycomb_shift (3, 0) (0, 0) honeycombRow228 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow86 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2)} [1, 8, 72, 704, 7360] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 88, 922]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow275 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174, 1792]) honeycomb_shift (0, -1) (0, -1) honeycombRow130 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 264, 2762]) honeycomb_shift (0, 1) (0, 0) honeycombRow159 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 352, 3680]) honeycomb_shift (1, -2) (0, 0) honeycombRow219 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 45, 440, 4598]) honeycomb_shift (2, 0) (0, 0) honeycombRow226 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 54, 530, 5568]) honeycomb_shift (3, -3) (0, 0) honeycombRow229 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 63, 616, 6438]) honeycomb_shift (3, -1) (0, 0) honeycombRow230 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 72, 704, 7360]) honeycomb_shift (4, -2) (0, 0) honeycombRow231 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow87 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1)} [1, 8, 70, 658, 6578] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -2), (2, -1), (3, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 870]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow274 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 170, 1688]) honeycomb_shift (0, -1) (0, -1) honeycombRow129 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 258, 2606]) honeycomb_shift (0, 1) (0, 0) honeycombRow160 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 344, 3476]) honeycomb_shift (1, -2) (0, 0) honeycombRow220 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 415, 4155]) honeycomb_shift (2, 0) (0, 0) honeycombRow227 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 53, 501, 5025]) honeycomb_shift (3, -2) (0, 0) honeycombRow230 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 572, 5708]) honeycomb_shift (3, 0) (0, 0) honeycombRow232 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 658, 6578]) honeycomb_shift (4, -1) (0, 0) honeycombRow233 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow88 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1)} [1, 8, 68, 616, 5940] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 84, 822]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow266 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 168, 1640]) honeycomb_shift (0, -1) (0, -1) honeycombRow121 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 237, 2281]) honeycomb_shift (0, 1) (0, 0) honeycombRow161 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 306, 2922]) honeycomb_shift (1, 1) (0, 0) honeycombRow222 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 392, 3792]) honeycomb_shift (2, -2) (0, 0) honeycombRow225 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 461, 4433]) honeycomb_shift (3, -1) (0, 0) honeycombRow234 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 59, 530, 5070]) honeycomb_shift (3, 0) (0, 0) honeycombRow235 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 616, 5940]) honeycomb_shift (3, 1) (0, 0) honeycombRow236 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow89 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1)} [1, 7, 55, 474, 4418] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 69, 641]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow271 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 138, 1278]) honeycomb_shift (0, -1) (0, -1) honeycombRow126 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 207, 1919]) honeycomb_shift (0, 1) (0, 0) honeycombRow162 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 278, 2598]) honeycomb_shift (2, -2) (0, 0) honeycombRow227 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 40, 347, 3239]) honeycomb_shift (2, 1) (0, 0) honeycombRow234 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 403, 3735]) honeycomb_shift (3, 0) (0, 0) honeycombRow237 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 474, 4418]) honeycomb_shift (4, -1) (0, 0) honeycombRow238 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow90 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, 0)} [1, 7, 55, 474, 4418] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (2, 0), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 69, 641]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow270 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 138, 1278]) honeycomb_shift (0, -1) (0, -1) honeycombRow125 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 207, 1919]) honeycomb_shift (0, 1) (0, 0) honeycombRow163 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 278, 2602]) honeycomb_shift (2, -2) (0, 0) honeycombRow228 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 40, 347, 3239]) honeycomb_shift (2, 1) (0, 0) honeycombRow235 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 403, 3735]) honeycomb_shift (3, -1) (0, 0) honeycombRow237 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 474, 4418]) honeycomb_shift (4, 0) (0, 0) honeycombRow239 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow91 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0)} [1, 7, 55, 478, 4522] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 69, 645]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow276 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 138, 1286]) honeycomb_shift (0, -1) (0, -1) honeycombRow131 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 209, 1973]) honeycomb_shift (0, 1) (0, 0) honeycombRow164 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 32, 280, 2656]) honeycomb_shift (2, -2) (0, 0) honeycombRow232 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 336, 3152]) honeycomb_shift (2, 0) (0, 0) honeycombRow237 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 407, 3835]) honeycomb_shift (4, -1) (0, 0) honeycombRow240 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 478, 4522]) honeycomb_shift (4, 0) (0, 0) honeycombRow241 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow92 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (4, -1)} [1, 8, 70, 662, 6698] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, -1), (3, -1), (4, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 874]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow277 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172, 1744]) honeycomb_shift (0, -1) (0, -1) honeycombRow132 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 260, 2666]) honeycomb_shift (0, 1) (0, 0) honeycombRow165 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 36, 346, 3536]) honeycomb_shift (2, -2) (0, 0) honeycombRow233 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 417, 4219]) honeycomb_shift (2, 0) (0, 0) honeycombRow238 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 488, 4902]) honeycomb_shift (3, 0) (0, 0) honeycombRow240 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 574, 5776]) honeycomb_shift (4, -2) (0, 0) honeycombRow242 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 662, 6698]) honeycomb_shift (5, -1) (0, 0) honeycombRow243 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow93 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0)} [1, 8, 68, 612, 5820] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 84, 818]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow268 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 168, 1636]) honeycomb_shift (0, -1) (0, -1) honeycombRow123 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 237, 2273]) honeycomb_shift (0, 1) (0, 0) honeycombRow166 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 306, 2910]) honeycomb_shift (1, 1) (0, 0) honeycombRow223 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 375, 3547]) honeycomb_shift (2, -1) (0, 0) honeycombRow235 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 50, 444, 4184]) honeycomb_shift (3, -1) (0, 0) honeycombRow244 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 59, 528, 5002]) honeycomb_shift (3, 1) (0, 0) honeycombRow245 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 612, 5820]) honeycomb_shift (4, 0) (0, 0) honeycombRow246 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow94 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1)} [1, 8, 70, 658, 6578] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (2, 1), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 870]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow267 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172, 1740]) honeycomb_shift (0, -1) (0, -1) honeycombRow122 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 243, 2423]) honeycomb_shift (0, 1) (0, 0) honeycombRow167 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 314, 3102]) honeycomb_shift (1, 1) (0, 0) honeycombRow224 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 400, 3972]) honeycomb_shift (2, -1) (0, 0) honeycombRow236 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 484, 4790]) honeycomb_shift (3, 0) (0, 0) honeycombRow245 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 572, 5708]) honeycomb_shift (3, 2) (0, 0) honeycombRow247 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 658, 6578]) honeycomb_shift (4, 1) (0, 0) honeycombRow248 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow95 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0)} [1, 7, 55, 474, 4418] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (3, -1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 69, 641]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow272 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 138, 1282]) honeycomb_shift (0, -1) (0, -1) honeycombRow127 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 24, 207, 1923]) honeycomb_shift (0, 1) (0, 0) honeycombRow168 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 31, 263, 2419]) honeycomb_shift (2, -1) (0, 0) honeycombRow237 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 332, 3056]) honeycomb_shift (2, 1) (0, 0) honeycombRow244 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 403, 3739]) honeycomb_shift (4, -1) (0, 0) honeycombRow249 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 474, 4418]) honeycomb_shift (4, 0) (0, 0) honeycombRow250 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow96 : Row honeycomb {(0, 0), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0)} [1, 8, 70, 658, 6578] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, -1), (1, 0), (2, 0), (3, 0), (4, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 870]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow273 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 172, 1740]) honeycomb_shift (0, -1) (0, -1) honeycombRow128 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 27, 258, 2610]) honeycomb_shift (0, 1) (0, 0) honeycombRow169 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 35, 329, 3293]) honeycomb_shift (2, -1) (0, 0) honeycombRow239 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 44, 413, 4111]) honeycomb_shift (2, 1) (0, 0) honeycombRow246 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 484, 4790]) honeycomb_shift (3, -1) (0, 0) honeycombRow250 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 570, 5660]) honeycomb_shift (4, 1) (0, 0) honeycombRow251 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 658, 6578]) honeycomb_shift (5, 0) (0, 0) honeycombRow252 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow97 : Row honeycomb {(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} [1, 7, 55, 478, 4522] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 71, 687]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow261 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 15, 127, 1183]) honeycomb_shift (0, 1) (0, 0) honeycombRow170 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 23, 198, 1870]) honeycomb_shift (0, 2) (0, 0) honeycombRow216 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 31, 269, 2553]) honeycomb_shift (1, -1) (0, 0) honeycombRow221 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 338, 3198]) honeycomb_shift (2, 2) (0, 0) honeycombRow253 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 409, 3881]) honeycomb_shift (3, 0) (0, 0) honeycombRow254 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 478, 4522]) honeycomb_shift (3, 1) (0, 0) honeycombRow255 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow98 : Row honeycomb {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)} [1, 7, 55, 474, 4418] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 71, 683]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow264 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 15, 127, 1179]) honeycomb_shift (0, 1) (0, 0) honeycombRow177 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 23, 196, 1816]) honeycomb_shift (1, -1) (0, 0) honeycombRow223 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 31, 267, 2499]) honeycomb_shift (1, 2) (0, 0) honeycombRow254 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 336, 3140]) honeycomb_shift (3, -1) (0, 0) honeycombRow256 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 405, 3777]) honeycomb_shift (3, 1) (0, 0) honeycombRow257 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 474, 4418]) honeycomb_shift (4, 0) (0, 0) honeycombRow258 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow99 : Row honeycomb {(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1)} [1, 7, 55, 474, 4418] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 71, 683]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow263 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 15, 127, 1179]) honeycomb_shift (0, 1) (0, 0) honeycombRow178 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 23, 198, 1858]) honeycomb_shift (1, -1) (0, 0) honeycombRow224 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 31, 267, 2499]) honeycomb_shift (1, 2) (0, 0) honeycombRow255 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 336, 3136]) honeycomb_shift (3, 0) (0, 0) honeycombRow257 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 405, 3777]) honeycomb_shift (3, 2) (0, 0) honeycombRow259 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 474, 4418]) honeycomb_shift (4, 1) (0, 0) honeycombRow260 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow100 : Row honeycomb {(0, 0), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0)} [1, 7, 55, 478, 4522] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, -1), (2, 0), (3, -1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 8, 71, 687]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow283 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 16, 140, 1332]) honeycomb_shift (0, 1) (0, 0) honeycombRow183 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 23, 196, 1828]) honeycomb_shift (1, -1) (0, 0) honeycombRow237 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 31, 267, 2515]) honeycomb_shift (2, -2) (0, 0) honeycombRow261 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 39, 336, 3156]) honeycomb_shift (2, 1) (0, 0) honeycombRow262 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 47, 407, 3839]) honeycomb_shift (4, -1) (0, 0) honeycombRow263 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 55, 478, 4522]) honeycomb_shift (4, 0) (0, 0) honeycombRow264 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p7 (by decide +kernel)

theorem honeycombRow101 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0)} [1, 8, 68, 616, 5940] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, -1), (3, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 870]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow281 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 155, 1511]) honeycomb_shift (0, 1) (0, 0) honeycombRow184 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 25, 224, 2148]) honeycomb_shift (1, -1) (0, 0) honeycombRow244 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 33, 293, 2789]) honeycomb_shift (1, 1) (0, 0) honeycombRow256 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 41, 362, 3430]) honeycomb_shift (2, -1) (0, 0) honeycombRow262 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 50, 446, 4252]) honeycomb_shift (3, 1) (0, 0) honeycombRow266 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 59, 532, 5122]) honeycomb_shift (4, -1) (0, 0) honeycombRow267 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 616, 5940]) honeycomb_shift (4, 0) (0, 0) honeycombRow268 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow102 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1)} [1, 8, 68, 616, 5940] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (3, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 870]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow279 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 155, 1511]) honeycomb_shift (0, 1) (0, 0) honeycombRow185 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 239, 2329]) honeycomb_shift (1, -1) (0, 0) honeycombRow245 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 308, 2966]) honeycomb_shift (1, 1) (0, 0) honeycombRow257 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 392, 3788]) honeycomb_shift (3, -1) (0, 0) honeycombRow266 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 478, 4658]) honeycomb_shift (3, 2) (0, 0) honeycombRow269 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 60, 547, 5299]) honeycomb_shift (4, 0) (0, 0) honeycombRow270 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 616, 5940]) honeycomb_shift (4, 1) (0, 0) honeycombRow271 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow103 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0)} [1, 8, 68, 616, 5940] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 0), (4, 0)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 870]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow282 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 155, 1511]) honeycomb_shift (0, 1) (0, 0) honeycombRow186 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 239, 2329]) honeycomb_shift (1, -1) (0, 0) honeycombRow246 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 308, 2970]) honeycomb_shift (1, 1) (0, 0) honeycombRow258 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 392, 3788]) honeycomb_shift (3, -1) (0, 0) honeycombRow268 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 461, 4429]) honeycomb_shift (3, 1) (0, 0) honeycombRow270 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 59, 530, 5070]) honeycomb_shift (4, 1) (0, 0) honeycombRow272 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 616, 5940]) honeycomb_shift (5, 0) (0, 0) honeycombRow273 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow104 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2)} [1, 8, 70, 662, 6706] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (3, 2)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 88, 922]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow278 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 159, 1609]) honeycomb_shift (0, 1) (0, 0) honeycombRow187 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 247, 2527]) honeycomb_shift (1, -1) (0, 0) honeycombRow247 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 316, 3168]) honeycomb_shift (1, 1) (0, 0) honeycombRow259 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 402, 4044]) honeycomb_shift (2, 2) (0, 0) honeycombRow265 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 488, 4914]) honeycomb_shift (3, 0) (0, 0) honeycombRow269 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 574, 5784]) honeycomb_shift (4, 1) (0, 0) honeycombRow274 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 662, 6706]) honeycomb_shift (4, 2) (0, 0) honeycombRow275 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow105 : Row honeycomb {(0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1)} [1, 8, 68, 620, 6060] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (2, 1), (3, 1), (4, 1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 86, 874]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow280 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 17, 155, 1519]) honeycomb_shift (0, 1) (0, 0) honeycombRow188 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 241, 2389]) honeycomb_shift (1, -1) (0, 0) honeycombRow248 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 310, 3030]) honeycomb_shift (1, 1) (0, 0) honeycombRow260 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 42, 379, 3671]) honeycomb_shift (3, 0) (0, 0) honeycombRow271 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 51, 465, 4541]) honeycomb_shift (3, 2) (0, 0) honeycombRow274 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 59, 534, 5186]) honeycomb_shift (4, 0) (0, 0) honeycombRow276 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 68, 620, 6060]) honeycomb_shift (5, 1) (0, 0) honeycombRow277 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

theorem honeycombRow106 : Row honeycomb {(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1)} [1, 8, 70, 662, 6698] := by
  have p0 := start (g := honeycomb) (s := ({(0, 0), (1, 0), (2, 0), (3, -1), (3, 0), (4, -1)} : Shape)) 4
  have p1 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [1, 9, 88, 922]) honeycomb_shift (-1, 0) (-1, 0) honeycombRow285 p0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p2 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [2, 18, 174, 1796]) honeycomb_shift (0, 1) (0, 0) honeycombRow189 p1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p3 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [3, 26, 245, 2479]) honeycomb_shift (1, -1) (0, 0) honeycombRow249 p2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p4 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [4, 34, 316, 3162]) honeycomb_shift (2, -1) (0, 0) honeycombRow263 p3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p5 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [5, 43, 402, 4032]) honeycomb_shift (2, 1) (0, 0) honeycombRow267 p4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p6 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [6, 52, 490, 4954]) honeycomb_shift (4, -2) (0, 0) honeycombRow278 p5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p7 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [7, 61, 576, 5824]) honeycomb_shift (4, 0) (0, 0) honeycombRow279 p6 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have p8 := push (shift := fun a => shiftShape a (decide ((a.1 + a.2) % 2 = 1))) (zs := [8, 70, 662, 6698]) honeycomb_shift (5, -1) (0, 0) honeycombRow280 p7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact finish p8 (by decide +kernel)

end RsaMoments.Checked
