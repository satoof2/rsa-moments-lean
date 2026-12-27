module
public import RsaMoments.CheckedData.Honeycomb1B0
public import RsaMoments.CheckedData.Square1B0

public section
namespace RsaMoments

theorem honeycomb_count_7 : historyCount honeycomb {origin} 7 = 158544 :=
  Checked.honeycombRow0 7 158544 rfl

theorem honeycomb_count_8 : historyCount honeycomb {origin} 8 = 1437552 :=
  Checked.honeycombRow0 8 1437552 rfl

theorem honeycomb_count_9 : historyCount honeycomb {origin} 9 = 13969680 :=
  Checked.honeycombRow0 9 13969680 rfl

theorem square_count_6 : historyCount square {origin} 6 = 156768 :=
  Checked.squareRow0 6 156768 rfl

theorem square_count_7 : historyCount square {origin} 7 = 1852512 :=
  Checked.squareRow0 7 1852512 rfl

theorem square_count_8 : historyCount square {origin} 8 = 23783264 :=
  Checked.squareRow0 8 23783264 rfl

theorem square_count_9 : historyCount square {origin} 9 = 329070176 :=
  Checked.squareRow0 9 329070176 rfl

end RsaMoments
