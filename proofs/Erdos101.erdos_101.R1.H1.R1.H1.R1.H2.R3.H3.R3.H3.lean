import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3




namespace ODStep_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3_H3

open EuclideanGeometry 
open scoped BigOperators Classical

theorem leaf : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3.H3 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3.H3
  intro T hT
  exact Finset.card_image_of_injOn hT

end ODStep_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3_H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3.H3 := ODStep_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R3_H3.leaf
