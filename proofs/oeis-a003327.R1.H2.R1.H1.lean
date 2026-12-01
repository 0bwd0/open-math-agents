import OMAReductions.R_oeis_a003327_R1_H2_R1
import Mathlib


/-! Each `n ≤ 7373170280034` is settled by an explicit witness; primality is checked by `norm_num`. -/

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a003327_R1_H2_R1.H1 := by
  intro n h0 h1 h2 hN
  interval_cases n
  · refine ⟨816, 9819, 748, 9640, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1050, 10540, 319, 8916, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1856, 9960, 454, 9489, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3466, 9827, 1608, 9514, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨983, 10190, 54, 9270, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨471, 10484, 257, 8975, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1559, 9967, 271, 9488, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2050, 10815, 288, 8622, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2237, 9831, 948, 9601, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨848, 9889, 246, 9572, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨769, 9894, 616, 9566, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨866, 9981, 161, 9480, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2815, 10931, 15, 8479, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1703, 11024, 24, 8414, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1174, 9760, 638, 9697, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨645, 9762, 514, 9699, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1219, 9882, 579, 9575, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1682, 10479, 1056, 8962, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2016, 10227, 63, 9220, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨514, 10365, 349, 9095, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2328, 9773, 706, 9661, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3226, 10136, 1644, 9220, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨436, 9948, 259, 9514, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1390, 9913, 286, 9544, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨578, 9736, 103, 9726, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨899, 9770, 140, 9691, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨3065, 9810, 2193, 9523, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1052, 9772, 882, 9684, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨534, 9850, 181, 9612, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨668, 10236, 515, 9224, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1348, 11864, 1074, 7513, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1012, 10920, 526, 8527, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨799, 10147, 478, 9313, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨977, 9853, 373, 9607, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1909, 10227, 150, 9222, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1421, 10926, 960, 8512, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2143, 9800, 302, 9644, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2283, 10627, 505, 8806, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1537, 10336, 813, 9113, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1003, 11510, 279, 7909, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1613, 9860, 1233, 9582, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1101, 9755, 63, 9705, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨833, 10117, 665, 9342, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1384, 10005, 276, 9452, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨275, 11643, 33, 7768, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1448, 9763, 60, 9694, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨735, 10150, 199, 9311, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨734, 9927, 647, 9533, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2608, 10187, 1212, 9223, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨277, 11745, 152, 7657, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨921, 10496, 409, 8961, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2066, 9862, 790, 9578, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1307, 9767, 253, 9691, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1031, 10629, 645, 8824, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨76, 10106, 23, 9356, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1601, 9794, 368, 9660, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1344, 9827, 114, 9631, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1543, 9986, 681, 9466, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨2594, 10889, 381, 8529, ?_, ?_, ?_⟩ <;> norm_num
  · omega
  · refine ⟨1143, 9815, 787, 9641, ?_, ?_, ?_⟩ <;> norm_num
  · omega
