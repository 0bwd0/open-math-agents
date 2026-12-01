import OMAReductions.R_oeis_a067126_R1_H1_R1_H1_R1
import Mathlib

/-! Each `p ≤ 1000` is settled by an explicit witness; primality is checked by `norm_num`. -/

theorem OMA.solution : OMA.R_oeis_a067126_R1_H1_R1_H1_R1.H1 := by
  intro p h0 h1 hN
  interval_cases p
  · exfalso; norm_num at h0
  · refine ⟨23, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨47, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨113, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨163, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨277, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨347, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨509, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨821, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨937, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1361, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨1657, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨1811, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2179, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨2767, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨3433, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨3671, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨4441, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨4973, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨5261, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨6173, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨6823, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨7841, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨9319, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨10103, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨10513, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨11351, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨11777, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨12659, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨16007, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨17033, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨18637, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨19207, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨22063, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨22669, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨24499, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨26417, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨27733, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨29759, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨31873, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨32587, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨36293, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨37061, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨38629, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨39409, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨44351, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨49523, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨51307, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨52223, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨54059, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨56891, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨57847, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨62753, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨65809, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨68909, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨72101, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨73181, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨76463, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨78691, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨79811, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨85571, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨93949, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨96419, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨97673, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨100183, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨109253, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨113279, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨120067, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨121469, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨124277, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨128549, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨134327, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨138763, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨143281, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨146309, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨150959, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨157217, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨160403, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨166909, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨175211, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨176849, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨185359, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨187067, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨192307, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨195809, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨201163, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨208409, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨212081, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨213919, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨217643, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨228983, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨236699, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨240599, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨248509, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨252509, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨258581, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨270923, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨273029, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨292147, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨298667, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨309707, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨316423, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨323201, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨325477, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨332393, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨343997, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨351059, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨358213, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨360611, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨367849, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨375163, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨380117, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨382549, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨397541, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨410243, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨412831, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨417983, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨425779, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨433627, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨436273, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨452269, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨457661, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨465809, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨476803, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨490733, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨501997, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨516247, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨527809, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨536561, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨545387, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨551311, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨563263, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨572303, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨578363, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨590599, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨596767, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨618587, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨634421, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨653687, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨656917, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨673223, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨676523, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨683119, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨686417, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨703117, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨726779, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨733619, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨737039, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨743917, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨768259, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨775309, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · refine ⟨778819, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨785903, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨821747, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨829013, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨843649, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨862117, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨877043, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨884573, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨895879, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨907259, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨934127, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨941879, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨953567, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨965317, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨981133, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · refine ⟨993037, ?_, ?_, ?_⟩ <;> norm_num
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
  · exfalso; norm_num at h0
