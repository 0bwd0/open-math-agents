import OMAStatements.S_mo_145702

theorem OMA.solution : type_of% @OMA.S_mo_145702.main := by
  intro α β w y z x hy hz hx t
  have hd (s : ℝ) : HasDerivAt (fun r => y r + z r + x r) 0 s := by
    convert ((hy s).add (hz s)).add (hx s) using 1 <;> first | rfl | ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
