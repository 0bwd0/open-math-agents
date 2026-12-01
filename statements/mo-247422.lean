import Mathlib

/-! # Gamma function in terms of a linear function
https://mathoverflow.net/questions/247422
-/
namespace OMA.S_mo_247422
open Real Filter
noncomputable def line (x : ℝ) := (1 - exp (-eulerMascheroniConstant)) * x + exp (-eulerMascheroniConstant)
theorem main : ¬ Tendsto (fun x : ℝ => Gamma (x + 1) / (line x) ^ x) atTop (nhds 1) := by sorry
end OMA.S_mo_247422
