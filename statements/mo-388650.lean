import Mathlib

/-!
https://mathoverflow.net/questions/388650

Find the leading asymptotic of the combinatorial series as q approaches one
from below. The finite product poch q k is the q-Pochhammer symbol (q;q)_k;
the change k = j+1 gives the sum over positive integers. With t = -log q,
the leading term is sqrt(t/(2π)) exp(π²/(6t)).
The MathOverflow comments identify the partition generating function and
point to its classical asymptotics.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_388650

open Filter Real
open scoped Topology

noncomputable def poch (q : ℝ) (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, (1 - q ^ (j+1))

noncomputable def series (q : ℝ) : ℝ := ∑' j : ℕ, q ^ ((j+1)^2) / (poch q (j+1))^2

theorem main : Tendsto (fun q : ℝ => series q /
    (Real.sqrt ((-Real.log q) / (2*π)) * Real.exp (π^2 / (6*(-Real.log q)))))
    (𝓝[<] 1) (𝓝 1) := by
  sorry

end OMA.S_mo_388650
