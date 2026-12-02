import OMAReductions.R_oeis_a223088_R1
import Mathlib

namespace WOa223088

open OMA.S_oeis_a223088

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
theorem H1 : OMA.R_oeis_a223088_R1.H1 := by
  intro n hn h2
  interval_cases n <;> decide

end WOa223088

theorem OMA.solution : OMA.R_oeis_a223088_R1.H1 := WOa223088.H1
