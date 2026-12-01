import Mathlib

/-!
# Two finite coupon-draw counts

The question's two-type, quota-(2,0) example compares single draws with
batches of two. For single fair draws, we count the binary outcomes in which
both of the first two draws are the required type, and those in which fewer
than two of the first four are of that type. Both counts are positive, so
single-draw completion can occur both before and after the four-coupon batch
completion time.

Source: https://mathoverflow.net/questions/235585
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_235585

def successes (n : ℕ) (draws : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => draws i = true)).card

theorem main :
    (Finset.univ.filter (fun f : Fin 2 → Bool => successes 2 f = 2)).card = 1 ∧
    (Finset.univ.filter (fun f : Fin 4 → Bool => successes 4 f < 2)).card = 5 := by sorry

end OMA.S_mo_235585