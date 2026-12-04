import OMAStatements.S_mo_273258
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273258.main := by
  intro k hk
  dsimp
  refine ⟨fun P hP => ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩,
    by field_simp <;> ring, ?_, ?_⟩
  · intro P Q hP hPQ
    apply (div_lt_div_iff₀ (by positivity) (by linarith)).2
    nlinarith [mul_pos hk (sub_pos.mpr hPQ)]
  · intro ε hε
    refine ⟨k/ε, fun P hP => ?_⟩
    have hden : 0 < k+P := by linarith [div_pos hk hε]
    apply (lt_div_iff₀ hden).2
    nlinarith [(div_le_iff₀ hε).mp hP, mul_pos hk hε]
