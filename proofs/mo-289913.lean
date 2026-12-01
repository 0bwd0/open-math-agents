import OMAStatements.S_mo_289913
import Mathlib

open scoped InnerProductSpace
open OMA.S_mo_289913

theorem OMA.solution : type_of% @OMA.S_mo_289913.main := by
  intro E _ _ _ _ I J K _ _ _ hIJ
  rintro ⟨P, ⟨_, hj, hk⟩, hi, hj', _⟩
  have swap (A : E ≃ₗᵢ[ℝ] E) (Q : Submodule ℝ E) (h : VanishesOn A Q)
      {x : E} (hx : x ∈ Q) : A x ∈ Qᗮ :=
    (Q.mem_orthogonal' _).2 (h x hx)
  have hbot : P = ⊥ := by
    apply (P.eq_bot_iff).2
    intro x hx
    have hn := swap J P hj hx
    have ht := swap I Pᗮ hi hn
    rw [P.orthogonal_orthogonal, hIJ] at ht
    have hz := hk x hx (K x) ht
    by_contra hne
    exact (real_inner_self_pos.mpr (show K x ≠ 0 by simpa using hne)).ne' hz
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hn : x ∈ Pᗮ := by simp [hbot]
  have ht := swap J Pᗮ hj' hn
  rw [P.orthogonal_orthogonal, hbot] at ht
  exact hx (by simpa using ht)
