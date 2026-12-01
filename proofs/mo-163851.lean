import OMAStatements.S_mo_163851
import Mathlib

open MvPolynomial OMA.S_mo_163851

theorem OMA.solution : type_of% @OMA.S_mo_163851.main := by
  intro m hm
  ext b
  let I := Ideal.span (Set.range (row b))
  change (∃ z : Fin m → ℂ, (fun k => ∏ j ∈ Finset.univ.erase k, (z j - z k)) = b) ↔ 1 ∉ I
  constructor
  · rintro ⟨z, hz⟩ h
    have hle : I ≤ RingHom.ker (aeval z : MvPolynomial (Fin m) ℂ →ₐ[ℂ] ℂ).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change aeval z (row b k) = 0
      simpa [row, sub_eq_zero] using congrFun hz k
    have hh := hle h
    change aeval z (1 : MvPolynomial (Fin m) ℂ) = 0 at hh
    simpa using hh
  · intro h
    have hn : (zeroLocus ℂ I).Nonempty := by
      by_contra he
      have hem := Set.not_nonempty_iff_eq_empty.mp he
      have hr := vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I
      rw [hem] at hr
      have hone : (1 : MvPolynomial (Fin m) ℂ) ∈ I.radical := by
        rw [← hr]
        simp
      obtain ⟨n, hh⟩ := hone
      exact h (by simpa using hh)
    obtain ⟨z, hz⟩ := hn
    refine ⟨z, funext fun k => ?_⟩
    have hh := mem_zeroLocus_iff.mp hz (row b k) (Ideal.subset_span (Set.mem_range_self k))
    simpa [row, sub_eq_zero] using hh
