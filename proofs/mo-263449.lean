import OMAStatements.S_mo_263449
import Mathlib
open Submodule

theorem OMA.solution : type_of% @OMA.S_mo_263449.main := by
  intro H _ _ _ _ _ _ R η sep large
  let L := ℂ ∙ η
  let p := Lᗮ.starProjection
  change IsStarProjection p ∧ _
  have hp : IsStarProjection p := isStarProjection_starProjection
  have hηL : η ∈ L := Submodule.mem_span_singleton_self η
  have hz : p η = 0 := by
    exact Submodule.starProjection_orthogonal_apply_eq_zero hηL
  have meet (q : H →L[ℂ] H) (hq : q ∈ R) (hs : IsStarProjection q) (hn : q ≠ 0) :
      ∃ x : H, x ≠ 0 ∧ p x = x ∧ q x = x := by
    obtain ⟨u, hu, hu'⟩ := large q hq hs hn 0
    have hu0 : u ≠ 0 := by rintro rfl; exact hu' (zero_mem _)
    let f := innerSL ℂ η
    have fixp (x : H) (hx : f x = 0) : p x = x := by
      apply (Submodule.starProjection_eq_self_iff).2
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hx
    by_cases h : f u = 0
    · exact ⟨u, hu0, fixp u h, hu⟩
    obtain ⟨v, hv, hv'⟩ := large q hq hs hn u
    let c := f v / f u
    refine ⟨v - c • u, ?_, fixp _ ?_, ?_⟩
    · intro he
      exact hv' (Submodule.mem_span_singleton.mpr ⟨c, (sub_eq_zero.mp he).symm⟩)
    · simp [map_sub, map_smul, c, h]
    · simp [map_sub, map_smul, hv, hu]
  have noncom (q : H →L[ℂ] H) (hq : q ∈ R) (hs : IsStarProjection q) (hn : q ≠ 0) (hi : q ≠ 1) : ¬ Commute p q := by
    intro hc
    have h0 : p (q η) = 0 := by
      calc
        p (q η) = q (p η) := congrArg (fun a : H →L[ℂ] H => a η) hc.eq
        _ = 0 := by simp [hz]
    have hm : q η ∈ L := by
      change Lᗮ.starProjection (q η) = 0 at h0
      have he := (Submodule.starProjection_apply_eq_zero_iff Lᗮ).mp h0
      rw [Submodule.orthogonal_orthogonal L] at he
      exact he
    obtain ⟨c, he⟩ := Submodule.mem_span_singleton.mp hm
    have hqq : q (q η) = q η := congrArg (fun a : H →L[ℂ] H => a η) hs.isIdempotentElem.eq
    have hcq : (c - 1) • q η = 0 := by
      rw [sub_smul, one_smul, ← map_smul, he, hqq, sub_self]
    rcases smul_eq_zero.mp hcq with hc1 | hq0
    · have hqη : q η = η := by simpa [sub_eq_zero.mp hc1] using he.symm
      apply hi
      apply sub_eq_zero.mp
      apply sep _ (R.sub_mem hq R.one_mem)
      simp [hqη]
    · exact hn (sep _ hq hq0)
  have contain (q : H →L[ℂ] H) (hq : q ∈ R) (hs : IsStarProjection q) (hf : ∀ x, p x = x → q x = x) : q = 1 := by
    by_contra hn
    have hneq : 1 - q ≠ 0 := fun h => hn (sub_eq_zero.mp h).symm
    obtain ⟨x, hx, hpx, hqx⟩ := meet (1-q) (R.sub_mem R.one_mem hq) hs.one_sub hneq
    apply hx
    simpa [hf x hpx] using hqx.symm
  refine ⟨hp, ?_, contain, fun q hq hs hn => ⟨meet q hq hs hn, noncom q hq hs hn⟩⟩
  intro hpR
  have hp0 := sep p hpR hz
  obtain ⟨x, hx, hpx, _⟩ := meet 1 R.one_mem (IsStarProjection.one _) one_ne_zero
  exact hx (by simpa [hp0] using hpx.symm)
