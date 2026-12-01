import OMAStatements.S_mo_418902
import Mathlib
open OMA.S_mo_418902
open scoped InnerProductSpace
private def stab {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (D : Submodule ℂ H) : Subgroup (H ≃ₗᵢ[ℂ] H) where
  carrier := {g | ∀ x, g x ∈ D ↔ x ∈ D}
  one_mem' := by intro x; rfl
  mul_mem' := by intro g h hg hh x; exact (hg (h x)).trans (hh x)
  inv_mem' := by intro g hg x; simpa using (hg (g.symm x)).symm
private theorem reflection_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (D : Submodule ℂ H) {u : H} (hu : u ∈ D) : (ℂ ∙ u).reflection ∈ stab D := by
  intro x
  rw [Submodule.reflection_singleton_apply]
  have ha := D.nsmul_mem (D.smul_mem (inner ℂ u x / (‖u‖ : ℂ)^2) hu) 2
  constructor
  · intro h; simpa using D.sub_mem ha h
  · exact D.sub_mem ha

theorem OMA.solution : type_of% @OMA.S_mo_418902.main := by
  intro H _ _ _ D hd hp
  have hn : D ≠ ⊥ := by
    intro h
    have hc : IsClosed (D : Set H) := by simpa [h] using (isClosed_singleton : IsClosed ({0} : Set H))
    exact hp (SetLike.coe_injective (hc.closure_eq ▸ hd.closure_eq))
  refine ⟨stab D, ?_, fun g hg v hv => (hg v).2 hv, hn, hp⟩
  intro V hi hc
  by_cases h : V = ⊥
  · exact Or.inl h
  right
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have key (u : H) (hu : u ∈ D) (hne : inner ℂ u x ≠ 0) : u ∈ V := by
    have hy := hi _ (reflection_mem D hu) x hx
    rw [Submodule.reflection_singleton_apply] at hy
    have hz := V.add_mem hy hx
    rw [sub_add_cancel] at hz
    have hu0 : u ≠ 0 := by intro e; simp [e] at hne
    have hs : (2 : ℂ) * (inner ℂ u x / (‖u‖ : ℂ)^2) ≠ 0 := by exact mul_ne_zero (by norm_num) (div_ne_zero hne (pow_ne_zero _ (by exact_mod_cast norm_ne_zero_iff.mpr hu0)))
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul] at hz
    exact (V.smul_mem_iff hs).mp hz
  have ho : IsOpen {u : H | inner ℂ u x ≠ 0} := by
    have hcont : Continuous (fun u : H => inner ℂ u x) := by fun_prop
    exact hcont.isOpen_preimage _ isOpen_ne
  have hxopen : x ∈ {u : H | inner ℂ u x ≠ 0} := inner_self_ne_zero.mpr hx0
  obtain ⟨y, hyD, hyx⟩ := hd.exists_mem_open ho ⟨x, hxopen⟩
  have hD : D ≤ V := by
    intro z hz
    by_cases he : inner ℂ z x = 0
    · have hh : inner ℂ (z+y) x ≠ 0 := by simpa [inner_add_left, he] using hyx
      simpa using V.sub_mem (key _ (D.add_mem hz hyD) hh) (key _ hyD hyx)
    · exact key _ hz he
  apply top_unique
  intro z _
  exact hc.closure_subset_iff.mpr hD (hd z)
