import OMAStatements.S_mo_219890
import Mathlib
open Set OMA.S_mo_219890
theorem OMA.solution : type_of% @OMA.S_mo_219890.main := by
  intro G Y I _ _ _ _ _ _ H _ _ _ b d hd
  letI := coordTopology (Y := Y) H d
  have coord (f : Maps (Y := Y) H) (p : H × I) : f.val (d p) = p.1 • f.val (b p.2) := by
    rw [hd, f.property]
  let F (f : Maps (Y := Y) H) : {y : I → Y // Good H d y} := ⟨fun i => f.val (b i), by
    intro U hU
    have he : d '' {p : H × I | p.1 • f.val (b p.2) ∈ U} = f.val ⁻¹' U := by
      ext g
      obtain ⟨p,rfl⟩ := d.surjective g
      simp [coord]
    rw [he]
    exact hU.preimage f.val.continuous⟩
  let R (y : {y : I → Y // Good H d y}) (g : G) := (d.symm g).1 • y.val (d.symm g).2
  have rd (y : {y : I → Y // Good H d y}) (p : H × I) : R y (d p) = p.1 • y.val p.2 := by simp [R]
  let B (y : {y : I → Y // Good H d y}) : Maps (Y := Y) H := ⟨⟨R y, by
    apply continuous_def.mpr
    intro U hU
    convert y.property U hU using 1
    ext g
    obtain ⟨p,rfl⟩ := d.surjective g
    simp [rd]⟩, by
      intro h g
      obtain ⟨p,rfl⟩ := d.surjective g
      have eq : h.val * d p = d (h * p.1, p.2) := by rw [hd, hd]; simp [mul_assoc]
      change R y (h.val * d p) = h • R y (d p)
      rw [eq, rd, rd]
      exact mul_smul _ _ _⟩
  have cF : Continuous F := by
    apply continuous_generateFrom_iff.mpr
    rintro S ⟨K,U,hK,hU,rfl⟩
    have eq : F ⁻¹' {y | ∀ p : H × I, d p ∈ K → p.1 • y.val p.2 ∈ U} =
        Subtype.val ⁻¹' {f : C(G,Y) | MapsTo f K U} := by
      ext f
      change (∀ p : H × I, d p ∈ K → p.1 • f.val (b p.2) ∈ U) ↔ MapsTo f.val K U
      simp only [← coord]
      exact ⟨fun h g hg => by obtain ⟨p,rfl⟩ := d.surjective g; exact h p hg, fun h p hp => h hp⟩
    rw [eq]
    exact (ContinuousMap.isOpen_setOf_mapsTo hK hU).preimage continuous_subtype_val
  have cB : Continuous B := by
    apply Continuous.subtype_mk
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨K,hK,U,hU,rfl⟩
    apply TopologicalSpace.GenerateOpen.basic
    refine ⟨K,U,hK,hU,?_⟩
    ext y
    change MapsTo (R y) K U ↔ ∀ p : H × I, d p ∈ K → p.1 • y.val p.2 ∈ U
    simp only [← rd]
    exact ⟨fun h p hp => h hp, fun h g hg => by obtain ⟨p,rfl⟩ := d.surjective g; exact h p hg⟩
  refine ⟨{ toFun := F, invFun := B, left_inv := ?_, right_inv := ?_, continuous_toFun := cF, continuous_invFun := cB }, fun _ _ => rfl⟩
  · intro f
    apply Subtype.ext
    apply ContinuousMap.ext
    intro g
    obtain ⟨p,rfl⟩ := d.surjective g
    exact (rd (F f) p).trans (coord f p).symm
  · intro y
    apply Subtype.ext
    funext i
    change R y (b i) = y.val i
    have hb : d (1,i) = b i := by simp [hd]
    simpa only [hb, one_smul] using rd y (1,i)
