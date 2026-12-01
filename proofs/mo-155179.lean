import OMAStatements.S_mo_155179
import Mathlib
open OMA.S_mo_155179

theorem OMA.solution : type_of% @OMA.S_mo_155179.main := by
  classical
  intro A _ x
  have crit : Potential A x ↔ ∃ S : Subring (AddMonoid.End A), Function.Bijective (fun f : S => f.val x) := by
    constructor
    · rintro ⟨m, hass, hl, hr, hu, hv⟩
      let L (a : A) : AddMonoid.End A := AddMonoidHom.mk' (m a) (hr a)
      let F : A →+ AddMonoid.End A := AddMonoidHom.mk' L (by intro a b; ext c; exact hl a b c)
      let S : Subring (AddMonoid.End A) :=
        { F.range with
          one_mem' := ⟨x, by ext a; exact hu a⟩
          mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨m a b, by ext c; exact hass a b c⟩ }
      refine ⟨S, ?_, ?_⟩
      · rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ h
        change m a x = m b x at h
        rw [hv, hv] at h
        subst b
        rfl
      · intro a; exact ⟨⟨F a, a, rfl⟩, hv a⟩
    · rintro ⟨S, hi, hs⟩
      let e : S ≃ A := Equiv.ofBijective _ ⟨hi, hs⟩
      have ev (a : A) : (e.symm a).val x = a := e.apply_symm_apply a
      have prod (a b : A) : e.symm ((e.symm a).val b) = e.symm a * e.symm b := by
        apply hi
        change (e.symm _).val x = (e.symm a).val ((e.symm b).val x)
        rw [ev, ev]
      refine ⟨fun a b => (e.symm a).val b, ?_, ?_, ?_, ?_, ev⟩
      · intro a b c; dsimp only; rw [prod]; rfl
      · intro a b c
        have h : e.symm (a+b) = e.symm a + e.symm b := by
          apply hi
          change (e.symm _).val x = (e.symm a).val x + (e.symm b).val x
          rw [ev, ev, ev]
        dsimp only; rw [h]; rfl
      · intro a b c; exact map_add _ _ _
      · intro a
        have h : e.symm x = 1 := hi (ev x)
        dsimp only; rw [h]; rfl
  refine ⟨crit, ?_⟩
  rintro ⟨g, hg⟩
  constructor
  · intro h a
    obtain ⟨S, _, hs⟩ := crit.mp h
    obtain ⟨f, hf⟩ := hs a
    change f.val x = a at hf
    obtain ⟨k,hk⟩ := hg x
    obtain ⟨n,hn⟩ := hg (f.val g)
    refine ⟨n, ?_⟩
    rw [← hf, ← hk, map_zsmul, ← hn, smul_comm]
  · intro hx
    apply crit.mpr
    refine ⟨⊤, ?_, ?_⟩
    · intro f h he
      apply Subtype.ext
      ext a
      obtain ⟨n,rfl⟩ := hx a
      simpa only [map_zsmul] using congrArg (fun b : A => n • b) he
    · intro a
      obtain ⟨n,rfl⟩ := hx a
      exact ⟨⟨n • (1 : AddMonoid.End A), trivial⟩, rfl⟩
