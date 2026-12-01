import OMAStatements.S_mo_449465
import Mathlib

open OMA.S_mo_449465
private abbrev D := DualNumber ℚ
private abbrev R := DualNumber D
private instance : IsLocalRing R := IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun x => by
  simp only [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_one, isUnit_iff_ne_zero]
  by_cases h : x.fst.fst = 0 <;> simp [h])
private noncomputable def coord (S : Type) [CommRing S] [Algebra ℚ S] : DualNumber S ≃ₗ[ℚ] S × S :=
  { toFun := fun x => (x.fst,x.snd)
    invFun := fun x => ⟨x.1,x.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
private instance : FiniteDimensional ℚ D := (coord ℚ).symm.finiteDimensional
private instance : FiniteDimensional ℚ R := (coord D).symm.finiteDimensional
private instance : IsArtinianRing R := isArtinian_of_tower ℚ inferInstance
private def z : R := ⟨⟨0,1⟩,0⟩
private def t : R := ⟨0,1⟩
private lemma memM (x : R) : x ∈ M R ↔ x.fst.fst = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  simp [TrivSqZeroExt.isUnit_iff_isUnit_fst]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449465.main) := by
  intro hyp
  let e : M R := ⟨z, (memM z).2 rfl⟩
  let x : M R := ⟨t, (memM t).2 rfl⟩
  have H : HE z (-z) := by
    refine ⟨LinearMap.id, -LinearMap.id, LinearMap.id, -LinearMap.id, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext y <;> simp [diff]
  obtain ⟨a,b,h⟩ := hyp ℚ R 0 e (-e) (by simpa [e] using H)
  simp only [map_zero, zero_add] at h
  have hab := congrArg (fun q : R => q.snd.snd) (h x)
  have ha := (memM _).1 a.property
  have hb := (memM _).1 b.property
  change ((1 + (b : R)) * z * t).snd.snd = (-z * (1 + (a : R)) * t).snd.snd at hab
  simp only [TrivSqZeroExt.snd_mul,TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_add,TrivSqZeroExt.fst_add,TrivSqZeroExt.snd_neg, TrivSqZeroExt.fst_neg, TrivSqZeroExt.fst_one,TrivSqZeroExt.snd_one, op_smul_eq_smul, smul_eq_mul] at hab
  dsimp [z,t] at hab
  simp [ha,hb] at hab
  change (1 : ℚ) + 0 * _ = -(0 * _) + -1 at hab
  norm_num at hab
