import OMAStatements.S_mo_488064
import Mathlib
open OMA.S_mo_488064

theorem OMA.solution : type_of% @OMA.S_mo_488064.main := by
  intro k B S _ _ _ _ _ _ _ _ σ hinv hz P
  obtain ⟨z,hz,hm⟩ := hz
  have cz := Subring.mem_center_iff.mp hz
  have hs : σ z ∈ Subring.center B := Subring.mem_center_iff.mpr (by
    intro x
    obtain ⟨a,rfl⟩ := σ.surjective x
    simpa only [map_mul] using congrArg σ (cz a))
  let d : Subring.center B := ⟨σ z - z, (Subring.center B).sub_mem hs hz⟩
  have hd : d ≠ 0 := by
    intro h
    exact hm (sub_eq_zero.mp (congrArg Subtype.val h))
  have huc : IsUnit d := by
    letI := (IsSimpleRing.isField_center B).toField
    exact isUnit_iff_ne_zero.mpr hd
  have hu : IsUnit (σ z - z) := huc.map (Subring.center B).subtype.toMonoidHom
  have inj : Function.Injective P.i := by
    intro x y h
    have h' : (x,(0:B)) = (y,0) := by
      apply P.normal.1
      simpa using h
    exact congrArg Prod.fst h'
  haveI : Nontrivial S := Function.Injective.nontrivial inj
  refine ⟨⟨?_⟩⟩
  intro I
  rcases eq_bot_or_eq_top (TwoSidedIdeal.comap P.i.toRingHom I) with hb | ht
  · left
    have vanish (x : B) (hx : P.i x ∈ I) : x = 0 := by
      have hh := (TwoSidedIdeal.mem_comap P.i.toRingHom (I := I) (x := x)).mpr hx
      rw [hb] at hh
      exact (TwoSidedIdeal.mem_bot B).mp hh
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨⟨a,b⟩,rfl⟩ := P.normal.2 x
    change P.i a + P.i b * P.g ∈ I at hx
    have hc := I.sub_mem (I.mul_mem_right _ (P.i z) hx) (I.mul_mem_left (P.i z) _ hx)
    have e : (P.i a + P.i b * P.g) * P.i z - P.i z * (P.i a + P.i b * P.g) = P.i (b * (σ z - z)) * P.g := by
      rw [add_mul, mul_add, mul_assoc, P.twist, ← mul_assoc, ← mul_assoc (P.i z), ← map_mul, ← map_mul, ← map_mul, ← map_mul, cz a, mul_sub, cz b, map_sub, sub_mul]
      abel
    rw [e] at hc
    have he := I.mul_mem_right _ P.g hc
    rw [mul_assoc, P.sq, mul_one] at he
    have bz : b = 0 := hu.mul_right_cancel (by simpa using vanish _ he)
    subst b
    have az : a = 0 := vanish _ (by simpa using hx)
    apply (TwoSidedIdeal.mem_bot S).mpr
    simp [az]
  · right
    apply le_antisymm le_top
    intro x _
    have h1 : (1 : B) ∈ TwoSidedIdeal.comap P.i.toRingHom I := by
      rw [ht]
      exact TwoSidedIdeal.mem_top B
    have h1' : P.i 1 ∈ I := (TwoSidedIdeal.mem_comap P.i.toRingHom).mp h1
    rw [map_one] at h1'
    simpa using I.mul_mem_left x 1 h1'
