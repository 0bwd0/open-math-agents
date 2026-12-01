import OMAStatements.S_mo_343158
import Mathlib

open OMA.S_mo_343158

private abbrev H := Equiv.Perm (Fin 2)
private abbrev K := H × H
private abbrev R : Act :=
  { G := K, Y := K, grp := inferInstance, act := inferInstance,
    fg := inferInstance, fy := inferInstance, ne := inferInstance,
    transitive := fun x y => ⟨y * x⁻¹, by
      change y * x⁻¹ * x = y
      simp⟩ }
private abbrev A : Act :=
  { G := K, Y := H, grp := inferInstance,
    act := MulAction.compHom H (MonoidHom.fst H H),
    fg := inferInstance, fy := inferInstance, ne := inferInstance,
    transitive := fun x y => ⟨(y * x⁻¹, 1), by
      change y * x⁻¹ * x = y
      simp⟩ }
private def k : K := (1, Equiv.swap 0 1)
private def f : Hom R A := ⟨MonoidHom.id K, Prod.fst, fun _ _ => rfl⟩
private def t : Hom R R :=
  ⟨MonoidHom.id K, fun (x : K) => x * k, fun (g : K) (x : K) => mul_assoc g x k⟩
private theorem collapse : comp f t = f := by rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343158.main) := by
  rintro ⟨D, q, L, hreg, _, hcomp, hnat⟩
  obtain ⟨p⟩ := (D R).ne
  obtain ⟨g, hg, _⟩ := (hreg R).1 p ((L t).pointMap p)
  have he : (L f).pointMap ((L t).pointMap p) = (L f).pointMap p := by
    have e := hcomp f t
    rw [collapse] at e
    exact congrArg (fun h : Hom (D R) (D A) => h.pointMap p) e.symm
  have hfix : (L f).groupMap g • (L f).pointMap p = (L f).pointMap p := by
    rw [← (L f).equivariant, hg, he]
  obtain ⟨u, _, hu⟩ := (hreg A).1 ((L f).pointMap p) ((L f).pointMap p)
  have hone : (L f).groupMap g = 1 := (hu _ hfix).trans (hu 1 (one_smul _ _)).symm
  have en := congrArg (fun h : Hom (D R) A => h.groupMap g) (hnat f)
  change (q A).groupMap ((L f).groupMap g) = (q R).groupMap g at en
  rw [hone, map_one] at en
  have ep := congrArg (fun h : Hom (D R) R => h.pointMap p) (hnat t)
  change (q R).pointMap ((L t).pointMap p) = ((q R).pointMap p : K) * k at ep
  rw [← hg, (q R).equivariant, ← en, one_smul] at ep
  have ek : (1 : K) = k := mul_left_cancel ((mul_one ((q R).pointMap p : K)).trans ep)
  have bad := congrArg (fun z : K => z.2 0) ek
  simpa [k, Equiv.swap_apply_left] using bad
