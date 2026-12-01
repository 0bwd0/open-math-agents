import OMAStatements.S_mo_300238
import Mathlib
open OMA.S_mo_300238
private abbrev M := Matrix (Fin 2) (Fin 2) (ZMod 6)
private lemma unitPow {s x : M} {a : ℤ} (hs : IsUnit s) (h : IPow s a x) : IsUnit x := by
  cases a with
  | ofNat n => exact (h ▸ hs.pow n : IsUnit x)
  | negSucc n => obtain ⟨u, -, rfl⟩ := h; exact Units.isUnit _
private lemma wordUnit {s t x : M} (hs : IsUnit s) (ht : IsUnit t) (h : Word s t x) : IsUnit x := by
  obtain ⟨a,b,c,A,B,C,ha,hb,hc,h|h⟩ := h
  · rw [h]; exact ((unitPow hs ha).mul (unitPow ht hb)).mul (unitPow hs hc)
  · obtain ⟨d,e,D,E,hd,he,rfl⟩ := h
    exact ((((unitPow hs ha).mul (unitPow ht hb)).mul (unitPow hs hc)).mul (unitPow ht hd)).mul (unitPow hs he)
private lemma splitUnit (a b : M) : IsUnit (a*b) ↔ IsUnit a ∧ IsUnit b := IsUnit.mul_iff
private lemma cpow {s x y : M} {a : ℤ} (hx : IsUnit x) (h : IPow s a x)
    (hc : IsUnit s → Commute y s) : Commute y x := by
  cases a with
  | ofNat n =>
    change x = s^n at h
    subst x
    by_cases hn : n = 0
    · simp [hn]
    · exact (hc ((isUnit_pow_iff hn).mp hx)).pow_right n
  | negSucc n =>
    obtain ⟨u,rfl,rfl⟩ := h
    simpa only [Units.val_pow_eq_pow_val] using ((hc u.isUnit).units_inv_right.pow_right (n+1))
private lemma cword {s t x y : M} (hx : IsUnit x) (h : Word s t x)
    (hs : IsUnit s → Commute y s) (ht : IsUnit t → Commute y t) : Commute y x := by
  obtain ⟨a,b,c,A,B,C,ha,hb,hc,h|h⟩ := h
  · subst x
    simp only [splitUnit] at hx
    exact ((cpow hx.1.1 ha hs).mul_right (cpow hx.1.2 hb ht)).mul_right (cpow hx.2 hc hs)
  · obtain ⟨d,e,D,E,hd,he,rfl⟩ := h
    simp only [splitUnit] at hx
    exact ((((cpow hx.1.1.1.1 ha hs).mul_right (cpow hx.1.1.1.2 hb ht)).mul_right (cpow hx.1.1.2 hc hs)).mul_right (cpow hx.1.2 hd ht)).mul_right (cpow hx.2 he hs)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300238.main) := by
  intro H
  obtain ⟨s,t,h⟩ := H 2 3 2 (by decide) (by decide) (by decide) (by decide)
  change ∀ x : M, Word s t x at h
  letI : Nontrivial M := ⟨⟨0, 1, by decide⟩⟩
  let A : M := !![1,1;0,1]
  let B : M := !![1,0;1,1]
  have ha : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    have hd : A.det = 1 := by decide
    simp [hd])
  have hb : IsUnit B := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    have hd : B.det = 1 := by decide
    simp [hd])
  have bad : ¬ Commute A B := by change ¬ A*B = B*A; decide
  apply bad
  apply cword hb (h B)
  · intro hs
    have ht : ¬IsUnit t := fun ht => not_isUnit_zero (wordUnit hs ht (h 0))
    exact (cword ha (h A) (fun _ => Commute.refl s) (fun h' => (ht h').elim)).symm
  · intro ht
    have hs : ¬IsUnit s := fun hs => not_isUnit_zero (wordUnit hs ht (h 0))
    exact (cword ha (h A) (fun h' => (hs h').elim) (fun _ => Commute.refl t)).symm
