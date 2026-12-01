import OMAStatements.S_mo_425323
import Mathlib
open Polynomial OMA.S_mo_425323
noncomputable section
private lemma constant_mem (p : conic) : ∃ c : ℂ, (p.val).coeff 0 = C c := by
  apply Algebra.adjoin_induction (p := fun x _ => ∃ c : ℂ, x.coeff 0 = C c) (s := ({t,t*s,t*s^2} : Set P)) (R := ℂ) _ _ _ _ p.property
  · intro x hx
    rcases hx with h | h | h <;> subst x <;> exact ⟨0, by simp [t,s,coeff_mul]⟩
  · intro r
    exact ⟨r, by simp [Polynomial.algebraMap_apply]⟩
  · rintro x y hx hy ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b, by simp [ha,hb]⟩
  · rintro x y hx hy ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a*b, by simp [coeff_mul,ha,hb]⟩
private lemma unit_deg (p : conic) (hp : p.val ≠ 0) (hd : p.val.natDegree = 0) : IsUnit p := by
  obtain ⟨c,hc⟩ := constant_mem p
  have he : p.val = C (C c) := by rw [← hc]; exact eq_C_of_natDegree_eq_zero hd
  have hn : c ≠ 0 := by rintro rfl; simp_all
  have hh : p = algebraMap ℂ conic c := Subtype.ext he
  rw [hh]; exact (isUnit_iff_ne_zero.mpr hn).map _
private def a : conic := ⟨t, Algebra.subset_adjoin (by simp)⟩
private def b : conic := ⟨t*s, Algebra.subset_adjoin (by simp)⟩
private def d : conic := ⟨t*s^2, Algebra.subset_adjoin (by simp)⟩
private lemma ir : Irreducible a := by
  constructor
  · intro h
    have h' := h.map conic.val
    exact not_isUnit_X h'
  · intro x y he
    have hf : t = x.val*y.val := congrArg Subtype.val he
    have hn : x.val ≠ 0 ∧ y.val ≠ 0 := mul_ne_zero_iff.mp (hf ▸ X_ne_zero)
    have hg := congrArg natDegree hf
    rw [natDegree_mul hn.1 hn.2] at hg
    change X.natDegree = _ at hg
    rw [natDegree_X] at hg
    rcases Nat.eq_zero_or_pos x.val.natDegree with h|h
    · exact Or.inl (unit_deg x hn.1 h)
    · exact Or.inr (unit_deg y hn.2 (by omega))
theorem OMA.solution : type_of% @OMA.S_mo_425323.main := by
  intro H
  have hp := UniqueFactorizationMonoid.irreducible_iff_prime.mp ir
  have hab : a ∣ b*b := ⟨d, Subtype.ext (by change (t*s)*(t*s) = t*(t*s^2); ring)⟩
  obtain ⟨q,hq⟩ := (hp.dvd_or_dvd hab).elim id id
  have he : t*s = t*q.val := congrArg Subtype.val hq
  have hs := mul_left_cancel₀ (show t ≠ 0 from X_ne_zero) he
  obtain ⟨c,hc⟩ := constant_mem q
  rw [← hs] at hc
  have hh : (X : Polynomial ℂ) = C c := by simpa [s] using hc
  have hd := congrArg natDegree hh
  simp at hd
