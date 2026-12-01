import OMAStatements.S_mo_122015
import Mathlib

private theorem sameOrd {H : Type*} [Group H] {x y : H} (h : x*y = 1) : orderOf x = orderOf y := by
  have e : x = y⁻¹ := eq_inv_of_mul_eq_one_left h
  rw [e, orderOf_inv]

theorem OMA.solution : type_of% @OMA.S_mo_122015.main := by
  intro G C _ _ _ _ _ a b c ha hb hc hr hgen hfix N _ hn g hg x hx
  let f := QuotientGroup.mk' N
  have hA := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp (ha ▸ orderOf_map_dvd f a)
  have hB := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (hb ▸ orderOf_map_dvd f b)
  have hC := (Nat.dvd_prime (by decide : Nat.Prime 7)).mp (hc ▸ orderOf_map_dvd f c)
  have rel : f a * f b * f c = 1 := by rw [← map_mul, ← map_mul, hr, map_one]
  have neq : ¬ (orderOf (f a) = 1 ∧ orderOf (f b) = 1 ∧ orderOf (f c) = 1) := by
    rintro ⟨A,B,D⟩
    apply hn
    apply top_unique
    rw [← hgen]
    apply (Subgroup.closure_le N).mpr
    intro d hd
    rcases hd with h|h|h <;> subst d
    · exact (QuotientGroup.eq_one_iff a).mp (orderOf_eq_one_iff.mp A)
    · exact (QuotientGroup.eq_one_iff b).mp (orderOf_eq_one_iff.mp B)
    · exact (QuotientGroup.eq_one_iff c).mp (orderOf_eq_one_iff.mp D)
  have A : orderOf (f a) = 2 := by
    rcases hA with h|h
    · have e := orderOf_eq_one_iff.mp h
      have z := sameOrd (by simpa [e] using rel : f b * f c = 1)
      omega
    · exact h
  have B : orderOf (f b) = 3 := by
    rcases hB with h|h
    · have e := orderOf_eq_one_iff.mp h
      have z := sameOrd (by simpa [e] using rel : f a * f c = 1)
      omega
    · exact h
  have D : orderOf (f c) = 7 := by
    rcases hC with h|h
    · have e := orderOf_eq_one_iff.mp h
      have z := sameOrd (by simpa [e] using rel : f a * f b = 1)
      omega
    · exact h
  obtain ⟨u,t,k,ht,rfl⟩ := hfix x g hx
  have ot : orderOf (f t) = orderOf t := by
    rcases ht with h|h|h <;> subst t <;> omega
  have z : f (u * t ^ k * u⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hg
  simp only [map_mul, map_inv, map_zpow] at z
  have z' : f t ^ k = 1 := by
    calc
      f t ^ k = (f u)⁻¹ * (f u * f t ^ k * (f u)⁻¹) * f u := by group
      _ = 1 := by rw [z]; simp
  have zd := orderOf_dvd_iff_zpow_eq_one.mpr z'
  rw [ot] at zd
  simp [orderOf_dvd_iff_zpow_eq_one.mp zd]
