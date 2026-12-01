import OMAStatements.S_mo_414995
import Mathlib

open OMA.S_mo_414995 Complex

private abbrev L := period 1 (2 * I)
private abbrev M := L ⊔ AddSubgroup.zmultiples I

private theorem oneL : (1 : ℂ) ∈ L := ⟨1,0,by simp⟩
private theorem twoIL : (2*I : ℂ) ∈ L := ⟨0,1,by simp⟩
private theorem notIL : I ∉ L := by
  rintro ⟨a,b,h⟩
  have t := congrArg Complex.im h
  simp [Complex.mul_im] at t
  by_cases hb : b ≤ 0
  · have hb' : (b : ℝ) ≤ 0 := by exact_mod_cast hb
    nlinarith
  · have hb1 : 1 ≤ b := by omega
    have hb1' : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    nlinarith

private theorem imM : I ∈ M := (show AddSubgroup.zmultiples I ≤ M from le_sup_right) (AddSubgroup.mem_zmultiples I)
private theorem iEnd : I ∈ endRing M := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := AddSubgroup.mem_sup.mp hz
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,rfl⟩ := hy
  simp only [zsmul_eq_mul]
  change I * ((a : ℂ) * 1 + (b : ℂ) * (2 * I) + (c : ℂ) * I) ∈ M
  have h : I * ((a:ℂ) * 1 + (b:ℂ) * (2 * I) + (c:ℂ) * I) = (-(b*2+c) : ℤ) + a*I := by
    push_cast
    linear_combination (2*(b:ℂ)+(c:ℂ))*Complex.I_mul_I
  rw [h]
  apply M.add_mem
  · simpa [zsmul_eq_mul] using M.zsmul_mem ((show L ≤ M from le_sup_left) oneL) (-(b*2+c))
  · simpa [zsmul_eq_mul] using M.zsmul_mem imM a

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414995.main) := by
  intro h
  have htor : (2:ℕ) • I ∈ period (1:ℂ) (2*I) := by
    rw [two_smul]
    convert twoIL using 1 <;> ring
  obtain ⟨e⟩ := h 1 (2*I) I (by norm_num [Complex.mul_im, Complex.mul_re]) 2 (by decide) notIL htor
  let j : endRing M := ⟨I,iEnd⟩
  have hj : j*j = -1 := Subtype.ext Complex.I_mul_I
  let k := e.symm j
  have hk : k*k = -1 := by simpa [k] using congrArg e.symm hj
  have hc : (k:ℂ)*(k:ℂ) = -1 := congrArg Subtype.val hk
  have hz : ((k:ℂ)-I)*((k:ℂ)+I) = 0 := by linear_combination hc - Complex.I_mul_I
  have hm : (k:ℂ) ∈ L := by simpa using k.property 1 oneL
  rcases mul_eq_zero.mp hz with he|he
  · exact notIL (sub_eq_zero.mp he ▸ hm)
  · have he' : (k:ℂ) = -I := eq_neg_of_add_eq_zero_left he
    exact notIL (by simpa [he'] using L.neg_mem hm)
