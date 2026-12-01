import OMAStatements.S_mo_332441
import Mathlib
open OMA.S_mo_332441
namespace Toroidal
private def translations (d n : ℕ) : Subgroup (Equiv.Perm (Cube d n)) where
  carrier := {p | ∃ v : Cube d n, ∀ x, p x = x + v}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro p q ⟨v,h⟩ ⟨w,f⟩
    exact ⟨w+v, fun x => by simp [Equiv.Perm.mul_apply,h,f,add_assoc]⟩
  inv_mem' := by
    rintro p ⟨v,h⟩
    refine ⟨-v, fun x => ?_⟩
    have e := h (p.symm x)
    change p.symm x = x + -v
    calc
      p.symm x = p (p.symm x) + (-v) := by rw [h]; simp
      _ = x + (-v) := by rw [p.apply_symm_apply]
private theorem top_le (d n : ℕ) : G d n d ≤ translations d n := by
  apply (Subgroup.closure_le (translations d n)).2
  rintro p ⟨S,i,y,hs,hi,h⟩
  have hu : S = Finset.univ := Finset.eq_univ_of_card _ (by simpa using hs)
  subst S
  refine ⟨fun j => if j = i then 1 else 0, fun x => ?_⟩
  funext j
  by_cases e : j = i <;> simp [h,e]
private def shear {d n : ℕ} (a b : Fin d) (hab : a ≠ b) (t : ZMod n) (x : Cube d n) : Cube d n :=
  fun j => if j = a ∧ x b = 0 then x j + t else x j
private def layer {d n : ℕ} (a b : Fin d) (h : a ≠ b) : Equiv.Perm (Cube d n) where
  toFun := shear a b h 1
  invFun := shear a b h (-1)
  left_inv := by intro x; funext j; by_cases e : j = a ∧ x b = 0 <;> simp [shear,Ne.symm h,e]
  right_inv := by intro x; funext j; by_cases e : j = a ∧ x b = 0 <;> simp [shear,Ne.symm h,e]
end Toroidal
open Toroidal
theorem OMA.solution : type_of% @OMA.S_mo_332441.main := by
  intro d n hd hn
  letI : NeZero n := ⟨by omega⟩
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  let v : Cube d n := fun j => if j = b then 1 else 0
  let t : Equiv.Perm (Cube d n) := Equiv.addRight v
  refine ⟨layer a b hab, Subgroup.subset_closure ?_, t, Subgroup.subset_closure ?_, ?_⟩
  · refine ⟨Finset.univ.erase b,a,0,by simp,by simp [hab],?_⟩
    intro x j
    change shear a b hab 1 x j = _
    simp [shear]
  · refine ⟨Finset.univ,b,0,by simp,by simp,?_⟩
    intro x j
    change x j + v j = _
    by_cases e : j = b <;> simp [e,v]
  · intro hc
    obtain ⟨w,hw⟩ := top_le d n hc
    have h1 : (1 : ZMod n) ≠ 0 := by
      intro e
      have z := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using e)
      have := Nat.le_of_dvd (by decide : 0 < 1) z
      omega
    have h2 : (1 : ZMod n) + 1 ≠ 0 := by
      intro e
      have z := (ZMod.natCast_eq_zero_iff 2 n).mp (by push_cast; convert e using 1 <;> norm_num)
      have := Nat.le_of_dvd (by decide : 0 < 2) z
      omega
    have hh (x : Cube d n) := congrFun (hw x) a
    change ∀ x : Cube d n, shear a b hab 1 (shear a b hab (-1) x + v) a = x a + w a at hh
    have e0 := hh 0
    have ev := hh v
    simp [shear,v,hab,Ne.symm hab,h1,h2] at e0 ev
    exact h1 (by linear_combination -e0 + ev)
