import OMAStatements.S_mo_429258
import Mathlib

private def S : AddSubgroup ℝ where
  carrier := {y | ∃ a b : ℤ, y = a * Real.pi + b}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by push_cast; ring⟩
  neg_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨-a,-b,by push_cast; ring⟩

private theorem denseS : Dense (S : Set ℝ) := by
  rcases S.dense_or_cyclic with h | ⟨t,ht⟩
  · exact h
  exfalso
  have h1 : (1:ℝ) ∈ S := ⟨0,1,by simp⟩
  have hp : Real.pi ∈ S := ⟨1,0,by simp⟩
  rw [ht, ← AddSubgroup.zmultiples_eq_closure] at h1 hp
  obtain ⟨m,hm⟩ := h1
  obtain ⟨k,hk⟩ := hp
  simp only [zsmul_eq_mul] at hm hk
  have hm' : (m:ℝ) ≠ 0 := by intro hz; rw [hz,zero_mul] at hm; norm_num at hm
  apply irrational_pi
  refine ⟨(k:ℚ) / m, ?_⟩
  push_cast
  apply (div_eq_iff hm').2
  rw [← hk]
  calc (k:ℝ) = k * ((m:ℝ)*t) := by rw [hm,mul_one]
       _ = _ := by ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429258.main) := by
  intro H
  have small (n : ℕ) : ∃ a b : ℤ, 0 < (a:ℝ)*Real.pi+b ∧ (a:ℝ)*Real.pi+b < 1/(n.factorial:ℝ) := by
    have hpos : 0 < 1/(n.factorial:ℝ) := by positivity
    obtain ⟨y,hS,hy⟩ := denseS.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr hpos)
    obtain ⟨a,b,rfl⟩ := hS
    exact ⟨a,b,hy⟩
  choose a b hab using small
  have hi := H 1 a b (fun n => (a n:ℝ)*Real.pi+b n) (by intro n; simp) hab
  exact hi ⟨1,by simp⟩
