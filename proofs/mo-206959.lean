import OMAStatements.S_mo_206959
import Mathlib
open OMA.S_mo_206959
noncomputable section
private def wave (n : ℕ) (s : ℝ) (p : ℝ × ℝ) := (2+s*(Real.sin (p.1*n*Real.pi)+Real.sin (p.2*n*Real.pi)))/4
private theorem bounds (n : ℕ) (p : ℝ × ℝ) : -2 ≤ Real.sin (p.1*n*Real.pi)+Real.sin (p.2*n*Real.pi) ∧ Real.sin (p.1*n*Real.pi)+Real.sin (p.2*n*Real.pi) ≤ 2 := by constructor <;> linarith [Real.neg_one_le_sin (p.1*n*Real.pi), Real.neg_one_le_sin (p.2*n*Real.pi), Real.sin_le_one (p.1*n*Real.pi), Real.sin_le_one (p.2*n*Real.pi)]
theorem OMA.solution : type_of% @OMA.S_mo_206959.main := by
 intro n hn
 have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
 have nz : (n:ℝ) ≠ 0 := by linarith
 let t : ℝ := 1/(2*n)
 have ht : (t,t) ∈ Sq := by
  have h : t ∈ Set.Icc (0:ℝ) 1 := ⟨by dsimp [t]; positivity, by dsimp [t]; apply (div_le_iff₀ (by positivity)).2; linarith⟩
  exact ⟨h,h⟩
 have he : t*n*Real.pi = Real.pi/2 := by dsimp [t]; field_simp
 have hw (s : ℝ) (hs : s = 1 ∨ s = -1) : Graphon (wave n s) := by
  refine ⟨?_, ?_, ?_, (0,0), by norm_num [Sq], (t,t), ht, ?_⟩
  · unfold wave; fun_prop
  · intro p _; obtain ⟨h,k⟩ := bounds n p; rcases hs with rfl|rfl <;> constructor <;> unfold wave <;> linarith
  · intro x y; simp [wave, add_comm]
  · rcases hs with rfl|rfl <;> norm_num [wave, he, Real.sin_pi_div_two]
 constructor
 · refine ⟨wave n 1, wave n (-1), hw _ (Or.inl rfl), hw _ (Or.inr rfl), ⟨(t,t), ht, ?_⟩, ?_⟩
   · norm_num [wave, he, Real.sin_pi_div_two]
   · intro σ; ext i j
     have z (k : Fin n) : Real.sin (((k.val:ℝ)+1)/n*n*Real.pi) = 0 := by rw [div_mul_cancel₀ _ nz]; exact_mod_cast Real.sin_nat_mul_pi (k.val+1)
     simp [obs, wave, z]
 · constructor
   · intro a ha
     refine ⟨?_, ?_, ?_, (0,0), by norm_num [Sq], (1,1), by norm_num [Sq], ?_⟩
     · unfold family; fun_prop
     · intro p hp; obtain ⟨⟨hx,hX⟩,hy,hY⟩ := hp
       constructor
       · unfold family; have := ha.1; positivity
       · unfold family; nlinarith [mul_le_mul_of_nonneg_left (add_le_add hX hY) ha.1.le, ha.2]
     · intro x y; simp [family, add_comm]
     · unfold family
       nlinarith [ha.1]
   · intro a ha b hb σ τ eq
     have le (a b : ℝ) (hb : 0 < b) (σ τ : Equiv.Perm (Fin n)) (h : obs (family a) σ = obs (family b) τ) : a ≤ b := by
       let m : Fin n := ⟨n-1, by omega⟩
       let i := σ.symm m
       have e := congrFun (congrFun h i) i
       have em : (m.val:ℝ)+1 = n := by exact_mod_cast (show m.val+1=n by dsimp [m]; omega)
       have hk : (((τ i).val:ℝ)+1)/n ≤ 1 := by apply (div_le_iff₀ (by positivity)).2; simp only [one_mul]; exact_mod_cast (τ i).isLt
       simp [obs, family, i, em, nz] at e
       dsimp [i] at hk
       nlinarith [mul_le_mul_of_nonneg_left hk hb.le]
     exact le_antisymm (le a b hb.1 σ τ eq) (le b a ha.1 τ σ eq.symm)
end
