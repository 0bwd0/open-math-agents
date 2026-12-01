import OMAStatements.S_mo_507875
import Mathlib

open OMA.S_mo_507875

private lemma factorSum {n : ℕ} (x : Fin (n+1) → V) (y : Fin n → V) (z : V) :
    harmonic x (Fin.lastCases z y) ↔ bracket (completion x y) z = 0 := by
  classical
  unfold OMA.S_mo_507875.harmonic
  have he (σ : Equiv.Perm (Fin (n+1))) :
      (∏ i, bracket (x (σ i)) (Fin.lastCases z y i)) =
      weight x y σ * bracket (x (σ (Fin.last n))) z := by
    rw [Fin.prod_univ_castSucc]
    simp [weight]
  simp_rw [he]
  simp [completion, bracket, Prod.fst_sum, Prod.snd_sum, Finset.sum_mul,
    mul_sub, Finset.sum_sub_distrib, mul_assoc]

private lemma classify (p z : V) (hz : z ≠ 0) : bracket p z = 0 ↔
    p = 0 ∨ ∃ t : ℂ, t ≠ 0 ∧ z = t • p := by
  rcases p with ⟨a,b⟩
  rcases z with ⟨c,d⟩
  change a*d-b*c = 0 ↔ _
  constructor
  · intro h
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · subst b; exact Or.inl rfl
      · have hc : c = 0 := by simpa [hb] using h
        subst c
        have hd : d ≠ 0 := fun e => hz (by simp [e])
        right
        refine ⟨d/b, div_ne_zero hd hb, ?_⟩
        ext <;> simp [hb]
    · have hc : c ≠ 0 := by
        intro e
        subst c
        have hd : d = 0 := by simpa [ha] using h
        exact hz (by simp [hd])
      right
      refine ⟨c/a, div_ne_zero hc ha, ?_⟩
      apply Prod.ext
      · change c = c/a*a
        field_simp
      · change d = c/a*b
        field_simp
        linear_combination h
  · rintro (h | ⟨t, _, h⟩)
    · have ha := congrArg Prod.fst h
      have hb := congrArg Prod.snd h
      change a = 0 at ha
      change b = 0 at hb
      simp [ha,hb]
    · have hc := congrArg Prod.fst h
      have hd := congrArg Prod.snd h
      change c = t*a at hc
      change d = t*b at hd
      rw [hc,hd]; ring

theorem OMA.solution : type_of% @OMA.S_mo_507875.main := by
  intro n _ x y _ _ _ z hz _
  exact (factorSum x y z).trans (classify _ _ hz)
