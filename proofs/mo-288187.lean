import OMAStatements.S_mo_288187
import Mathlib

open OMA.S_mo_288187
private def unip {K : Type*} [Field K] (t : K) : G K :=
  ⟨!![1,t;0,1], by simp [Matrix.det_fin_two]⟩
private lemma inslice {K : Type*} [Field K] (t : K) : slice K (unip t,t^2) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_288187.main := by
  intro K _ _ _
  have orb (x z : Space K) : (∃ g : G K, act K g x = z) ↔ z.2 = x.2 := by
    constructor
    · rintro ⟨g,rfl⟩; rfl
    · intro h; use z.1 * x.1⁻¹; apply Prod.ext <;> simp [act,h]
  refine ⟨orb, ?_, ?_⟩
  · intro x
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq x.2 (by decide : 0 < 2)
    refine ⟨(unip t,t^2), ⟨inslice t,(orb _ _).2 ht⟩, ?_⟩
    rintro z ⟨⟨h00,h10,h11,hs⟩,hz⟩
    have hy := (orb _ _).1 hz
    have he : z.1.val 0 1 = t := by
      have h2 : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
      have hh : (z.1.val 0 1 - t)^2 = 0 := by
        linear_combination hs + hy - ht + (t^2 - z.1.val 0 1*t)*h2
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
    apply Prod.ext
    · apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> first | exact h00 | exact he | exact h10 | exact h11
    · exact hy.trans ht.symm
  · refine ⟨MvPolynomial.X (some (0,1)), ?_⟩
    rintro ⟨p,hp,he⟩
    let v : Coord → Polynomial K := fun i => match i with
      | none => Polynomial.X
      | some ij => Polynomial.C ((1 : G K).val ij.1 ij.2)
    let f := MvPolynomial.eval₂Hom Polynomial.C v p
    have ev (s : K) : f.eval s = value K p (1,s) := by
      change Polynomial.evalRingHom s (MvPolynomial.eval₂Hom Polynomial.C v p) = _
      rw [MvPolynomial.map_eval₂Hom]
      apply MvPolynomial.eval₂Hom_congr
      · ext a; simp
      · funext i; cases i with
        | none => simp [v,coords]
        | some ij => simp [v,coords]
      · rfl
    have eqn (t : K) : f.eval (t^2) = t := by
      have ha : act K (unip t) (1,t^2) = (unip t,t^2) := Prod.ext (mul_one _) rfl
      rw [ev, ← hp (unip t) (1,t^2), ha]
      simpa [value,coords,unip] using he (unip t,t^2) (inslice t)
    have poly : f.comp (Polynomial.X^2) = Polynomial.X := by
      apply Polynomial.funext; intro t; simpa [Polynomial.eval_comp] using eqn t
    have d := congrArg Polynomial.natDegree poly
    simp [Polynomial.natDegree_comp,Polynomial.natDegree_pow] at d
