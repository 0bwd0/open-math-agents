import OMAStatements.S_mo_447497
import Mathlib

open OMA.S_mo_447497

private lemma add_rigid (a : ℂ → ℂ) (ha : Differentiable ℂ a) (hp : Function.Periodic a period) (h : ∀ z w, a (z+w) = a z + a w) : ∀ z, a z = 0 := by
  have hd (z : ℂ) : HasDerivAt a (deriv a 0) z := by
    have he : (fun w => a (w+z)) = fun w => a w + a z := funext fun w => h w z
    have hs : HasDerivAt (fun w => a (w+z)) (deriv a z) 0 := by
      have H : HasDerivAt a (deriv a z) (id (0:ℂ) + z) := by simpa using (ha z).hasDerivAt
      simpa [Function.comp_def] using H.comp 0 ((hasDerivAt_id (0:ℂ)).add_const z)
    have ht : HasDerivAt (fun w => a (w+z)) (deriv a 0) 0 := by
      rw [he]
      simpa using ((ha 0).hasDerivAt.add_const (a z))
    have hz : deriv a z = deriv a 0 := by exact hs.unique ht
    simpa [hz] using (ha z).hasDerivAt
  let b := fun z : ℂ => a z - z * deriv a 0
  have hb (z : ℂ) : HasDerivAt b 0 z := by
    change HasDerivAt (a - fun y => y * deriv a 0) 0 z
    simpa only [id_eq,one_mul, sub_self] using (hd z).sub ((hasDerivAt_id z).mul_const (deriv a 0))
  have hc (z : ℂ) := is_const_of_deriv_eq_zero (fun z => (hb z).differentiableAt) (fun z => (hb z).deriv) z 0
  have hz : a 0 = 0 := by simpa using h 0 0
  have he (z : ℂ) : a z = z * deriv a 0 := by simpa [b,hz,sub_eq_zero] using hc z
  have hn : period ≠ 0 := by simp [period, Real.pi_ne_zero]
  have ht : period * deriv a 0 = 0 := by rw [← he, ← zero_add period, hp, hz]
  simp [he, (mul_eq_zero.mp ht).resolve_left hn]

theorem OMA.solution : type_of% @OMA.S_mo_447497.main := by
  intro n F G h0
  have hm (E : EndCoord n) (z w : ℂ) : E.coeff 0 (z+w) = E.coeff 0 z * E.coeff 0 w := by
    rw [E.product]; simp [Fin.val_eq_zero]
  have hu (z : ℂ) : F.coeff 0 z ≠ 0 := by
    have H := hm F z (-z)
    simp [F.identity] at H
    intro hz
    simp [hz] at H
  have hall (k : ℕ) (hk : k < n+1) : F.coeff ⟨k,hk⟩ = G.coeff ⟨k,hk⟩ := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hzero : k = 0
      · subst k; exact h0
      let i : Fin (n+1) := ⟨k,hk⟩
      let d := fun z => F.coeff i z - G.coeff i z
      have law (z w : ℂ) : d (z+w) = F.coeff 0 z * d w + d z * F.coeff 0 w := by
        unfold d
        rw [F.product, G.product, ← Finset.sum_sub_distrib]
        trans ∑ j : Fin (n+1), ((if j = 0 then F.coeff 0 z * (F.coeff i w - G.coeff i w) else 0) + (if j = i then (F.coeff i z - G.coeff i z) * F.coeff 0 w else 0))
        · apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j = 0
          · subst j; simp [i,hzero, ← h0, mul_sub]
          by_cases hji : j = i
          · subst j; simp [i,hj, ← h0, sub_mul]
          by_cases hle : j.val ≤ i.val
          · have hlt : j.val < k := by change j.val < i.val; exact lt_of_le_of_ne hle (by intro e; apply hji; exact Fin.ext e)
            have hjp : 0 < j.val := Nat.pos_of_ne_zero (by intro e; apply hj; exact Fin.ext (by simp [e]))
            simp [hj,hji,hle,ih j.val hlt j.isLt, ih (k-j.val) (by omega) (by omega), i]
          · simp [hle,hj,hji]
        · simp [Finset.sum_add_distrib]
      let a := fun z => d z / F.coeff 0 z
      have ha : Differentiable ℂ a := ((F.holo i).sub (G.holo i)).div (F.holo 0) hu
      have hp : Function.Periodic a period := ((F.descends i).sub (G.descends i)).div (F.descends 0)
      have hh (z w : ℂ) : a (z+w) = a z + a w := by
        dsimp [a]; rw [law,hm]; field_simp [hu]; ring
      funext z
      have H := add_rigid a ha hp hh z
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp H).resolve_right (hu z))
  cases F; cases G; congr 1; funext i; exact hall i.val i.isLt
