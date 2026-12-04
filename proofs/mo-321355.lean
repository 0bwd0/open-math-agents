import OMAStatements.S_mo_321355
open OMA.S_mo_321355
open Polynomial

lemma lamplighter_iterate_sum (n m : ℕ) (s : State n) :
    (transfer^[m] (fun t : State n => X ^ dark t)) s =
      ∑ w : Fin m → Fin 3, (X : ℕ[X]) ^ visits m s w := by
  induction m generalizing s with
  | zero =>
      classical
      simp [visits]
  | succ m ih =>
      classical
      let e : (Fin 3 × (Fin m → Fin 3)) ≃ (Fin (m + 1) → Fin 3) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun w => (w 0, Fin.tail w)
          left_inv := by
            intro p
            simp
          right_inv := by
            intro w
            funext i
            refine Fin.cases ?_ ?_ i
            · simp
            · intro j
              simp [Fin.tail] }
      calc
        (transfer^[m + 1] (fun t : State n => X ^ dark t)) s =
            transfer (transfer^[m] (fun t : State n => X ^ dark t)) s := by
          rw [Function.iterate_succ_apply']
        _ = ∑ a : Fin 3, ∑ w : Fin m → Fin 3,
            (X : ℕ[X]) ^ dark s * X ^ visits m (step s a) w := by
          change (X : ℕ[X]) ^ dark s *
            (∑ a : Fin 3, (transfer^[m] (fun t : State n => X ^ dark t)) (step s a)) = _
          simp only [ih, Finset.mul_sum]
        _ = ∑ p : Fin 3 × (Fin m → Fin 3), (X : ℕ[X]) ^ visits (m + 1) s (e p) := by
          rw [Fintype.sum_prod_type]
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro w _
          simp [e, visits, pow_add]
        _ = _ := e.sum_comp (fun w => (X : ℕ[X]) ^ visits (m + 1) s w)

theorem OMA.solution : type_of% @OMA.S_mo_321355.main := by
  classical
  intro n hn m k
  rw [series, PowerSeries.coeff_mk, lamplighter_iterate_sum]
  simp [Polynomial.coeff_X_pow, Finset.sum_boole, eq_comm]
