import OMAStatements.S_mo_171968
import Mathlib
open OMA.S_mo_171968

theorem OMA.solution : type_of% @OMA.S_mo_171968.main := by
  classical
  intro k n hk hn
  constructor
  · let A := {m : Table n // Admissible n k m}
    let g (m : A) := m.property.2.choose
    let code (m : A) := (g m, fun (x : Fin n) (i : Fin k) => m.val x (g m i))
    have inj : Function.Injective code := by
      intro m t h
      have hg : g m = g t := congrArg Prod.fst h
      have hc : (fun x i => m.val x (g m i)) = (fun x i => t.val x (g t i)) := congrArg Prod.snd h
      have hall := m.property.2.choose_spec (fun y => ∀ x, m.val x y = t.val x y)
      have H : ∀ y x, m.val x y = t.val x y := by
        apply hall
        · intro i x
          change m.val x (g m i) = t.val x (g m i)
          simpa only [← hg] using congrFun (congrFun hc x) i
        · intro y z hy hz x
          rw [← m.property.1, hz, hy, t.property.1, hz]
      exact Subtype.ext (funext fun x => funext fun y => H y x)
    have h := Nat.card_le_card_of_injective code inj
    simpa [A, Nat.card_eq_fintype_card, Fintype.card_fun, pow_add, pow_mul, Nat.mul_comm] using h
  · rintro m ⟨assoc, g, gen⟩ ⟨z, hz⟩
    let D := Fin k ⊕ ((Fin k × Fin k) ⊕ Unit)
    let f : D → Fin n := Sum.elim g (Sum.elim (fun p => m (g p.1) (g p.2)) (fun _ => z))
    have zr (x : Fin n) : m z x = z := by
      calc
        m z x = m (m (m z z) z) x := congrArg (fun a => m a x) (hz z z z).symm
        _ = z := hz _ _ _
    have zl (x : Fin n) : m x z = z := by
      calc
        m x z = m x (m (m z z) z) := congrArg (m x) (hz z z z).symm
        _ = m (m x (m z z)) z := (assoc _ _ _).symm
        _ = z := hz _ _ _
    have sur : Function.Surjective f := by
      apply gen (fun x => ∃ d, f d = x)
      · intro i
        exact ⟨Sum.inl i, rfl⟩
      · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        rcases a with i | (p | u)
        · rcases b with j | (q | v)
          · exact ⟨Sum.inr (Sum.inl (i,j)), rfl⟩
          · refine ⟨Sum.inr (Sum.inr ()), ?_⟩
            change z = m (g i) (m (g q.1) (g q.2))
            rw [← assoc, hz]
          · exact ⟨Sum.inr (Sum.inr ()), (zl _).symm⟩
        · exact ⟨Sum.inr (Sum.inr ()), (hz _ _ _).symm⟩
        · exact ⟨Sum.inr (Sum.inr ()), (zr _).symm⟩
    simpa [D, sq, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using Fintype.card_le_of_surjective f sur
