import OMAStatements.S_mo_460268

open SemidirectProduct in
theorem OMA.solution : type_of% @OMA.S_mo_460268.main := by
  intro k G V _ _ _ _ ρ g φ D
  have hD : ∀ v : V, D v = ρ g v - v := fun v => by
    simp [D]
  refine ⟨fun v => ?_, ?_, fun v => ?_⟩
  · rw [commutatorElement_def, ← map_inv inr, ← inl_aut, ← map_inv inl, ← map_mul inl]
    congr 1
    have : φ g (Multiplicative.ofAdd v) = Multiplicative.ofAdd (ρ g v) := rfl
    rw [this, ← ofAdd_neg, ← ofAdd_add, sub_eq_add_neg]
  · have : (Set.range fun v : V => ρ g v - v) = (D.range : Set V) := by
      ext w; simp [hD]
    rw [this, Submodule.span_eq]
  · rw [Submodule.Quotient.eq]
    exact ⟨v, hD v⟩
