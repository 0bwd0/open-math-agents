import OMAStatements.S_mo_468958
import Mathlib
open OMA.S_mo_468958 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_468958.main := by
  intro K _ n f g h _ _
  let v := family f (g+h)
  let E := aeval (R := K) (Sum.elim (X : I n → MvPolynomial (I n) K) v)
  have he (p : MvPolynomial (I n) K) : E (rename Sum.inl p) = p := by
    unfold E
    rw [aeval_rename]
    change aeval X p = p
    rw [aeval_X_left]; rfl
  have hr (p : MvPolynomial (I n) K) : E (rename Sum.inr p) = aeval v p := by
    unfold E
    rw [aeval_rename]; rfl
  have sub : graph v ≤ RingHom.ker E.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change E _ = 0
    rw [map_sub, he]
    simp [E]
  let Q := Ideal.Quotient.mkₐ K (graph v)
  have eqn : Q.comp (rename Sum.inr) = (Q.comp (rename Sum.inl)).comp (aeval v) := by
    apply algHom_ext
    intro j
    simp only [AlgHom.comp_apply, rename_X, aeval_X]
    apply Ideal.Quotient.eq.mpr
    exact Ideal.subset_span ⟨j,rfl⟩
  change Function.Injective (aeval (R := K) v) ↔ _
  constructor
  · intro hi
    apply le_antisymm _ bot_le
    intro p hp
    change p = 0
    apply hi
    rw [map_zero, ← hr]
    exact sub hp
  · intro hb
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    have hh := DFunLike.congr_fun eqn p
    simp only [AlgHom.comp_apply, hp, map_zero] at hh
    have hm : p ∈ Ideal.comap (rename (R := K) (Sum.inr : I n → I n ⊕ I n)).toRingHom (graph v) := (Ideal.Quotient.eq_zero_iff_mem (I := graph v)).mp hh
    rw [show Ideal.comap (rename (R := K) (Sum.inr : I n → I n ⊕ I n)).toRingHom (graph v) = ⊥ from hb] at hm
    exact hm
