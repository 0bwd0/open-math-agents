import OMAStatements.S_mo_450256
import Mathlib

namespace OMA.W231c
open OMA.S_mo_450256

def Cr {m : ℕ} (a : Fin m → ℕ) (v : Fin m) (i : ℕ) : SetRel (State m) (State m) :=
  {x | x.2 = Function.update x.1 v (a v * x.1 v + i)}

def Dr {m : ℕ} (a : Fin m → ℕ) (v : Fin m) (i : ℕ) : SetRel (State m) (State m) :=
  {x | x.1 v % a v = i ∧ x.2 = Function.update x.1 v (x.1 v / a v)}

lemma mem_comp_CD {m : ℕ} (a : Fin m → ℕ) (v w : Fin m) (i j : ℕ) (s t : State m) :
    (s, t) ∈ (Cr a v i).comp (Dr a w j) ↔
      (Function.update s v (a v * s v + i)) w % a w = j ∧
      t = Function.update (Function.update s v (a v * s v + i)) w
        ((Function.update s v (a v * s v + i)) w / a w) := by
  simp only [SetRel.comp, Cr, Dr, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, hb, h1, h2⟩
    subst hb
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, rfl, h1, h2⟩

lemma mem_comp_DC {m : ℕ} (a : Fin m → ℕ) (v w : Fin m) (i j : ℕ) (s t : State m) :
    (s, t) ∈ (Dr a w j).comp (Cr a v i) ↔
      s w % a w = j ∧
      t = Function.update (Function.update s w (s w / a w)) v
        (a v * (Function.update s w (s w / a w)) v + i) := by
  simp only [SetRel.comp, Cr, Dr, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, ⟨h1, hb⟩, h2⟩
    subst hb
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, ⟨h1, rfl⟩, h2⟩

end OMA.W231c

open OMA.W231c in
theorem OMA.solution : type_of% @OMA.S_mo_450256.main := by
  intro m a ha
  refine ⟨fun v i => Cr a v i, fun v i => Dr a v i, ?_, ?_, ?_, ?_⟩
  · intro v i j hij
    ext ⟨s, t⟩
    simp only [mem_comp_CD, Function.update_self, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h1, -⟩
    apply hij
    apply Fin.ext
    rw [← h1, Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  · intro v i
    ext ⟨s, t⟩
    simp only [mem_comp_CD, Function.update_self, SetRel.mem_id]
    have hd : (a v * s v + i) / a v = s v := by
      rw [Nat.mul_add_div (ha v), Nat.div_eq_of_lt i.2, add_zero]
    rw [hd, Function.update_idem, Function.update_eq_self]
    constructor
    · rintro ⟨-, h⟩; exact h.symm
    · intro h
      exact ⟨by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.2], h.symm⟩
  · intro v
    ext ⟨s, t⟩
    simp only [Set.mem_iUnion, mem_comp_DC, Function.update_self, SetRel.mem_id]
    constructor
    · rintro ⟨i, h1, h2⟩
      rw [h2, Function.update_idem, ← h1, Nat.div_add_mod, Function.update_eq_self]
    · intro h
      refine ⟨⟨s v % a v, Nat.mod_lt _ (ha v)⟩, rfl, ?_⟩
      rw [Function.update_idem, Nat.div_add_mod, Function.update_eq_self, h]
  · intro v w hvw i j
    ext ⟨s, t⟩
    simp only [mem_comp_CD, mem_comp_DC, Function.update_of_ne hvw.symm,
      Function.update_of_ne hvw]
    rw [Function.update_comm hvw]
