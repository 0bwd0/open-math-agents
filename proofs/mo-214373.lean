import OMAStatements.S_mo_214373

namespace OMA.X_mo_214373

def bv (b : Bool) : ZMod 3 := if b then 1 else 0

theorem bv_inj : ∀ a b : Bool, bv a = bv b → a = b := by decide

theorem avg : ∀ a b c : Bool, bv a + bv a = bv b + bv c → b = a ∧ c = a := by decide

def vec (n : ℕ) (i : Fin (2 ^ n)) : Fin n → ZMod 3 := fun m => bv ((i : ℕ).testBit m)

theorem vec_inj (n : ℕ) : Function.Injective (vec n) := by
  intro i j h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < n
  · exact bv_inj _ _ (congrFun h ⟨b, hb⟩)
  · have h2 : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le i.2 h2),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le j.2 h2)]

end OMA.X_mo_214373

open OMA.X_mo_214373 in
theorem OMA.solution : type_of% @OMA.S_mo_214373.main := by
  intro n
  refine ⟨vec n, vec_inj n, fun i m => ?_, fun i j k hne heq => ?_⟩
  · unfold vec bv; split <;> simp
  · apply hne
    have hj : vec n j = vec n i := funext fun m => by
      have e := congrFun heq m
      simp only [Pi.add_apply, vec] at e
      have := avg _ _ _ e
      simp only [vec]; rw [this.1]
    have hk : vec n k = vec n i := funext fun m => by
      have e := congrFun heq m
      simp only [Pi.add_apply, vec] at e
      have := avg _ _ _ e
      simp only [vec]; rw [this.2]
    exact ⟨(vec_inj n hj).symm, (vec_inj n hj).trans (vec_inj n hk).symm⟩
