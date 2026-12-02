import OMAStatements.S_mo_331096
import Mathlib

namespace OMA.W266A
open OMA.S_mo_331096

theorem stage_iff {d : ℕ} (j : Fin d) (s : Controls j) (z y : Word d) :
    stage j s z = y ↔ ∀ p : Switch j,
      (if s p then (fun b => readPair z p (!b)) = readPair y p
        else readPair z p = readPair y p) := by
  constructor
  · intro h p
    have key : ∀ b : Bool, switchAt j (Function.update p.val j b) = p := by
      intro b
      apply Subtype.ext
      simp only [switchAt, Function.update_idem]
      exact Function.update_eq_self_iff.mpr p.2.symm
    have hb : ∀ b : Bool, y (Function.update p.val j b) =
        readPair z p (sourceSide (s p) b) := by
      intro b
      rw [← h]
      simp only [stage, key b, Function.update_self]
    cases hs : s p
    · simp only [Bool.false_eq_true, if_false]
      funext b
      have := hb b
      simp only [hs, sourceSide, Bool.false_eq_true, if_false] at this
      simp only [readPair] at this ⊢
      rw [this]
    · simp only [if_true]
      funext b
      have := hb b
      simp only [hs, sourceSide, if_true] at this
      simp only [readPair] at this ⊢
      rw [this]
  · intro h
    funext v
    have hv : Function.update (switchAt j v).val j (v j) = v := by
      simp only [switchAt, Function.update_idem, Function.update_eq_self]
    have hp := h (switchAt j v)
    simp only [stage]
    cases hs : s (switchAt j v)
    · rw [hs] at hp
      simp only [Bool.false_eq_true, if_false] at hp
      have := congrFun hp (v j)
      simp only [readPair, hv] at this
      simp only [sourceSide, Bool.false_eq_true, if_false, readPair, hv]
      exact this
    · rw [hs] at hp
      simp only [if_true] at hp
      have := congrFun hp (v j)
      simp only [readPair] at this
      simp only [sourceSide, if_true, readPair]
      rw [hv] at this
      exact this

theorem pc_eq {d : ℕ} (j : Fin d) (z y : Word d) (p : Switch j) :
    pairCount (readPair z p) (readPair y p) =
      ∑ c : Bool, (if (if c then (fun b => readPair z p (!b)) = readPair y p
        else readPair z p = readPair y p) then 1 else 0) := by
  classical
  rw [Fintype.sum_bool]
  simp only [pairCount, if_true, Bool.false_eq_true, if_false]
  rw [add_comm]

theorem stage_count {d : ℕ} (j : Fin d) (z y : Word d) :
    (∑ s : Controls j, if stage j s z = y then 1 else 0) = transfer j z y := by
  classical
  simp only [stage_iff]
  unfold transfer
  simp only [pc_eq]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_boole]
  simp

theorem mult_eq {d : ℕ} : ∀ (js : List (Fin d)) (x y : Word d),
    OMA.S_mo_331096.multiplicity js x y = recurrence js x y
  | [], x, y => by
    classical
    show (∑ _h : Unit, if x = y then 1 else 0) = _
    simp [recurrence]
  | j :: js, x, y => by
    classical
    have ih := fun z => mult_eq js x z
    simp only [recurrence, ← ih]
    simp only [OMA.S_mo_331096.multiplicity, count]
    change (∑ a : Controls j × Settings js,
      if stage j a.1 (run js a.2 x) = y then 1 else 0) = _
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [stage_count]
    simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    rw [Finset.sum_ite_eq]
    simp

end OMA.W266A

open OMA.S_mo_331096 in
theorem OMA.solution : type_of% @OMA.S_mo_331096.main := by
  intro d w y _
  exact OMA.W266A.mult_eq _ _ _

