import OMAStatements.S_mo_417254
import Mathlib

open OMA.S_mo_417254

private def radialDist {α : Type*} [DecidableEq α] (L : ℕ) (x a b : α) :=
  if a = b then 0 else if a = x ∨ b = x then L else 2*L

set_option maxHeartbeats 4000000 in
private theorem starFour {α : Type*} [DecidableEq α] (L : ℕ) (x a b c e : α) :
    radialDist L x a b + radialDist L x c e ≤ max (radialDist L x a c + radialDist L x b e) (radialDist L x a e + radialDist L x b c) := by
  unfold radialDist
  grind

private theorem starMed {α : Type*} [DecidableEq α] (L : ℕ) (x a b c : α) (S : Set α)
    (hx : x ∈ S) (ha : a ∈ S) (hb : b ∈ S) : ∃ t ∈ S,
    radialDist L x a b = radialDist L x a t + radialDist L x t b ∧ radialDist L x b c = radialDist L x b t + radialDist L x t c ∧
    radialDist L x a c = radialDist L x a t + radialDist L x t c := by
  by_cases h : a = b ∨ a = c
  · refine ⟨a, ha, ?_⟩
    unfold radialDist
    grind
  by_cases h' : b = c
  · refine ⟨b, hb, ?_⟩
    unfold radialDist
    grind
  refine ⟨x, hx, ?_⟩
  unfold radialDist
  grind

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_417254.main := by
  intro m n hm hn L hL
  constructor
  · intro x
    let S : Set (Fin m ⊕ Fin n) := {y | D L x y ≤ 2*L-1}
    change TreeOn (D L) S
    have hx : x ∈ S := by simp [S,D]
    have eqv (a b) (ha : a ∈ S) (hb : b ∈ S) : D L a b = radialDist L x a b := by
      change D L x a ≤ _ at ha
      change D L x b ≤ _ at hb
      unfold D at ha hb ⊢
      unfold radialDist
      cases ha' : side a <;> cases hb' : side b <;> cases hx' : side x <;> grind
    constructor
    · intro a ha b hb c hc e he
      rw [eqv a b ha hb, eqv c e hc he, eqv a c ha hc, eqv b e hb he, eqv a e ha he, eqv b c hb hc]
      exact starFour L x a b c e
    · intro a ha b hb c hc
      obtain ⟨t, ht, h⟩ := starMed L x a b c S hx ha hb
      refine ⟨t, ht, ?_⟩
      simpa only [eqv a b ha hb, eqv a t ha ht, eqv t b ht hb, eqv b c hb hc,
        eqv b t hb ht, eqv t c ht hc, eqv a c ha hc] using h
  · intro r hr
    by_contra! h
    let i : Fin m := ⟨0, by omega⟩
    let j : Fin m := ⟨1, by omega⟩
    let k : Fin n := ⟨0, by omega⟩
    let l : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i,j]
    have hkl : k ≠ l := by simp [k,l]
    let a : Fin m ⊕ Fin n := .inl i
    let b : Fin m ⊕ Fin n := .inl j
    let c : Fin m ⊕ Fin n := .inr k
    let e : Fin m ⊕ Fin n := .inr l
    have allmem (y : Fin m ⊕ Fin n) : y ∈ ({z | D L a z ≤ r} : Set _) := by
      change D L a y ≤ r
      unfold D
      split_ifs <;> omega
    have bad := (hr a).1 a (allmem a) b (allmem b) c (allmem c) e (allmem e)
    simp [a,b,c,e,D,side,hij,hkl] at bad
    omega
