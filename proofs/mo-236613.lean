import OMAStatements.S_mo_236613
import Mathlib
open OMA.S_mo_236613
variable {α : Type}
private theorem lf (h : Nat) (a : α) : Fits h (leaf a) := .leaf
private theorem lo {a x : α} (hh : Occurs α x (leaf a)) : x = a := by
  cases hh with
  | here => rfl
  | down hm _ => simp at hm
private theorem la {a x y : α} (hh : Arc α x y (leaf a)) : False := by
  cases hh <;> simp_all
private theorem ld (a : α) : Distinct (leaf a) := .node (by simp) (by simp) (by simp)
private theorem ta {p : α × α} {x y} (hh : Arc α x y (twig p)) : x = p.1 ∧ y = p.2 := by
  cases hh with
  | child hm hr =>
    simp only [List.mem_singleton] at hm
    subst_vars
    exact ⟨rfl, rfl⟩
  | down hm ha =>
    simp only [List.mem_singleton] at hm
    subst_vars
    exact (la ha).elim
private theorem impossible {t : OMA.S_mo_236613.Tree α} {x y}
    (f : Fits 0 t) (a : Arc α x y t) : False := by
  cases f
  exact la a

theorem OMA.solution : type_of% @OMA.S_mo_236613.main := by
  intro α v e h he
  unfold solve
  by_cases bad : h = 0 ∧ !e.isEmpty
  · rw [if_pos bad]
    rintro ⟨ts, hs, hv, hc⟩
    obtain ⟨p, hp⟩ : ∃ p, p ∈ e := by
      cases e with
      | nil => simp at bad
      | cons p ps => exact ⟨p, by simp⟩
    obtain ⟨t, ht, ha⟩ := hc p hp
    have hz : h = 0 := bad.1
    rw [hz] at hs
    rcases ha with ha | ha
    · exact impossible (hs t ht).1 ha
    · exact impossible (hs t ht).1 ha
  · rw [if_neg bad]
    constructor
    · refine ⟨?_, ?_, ?_⟩
      · intro t ht
        simp only [List.mem_append, List.mem_map] at ht
        rcases ht with ⟨a, ha, rfl⟩ | ⟨p, hp, rfl⟩
        · exact ⟨lf _ _, ld _,
            fun x hx => (lo hx).symm ▸ ha,
            fun _ _ hx => (la hx).elim⟩
        · obtain ⟨ha, hb, hab⟩ := he p hp
          have hh : 0 < h := by
            apply Nat.pos_of_ne_zero
            intro hz
            apply bad
            exact ⟨hz, by
              cases e with
              | nil => simp at hp
              | cons q qs => simp⟩
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hh)
          subst h
          refine ⟨.step (by
              intro t ht
              simp only [List.mem_singleton] at ht
              subst t
              exact .leaf), ?_, ?_, ?_⟩
          · refine .node (by
              intro t ht
              simp only [List.mem_singleton] at ht
              subst t
              exact ld p.2) (by
              intro t ht
              simp only [List.mem_singleton] at ht
              subst t
              intro hx
              exact hab (lo hx)) (by simp)
          · intro x hx
            cases hx with
            | here => exact ha
            | down hm hx =>
              simp only [List.mem_singleton] at hm
              subst_vars
              exact (lo hx).symm ▸ hb
          · intro x y hx
            obtain ⟨rfl, rfl⟩ := ta hx
            exact Or.inl hp
      · intro x hx
        have hm : leaf x ∈ v.map leaf := List.mem_map.mpr ⟨x, hx, rfl⟩
        have hm' : leaf x ∈ v.map leaf ++ e.map twig := List.mem_append_left _ hm
        exact ⟨leaf x, hm', .here _⟩
      · intro p hp
        have hm : twig p ∈ e.map twig := List.mem_map.mpr ⟨p, hp, rfl⟩
        have hm' : twig p ∈ v.map leaf ++ e.map twig := List.mem_append_right _ hm
        exact ⟨twig p, hm', Or.inl (.child (List.mem_singleton_self _) rfl)⟩
    · simp
