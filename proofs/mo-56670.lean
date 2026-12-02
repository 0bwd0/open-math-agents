import OMAStatements.S_mo_56670
import Mathlib

namespace OMA.H56670
open OMA.S_mo_56670

def P (G : SimpleGraph (Fin 6)) : Prop :=
  ∀ x y : Fin 6, x.val < 3 → 3 ≤ y.val → ¬ G.Adj x y

def Agree (G G' : SimpleGraph (Fin 6)) : Prop :=
  ∀ x y : Fin 6, x.val < 3 → y.val < 3 → (G.Adj x y ↔ G'.Adj x y)

theorem P_lc (u : Fin 6) (G : SimpleGraph (Fin 6)) (h : P G) : P (lc u G) := by
  intro x y hx hy
  have hxy : ¬ G.Adj x y := h x y hx hy
  have hyx : ¬ G.Adj y x := fun e => hxy e.symm
  have hu : ¬ (G.Adj u x ∧ G.Adj u y) := by
    rintro ⟨h1, h2⟩
    by_cases hu3 : u.val < 3
    · exact h u y hu3 hy h2
    · exact h x u hx (by omega) h1.symm
  simp only [lc, SimpleGraph.fromRel_adj, Xor]
  rintro ⟨-, h1 | h1⟩
  · rcases h1 with ⟨a, -⟩ | ⟨b, -⟩
    · exact hxy a
    · exact hu b
  · rcases h1 with ⟨a, -⟩ | ⟨b, -⟩
    · exact hyx a
    · exact hu ⟨b.2, b.1⟩

theorem Agree_lc (u : Fin 6) (G G' : SimpleGraph (Fin 6)) (hG : P G) (hG' : P G')
    (h : Agree G G') : Agree (lc u G) (lc u G') := by
  intro x y hx hy
  by_cases hu3 : u.val < 3
  · have e1 := h x y hx hy
    have e2 := h y x hy hx
    have e3 := h u x hu3 hx
    have e4 := h u y hu3 hy
    simp only [lc, SimpleGraph.fromRel_adj, Xor]
    rw [e1, e2, e3, e4]
  · have a1 : ¬ G.Adj u x := fun e => hG x u hx (by omega) e.symm
    have a2 : ¬ G'.Adj u x := fun e => hG' x u hx (by omega) e.symm
    have e1 := h x y hx hy
    have e2 := h y x hy hx
    simp only [lc, SimpleGraph.fromRel_adj, Xor]
    rw [e1, e2]
    simp [a1, a2]

theorem word_inv (l : List (Fin 6)) : ∀ G G' : SimpleGraph (Fin 6), P G → P G' → Agree G G' →
    P (word l G) ∧ P (word l G') ∧ Agree (word l G) (word l G') := by
  induction l with
  | nil => intro G G' h1 h2 h3; exact ⟨h1, h2, h3⟩
  | cons u l ih =>
    intro G G' h1 h2 h3
    obtain ⟨a, b, c⟩ := ih G G' h1 h2 h3
    refine ⟨P_lc u _ a, P_lc u _ b, ?_⟩
    exact Agree_lc u _ _ a b c

def g0 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel fun x y => (x.val, y.val) ∈ [(0, 1), (1, 2), (3, 4), (4, 5)]

theorem hP0 : P g0 := by
  intro x y hx hy
  fin_cases x <;> fin_cases y <;> simp_all [g0]

theorem hP4 : P (lc 4 g0) := P_lc 4 g0 hP0

theorem hA : Agree g0 (lc 4 g0) := by
  intro x y hx hy
  fin_cases x <;> fin_cases y <;> simp_all [g0, lc]

theorem h4 : ¬ (lc 4 g0).Adj 0 2 := by simp [g0, lc]
theorem h1 : (lc 1 g0).Adj 0 2 := by simp [g0, lc]
theorem h35 : (lc 4 g0).Adj 3 5 := by simp [g0, lc]
theorem h35' : ¬ g0.Adj 3 5 := by simp [g0]
theorem h02 : ¬ g0.Adj 0 2 := by simp [g0]

end OMA.H56670

open OMA.H56670 OMA.S_mo_56670 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_56670.main) := by
  classical
  intro hmain
  let X : Orbit g0 := ⟨g0, [], rfl⟩
  let Y : Orbit g0 := ⟨lc 4 g0, [4], rfl⟩
  let Z : Orbit g0 := ⟨lc 1 g0, [1], rfl⟩
  have hXY : X ≠ Y := by
    intro e
    have := congrArg (fun H : Orbit g0 => H.1.Adj 3 5) e
    simp only [X, Y] at this
    exact h35' (this ▸ h35)
  have hXZ : X ≠ Z := by
    intro e
    have := congrArg (fun H : Orbit g0 => H.1.Adj 0 2) e
    simp only [X, Z] at this
    exact h02 (this ▸ h1)
  have hYZ : Y ≠ Z := by
    intro e
    have := congrArg (fun H : Orbit g0 => H.1.Adj 0 2) e
    simp only [Y, Z] at this
    exact h4 (this ▸ h1)
  let π : Equiv.Perm (Orbit g0) := Equiv.swap X Z * Equiv.swap X Y
  have hs : Equiv.Perm.sign π = 1 := by
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hXZ, Equiv.Perm.sign_swap hXY]; decide
  obtain ⟨l, hl⟩ := hmain 6 g0 π hs
  have eX : word l g0 = lc 4 g0 := by
    have := hl X
    have hπ : π X = Y := by
      simp only [π, Equiv.Perm.mul_apply, Equiv.swap_apply_left]; exact Equiv.swap_apply_of_ne_of_ne hXY.symm hYZ
    rw [hπ] at this
    exact this
  have eY : word l (lc 4 g0) = lc 1 g0 := by
    have := hl Y
    have hπ : π Y = Z := by
      simp only [π, Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
    rw [hπ] at this
    exact this
  obtain ⟨-, -, hag⟩ := word_inv l g0 (lc 4 g0) hP0 hP4 hA
  have := hag 0 2 (by decide) (by decide)
  rw [eX, eY] at this
  exact h4 (this.mpr h1)
