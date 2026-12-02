import OMAStatements.S_mo_358902
import Mathlib

namespace OMA.P266b

open OMA.S_mo_358902

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem walk_oneChain : ∀ {u v : V} (w : G.Walk u v), IsOneChain G (walkChain w)
  | _, _, .nil => ⟨fun _ _ _ => rfl, fun _ _ => by simp [walkChain]⟩
  | _, _, .cons (u := a) (v := b) h w => by
    obtain ⟨h1, h2⟩ := walk_oneChain w
    refine ⟨fun x y hxy => ?_, fun x y => ?_⟩
    · simp only [walkChain]
      rw [h1 x y hxy]
      unfold edgeChain
      have : ¬ (x = a ∧ y = b) := by rintro ⟨rfl, rfl⟩; exact hxy h
      have : ¬ (x = b ∧ y = a) := by rintro ⟨rfl, rfl⟩; exact hxy h.symm
      simp [*]
    · simp only [walkChain]
      rw [h2 x y]
      unfold edgeChain
      simp only [and_comm (a := y = a), and_comm (a := y = b)]
      ring

theorem walk_bdry : ∀ {u v : V} (w : G.Walk u v) (z : V),
    bdry1 (walkChain w) z = (if z = v then 1 else 0) - (if z = u then 1 else 0)
  | _, _, .nil, z => by simp [bdry1, walkChain]
  | _, _, .cons (u := a) (v := b) h w, z => by
    have ih := walk_bdry w z
    unfold bdry1 at *
    simp only [walkChain]
    rw [Finset.sum_add_distrib, ih]
    unfold edgeChain
    simp only [ite_and, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring

noncomputable def sgn (x y : V) : ZMod 2 :=
  if Fintype.equivFin V x < Fintype.equivFin V y then 1 else 0

noncomputable def psi (c : V → V → ℤ) : ZMod 2 := ∑ x : V, ∑ y : V, ((c x y : ℤ) : ZMod 2) * sgn x y

theorem psi_edge (a b : V) (hab : a ≠ b) : psi (edgeChain a b) = 1 := by
  unfold psi edgeChain
  push_cast
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, ite_and,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hne : Fintype.equivFin V a ≠ Fintype.equivFin V b := fun h => hab ((Fintype.equivFin V).injective h)
  unfold sgn
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h, if_neg (not_lt.2 h.le)]; simp
  · rw [if_neg (not_lt.2 h.le), if_pos h]
    have : (-1 : ZMod 2) = 1 := by decide
    simpa using this

theorem psi_walk : ∀ {u v : V} (w : G.Walk u v), psi (walkChain w) = (w.length : ZMod 2)
  | _, _, .nil => by simp [psi, walkChain]
  | _, _, .cons (u := a) (v := b) h w => by
    have ih := psi_walk w
    have he := psi_edge a b h.ne
    unfold psi at *
    simp only [walkChain]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib]
    rw [ih, he, SimpleGraph.Walk.length_cons]
    push_cast; ring

end OMA.P266b

open OMA.P266b in
theorem OMA.solution : type_of% @OMA.S_mo_358902.main := by
  intro V F _ _ _ G faceBase faceCycle _ hH
  constructor
  · intro hc f
    exact SimpleGraph.two_colorable_iff_forall_loop_even.1 hc _ _
  · intro hf
    rw [SimpleGraph.two_colorable_iff_forall_loop_even]
    intro u w
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨α, hα⟩ := hH (OMA.S_mo_358902.walkChain w) (walk_oneChain w)
      (fun z => by rw [walk_bdry]; simp)
    have h1 : psi (OMA.S_mo_358902.walkChain w) = 1 := by
      rw [psi_walk]; exact (ZMod.natCast_eq_one_iff_odd).2 hodd
    have h0 : psi (OMA.S_mo_358902.walkChain w) = 0 := by
      have : OMA.S_mo_358902.walkChain w = fun x y =>
          ∑ f : F, α f * OMA.S_mo_358902.walkChain (faceCycle f) x y := by
        funext x y; exact hα x y
      rw [this]
      unfold psi
      push_cast
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro f _
      have hp := psi_walk (faceCycle f)
      rw [(ZMod.natCast_eq_zero_iff_even).2 (hf f)] at hp
      unfold psi at hp
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [hp, mul_zero]
    rw [h1] at h0
    exact one_ne_zero h0

