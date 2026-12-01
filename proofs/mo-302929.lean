import OMAStatements.S_mo_302929
import Mathlib

open OMA.S_mo_302929

namespace OMA.P_mo_302929

/-- The 10-element face lattice of a square: `bot`, 4 vertices, 4 edges, and `top`. -/
inductive SquareFace
  | bot | v0 | v1 | v2 | v3 | e0 | e1 | e2 | e3 | top
  deriving DecidableEq

namespace SquareFace

instance : Fintype SquareFace where
  elems := ⟨[bot, v0, v1, v2, v3, e0, e1, e2, e3, top], by decide⟩
  complete x := by cases x <;> decide

/-- Bitmask representation of each face as a subset of `{0, 1, 2, 3}`. -/
def toMask : SquareFace → Nat
  | bot => 0
  | v0  => 1
  | v1  => 2
  | v2  => 4
  | v3  => 8
  | e0  => 3
  | e1  => 6
  | e2  => 12
  | e3  => 9
  | top => 15

def leFace (a b : SquareFace) : Bool :=
  (toMask a &&& toMask b) == toMask a

instance : LE SquareFace where
  le a b := leFace a b = true

instance : DecidableRel (α := SquareFace) (· ≤ ·) :=
  fun a b => inferInstanceAs (Decidable (leFace a b = true))

instance : PartialOrder SquareFace where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

def supFace : SquareFace → SquareFace → SquareFace
  | bot, x => x
  | x, bot => x
  | top, _ => top
  | _, top => top
  | v0, v0 => v0
  | v0, v1 => e0
  | v0, v3 => e3
  | v0, e0 => e0
  | v0, e3 => e3
  | v1, v0 => e0
  | v1, v1 => v1
  | v1, v2 => e1
  | v1, e0 => e0
  | v1, e1 => e1
  | v2, v1 => e1
  | v2, v2 => v2
  | v2, v3 => e2
  | v2, e1 => e1
  | v2, e2 => e2
  | v3, v0 => e3
  | v3, v2 => e2
  | v3, v3 => v3
  | v3, e2 => e2
  | v3, e3 => e3
  | e0, v0 => e0
  | e0, v1 => e0
  | e0, e0 => e0
  | e1, v1 => e1
  | e1, v2 => e1
  | e1, e1 => e1
  | e2, v2 => e2
  | e2, v3 => e2
  | e2, e2 => e2
  | e3, v0 => e3
  | e3, v3 => e3
  | e3, e3 => e3
  | _, _ => top

def infFace : SquareFace → SquareFace → SquareFace
  | top, x => x
  | x, top => x
  | bot, _ => bot
  | _, bot => bot
  | e0, e0 => e0
  | e0, e1 => v1
  | e0, e3 => v0
  | e0, v0 => v0
  | e0, v1 => v1
  | e1, e0 => v1
  | e1, e1 => e1
  | e1, e2 => v2
  | e1, v1 => v1
  | e1, v2 => v2
  | e2, e1 => v2
  | e2, e2 => e2
  | e2, e3 => v3
  | e2, v2 => v2
  | e2, v3 => v3
  | e3, e0 => v0
  | e3, e2 => v3
  | e3, e3 => e3
  | e3, v0 => v0
  | e3, v3 => v3
  | v0, e0 => v0
  | v0, e3 => v0
  | v0, v0 => v0
  | v1, e0 => v1
  | v1, e1 => v1
  | v1, v1 => v1
  | v2, e1 => v2
  | v2, e2 => v2
  | v2, v2 => v2
  | v3, e2 => v3
  | v3, e3 => v3
  | v3, v3 => v3
  | _, _ => bot

instance : Lattice SquareFace where
  sup := supFace
  le_sup_left := by decide
  le_sup_right := by decide
  sup_le := by decide
  inf := infFace
  inf_le_left := by decide
  inf_le_right := by decide
  le_inf := by decide

instance : BoundedOrder SquareFace where
  top := top
  le_top := by decide
  bot := bot
  bot_le := by decide

lemma triple_le_sup : ∀ a b c : SquareFace, c ≤ a ⊔ b ∨ b ≤ a ⊔ c ∨ a ≤ b ⊔ c := by
  decide

lemma card_eq_ten : Fintype.card SquareFace = 10 := rfl

lemma vcDim_le_two : latticeVCDim SquareFace ≤ 2 := by
  unfold latticeVCDim Finset.vcDim
  refine Finset.sup_le ?_
  intro s hs
  simp only [Finset.mem_shatterer] at hs
  by_contra hcard
  have hlt : 2 < s.card := by omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hlt
  have hget : ∀ t : Finset SquareFace, t ⊆ s → ∃ x : SquareFace, ∀ y ∈ s, y ≤ x ↔ y ∈ t := by
    intro t ht
    obtain ⟨u, hu, hsu⟩ := hs ht
    simp only [principalIdeals, Finset.mem_image, Finset.mem_univ, true_and] at hu
    obtain ⟨x, rfl⟩ := hu
    refine ⟨x, fun y hy => ?_⟩
    rw [← hsu]
    simp [hy]
  have h1 : ¬ (c ≤ a ⊔ b) := by
    have hsub : ({a, b} : Finset SquareFace) ⊆ s := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    obtain ⟨x, hx⟩ := hget {a, b} hsub
    have hax : a ≤ x := (hx a ha).mpr (by simp)
    have hbx : b ≤ x := (hx b hb).mpr (by simp)
    have hcx : ¬ c ≤ x := fun h => by
      have := (hx c hc).mp h
      simp [hac.symm, hbc.symm] at this
    exact fun h => hcx (h.trans (sup_le hax hbx))
  have h2 : ¬ (b ≤ a ⊔ c) := by
    have hsub : ({a, c} : Finset SquareFace) ⊆ s := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    obtain ⟨x, hx⟩ := hget {a, c} hsub
    have hax : a ≤ x := (hx a ha).mpr (by simp)
    have hcx : c ≤ x := (hx c hc).mpr (by simp)
    have hbx : ¬ b ≤ x := fun h => by
      have := (hx b hb).mp h
      simp [hab.symm, hbc] at this
    exact fun h => hbx (h.trans (sup_le hax hcx))
  have h3 : ¬ (a ≤ b ⊔ c) := by
    have hsub : ({b, c} : Finset SquareFace) ⊆ s := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    obtain ⟨x, hx⟩ := hget {b, c} hsub
    have hbx : b ≤ x := (hx b hb).mpr (by simp)
    have hcx : c ≤ x := (hx c hc).mpr (by simp)
    have hax : ¬ a ≤ x := fun h => by
      have := (hx a ha).mp h
      simp [hab, hac] at this
    exact fun h => hax (h.trans (sup_le hbx hcx))
  rcases triple_le_sup a b c with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

lemma supIrred_mem : ∀ x : SquareFace, SupIrred x → x ∈ ({v0, v1, v2, v3} : Finset SquareFace) := by
  intro x hx
  cases x with
  | v0 => simp
  | v1 => simp
  | v2 => simp
  | v3 => simp
  | bot => exact absurd rfl hx.ne_bot
  | e0 =>
    rcases hx.2 (show v0 ⊔ v1 = e0 from rfl) with h | h <;> exact absurd h (by decide)
  | e1 =>
    rcases hx.2 (show v1 ⊔ v2 = e1 from rfl) with h | h <;> exact absurd h (by decide)
  | e2 =>
    rcases hx.2 (show v2 ⊔ v3 = e2 from rfl) with h | h <;> exact absurd h (by decide)
  | e3 =>
    rcases hx.2 (show v3 ⊔ v0 = e3 from rfl) with h | h <;> exact absurd h (by decide)
  | top =>
    rcases hx.2 (show e0 ⊔ e2 = top from rfl) with h | h <;> exact absurd h (by decide)

lemma infIrred_mem : ∀ x : SquareFace, InfIrred x → x ∈ ({e0, e1, e2, e3} : Finset SquareFace) := by
  intro x hx
  cases x with
  | e0 => simp
  | e1 => simp
  | e2 => simp
  | e3 => simp
  | top => exact absurd rfl hx.ne_top
  | v0 =>
    rcases hx.2 (show e3 ⊓ e0 = v0 from rfl) with h | h <;> exact absurd h (by decide)
  | v1 =>
    rcases hx.2 (show e0 ⊓ e1 = v1 from rfl) with h | h <;> exact absurd h (by decide)
  | v2 =>
    rcases hx.2 (show e1 ⊓ e2 = v2 from rfl) with h | h <;> exact absurd h (by decide)
  | v3 =>
    rcases hx.2 (show e2 ⊓ e3 = v3 from rfl) with h | h <;> exact absurd h (by decide)
  | bot =>
    rcases hx.2 (show e0 ⊓ e2 = bot from rfl) with h | h <;> exact absurd h (by decide)

lemma card_supIrred_le : Nat.card {x : SquareFace // SupIrred x} ≤ 4 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    (Finset.univ.filter (SupIrred (α := SquareFace))).card
        ≤ ({v0, v1, v2, v3} : Finset SquareFace).card := by
          refine Finset.card_le_card ?_
          intro x hx
          exact supIrred_mem x (Finset.mem_filter.mp hx).2
    _ = 4 := by decide

lemma card_infIrred_le : Nat.card {x : SquareFace // InfIrred x} ≤ 4 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    (Finset.univ.filter (InfIrred (α := SquareFace))).card
        ≤ ({e0, e1, e2, e3} : Finset SquareFace).card := by
          refine Finset.card_le_card ?_
          intro x hx
          exact infIrred_mem x (Finset.mem_filter.mp hx).2
    _ = 4 := by decide

end SquareFace

end OMA.P_mo_302929

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302929.main) := by
  intro h
  have hle := h 2 2 (by omega) (by omega) OMA.P_mo_302929.SquareFace
    OMA.P_mo_302929.SquareFace.vcDim_le_two
    OMA.P_mo_302929.SquareFace.card_supIrred_le
    OMA.P_mo_302929.SquareFace.card_infIrred_le
  rw [OMA.P_mo_302929.SquareFace.card_eq_ten] at hle
  have hprod : Fintype.card (Fin 2 → Fin (2 + 1)) = 9 := by
    simp
  omega
