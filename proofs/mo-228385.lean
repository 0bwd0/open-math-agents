import OMAStatements.S_mo_228385
import Mathlib
open OMA.S_mo_228385

private theorem rank_aux {α : Type} [LinearOrder α] {n : ℕ} (x : Fin n → α) (q : α → Prop) [DecidablePred q] (hq : ∀ {a b}, a ≤ b → q b → q a) (j : Fin n) :
 q (x (Tuple.sort x j)) ↔ j.val < (Finset.univ.filter (fun k => q (x k))).card := by
 conv_rhs => rw [← Finset.map_univ_equiv (Tuple.sort x), Finset.filter_map, Finset.card_map]
 let y := x ∘ (Tuple.sort x)
 change q (y j) ↔ j.val < (Finset.univ.filter (fun k => q (y k))).card
 have hy : Monotone y := Tuple.monotone_sort x
 constructor
 · intro h
   have sub : Finset.Iic j ⊆ Finset.univ.filter (fun k => q (y k)) := by
     intro k hk
     exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq (hy (Finset.mem_Iic.mp hk)) h⟩
   simpa [Fin.card_Iic, Nat.succ_le_iff] using Finset.card_le_card sub
 · contrapose!
   intro h
   have sub : Finset.univ.filter (fun k => q (y k)) ⊆ Finset.Iio j := by
     intro k hk
     apply Finset.mem_Iio.mpr
     by_contra! hle
     exact h (hq (hy hle) (Finset.mem_filter.mp hk).2)
   simpa [Fin.card_Iio] using Finset.card_le_card sub

private theorem hit_iff {n m : ℕ} (x : Fin n → Fin m) (j : Fin n) (s : Fin m) : HitsRank x j s ↔ s = x (Tuple.sort x j) := by
 have h₁ := rank_aux x (fun a => a < s) (fun h h' => lt_of_le_of_lt h h') j
 have h₂ := rank_aux x (fun a => a ≤ s) (fun h h' => le_trans h h') j
 unfold HitsRank
 rw [← not_lt, ← h₁, ← h₂]
 exact ⟨fun h => le_antisymm (le_of_not_gt h.1) h.2, fun h => by simp [h]⟩

theorem OMA.solution : type_of% @OMA.S_mo_228385.main := by
 intro m n p P μ h j t i
 constructor <;> simp [PMF.map_apply, tsum_fintype, h, hit_iff]
