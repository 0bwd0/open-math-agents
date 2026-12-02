import OMAStatements.S_mo_426940
import Mathlib

namespace OMA.W255C
open OMA.S_mo_426940

lemma memL {r m : ℕ} (hm : m ≤ r) (x : Finset (Fin r)) : x ∈ L (layer r m) ↔ x.card ≤ m := by
  simp only [L, layer, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, hxy⟩; rw [← hy]; exact Finset.card_le_card hxy
  · intro hx
    obtain ⟨u, h1, -, h3⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ x) hx
      (by simpa using hm)
    exact ⟨u, h3, h1⟩

lemma step_lt {r m : ℕ} (hm : m ≤ r) : plus (layer r m) = layer r (m + 1) := by
  ext x
  have hl : x ∈ layer r (m + 1) ↔ x.card = m + 1 := by simp [layer]
  rw [hl]
  simp only [plus, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, memL hm,
    not_le]
  constructor
  · rintro ⟨hx, hmin⟩
    by_contra hne
    have hlt : m + 1 < x.card := by omega
    obtain ⟨a, ha⟩ : x.Nonempty := Finset.card_pos.1 (by omega)
    have := hmin (x.erase a) (by rw [Finset.card_erase_of_mem ha]; omega)
      (Finset.erase_subset a x)
    exact Finset.notMem_erase a x (by rw [this]; exact ha)
  · intro hx
    refine ⟨by omega, fun y hy hyx => ?_⟩
    exact Finset.eq_of_subset_of_card_le hyx (by omega)

lemma layer_big {r m : ℕ} (hm : r < m) : layer r m = ∅ := by
  ext x
  simp only [layer, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  have := Finset.card_le_univ x
  simp at this; omega

lemma step {r m : ℕ} (hm : m ≤ r + 1) : plus (layer r m) = layer r ((m + 1) % (r + 2)) := by
  rcases Nat.lt_or_ge m (r + 1) with h | h
  · rw [step_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · have hm' : m = r + 1 := by omega
    subst hm'
    rw [layer_big (by omega), show r + 1 + 1 = r + 2 by ring, Nat.mod_self]
    ext x
    have hL : L (∅ : Finset (Finset (Fin r))) = ∅ := by simp [L]
    simp only [plus, layer, hL, Finset.sdiff_empty, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.card_eq_zero, forall_const]
    constructor
    · intro h; exact (h ∅ (Finset.empty_subset x)).symm
    · rintro rfl y hy; exact Finset.subset_empty.1 hy

end OMA.W255C

theorem OMA.solution : type_of% @OMA.S_mo_426940.main := by
  intro r k hk n
  induction n with
  | zero => simp [Nat.mod_eq_of_lt (show k < r + 2 by omega)]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, OMA.W255C.step
      (by have := Nat.mod_lt (k + n) (show 0 < r + 2 by omega); omega)]
    congr 1
    rw [Nat.mod_add_mod, add_assoc]
