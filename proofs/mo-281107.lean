import OMAStatements.S_mo_281107
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_281107.main := by
  refine ⟨1, one_pos, ?_⟩
  intro r k n i B hrk hkn hi hir V hV M LZ LQ
  have hM : ∀ a j, (B a j).natAbs ≤ M := by
    intro a j
    exact le_trans (Finset.le_sup (f := fun j : Fin n => (B a j).natAbs) (Finset.mem_univ j))
      (Finset.le_sup (f := fun a : Fin k => Finset.univ.sup (fun j : Fin n => (B a j).natAbs))
        (Finset.mem_univ a))
  let rowsQ : Fin k → (Fin n → ℚ) := fun a j => (B a j : ℚ)
  obtain ⟨κ, sel, hsel, hspan, hli⟩ := exists_linearIndependent' ℚ rowsQ
  haveI : Finite κ := Finite.of_injective sel hsel
  haveI : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = r := by
    rw [← hV, linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan]
  have hle : i ≤ Fintype.card κ := hcard ▸ hir
  let e : Fin i ↪ κ := (Fin.castLEEmb hle).trans (Fintype.equivFin κ).symm.toEmbedding
  have hmem : M ∈ {t : ℕ | ∃ v : Fin i → Fin n → ℤ,
      LinearIndependent ℚ (fun a : Fin i => fun j : Fin n => (v a j : ℚ)) ∧
      ∀ a, v a ∈ LZ ∧ ∀ j, (v a j).natAbs ≤ t} := by
    refine ⟨fun a => B (sel (e a)), ?_, ?_⟩
    · exact hli.comp e e.injective
    · intro a
      refine ⟨Submodule.subset_span ⟨sel (e a), rfl⟩, fun j => hM _ _⟩
  have h1 : OMA.S_mo_281107.minimumRadius i LZ ≤ M := Nat.sInf_le hmem
  have h2 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have h3 : 2 ^ (Nat.log 2 M + 1) ≤ 2 ^ (1 * (i + Nat.log 2 M)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact le_trans (Nat.sub_le _ _) (by omega)
