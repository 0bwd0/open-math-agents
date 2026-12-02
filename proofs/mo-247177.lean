import OMAStatements.S_mo_247177
import Mathlib

namespace OMA.P288

open CategoryTheory

abbrev V : Type := {s : Finset (Fin 2) // s.card ≤ 1}

noncomputable instance finCatV : FinCategory V where
  fintypeObj := inferInstance
  fintypeHom := fun _ _ => Fintype.ofFinite _

noncomputable instance finCatVd : FinCategory Vᵒᵈ where
  fintypeObj := inferInstance
  fintypeHom := fun _ _ => Fintype.ofFinite _

def eqv (m : ℕ) : (Fin (m + 1) ⥤ V) ≃ (Fin (m + 1) ⥤ Vᵒᵈ) where
  toFun F := Monotone.functor (f := fun i => OrderDual.toDual (F.obj (Fin.rev i)))
    (fun _ _ h => leOfHom (F.map (homOfLE (Fin.rev_le_rev.mpr h))))
  invFun G := Monotone.functor (f := fun i => OrderDual.ofDual (G.obj (Fin.rev i)))
    (fun _ _ h => leOfHom (G.map (homOfLE (Fin.rev_le_rev.mpr h))))
  left_inv F := CategoryTheory.Functor.ext (fun i => congrArg F.obj (Fin.rev_rev i)) (fun _ _ _ => Subsingleton.elim _ _)
  right_inv G := CategoryTheory.Functor.ext (fun i => congrArg G.obj (Fin.rev_rev i)) (fun _ _ _ => Subsingleton.elim _ _)

theorem noTop : ∀ t : V, ¬ ∀ y : V, y ≤ t := by decide

theorem noEquiv (e : V ≌ Vᵒᵈ) : False := by
  let b : V := ⟨∅, by decide⟩
  apply noTop (OrderDual.ofDual (e.functor.obj b))
  intro y
  have hb : b ≤ e.inverse.obj (OrderDual.toDual y) := by
    change (∅ : Finset (Fin 2)) ⊆ _
    exact Finset.empty_subset _
  have := leOfHom (e.functor.map (homOfLE hb) ≫ e.counitIso.hom.app (OrderDual.toDual y))
  exact this

end OMA.P288

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_247177.main) := by
  intro h
  have hc : ∀ m, OMA.S_mo_247177.chainCount OMA.P288.V m =
      OMA.S_mo_247177.chainCount OMA.P288.Vᵒᵈ m := fun m => Nat.card_congr (OMA.P288.eqv m)
  have hz : OMA.S_mo_247177.zeta OMA.P288.V = OMA.S_mo_247177.zeta OMA.P288.Vᵒᵈ := by
    simp only [OMA.S_mo_247177.zeta, hc]
  exact OMA.P288.noEquiv (Classical.choice (h OMA.P288.V OMA.P288.Vᵒᵈ hz))
