import OMAStatements.S_mo_460203
import Mathlib
namespace OMA.S_mo_460203
private abbrev S := fun _ : Fin 2 => true
private abbrev A : F S true := .var 0
private abbrev B : F S true := .var 1
private abbrev nn (a : F S true) : F S true := .imp (.imp a .bot) .bot
private abbrev L : F S true := nn (.or A B)
private abbrev R : F S true := .imp (.imp (.and A B) .bot) (.or (nn A) (nn B))
private noncomputable def trans (X : Fin 2 → FintypeCat) : Val X L → Val X R := by
  classical
  intro h _
  by_cases e : Nonempty (X 0)
  · exact Sum.inl (fun k => k e.some)
  · exact Sum.inr (fun k => h (Sum.elim (fun x => (e ⟨x⟩).elim) k))
private theorem uniq (X : Fin 2 → FintypeCat) (a b : Val X R) : a = b := by
  funext k
  cases ha : a k with
  | inl u =>
    cases hb : b k with
    | inl v =>
      apply congrArg Sum.inl
      funext q
      exact (u q).elim
    | inr v => exact (u (fun x => v (fun y => k (x,y)))).elim
  | inr u =>
    cases hb : b k with
    | inr v =>
      apply congrArg Sum.inr
      funext q
      exact (u q).elim
    | inl v => exact (v (fun x => u (fun y => k (x,y)))).elim
end OMA.S_mo_460203
open OMA.S_mo_460203 TopologicalSpace
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460203.main) := by
  intro h
  have bad := h 2 S L R ⟨trans, fun _ Y _ _ => uniq Y _ _⟩
  let U : Opens ℝ := ⟨Set.Iio 0, isOpen_Iio⟩
  let W : Opens ℝ := ⟨Set.Ioi 0, isOpen_Ioi⟩
  have hu : Uᶜ = W := by
    rw [← himp_bot]
    apply SetLike.coe_injective
    rw [Opens.coe_himp]
    change interior (Set.Iio (0:ℝ) ⇨ ⊥) = Set.Ioi 0
    rw [himp_bot, Set.compl_Iio, interior_Ici]
  have hw : Wᶜ = U := by
    rw [← himp_bot]
    apply SetLike.coe_injective
    rw [Opens.coe_himp]
    change interior (Set.Ioi (0:ℝ) ⇨ ⊥) = Set.Iio 0
    rw [himp_bot, Set.compl_Ioi, interior_Iic]
  have hd : U ⊓ W = ⊥ := by rw [← hu, inf_compl_eq_bot]
  let V := fun i : Fin 2 => if i = 0 then U else W
  have z := bad _ V
  change ((U ⊔ W) ⇨ ⊥) ⇨ ⊥ ≤ ((U ⊓ W) ⇨ ⊥) ⇨ (((U ⇨ ⊥) ⇨ ⊥) ⊔ ((W ⇨ ⊥) ⇨ ⊥)) at z
  simp only [himp_bot, compl_sup, hu, hw, inf_comm W U, hd, compl_bot, top_himp] at z
  have hz := z (show (0:ℝ) ∈ (⊤ : Opens ℝ) from Set.mem_univ _)
  have hz' : (0:ℝ) ∈ Set.Iio 0 ∪ Set.Ioi 0 := by simpa [U, W] using hz
  norm_num [Set.mem_Iio, Set.mem_Ioi] at hz'
