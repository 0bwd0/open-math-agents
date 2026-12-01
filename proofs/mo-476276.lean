import OMAStatements.S_mo_476276
import Mathlib

theorem OMA.solution :
    type_of% @OMA.S_mo_476276.main := by
  intro α inst S r k l blocks hr hl hlk hsub hcard huniq
  let U : Finset (Σ _ : Fin r, Finset α) :=
    Finset.univ.sigma (fun i => (blocks i).powersetCard l)
  have hUcard : U.card = r * k.choose l := by
    dsimp [U]
    rw [Finset.card_sigma]
    simp [Finset.card_powersetCard, hcard]
  have hmap : Set.MapsTo (fun x : (Σ _ : Fin r, Finset α) => x.2)
      (↑U : Set (Σ _ : Fin r, Finset α))
      (↑(S.powersetCard l) : Set (Finset α)) := by
    intro x hx
    have hx' := (Finset.mem_sigma.mp hx).2
    have hx'' := Finset.mem_powersetCard.mp hx'
    exact Finset.mem_powersetCard.mpr
      ⟨hx''.1.trans (hsub x.1), hx''.2⟩
  have hinj : Set.InjOn (fun x : (Σ _ : Fin r, Finset α) => x.2)
      (↑U : Set (Σ _ : Fin r, Finset α)) := by
    intro x hx y hy hxy
    obtain ⟨i, A⟩ := x
    obtain ⟨j, B⟩ := y
    change A = B at hxy
    subst B
    have hAi : A ∈ (blocks i).powersetCard l :=
      (Finset.mem_sigma.mp hx).2
    have hAj : A ∈ (blocks j).powersetCard l :=
      (Finset.mem_sigma.mp hy).2
    have hAi' := Finset.mem_powersetCard.mp hAi
    have hAj' := Finset.mem_powersetCard.mp hAj
    have hij : i = j := huniq i j A hAi'.2 hAi'.1 hAj'.1
    subst j
    rfl
  have hle : U.card ≤ (S.powersetCard l).card :=
    Finset.card_le_card_of_injOn (fun x : (Σ _ : Fin r, Finset α) => x.2)
      hmap hinj
  rw [hUcard, Finset.card_powersetCard] at hle
  exact hle
