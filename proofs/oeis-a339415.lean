import OMAStatements.S_oeis_a339415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a339415.main := by
  intro p q hp hq h2 hlt hnext hmod
  dsimp only
  have hp' := hp.odd_of_ne_two (by omega)
  have hq' := hq.odd_of_ne_two (by omega)
  obtain ⟨i, hi⟩ := hp'
  obtain ⟨j, hj⟩ := hq'
  have he : Even ((p+q)/2) := by
    use (p+q)/4
    omega
  have h4 : 4 ≤ (p+q)/2 := by omega
  refine ⟨he, h4, ?_⟩
  intro hGold
  obtain ⟨a,b,ha,hb,hab⟩ := hGold _ he h4
  have hs : (p+q)/2 - a = b := by omega
  exact ⟨a,ha,hs.symm ▸ hb,by omega⟩
