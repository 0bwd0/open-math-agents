import OMAStatements.S_mo_444294
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_444294.main := by
  intro G _
  refine { refl := ?_, trans := ?_, antisymm := ?_ }
  · intro x
    exact ⟨le_rfl, fun h hh => ⟨1, x.N.one_mem, h, hh, (one_mul h).symm⟩⟩
  · intro x y z hxy hyz
    refine ⟨hyz.1.trans hxy.1, fun h hh => ?_⟩
    obtain ⟨n, hn, h', hh', rfl⟩ := hxy.2 h hh
    obtain ⟨m, hm, h'', hh'', rfl⟩ := hyz.2 h' hh'
    exact ⟨n * m, x.N.mul_mem hn (hxy.1 hm), h'', hh'', (mul_assoc _ _ _).symm⟩
  · intro x y hxy hyx
    have hN : x.N = y.N := le_antisymm hyx.1 hxy.1
    have key : ∀ a b : OMA.S_mo_444294.NPair G, a.N = b.N → OMA.S_mo_444294.rel a b →
        a.H ≤ b.H := by
      intro a b hab h g hg
      obtain ⟨n, hn, g', hg', rfl⟩ := h.2 g hg
      exact b.H.mul_mem (b.le (hab ▸ hn)) hg'
    have hH : x.H = y.H := le_antisymm (key x y hN hxy) (key y x hN.symm hyx)
    cases x
    cases y
    cases hN
    cases hH
    rfl

