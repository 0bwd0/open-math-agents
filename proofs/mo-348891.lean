import OMAStatements.S_mo_348891
import Mathlib
open OMA.S_mo_348891

private lemma predDist {V : Type} {H : SimpleGraph V} (hc : H.Connected) {t y : V}
    (hp : 0 < H.dist t y) : ∃ z, H.Adj y z ∧ H.dist t z + 1 = H.dist t y := by
  obtain ⟨p, he⟩ := hc.exists_walk_length_eq_dist y t
  cases p with
  | nil => simp at hp
  | @cons _ z _ a w =>
    refine ⟨z, a, ?_⟩
    have hw := SimpleGraph.dist_le w
    have ht := a.diff_dist_adj (u := t)
    rw [SimpleGraph.Walk.length_cons, SimpleGraph.dist_comm (u := y)] at he
    rw [SimpleGraph.dist_comm (u := z)] at hw
    omega

private lemma lineAdj {V : Type} {H : SimpleGraph V} (hc : H.Connected) (t : V)
    (hi : Function.Injective (H.dist t)) (x y : V) :
    H.Adj x y ↔ Nat.dist (H.dist t x) (H.dist t y) = 1 := by
  constructor
  · intro a
    have hn : H.dist t x ≠ H.dist t y := fun h => a.ne (hi h)
    have h := a.diff_dist_adj (u := t)
    unfold Nat.dist
    omega
  · unfold Nat.dist
    intro h
    by_cases hh : H.dist t x < H.dist t y
    · obtain ⟨z, hz, he⟩ := predDist hc (t := t) (y := y) (by omega)
      have heq : z = x := hi (by omega)
      simpa [heq] using hz.symm
    · obtain ⟨z, hz, he⟩ := predDist hc (t := t) (y := x) (by omega)
      have heq : z = y := hi (by omega)
      simpa [heq] using hz

theorem OMA.solution : type_of% @OMA.S_mo_348891.main := by
  classical
  constructor
  · intro n s G hG H hH h
    ext x y
    by_cases hx : x = s
    · by_cases hy : y = s
      · simp [hx, hy]
      · rw [SimpleGraph.adj_comm, ← SimpleGraph.dist_eq_one_iff_adj, ← SimpleGraph.dist_eq_one_iff_adj, h y (by simp [hy]) x, SimpleGraph.dist_comm]
    · rw [← SimpleGraph.dist_eq_one_iff_adj, ← SimpleGraph.dist_eq_one_iff_adj, h x (by simp [hx]) y]
  · intro n s G hG hpath t hmax H hH h
    obtain ⟨f, hf⟩ := hpath
    simp_rw [hf] at hmax
    have hn := s.isLt
    let lo : Fin n := ⟨0, by omega⟩
    let up : Fin n := ⟨n-1, by omega⟩
    have hl := hmax (f.symm lo)
    have hu := hmax (f.symm up)
    simp only [Equiv.apply_symm_apply, lo, up, Nat.dist] at hl hu
    have ht := (f t).isLt
    have hs := (f s).isLt
    have hend : (f t).val = 0 ∨ (f t).val = n-1 := by omega
    have hg : Function.Injective (G.dist t) := by
      intro x y he
      apply f.injective
      apply Fin.ext
      rw [hf, hf] at he
      unfold Nat.dist at he
      have hx := (f x).isLt
      have hy := (f y).isLt
      omega
    have hr : H.dist t = G.dist t := funext (h t (by simp))
    have hi : Function.Injective (H.dist t) := hr.symm ▸ hg
    ext x y
    rw [lineAdj hH t hi, lineAdj hG t hg, hr]
