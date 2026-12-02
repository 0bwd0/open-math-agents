import OMAStatements.S_arxiv_2303_05723
import Mathlib

namespace OMA.W276c

lemma core {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.Connected) (K : Set V)
    (hK : G.IsClique K) (hI : ∀ x ∈ Kᶜ, ∀ y ∈ Kᶜ, ¬ G.Adj x y) (c : V) (hc : c ∈ K) :
    ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧ ∀ x y : V, G.Adj x y → T.dist x y ≤ 3 := by
  classical
  have hnb : ∀ v, v ∉ K → ∃ w ∈ K, G.Adj v w := by
    intro v hv
    have hne : v ≠ c := fun h => hv (h ▸ hc)
    obtain ⟨W⟩ := hG.preconnected v c
    cases W with
    | nil => exact absurd rfl hne
    | @cons _ w _ h _ =>
      refine ⟨w, ?_, h⟩
      by_contra hw
      exact hI v hv w hw h
  let p : V → V := fun v =>
    if v ∈ K then c else if h : ∃ w ∈ K, G.Adj v w then h.choose else c
  have hpK : ∀ v, v ∈ K → p v = c := by
    intro v hv; simp [p, hv]
  have hpN : ∀ v, v ∉ K → p v ∈ K ∧ G.Adj v (p v) := by
    intro v hv
    have h := hnb v hv
    simp only [p, hv, if_false, dif_pos h]
    exact h.choose_spec
  let T : SimpleGraph V := SimpleGraph.fromRel (fun x y => p x = y)
  have hadjG : ∀ x, x ≠ p x → G.Adj x (p x) := by
    intro x hx
    by_cases hxK : x ∈ K
    · rw [hpK x hxK] at hx ⊢
      exact hK hxK hc hx
    · exact (hpN x hxK).2
  have hTle : T ≤ G := by
    intro x y h
    simp only [T, SimpleGraph.fromRel_adj] at h
    obtain ⟨hne, h | h⟩ := h
    · subst h; exact hadjG x hne
    · subst h; exact (hadjG y (Ne.symm hne)).symm
  have hTadj : ∀ x, x ≠ p x → T.Adj x (p x) := by
    intro x hx
    exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hx, Or.inl rfl⟩
  -- walks to c
  have wK : ∀ v, v ∈ K → ∃ W : T.Walk v c, W.length ≤ 1 := by
    intro v hv
    by_cases hvc : v = c
    · subst hvc; exact ⟨SimpleGraph.Walk.nil, by simp⟩
    · have h := hTadj v (by rw [hpK v hv]; exact hvc)
      rw [hpK v hv] at h
      exact ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil, by simp⟩
  have wA : ∀ v, ∃ W : T.Walk v c, W.length ≤ (if v ∈ K then 1 else 2) := by
    intro v
    by_cases hv : v ∈ K
    · simp only [hv, if_true]; exact wK v hv
    · simp only [hv, if_false]
      obtain ⟨hpk, hadj⟩ := hpN v hv
      have hne : v ≠ p v := fun h => hv (h ▸ hpk)
      obtain ⟨W, hW⟩ := wK (p v) hpk
      exact ⟨SimpleGraph.Walk.cons (hTadj v hne) W, by simp; omega⟩
  have : Nonempty V := ⟨c⟩
  have hconn : T.Connected := by
    refine SimpleGraph.Connected.mk (fun u v => ?_)
    obtain ⟨W1, -⟩ := wA u
    obtain ⟨W2, -⟩ := wA v
    exact ⟨W1.append W2.reverse⟩
  -- depth
  let d : V → ℕ := fun v => if v = c then 0 else if v ∈ K then 1 else 2
  have hd : ∀ v, v ≠ c → d (p v) < d v := by
    intro v hvc
    by_cases hv : v ∈ K
    · rw [hpK v hv]; simp [d, hvc, hv]
    · obtain ⟨hpk, -⟩ := hpN v hv
      have : d (p v) ≤ 1 := by simp only [d]; split_ifs <;> simp_all
      have h2 : d v = 2 := by simp [d, hvc, hv]
      omega
  have hpc : p c = c := hpK c hc
  have htree : T.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn, ?_⟩
    let f : {v : V // v ≠ c} → T.edgeSet := fun v =>
      ⟨s(v.1, p v.1), by
        rw [SimpleGraph.mem_edgeSet]
        apply hTadj
        intro h
        have := hd v.1 v.2
        rw [← h] at this
        exact lt_irrefl _ this⟩
    have hbij : Function.Bijective f := by
      constructor
      · rintro ⟨v, hv⟩ ⟨w, hw⟩ h
        simp only [f, Subtype.mk.injEq, Sym2.eq_iff] at h
        rcases h with ⟨h1, -⟩ | ⟨h1, h2⟩
        · exact Subtype.ext h1
        · exfalso
          have a1 := hd v hv
          have a2 := hd w hw
          rw [← h1] at a2
          rw [h2] at a1
          omega
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | h x y =>
          rw [SimpleGraph.mem_edgeSet] at he
          simp only [T, SimpleGraph.fromRel_adj] at he
          obtain ⟨hne, h | h⟩ := he
          · have hxc : x ≠ c := by
              intro hx; subst hx; exact hne (hpc ▸ h)
            refine ⟨⟨x, hxc⟩, ?_⟩
            simp only [f, h]
          · have hyc : y ≠ c := by
              intro hy; subst hy; exact hne (hpc ▸ h).symm
            refine ⟨⟨y, hyc⟩, ?_⟩
            simp only [f, h, Subtype.mk.injEq]
            exact Sym2.eq_swap
    rw [← Nat.card_eq_of_bijective f hbij]
    simp only [Nat.card_eq_fintype_card]
    have h1 : Fintype.card {v : V // v ≠ c} = Fintype.card V - 1 := by simp
    have h2 : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨c⟩
    omega
  refine ⟨T, hTle, htree, fun x y hxy => ?_⟩
  have dK : ∀ v, v ∈ K → T.dist v c ≤ 1 := by
    intro v hv
    obtain ⟨W, hW⟩ := wK v hv
    exact (SimpleGraph.dist_le W).trans hW
  have dA : ∀ v, T.dist v c ≤ 2 := by
    intro v
    obtain ⟨W, hW⟩ := wA v
    refine (SimpleGraph.dist_le W).trans (hW.trans ?_)
    split_ifs <;> omega
  have tri := hconn.dist_triangle (u := x) (v := c) (w := y)
  rw [SimpleGraph.dist_comm (u := c)] at tri
  by_cases hy : y ∈ K
  · have := dK y hy; have := dA x; omega
  · have hx : x ∈ K := by
      by_contra hx
      exact hI x hx y hy hxy
    have := dK x hx; have := dA y; omega

end OMA.W276c

open OMA.S_arxiv_2303_05723 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_05723.main := by
  intro V _ G hG ⟨K, hK, hI⟩
  by_cases hne : ∃ c, c ∈ K
  · obtain ⟨c, hc⟩ := hne
    exact OMA.W276c.core G hG K hK hI c hc
  · simp only [not_exists] at hne
    obtain ⟨c⟩ := hG.nonempty
    refine OMA.W276c.core G hG {c} (Set.pairwise_singleton _ _) ?_ c rfl
    intro x _ y _
    exact hI x (hne x) y (hne y)
