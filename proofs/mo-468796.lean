import OMAStatements.S_mo_468796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_468796.main := by
  classical
  intro M _ _ _ _ h0
  constructor
  · intro hn
    have hex : ¬ (∀ x y : M, 0 < y → ∃ n : ℕ, x ≤ n • y) := fun h => hn ⟨fun x {y} => h x y⟩
    push_neg at hex
    obtain ⟨b, y, hy, hb⟩ := hex
    let S := {x : M | 0 < x}
    have hs : S.Nonempty := ⟨y, hy⟩
    let a := wellFounded_lt.min S hs
    have ha : 0 < a := wellFounded_lt.min_mem S hs
    have hmin : ∀ z ∈ S, a ≤ z := fun z hz => le_of_not_gt (wellFounded_lt.not_lt_min S hz)
    have hab (n : ℕ) : n • a < b := (nsmul_le_nsmul_right (hmin y hy) n).trans_lt (hb n)
    let f : (ℕ × ℕ) →+ M := {
      toFun := fun p => p.1 • b + p.2 • a
      map_zero' := by simp
      map_add' := by intro p q; simp [add_nsmul]; abel }
    have forward (p q : ℕ × ℕ) (h : p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)) : f p < f q := by
      change p.1 • b + p.2 • a < q.1 • b + q.2 • a
      rcases h with h | ⟨h, k⟩
      · calc
          _ < p.1 • b + b := add_lt_add_right (hab _) _
          _ = (p.1 + 1) • b := (succ_nsmul b _).symm
          _ ≤ q.1 • b := nsmul_le_nsmul_left (h0 b) h
          _ ≤ _ := le_add_of_nonneg_right (h0 _)
      · rw [h]; exact add_lt_add_right (nsmul_lt_nsmul_left ha k) _
    have tri (p q : ℕ × ℕ) (hne : p ≠ q) : f p < f q ∨ f q < f p := by
      rcases lt_trichotomy p.1 q.1 with h|h|h
      · exact Or.inl (forward _ _ (Or.inl h))
      · rcases lt_trichotomy p.2 q.2 with k|k|k
        · exact Or.inl (forward _ _ (Or.inr ⟨h,k⟩))
        · exact (hne (Prod.ext h k)).elim
        · exact Or.inr (forward _ _ (Or.inr ⟨h.symm,k⟩))
      · exact Or.inr (forward _ _ (Or.inl h))
    refine ⟨f, fun {p q} e => by by_contra hn'; exact (tri p q hn').elim (fun h => h.ne e) (fun h => h.ne' e), ?_, ?_⟩
    · simpa [f, S] using (show IsLeast S a from ⟨ha,hmin⟩)
    · intro p q
      refine ⟨fun h => ?_, forward p q⟩
      rcases lt_trichotomy p.1 q.1 with k|k|k
      · exact Or.inl k
      · refine Or.inr ⟨k, ?_⟩
        rcases lt_trichotomy p.2 q.2 with t|t|t
        · exact t
        · exact (h.ne (congrArg f (Prod.ext k t))).elim
        · exact (h.asymm (forward _ _ (Or.inr ⟨k.symm,t⟩))).elim
      · exact (h.asymm (forward _ _ (Or.inl k))).elim
  · rintro ⟨f, _, hmin, hf⟩ hA
    obtain ⟨n, hn⟩ := hA.arch (f (1, 0)) hmin.1
    have h := (hf (0,n) (1,0)).2 (Or.inl (by omega))
    have he : n • f (0,1) = f (0,n) := by rw [← map_nsmul]; simp
    exact h.not_ge (he ▸ hn)
