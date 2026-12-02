import OMAStatements.S_arxiv_2603_26626

namespace OMA.S_arxiv_2603_26626

private lemma w_main :
    ∀ (G : Type*) [Group G] (n : ℕ) (a b c : G), 0 < n →
      gcomm (a * b) c = gconj a (gcomm b c) * gcomm a c ∧
      gcomm (a ^ n) c =
        ((List.range n).reverse.map (fun i => gconj (a ^ i) (gcomm a c))).prod := by
  intro G _ n a b c _
  have h1 : ∀ x y : G, gcomm (x * y) c = gconj x (gcomm y c) * gcomm x c := by
    intro x y
    simp only [gcomm, gconj]
    group
  refine ⟨h1 a b, ?_⟩
  suffices ∀ m : ℕ, gcomm (a ^ m) c =
      ((List.range m).reverse.map (fun i => gconj (a ^ i) (gcomm a c))).prod from this n
  intro m
  induction m with
  | zero => simp [gcomm, gconj]
  | succ k ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.prod_cons, pow_succ, h1 (a ^ k) a, ih]

end OMA.S_arxiv_2603_26626

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_26626.main := OMA.S_arxiv_2603_26626.w_main
