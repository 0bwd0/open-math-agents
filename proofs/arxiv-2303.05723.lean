import OMAStatements.S_arxiv_2303_05723
-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_05723.main := by
  classical
  intro V _ G hconn ⟨K, hclique, hind⟩
  rcases K.eq_empty_or_nonempty with hK | ⟨r, hr⟩
  · have hno : ∀ x y : V, ¬ G.Adj x y := fun x y =>
      hind x (by simp [hK]) y (by simp [hK])
    let _ : Subsingleton V := ⟨fun x y => by
      by_contra hne
      obtain ⟨p⟩ := hconn x y
      cases p with
      | nil => exact hne rfl
      | cons h _ => exact hno _ _ h⟩
    let _ : Nonempty V := hconn.nonempty
    exact ⟨⊥, bot_le, SimpleGraph.IsTree.of_subsingleton,
      fun x y h => False.elim (hno x y h)⟩
  · have hex : ∀ v : V, ∃ w ∈ K, (v ∈ K → w = r) ∧ (v ≠ r → G.Adj v w) := by
      intro v
      by_cases hvK : v ∈ K
      · exact ⟨r, hr, fun _ => rfl, fun hvr => hclique hvK hr hvr⟩
      · obtain ⟨p⟩ := hconn v r
        cases p with
        | nil => exact False.elim (hvK hr)
        | @cons _ w _ hadj _ =>
          have hwK : w ∈ K := by
            by_contra hw
            exact hind v hvK w hw hadj
          exact ⟨w, hwK, fun h => False.elim (hvK h), fun _ => hadj⟩
    choose par hparK hpar_inK hpar_adj using hex
    let T : SimpleGraph V :=
      { Adj := fun u v => (u ≠ r ∧ par u = v) ∨ (v ≠ r ∧ par v = u)
        symm := ⟨fun _ _ h => Or.symm h⟩
        loopless := ⟨fun v hv => by
          rcases hv with ⟨hvr, h⟩ | ⟨hvr, h⟩ <;> exact (hpar_adj v hvr).ne h.symm⟩ }
    have hTle : T ≤ G := by
      intro u v h
      rcases h with ⟨hur, rfl⟩ | ⟨hvr, rfl⟩
      · exact hpar_adj u hur
      · exact (hpar_adj v hvr).symm
    have hwalkK : ∀ v ∈ K, ∃ p : T.Walk v r, p.length ≤ 1 := by
      intro v hvK
      by_cases hvr : v = r
      · subst hvr; exact ⟨SimpleGraph.Walk.nil, Nat.zero_le 1⟩
      · exact ⟨SimpleGraph.Walk.cons (Or.inl ⟨hvr, hpar_inK v hvK⟩) SimpleGraph.Walk.nil, le_rfl⟩
    have hwalk : ∀ v : V, ∃ p : T.Walk v r, p.length ≤ 2 := by
      intro v
      by_cases hvr : v = r
      · subst hvr; exact ⟨SimpleGraph.Walk.nil, Nat.zero_le 2⟩
      · obtain ⟨q, hq⟩ := hwalkK (par v) (hparK v)
        exact ⟨SimpleGraph.Walk.cons (Or.inl ⟨hvr, rfl⟩) q, Nat.succ_le_succ hq⟩
    have hTconn : T.Connected :=
      { preconnected := fun u v =>
          let ⟨pu, _⟩ := hwalk u
          let ⟨pv, _⟩ := hwalk v
          ⟨pu.append pv.reverse⟩
        nonempty := ⟨r⟩ }
    let depth : V → ℕ := fun v => if v = r then 0 else if v ∈ K then 1 else 2
    have hdepth_par : ∀ v, v ≠ r → depth (par v) < depth v := by
      intro v hvr
      by_cases hvK : v ∈ K
      · simp [depth, hvr, hvK, hpar_inK v hvK]
      · by_cases hpr : par v = r
        · simp [depth, hvr, hvK, hpr]
        · simp [depth, hvr, hvK, hparK v, hpr]
    have hTacyc : T.IsAcyclic := by
      intro u c hc
      obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image c.support.toFinset depth
        ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
      have hm : m ∈ c.support := List.mem_toFinset.mp hm_mem
      let c' := c.rotate m hm
      have hc' : c'.IsCycle := hc.rotate hm
      have huniq : ∀ w, T.Adj m w → depth w ≤ depth m → w = par m := by
        intro w hadj hle
        rcases hadj with ⟨_, h⟩ | ⟨hwr, h⟩
        · exact h.symm
        · exact False.elim (not_lt_of_ge hle (h ▸ hdepth_par w hwr))
      have hsnd_mem : c'.snd ∈ c.support :=
        (c.mem_support_rotate_iff m hm).mp (c'.getVert_mem_support 1)
      have hpen_mem : c'.penultimate ∈ c.support :=
        (c.mem_support_rotate_iff m hm).mp (c'.getVert_mem_support (c'.length - 1))
      have hsnd : c'.snd = par m :=
        huniq c'.snd (c'.adj_snd hc'.not_nil) (hm_max _ (List.mem_toFinset.mpr hsnd_mem))
      have hpen : c'.penultimate = par m :=
        huniq c'.penultimate (c'.adj_penultimate hc'.not_nil).symm
          (hm_max _ (List.mem_toFinset.mpr hpen_mem))
      exact hc'.snd_ne_penultimate (hsnd.trans hpen.symm)
    refine ⟨T, hTle, ⟨hTconn, hTacyc⟩, fun x y hadj => ?_⟩
    by_cases hxK : x ∈ K
    · obtain ⟨px, hpx⟩ := hwalkK x hxK
      obtain ⟨py, hpy⟩ := hwalk y
      exact (T.dist_le (px.append py.reverse)).trans
        (by simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega)
    · have hyK : y ∈ K := by
        by_contra hy
        exact hind x hxK y hy hadj
      obtain ⟨px, hpx⟩ := hwalk x
      obtain ⟨py, hpy⟩ := hwalkK y hyK
      exact (T.dist_le (px.append py.reverse)).trans
        (by simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]; omega)
