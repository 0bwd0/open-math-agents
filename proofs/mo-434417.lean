import OMAStatements.S_mo_434417
import Mathlib

open OMA.S_mo_434417

private lemma sum_adjMatrix_filter_lt_eq_card {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    ∑ i ∈ Finset.univ.filter (· < j), G.adjMatrix ℕ (σ i) (σ j) =
      (Finset.univ.filter (fun i : Fin n => i < j ∧ G.Adj (σ i) (σ j))).card := by
  rw [Finset.card_filter]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hlt : i < j
  · simp [hlt, SimpleGraph.adjMatrix_apply]
  · simp [hlt]

private lemma adj_of_interval_cond {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {σ : Equiv.Perm (Fin n)}
    (h1 : ∀ i j k : Fin n, i < j → j < k →
      G.adjMatrix ℕ (σ i) (σ k) ≤ G.adjMatrix ℕ (σ i) (σ j))
    {i j k : Fin n} (hij : i < j) (hjk : j < k) (hik : G.Adj (σ i) (σ k)) :
    G.Adj (σ i) (σ j) := by
  have hle := h1 i j k hij hjk
  simp only [SimpleGraph.adjMatrix_apply, hik, ↓reduceIte] at hle
  by_contra hnot
  simp [hnot] at hle

private lemma greedy_colorable {n c : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (σ : Equiv.Perm (Fin n))
    (h2 : ∀ j : Fin n,
      1 + ∑ i ∈ Finset.univ.filter (· < j), G.adjMatrix ℕ (σ i) (σ j) ≤ c) :
    G.Colorable c := by
  have hstep : ∀ m : ℕ, m ≤ n →
      ∃ f : {i : Fin n // i.val < m} → Fin c,
        ∀ u v : {i : Fin n // i.val < m}, G.Adj (σ u.1) (σ v.1) → f u ≠ f v := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun u => absurd u.2 (Nat.not_lt_zero _), fun u => absurd u.2 (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨f, hf⟩ := ih (Nat.le_of_succ_le hm)
      let j : Fin n := ⟨m, hm⟩
      let N : Finset {i : Fin n // i.val < m} :=
        Finset.univ.filter (fun u => G.Adj (σ u.1) (σ j))
      have hNcard : N.card =
          (Finset.univ.filter (fun i : Fin n => i < j ∧ G.Adj (σ i) (σ j))).card := by
        refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
        · intro u hu
          simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact ⟨u.2, hu⟩
        · intro u _ v _ huv
          exact Subtype.ext huv
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨⟨i, hi.1⟩, by simp [N, hi.2], rfl⟩
      have hcard_lt : (N.image f).card < (Finset.univ : Finset (Fin c)).card := by
        have h2j := h2 j
        rw [sum_adjMatrix_filter_lt_eq_card] at h2j
        rw [← hNcard] at h2j
        have himg : (N.image f).card ≤ N.card := Finset.card_image_le
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      have hne : (Finset.univ \ N.image f).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        exact absurd (Finset.card_le_card hsub) (not_le_of_gt hcard_lt)
      obtain ⟨col_j, hcol_j⟩ := hne
      rw [Finset.mem_sdiff] at hcol_j
      let f' : {i : Fin n // i.val < m + 1} → Fin c := fun u =>
        if h : u.1.val < m then f ⟨u.1, h⟩ else col_j
      refine ⟨f', fun u v huv => ?_⟩
      by_cases hu : u.1.val < m <;> by_cases hv : v.1.val < m
      · simp only [f', hu, hv, ↓reduceDIte]
        exact hf ⟨u.1, hu⟩ ⟨v.1, hv⟩ huv
      · simp only [f', hu, hv, ↓reduceDIte]
        have hvj : v.1 = j := Fin.ext (by have := v.2; dsimp [j]; omega)
        have huN : ⟨u.1, hu⟩ ∈ N := by
          simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
          rwa [← hvj]
        intro heq
        apply hcol_j.2
        rw [← heq]
        exact Finset.mem_image_of_mem f huN
      · simp only [f', hu, hv, ↓reduceDIte]
        have huj : u.1 = j := Fin.ext (by have := u.2; dsimp [j]; omega)
        have hvN : ⟨v.1, hv⟩ ∈ N := by
          simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← huj]
          exact huv.symm
        intro heq
        apply hcol_j.2
        rw [heq]
        exact Finset.mem_image_of_mem f hvN
      · have huv_eq : u.1 = v.1 := Fin.ext (by have := u.2; have := v.2; omega)
        rw [huv_eq] at huv
        exact absurd huv (G.loopless.irrefl _)
  obtain ⟨f, hf⟩ := hstep n le_rfl
  refine ⟨SimpleGraph.Coloring.mk (fun v => f ⟨σ.symm v, (σ.symm v).2⟩) ?_⟩
  intro u v huv
  apply hf ⟨σ.symm u, (σ.symm u).2⟩ ⟨σ.symm v, (σ.symm v).2⟩
  simpa using huv

private lemma isIntervalGraph_of_interval_cond {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (σ : Equiv.Perm (Fin n))
    (h1 : ∀ i j k : Fin n, i < j → j < k →
      G.adjMatrix ℕ (σ i) (σ k) ≤ G.adjMatrix ℕ (σ i) (σ j)) :
    IsIntervalGraph G := by
  let S : Fin n → Finset (Fin n) := fun i =>
    insert i (Finset.univ.filter (fun k : Fin n => i < k ∧ G.Adj (σ i) (σ k)))
  let r : Fin n → Fin n := fun i => (S i).max' (Finset.insert_nonempty i _)
  have hi_le_r : ∀ i : Fin n, i ≤ r i := fun i =>
    Finset.le_max' (S i) i (Finset.mem_insert_self i _)
  have hr_mem : ∀ i : Fin n, r i ∈ S i := fun i =>
    Finset.max'_mem (S i) (Finset.insert_nonempty i _)
  refine ⟨fun v => ((σ.symm v : Fin n) : ℕ), fun v => ((r (σ.symm v) : Fin n) : ℕ), ?_, ?_⟩
  · intro v
    dsimp only
    exact_mod_cast hi_le_r (σ.symm v)
  · suffices haux : ∀ i j : Fin n, i < j →
        (G.Adj (σ i) (σ j) ↔
          (Set.Icc ((i : ℕ) : ℝ) ((r i : ℕ) : ℝ) ∩
            Set.Icc ((j : ℕ) : ℝ) ((r j : ℕ) : ℝ)).Nonempty) by
      intro u v huv
      have hne : σ.symm u ≠ σ.symm v := fun h => huv (σ.symm.injective h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simpa using haux (σ.symm u) (σ.symm v) hlt
      · rw [G.adj_comm, Set.inter_comm]
        simpa using haux (σ.symm v) (σ.symm u) hgt
    intro i j hij
    constructor
    · intro hadj
      have hj_mem : j ∈ S i := by
        simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        exact Or.inr ⟨hij, hadj⟩
      have hj_le : j ≤ r i := Finset.le_max' (S i) j hj_mem
      refine ⟨((j : ℕ) : ℝ), ?_, ?_⟩
      · exact ⟨by exact_mod_cast le_of_lt hij, by exact_mod_cast hj_le⟩
      · exact ⟨le_rfl, by exact_mod_cast hi_le_r j⟩
    · rintro ⟨x, ⟨_, hxb⟩, ⟨hja, _⟩⟩
      have hj_le_real : ((j : ℕ) : ℝ) ≤ ((r i : ℕ) : ℝ) := le_trans hja hxb
      have hj_le : j ≤ r i := by exact_mod_cast hj_le_real
      have hrm := hr_mem i
      simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hrm
      rcases hrm with hreq | ⟨_, hadj_r⟩
      · exact absurd (lt_of_lt_of_le hij (hreq ▸ hj_le)) (lt_irrefl i)
      · rcases eq_or_lt_of_le hj_le with rfl | hjlt
        · exact hadj_r
        · exact adj_of_interval_cond h1 hij hjlt hadj_r

theorem OMA.solution : type_of% @OMA.S_mo_434417.main := by
  intro n c G _
  constructor
  · rintro ⟨⟨a, b, hab, hadj⟩, hcol⟩
    let σ : Equiv.Perm (Fin n) := Tuple.sort a
    have hmono : Monotone (a ∘ σ) := Tuple.monotone_sort a
    have h1_adj : ∀ i j k : Fin n, i < j → j < k →
        G.Adj (σ i) (σ k) → G.Adj (σ i) (σ j) := by
      intro i j k hij hjk hik
      have hne_ik : σ i ≠ σ k := fun h => ne_of_lt (lt_trans hij hjk) (σ.injective h)
      have hne_ij : σ i ≠ σ j := fun h => ne_of_lt hij (σ.injective h)
      obtain ⟨x, ⟨_, hxbi⟩, ⟨hakx, _⟩⟩ := (hadj (σ i) (σ k) hne_ik).mp hik
      have haij : a (σ i) ≤ a (σ j) := hmono (le_of_lt hij)
      have hajk : a (σ j) ≤ a (σ k) := hmono (le_of_lt hjk)
      refine (hadj (σ i) (σ j) hne_ij).mpr ⟨a (σ j), ?_, ?_⟩
      · exact ⟨haij, le_trans hajk (le_trans hakx hxbi)⟩
      · exact ⟨le_rfl, hab (σ j)⟩
    refine ⟨σ, ?_, ?_⟩
    · intro i j k hij hjk
      simp only [SimpleGraph.adjMatrix_apply]
      split_ifs with hik h'
      · exact le_rfl
      · exact absurd (h1_adj i j k hij hjk hik) h'
      · exact Nat.zero_le _
      · exact le_rfl
    · intro j
      rw [sum_adjMatrix_filter_lt_eq_card]
      let L : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i < j ∧ G.Adj (σ i) (σ j))
      let C : Finset (Fin n) := insert j L
      have hj_not_mem : j ∉ L := by
        simp [L]
      have hCcard : C.card = 1 + L.card := by
        rw [Finset.card_insert_of_notMem hj_not_mem, add_comm]
      rw [← hCcard]
      have hpair : Pairwise (fun u v : C => G.Adj (σ u.1) (σ v.1)) := by
        intro u v huv
        have hne : u.1 ≠ v.1 := fun h => huv (Subtype.ext h)
        suffices hlt : ∀ x y : Fin n, x ∈ C → y ∈ C → x < y → G.Adj (σ x) (σ y) by
          rcases lt_or_gt_of_ne hne with h | h
          · exact hlt u.1 v.1 u.2 v.2 h
          · exact (hlt v.1 u.1 v.2 u.2 h).symm
        intro x y hx hy hxy
        simp only [C, L, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        rcases hx with rfl | ⟨hxj, hxadj⟩
        · rcases hy with rfl | ⟨hyj, _⟩
          · exact absurd hxy (lt_irrefl _)
          · exact absurd (lt_trans hxy hyj) (lt_irrefl _)
        · rcases hy with rfl | ⟨hyj, _⟩
          · exact hxadj
          · exact h1_adj x y j hxy hyj hxadj
      have hle := hcol.card_le_of_pairwise_adj (fun u : C => σ u.1) hpair
      simpa [Nat.card_eq_fintype_card] using hle
  · rintro ⟨σ, h1, h2⟩
    exact ⟨isIntervalGraph_of_interval_cond G σ h1, greedy_colorable G σ h2⟩
