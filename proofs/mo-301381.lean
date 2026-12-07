import OMAStatements.S_mo_301381

namespace OMA.S_mo_301381

lemma exists_code (n : ℕ) (S : Setoid (Fin n)) :
    ∃ c ∈ partitionCodes n, ∀ i j, c i = c j ↔ S.r i j := by
  induction n with
  | zero => exact ⟨Fin.elim0, by simp [partitionCodes], fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨c, hc, hcS⟩ := ih (S.comap Fin.castSucc)
    classical
    let t : Fin (n+1) := if h : ∃ i : Fin n, S.r i.castSucc (Fin.last n)
      then (c h.choose).castSucc else Fin.last n
    refine ⟨Fin.lastCases t (fun i => (c i).castSucc), ?_, ?_⟩
    · simp only [partitionCodes, Finset.mem_biUnion, Finset.mem_image]
      refine ⟨c, hc, t, ?_, rfl⟩
      simp only [t]; split_ifs <;> simp
    · have key : ∀ j : Fin n, t = (c j).castSucc ↔ S.r (Fin.last n) j.castSucc := by
        intro j
        simp only [t]
        split_ifs with h
        · rw [Fin.castSucc_inj, hcS]
          have hs := h.choose_spec
          change _ ↔ _
          constructor
          · intro h'; exact S.iseqv.trans (S.iseqv.symm hs) h'
          · intro h'; exact S.iseqv.trans hs h'
        · constructor
          · intro h'; exact absurd h' (Fin.ne_of_gt (Fin.castSucc_lt_last _))
          · intro h'; exact absurd ⟨j, S.iseqv.symm h'⟩ h
      intro i j
      cases i using Fin.lastCases with
      | last =>
        cases j using Fin.lastCases with
        | last => simp
        | cast j => simpa using key j
      | cast i =>
        cases j using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
          rw [eq_comm, key]; exact ⟨S.iseqv.symm, S.iseqv.symm⟩
        | cast j =>
          simp only [Fin.lastCases_castSucc, Fin.castSucc_inj]
          exact hcS i j

lemma pairMask_subset {n : ℕ} (f : Fin n → Fin n) : pairMask f ⊆ edges n :=
  Finset.filter_subset _ _

lemma pairMask_mem_rounds {n : ℕ} (f : Fin n → Fin n) : pairMask f ∈ rounds n := by
  obtain ⟨c, hc, hcf⟩ := exists_code n (Setoid.ker f)
  refine Finset.mem_image.2 ⟨c, hc, ?_⟩
  ext e
  simp only [pairMask, Finset.mem_filter]
  rw [hcf]; rfl

lemma meets_pairMask {n : ℕ} (f : Fin n → Fin n) (i j : Fin n) :
    Meets (pairMask f) i j ↔ f i = f j := by
  simp only [Meets, pairMask, edges, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, min_eq_left h.le, max_eq_right h.le]
  · subst h; simp
  · simp [h, h.ne', min_eq_right h.le, max_eq_left h.le, eq_comm]

lemma round_eq_of_meets {n : ℕ} {r r' : Round n} (hr : r ⊆ edges n) (hr' : r' ⊆ edges n)
    (h : ∀ i j, Meets r i j ↔ Meets r' i j) : r = r' := by
  have key : ∀ (r : Round n), r ⊆ edges n → ∀ e, e ∈ r ↔ (e ∈ edges n ∧ Meets r e.1 e.2) := by
    intro r hr e
    constructor
    · intro he
      have h1 := hr he
      simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      refine ⟨hr he, Or.inr ?_⟩
      simpa [min_eq_left h1.le, max_eq_right h1.le] using he
    · rintro ⟨he, hm⟩
      have h1 := he
      simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      rcases hm with hm | hm
      · exact absurd hm h1.ne
      · simpa [min_eq_left h1.le, max_eq_right h1.le] using hm
  ext e
  rw [key r hr, key r' hr', h]

lemma moveEdge_edge {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) (h : e.1 < e.2) :
    moveEdge σ e = (min (σ e.1) (σ e.2), max (σ e.1) (σ e.2)) := by
  simp [moveEdge, h]

lemma moveEdge_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) (h : e.1 < e.2) :
    (moveEdge σ e).1 < (moveEdge σ e).2 := by
  rw [moveEdge_edge σ e h]
  have : σ e.1 ≠ σ e.2 := fun h' => h.ne (σ.injective h')
  rcases lt_or_gt_of_ne this with h2 | h2
  · simp [min_eq_left h2.le, max_eq_right h2.le, h2]
  · simp [min_eq_right h2.le, max_eq_left h2.le, h2]

lemma moveEdge_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (e : Edge n) :
    moveEdge (σ * τ) e = moveEdge σ (moveEdge τ e) := by
  by_cases h : e.1 < e.2
  · rw [moveEdge_edge _ _ h, moveEdge_edge _ _ (moveEdge_lt τ e h), moveEdge_edge _ _ h]
    simp only [Equiv.Perm.mul_apply]
    rcases le_total (τ e.1) (τ e.2) with h2 | h2
    · simp [min_eq_left h2, max_eq_right h2]
    · simp [min_eq_right h2, max_eq_left h2, min_comm, max_comm]
  · simp [moveEdge, h]

lemma moveEdge_one {n : ℕ} (e : Edge n) : moveEdge 1 e = e := by
  by_cases h : e.1 < e.2
  · rw [moveEdge_edge _ _ h]; simp [min_eq_left h.le, max_eq_right h.le]
  · simp [moveEdge, h]

lemma moveEdge_inv_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    moveEdge σ⁻¹ (moveEdge σ e) = e := by
  rw [← moveEdge_mul, inv_mul_cancel, moveEdge_one]

lemma moveEdge_self_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) :
    moveEdge σ (moveEdge σ⁻¹ e) = e := by
  rw [← moveEdge_mul, mul_inv_cancel, moveEdge_one]

lemma mem_edges {n : ℕ} (e : Edge n) : e ∈ edges n ↔ e.1 < e.2 := by
  simp [edges]

lemma mem_moveRound {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Round n) (e : Edge n) :
    e ∈ moveRound σ r ↔ moveEdge σ⁻¹ e ∈ r := by
  simp only [moveRound, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩; rwa [moveEdge_inv_self]
  · intro h; exact ⟨_, h, moveEdge_self_inv σ e⟩

lemma moveRound_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (r : Round n) :
    moveRound (σ * τ) r = moveRound σ (moveRound τ r) := by
  ext e; simp only [mem_moveRound, mul_inv_rev, moveEdge_mul]

lemma moveRound_one {n : ℕ} (r : Round n) : moveRound 1 r = r := by
  ext e; simp only [mem_moveRound, inv_one, moveEdge_one]

lemma moveRound_inv_self {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Round n) :
    moveRound σ⁻¹ (moveRound σ r) = r := by
  rw [← moveRound_mul, inv_mul_cancel, moveRound_one]

lemma relabel_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (K : Schedule n) :
    relabel (σ * τ) K = relabel σ (relabel τ K) := by
  simp only [relabel, Finset.image_image]
  congr 1; funext r; simp [moveRound_mul]

lemma relabel_one {n : ℕ} (K : Schedule n) : relabel 1 K = K := by
  have : moveRound (1 : Equiv.Perm (Fin n)) = id := funext moveRound_one
  simp [relabel, this]

lemma moveRound_pairMask {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n) :
    moveRound σ (pairMask f) = pairMask (f ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin n))) := by
  ext e
  rw [mem_moveRound]
  simp only [pairMask, Finset.mem_filter, mem_edges, Function.comp]
  by_cases h : e.1 < e.2
  · simp only [h, moveEdge_lt _ _ h, true_and]
    rw [moveEdge_edge _ _ h]
    rcases le_total (σ⁻¹ e.1) (σ⁻¹ e.2) with h2 | h2
    · rw [min_eq_left h2, max_eq_right h2]
    · rw [min_eq_right h2, max_eq_left h2, eq_comm]
  · simp [moveEdge, h]

lemma klatsch_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (K : Schedule n) (hK : IsKlatsch K) :
    IsKlatsch (relabel σ K) := by
  obtain ⟨h1, h2⟩ := hK
  refine ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨f, rfl⟩ := h1 r0 hr0
    exact ⟨f ∘ ⇑(σ⁻¹ : Equiv.Perm (Fin n)), (moveRound_pairMask σ f).symm⟩
  · intro e he
    have he' : moveEdge σ⁻¹ e ∈ edges n := by
      rw [mem_edges] at he ⊢; exact moveEdge_lt _ _ he
    obtain ⟨r0, ⟨hr0K, hr0e⟩, huniq⟩ := h2 _ he'
    refine ⟨moveRound σ r0, ⟨Finset.mem_image_of_mem _ hr0K, (mem_moveRound _ _ _).2 hr0e⟩, ?_⟩
    rintro r ⟨hr, her⟩
    obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.1 hr
    rw [mem_moveRound] at her
    rw [huniq r1 ⟨hr1, her⟩]

section cover
variable {E : Type*} [LinearOrder E]

lemma coverSearch_sound (rows : Finset (Finset E)) (t : ℕ) :
    ∀ U K, K ∈ coverSearch rows t U → IsExactCover rows U K := by
  induction t with
  | zero =>
    intro U K hK
    simp only [coverSearch] at hK
    split_ifs at hK with hU
    · rw [Finset.mem_singleton] at hK; subst hK; subst hU
      exact ⟨by simp, by simp⟩
    · simp at hK
  | succ t ih =>
    intro U K hK
    simp only [coverSearch] at hK
    split_ifs at hK with hU
    · simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image] at hK
      obtain ⟨r, ⟨hr, hmr, hrU⟩, K', hK', rfl⟩ := hK
      obtain ⟨h1, h2⟩ := ih _ _ hK'
      refine ⟨?_, ?_⟩
      · intro r' hr'
        rcases Finset.mem_insert.1 hr' with rfl | hr'
        · exact ⟨hr, ⟨_, hmr⟩, hrU⟩
        · obtain ⟨a, b, c⟩ := h1 r' hr'
          exact ⟨a, b, c.trans Finset.sdiff_subset⟩
      · intro u hu
        by_cases hur : u ∈ r
        · refine ⟨r, ⟨Finset.mem_insert_self _ _, hur⟩, ?_⟩
          rintro r' ⟨hr', hur'⟩
          rcases Finset.mem_insert.1 hr' with rfl | hr'
          · rfl
          · have := (h1 r' hr').2.2 hur'
            exact absurd hur (Finset.mem_sdiff.1 this).2
        · obtain ⟨r', ⟨hr', hur'⟩, hu'⟩ := h2 u (Finset.mem_sdiff.2 ⟨hu, hur⟩)
          refine ⟨r', ⟨Finset.mem_insert_of_mem hr', hur'⟩, ?_⟩
          rintro r'' ⟨hr'', hur''⟩
          rcases Finset.mem_insert.1 hr'' with rfl | hr''
          · exact absurd hur'' hur
          · exact hu' r'' ⟨hr'', hur''⟩
    · rw [Finset.mem_singleton] at hK; subst hK
      rw [Finset.not_nonempty_iff_eq_empty] at hU; subst hU
      exact ⟨by simp, by simp⟩

lemma coverSearch_complete (rows : Finset (Finset E)) (t : ℕ) :
    ∀ U K, IsExactCover rows U K → U.card ≤ t → K ∈ coverSearch rows t U := by
  have hKempty : ∀ K : Finset (Finset E), IsExactCover rows ∅ K → K = ∅ := by
    intro K hK
    rw [Finset.eq_empty_iff_forall_notMem]
    intro r hr
    obtain ⟨_, ⟨x, hx⟩, hsub⟩ := hK.1 r hr
    exact absurd (hsub hx) (Finset.notMem_empty _)
  induction t with
  | zero =>
    intro U K hK hc
    have hU : U = ∅ := Finset.card_eq_zero.1 (by omega)
    subst hU
    rw [hKempty K hK]; simp [coverSearch]
  | succ t ih =>
    intro U K hK hc
    simp only [coverSearch]
    split_ifs with hU
    · obtain ⟨r, ⟨hrK, hmr⟩, huniq⟩ := hK.2 _ (U.min'_mem hU)
      obtain ⟨hrrows, -, hrU⟩ := hK.1 r hrK
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
      refine ⟨r, ⟨hrrows, hmr, hrU⟩, K.erase r, ?_, Finset.insert_erase hrK⟩
      apply ih
      · refine ⟨?_, ?_⟩
        · intro r' hr'
          obtain ⟨hne, hr'K⟩ := Finset.mem_erase.1 hr'
          obtain ⟨a, b, c⟩ := hK.1 r' hr'K
          refine ⟨a, b, ?_⟩
          intro x hx
          refine Finset.mem_sdiff.2 ⟨c hx, fun hxr => hne ?_⟩
          obtain ⟨r0, _, h0⟩ := hK.2 x (c hx)
          rw [h0 r' ⟨hr'K, hx⟩, h0 r ⟨hrK, hxr⟩]
        · intro u hu
          obtain ⟨huU, hur⟩ := Finset.mem_sdiff.1 hu
          obtain ⟨r', ⟨hr', hur'⟩, hu'⟩ := hK.2 u huU
          refine ⟨r', ⟨Finset.mem_erase.2 ⟨?_, hr'⟩, hur'⟩, ?_⟩
          · rintro rfl; exact hur hur'
          · rintro r'' ⟨hr'', hur''⟩
            exact hu' r'' ⟨(Finset.mem_erase.1 hr'').2, hur''⟩
      · have : (U \ r).card < U.card := by
          apply Finset.card_lt_card
          refine ⟨Finset.sdiff_subset, fun h => ?_⟩
          have := h (U.min'_mem hU)
          exact (Finset.mem_sdiff.1 this).2 hmr
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hU; subst hU
      rw [hKempty K hK]; simp

end cover

section orbit
variable {A G : Type*} [LinearOrder A] [Group G] [Fintype G]

omit [Group G] in
lemma mem_orbitOf (act : G → A → A) (a x : A) : x ∈ orbitOf act a ↔ ∃ g, act g a = x := by
  simp [orbitOf]

omit [Group G] in
lemma fastOrbitAux_subset (act : G → A → A) (k : ℕ) :
    ∀ X, fastOrbitAux act k X ⊆ X := by
  induction k with
  | zero => intro X; simp [fastOrbitAux]
  | succ k ih =>
    intro X
    simp only [fastOrbitAux]
    split_ifs with h
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact X.min'_mem h
      · exact (Finset.mem_sdiff.1 (ih _ hx)).1
    · simp

variable (act : G → A → A) (h1 : ∀ x, act 1 x = x)
  (hmul : ∀ g h x, act (g * h) x = act g (act h x))
include h1 hmul

lemma fastOrbitAux_distinct (k : ℕ) :
    ∀ X, ∀ y1 ∈ fastOrbitAux act k X, ∀ y2 ∈ fastOrbitAux act k X,
      ∀ g, act g y1 = y2 → y1 = y2 := by
  induction k with
  | zero => intro X; simp [fastOrbitAux]
  | succ k ih =>
    intro X
    simp only [fastOrbitAux]
    split_ifs with h
    · intro y1 hy1 y2 hy2 g hg
      have hsub := fastOrbitAux_subset act k (X \ orbitOf act (X.min' h))
      rcases Finset.mem_insert.1 hy1 with rfl | hy1 <;>
        rcases Finset.mem_insert.1 hy2 with rfl | hy2
      · rfl
      · exact absurd ((mem_orbitOf _ _ _).2 ⟨g, hg⟩) (Finset.mem_sdiff.1 (hsub hy2)).2
      · refine absurd ((mem_orbitOf _ _ _).2 ⟨g⁻¹, ?_⟩) (Finset.mem_sdiff.1 (hsub hy1)).2
        rw [← hg, ← hmul, inv_mul_cancel, h1]
      · exact ih _ y1 hy1 y2 hy2 g hg
    · simp

lemma fastOrbitAux_cover (k : ℕ) :
    ∀ X : Finset A, (∀ x ∈ X, ∀ g, act g x ∈ X) → X.card ≤ k →
      ∀ x ∈ X, ∃ y ∈ fastOrbitAux act k X, ∃ g, act g x = y := by
  induction k with
  | zero =>
    intro X _ hc x hx
    have := Finset.card_eq_zero.1 (by omega : X.card = 0)
    subst this; simp at hx
  | succ k ih =>
    intro X hX hc x hx
    simp only [fastOrbitAux]
    have h : X.Nonempty := ⟨x, hx⟩
    rw [dif_pos h]
    set a := X.min' h
    by_cases hxo : x ∈ orbitOf act a
    · obtain ⟨g, rfl⟩ := (mem_orbitOf _ _ _).1 hxo
      refine ⟨a, Finset.mem_insert_self _ _, g⁻¹, ?_⟩
      rw [← hmul, inv_mul_cancel, h1]
    · have hclosed : ∀ y ∈ X \ orbitOf act a, ∀ g, act g y ∈ X \ orbitOf act a := by
        intro y hy g
        obtain ⟨hyX, hyo⟩ := Finset.mem_sdiff.1 hy
        refine Finset.mem_sdiff.2 ⟨hX y hyX g, fun hgo => hyo ?_⟩
        obtain ⟨g', hg'⟩ := (mem_orbitOf _ _ _).1 hgo
        refine (mem_orbitOf _ _ _).2 ⟨g⁻¹ * g', ?_⟩
        rw [hmul, hg', ← hmul, inv_mul_cancel, h1]
      have hcard : (X \ orbitOf act a).card < X.card := by
        apply Finset.card_lt_card
        refine ⟨Finset.sdiff_subset, fun hs => ?_⟩
        have := hs (X.min'_mem h)
        exact (Finset.mem_sdiff.1 this).2 ((mem_orbitOf _ _ _).2 ⟨1, h1 _⟩)
      obtain ⟨y, hy, g, hg⟩ := ih _ hclosed (by omega) x (Finset.mem_sdiff.2 ⟨hx, hxo⟩)
      exact ⟨y, Finset.mem_insert_of_mem hy, g, hg⟩

end orbit

lemma mem_labeled {n : ℕ} (K : Schedule n) : K ∈ labeled n ↔ IsKlatsch K := by
  letI := edgeOrder n
  simp only [labeled, Finset.mem_union, Finset.mem_image, exactCovers]
  constructor
  · rintro (hK | ⟨K', hK', rfl⟩)
    · obtain ⟨h1, h2⟩ := coverSearch_sound _ _ _ _ hK
      refine ⟨fun r hr => ?_, h2⟩
      obtain ⟨f, -, hf⟩ := Finset.mem_image.1 (h1 r hr).1
      exact ⟨f, hf⟩
    · obtain ⟨h1, h2⟩ := coverSearch_sound _ _ _ _ hK'
      refine ⟨fun r hr => ?_, fun u hu => ?_⟩
      · rcases Finset.mem_insert.1 hr with rfl | hr
        · refine ⟨id, ?_⟩
          ext e; simpa [pairMask, edges] using fun h : e.1 < e.2 => h.ne
        · obtain ⟨f, -, hf⟩ := Finset.mem_image.1 (h1 r hr).1
          exact ⟨f, hf⟩
      · have : ∀ r, (r ∈ insert ∅ K' ∧ u ∈ r) ↔ (r ∈ K' ∧ u ∈ r) := by
          intro r
          constructor
          · rintro ⟨hr, hur⟩
            rcases Finset.mem_insert.1 hr with rfl | hr
            · simp at hur
            · exact ⟨hr, hur⟩
          · rintro ⟨hr, hur⟩; exact ⟨Finset.mem_insert_of_mem hr, hur⟩
        simp only [this]; exact h2 u hu
  · intro hK
    obtain ⟨h1, h2⟩ := hK
    have hcov : IsExactCover (rounds n) (edges n) (K.erase ∅) := by
      refine ⟨fun r hr => ?_, fun u hu => ?_⟩
      · obtain ⟨hne, hrK⟩ := Finset.mem_erase.1 hr
        obtain ⟨f, rfl⟩ := h1 r hrK
        exact ⟨pairMask_mem_rounds f, Finset.nonempty_iff_ne_empty.2 hne, pairMask_subset f⟩
      · have : ∀ r, (r ∈ K.erase ∅ ∧ u ∈ r) ↔ (r ∈ K ∧ u ∈ r) := by
          intro r
          constructor
          · rintro ⟨hr, hur⟩; exact ⟨(Finset.mem_erase.1 hr).2, hur⟩
          · rintro ⟨hr, hur⟩
            refine ⟨Finset.mem_erase.2 ⟨?_, hr⟩, hur⟩
            rintro rfl; simp at hur
        simp only [this]; exact h2 u hu
    have hmem := coverSearch_complete _ _ _ _ hcov le_rfl
    by_cases h0 : ∅ ∈ K
    · exact Or.inr ⟨_, hmem, Finset.insert_erase h0⟩
    · rw [Finset.erase_eq_of_notMem h0] at hmem
      exact Or.inl hmem

lemma klatsch_card {n : ℕ} (K : Schedule n) (hK : IsKlatsch K) :
    K.card ≤ (edges n).card + 1 := by
  obtain ⟨h1, h2⟩ := hK
  have : (K.erase ∅).card ≤ (edges n).card := by
    apply Finset.card_le_card_of_forall_subsingleton (fun r e => e ∈ r)
    · intro r hr
      obtain ⟨hne, hrK⟩ := Finset.mem_erase.1 hr
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hne
      obtain ⟨f, rfl⟩ := h1 r hrK
      exact ⟨e, pairMask_subset f he, he⟩
    · intro e he r1 hr1 r2 hr2
      obtain ⟨hr1, hr1'⟩ := hr1
      obtain ⟨hr2, hr2'⟩ := hr2
      obtain ⟨r0, _, hu⟩ := h2 e he
      rw [hu r1 ⟨(Finset.mem_erase.1 hr1).2, hr1'⟩, hu r2 ⟨(Finset.mem_erase.1 hr2).2, hr2'⟩]
  have := Finset.pred_card_le_card_erase (s := K) (a := ∅)
  omega

end OMA.S_mo_301381

open OMA.S_mo_301381 in
theorem OMA.solution : type_of% @OMA.S_mo_301381.main := by
  intro n
  letI := LinearOrder.lift' (scheduleKey n) (scheduleKey n).injective
  have h1 : ∀ x : Schedule n, relabel 1 x = x := relabel_one
  have hmul : ∀ (g h : Equiv.Perm (Fin n)) x, relabel (g * h) x = relabel g (relabel h x) :=
    relabel_mul
  have hsub : ∀ K ∈ generate n, K ∈ labeled n := by
    intro K hK
    exact fastOrbitAux_subset _ _ _ hK
  refine ⟨?_, ?_, ?_⟩
  · intro S
    obtain ⟨c, hc, hcS⟩ := exists_code n S
    refine ⟨pairMask c, ⟨Finset.mem_image_of_mem _ hc, fun i j => by rw [meets_pairMask, hcS]⟩, ?_⟩
    rintro r ⟨hr, hrS⟩
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hr
    apply round_eq_of_meets (pairMask_subset _) (pairMask_subset _)
    intro i j
    rw [hrS, meets_pairMask, hcS]
  · intro K hK
    exact (mem_labeled K).1 (hsub K hK)
  · intro K hK
    refine ⟨?_, klatsch_card K hK⟩
    have hclosed : ∀ x ∈ labeled n, ∀ g, relabel g x ∈ labeled n := by
      intro x hx g
      exact (mem_labeled _).2 (klatsch_relabel g x ((mem_labeled x).1 hx))
    obtain ⟨y, hy, g, hg⟩ := fastOrbitAux_cover relabel h1 hmul _ _ hclosed le_rfl K
      ((mem_labeled K).2 hK)
    refine ⟨y, ⟨hy, g, hg⟩, ?_⟩
    rintro R ⟨hR, σ, rfl⟩
    symm
    refine fastOrbitAux_distinct relabel h1 hmul _ _ y hy _ hR (σ * g⁻¹) ?_
    rw [← hg, ← relabel_mul, mul_assoc, inv_mul_cancel, mul_one]
