import OMAStatements.S_mo_405182

open Set Filter Topology

namespace OMA.Thomas405182

open OMA.S_mo_405182 Plank

private theorem open_conditions {U : Set Plank} :
    IsOpen U ↔
      (∀ n, left n ∈ U → {x | middle x n ∉ U}.Finite) ∧
      (∀ x, bottom x ∈ U → ∃ N : ℕ, ∀ n ≥ N, middle x n ∈ U) :=
  Iff.rfl

private def row (n : ℕ) : Set Plank :=
  {p | match p with
    | left k => k = n
    | middle _ k => k = n
    | bottom _ => False}

private theorem row_open (n : ℕ) : IsOpen (row n) := by
  refine open_conditions.2 ⟨?_, ?_⟩
  · intro k hk
    change k = n at hk
    subst k
    change {x : Column | ¬ n = n}.Finite
    simp
  · intro x hx
    exact False.elim hx

private theorem left_row_finite {V : Set Plank} {n : ℕ} (h : left n ∉ closure V) :
    {x | middle x n ∈ V}.Finite := by
  have ho := open_conditions.1 (isClosed_closure (s := V)).isOpen_compl
  exact (ho.1 n h).subset (fun x hx hxc => hxc (subset_closure hx))

private def fillRows (V W : Set Plank) (S : Set ℕ) : Set Plank :=
  V ∪ ⋃ n ∈ S, W ∩ row n

private theorem fillRows_open {V W : Set Plank} (hV : IsOpen V) (hW : IsOpen W) (S : Set ℕ) :
    IsOpen (fillRows V W S) :=
  hV.union (isOpen_iUnion fun n => isOpen_iUnion fun _ => hW.inter (row_open n))

private theorem fillRows_middle {V W : Set Plank} {S : Set ℕ} (n : ℕ) (x : Column) :
    middle x n ∈ fillRows V W S ↔ middle x n ∈ V ∨ (n ∈ S ∧ middle x n ∈ W) := by
  simp [fillRows, row, and_comm]

private theorem fillRows_left {V W : Set Plank} {S : Set ℕ} (n : ℕ) :
    left n ∈ fillRows V W S ↔ left n ∈ V ∨ (n ∈ S ∧ left n ∈ W) := by
  simp [fillRows, row, and_comm]

private theorem fillRows_subset {V W : Set Plank} (hVW : V ⊆ W) (S : Set ℕ) :
    fillRows V W S ⊆ W := by
  intro p hp
  rcases hp with hp | hp
  · exact hVW hp
  · simp only [mem_iUnion, mem_inter_iff] at hp
    obtain ⟨n, _, hpW, _⟩ := hp
    exact hpW

private theorem exists_clopen_from_tails {D U : Set Plank}
    (hD : IsOpen D) (hDU : closure D ⊆ U)
    (hfinite : ∀ n, left n ∉ D → {x | middle x n ∈ D}.Finite)
    (start : {x : Column | bottom x ∈ closure D} → ℕ)
    (hstart : ∀ x n, start x ≤ n → middle x.val n ∈ U)
    (hstartFinite : ∀ n, left n ∉ D → {x | start x ≤ n}.Finite) :
    ∃ C : Set Plank, IsClopen C ∧ D ⊆ C ∧ C ⊆ U := by
  let B : Set Column := {x | bottom x ∈ closure D}
  let C : Set Plank := {p | match p with
    | left n => left n ∈ D
    | bottom x => x ∈ B
    | middle x n => middle x n ∈ D ∨ ∃ hx : x ∈ B, start ⟨x, hx⟩ ≤ n}
  have hDC : D ⊆ C := by
    intro p hp
    cases p with
    | left => exact hp
    | bottom => exact subset_closure hp
    | middle => exact Or.inl hp
  refine ⟨C, ⟨?_, ?_⟩, hDC, ?_⟩
  · apply isOpen_compl_iff.mp
    apply open_conditions.2
    constructor
    · intro n hn
      change left n ∉ D at hn
      have ha := hfinite n hn
      have hb := (hstartFinite n hn).image (Subtype.val : B → Column)
      apply (ha.union hb).subset
      intro x hx
      change ¬ ¬ (middle x n ∈ C) at hx
      have hxC := not_not.mp hx
      change middle x n ∈ D ∨ ∃ hx : x ∈ B, start ⟨x, hx⟩ ≤ n at hxC
      rcases hxC with hxD | ⟨hxB, hx⟩
      · exact Or.inl hxD
      · exact Or.inr ⟨⟨x, hxB⟩, hx, rfl⟩
    · intro x hx
      change bottom x ∉ closure D at hx
      obtain ⟨N, hN⟩ := (open_conditions.1 (isClosed_closure (s := D)).isOpen_compl).2 x hx
      refine ⟨N, fun n hn hm => ?_⟩
      change middle x n ∈ D ∨ ∃ hx : x ∈ B, start ⟨x, hx⟩ ≤ n at hm
      exact hm.elim (fun hmD => hN n hn (subset_closure hmD)) (fun hmB => hx hmB.1)
  · apply open_conditions.2
    constructor
    · intro n hn
      exact ((open_conditions.1 hD).1 n hn).subset fun x hx hxD => hx (hDC hxD)
    · intro x hx
      change x ∈ B at hx
      exact ⟨start ⟨x, hx⟩, fun n hn => Or.inr ⟨hx, hn⟩⟩
  · intro p hp
    cases p with
    | left => exact hDU (subset_closure hp)
    | bottom => exact hDU hp
    | middle x n =>
        rcases hp with hd | ⟨hx, hxn⟩
        · exact hDU (subset_closure hd)
        · exact hstart ⟨x, hx⟩ n hxn

private theorem row_finite_when_unfilled {V W : Set Plank} {S : Set ℕ}
    (hS : ∀ n, left n ∈ closure V → n ∈ S)
    (hSW : ∀ n ∈ S, left n ∈ W) :
    ∀ n, left n ∉ fillRows V W S → {x | middle x n ∈ fillRows V W S}.Finite := by
  intro n hn
  have hnS : n ∉ S := fun h => hn ((fillRows_left n).2 (Or.inr ⟨h, hSW n h⟩))
  have hf := left_row_finite (V := V) (n := n) (fun hv => hnS (hS n hv))
  refine hf.subset (fun x hx => ?_)
  exact ((fillRows_middle n x).1 hx).resolve_right (fun hxS => hnS hxS.1)

private theorem large_bottom_many_rows {D : Set Plank} (hD : IsOpen D)
    (hlarge : ¬ {x | bottom x ∈ D}.Countable) :
    ∃ N : ℕ, ∀ n ≥ N, left n ∈ closure D := by
  classical
  let B (N : ℕ) : Set Column := {x | ∀ n ≥ N, middle x n ∈ D}
  have hsub : {x | bottom x ∈ D} ⊆ ⋃ N, B N := by
    intro x hx
    obtain ⟨N, hN⟩ := (open_conditions.1 hD).2 x hx
    exact mem_iUnion.2 ⟨N, hN⟩
  have hex : ∃ N, ¬ (B N).Countable := by
    by_contra! hc
    exact hlarge ((countable_iUnion hc).mono hsub)
  obtain ⟨N, hN⟩ := hex
  refine ⟨N, fun n hn => ?_⟩
  by_contra hleft
  exact hN ((left_row_finite hleft).countable.mono (fun x hx => hx n hn))

private theorem interpolate_clopen {V₀ V₁ V₂ V₃ U : Set Plank}
    (hV₀ : IsOpen V₀) (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hV₃ : IsOpen V₃)
    (hU : IsOpen U) (h₀₁ : closure V₀ ⊆ V₁) (h₁₂ : closure V₁ ⊆ V₂)
    (h₂₃ : closure V₂ ⊆ V₃) (h₃U : closure V₃ ⊆ U) :
    ∃ C : Set Plank, IsClopen C ∧ V₀ ⊆ C ∧ C ⊆ U := by
  classical
  have hV₀V₁ := (subset_closure (s := V₀)).trans h₀₁
  have hV₁V₂ := (subset_closure (s := V₁)).trans h₁₂
  have hV₂V₃ := (subset_closure (s := V₂)).trans h₂₃
  have startExists {D : Set Plank} (hDU : closure D ⊆ U) :
      ∃ start : {x : Column | bottom x ∈ closure D} → ℕ,
        ∀ x n, start x ≤ n → middle x.val n ∈ U := by
    exact Classical.skolem.1 (fun (x : {x : Column | bottom x ∈ closure D}) =>
      (open_conditions.1 hU).2 x.val (hDU x.property))
  by_cases hcount : {x | bottom x ∈ V₂}.Countable
  · let S : Set ℕ := {n | left n ∈ closure V₀}
    let D := fillRows V₀ V₁ S
    have hD : IsOpen D := fillRows_open hV₀ hV₁ S
    have hDV₁ : D ⊆ V₁ := fillRows_subset hV₀V₁ S
    have hclDV₂ : closure D ⊆ V₂ := (closure_mono hDV₁).trans h₁₂
    have hDU : closure D ⊆ U := hclDV₂.trans (hV₂V₃.trans (subset_closure.trans h₃U))
    have hfinite := row_finite_when_unfilled (V := V₀) (W := V₁) (S := S)
      (fun _ h => h) (fun _ h => h₀₁ h)
    obtain ⟨start, hstart⟩ := startExists hDU
    have hB : {x | bottom x ∈ closure D}.Countable := hcount.mono (fun _ hx => hclDV₂ hx)
    obtain ⟨code, hcode⟩ := Set.countable_iff_exists_injective.1 hB
    let start' := fun x => max (start x) (code x)
    have hstart' x n (h : start' x ≤ n) := hstart x n ((le_max_left _ _).trans h)
    have hfin n (_ : left n ∉ D) : {x | start' x ≤ n}.Finite := by
      apply ((Set.finite_le_nat n).preimage hcode.injOn).subset
      exact fun x hx => (le_max_right (start x) (code x)).trans hx
    obtain ⟨C, hC, hDC, hCU⟩ := exists_clopen_from_tails hD hDU hfinite start' hstart' hfin
    exact ⟨C, hC, (show V₀ ⊆ D from subset_union_left).trans hDC, hCU⟩
  · obtain ⟨N, hN⟩ := large_bottom_many_rows hV₂ hcount
    let S : Set ℕ := {n | left n ∈ closure V₂}
    let D := fillRows V₀ V₃ S
    have hD : IsOpen D := fillRows_open hV₀ hV₃ S
    have hDV₃ : D ⊆ V₃ := fillRows_subset (hV₀V₁.trans (hV₁V₂.trans hV₂V₃)) S
    have hDU : closure D ⊆ U := (closure_mono hDV₃).trans h₃U
    have hfinite := row_finite_when_unfilled (V := V₀) (W := V₃) (S := S)
      (fun _ h => closure_mono (hV₀V₁.trans hV₁V₂) h) (fun _ h => h₂₃ h)
    obtain ⟨start, hstart⟩ := startExists hDU
    let start' := fun x => max (start x) N
    have hstart' x n (h : start' x ≤ n) := hstart x n ((le_max_left _ _).trans h)
    have hfin n (hn : left n ∉ D) : {x | start' x ≤ n}.Finite := by
      apply Set.finite_empty.subset
      intro x hx
      exact hn ((fillRows_left n).2 (Or.inr ⟨hN n ((le_max_right _ _).trans hx),
        h₂₃ (hN n ((le_max_right _ _).trans hx))⟩))
    obtain ⟨C, hC, hDC, hCU⟩ := exists_clopen_from_tails hD hDU hfinite start' hstart' hfin
    exact ⟨C, hC, (show V₀ ⊆ D from subset_union_left).trans hDC, hCU⟩

private theorem shrink {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {p : X} {U : Set X} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ V : Set X, IsOpen V ∧ p ∈ V ∧ closure V ⊆ U := by
  obtain ⟨F, hF, hFc, hFU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hp)
  obtain ⟨V, hVF, hVo, hpV⟩ := mem_nhds_iff.1 hF
  exact ⟨V, hVo, hpV, (closure_minimal hVF hFc).trans hFU⟩

private theorem extension_clopen {X : Type*} [TopologicalSpace X] [T3Space X]
    {f : Plank → X} (hf : IsEmbedding f) (hFin : (range f)ᶜ.Finite)
    {p : X} {U : Set X} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ V : Set X, IsClopen V ∧ p ∈ V ∧ V ⊆ U := by
  let E := (range f)ᶜ \ {p}
  have hE : IsClosed E := (hFin.subset sdiff_subset).isClosed
  have hW := hU.sdiff hE
  have hpW : p ∈ U \ E := ⟨hp, by simp [E]⟩
  have hf' : IsOpenEmbedding f := ⟨hf, by simpa only [compl_compl] using hFin.isClosed.isOpen_compl⟩
  obtain ⟨W, hWo, hpW', hWc⟩ := shrink hW hpW
  obtain ⟨V₃, hV₃, hpV₃, h₃W⟩ := shrink hWo hpW'
  obtain ⟨V₂, hV₂, hpV₂, h₂₃⟩ := shrink hV₃ hpV₃
  obtain ⟨V₁, hV₁, hpV₁, h₁₂⟩ := shrink hV₂ hpV₂
  obtain ⟨V₀, hV₀, hpV₀, h₀₁⟩ := shrink hV₁ hpV₁
  have hpre {V T : Set X} (h : closure V ⊆ T) : closure (f ⁻¹' V) ⊆ f ⁻¹' T :=
    (hf.continuous.closure_preimage_subset V).trans (preimage_mono h)
  obtain ⟨C, hC, hV₀C, hCW⟩ := interpolate_clopen (hV₀.preimage hf.continuous)
    (hV₁.preimage hf.continuous) (hV₂.preimage hf.continuous) (hV₃.preimage hf.continuous)
    (hWo.preimage hf.continuous) (hpre h₀₁) (hpre h₁₂) (hpre h₂₃) (hpre h₃W)
  have hCW' : f '' C ⊆ W := image_subset_iff.2 hCW
  have hCclW : closure (f '' C) ⊆ U \ E := (closure_mono hCW').trans hWc
  have hV₀W : V₀ ⊆ U \ E :=
    (subset_closure.trans h₀₁).trans ((subset_closure.trans h₁₂).trans
      ((subset_closure.trans h₂₃).trans ((subset_closure.trans h₃W).trans
      (subset_closure.trans hWc))))
  let S := f '' C ∪ {p}
  have hpS : p ∈ S := Or.inr (mem_singleton p)
  have hV₀S : V₀ ⊆ S := by
    intro x hx
    by_cases hxp : x = p
    · exact Or.inr hxp
    have hxE := (hV₀W hx).2
    have hxr : x ∈ range f := by
      by_contra hxnr
      exact hxE ⟨hxnr, hxp⟩
    obtain ⟨y, rfl⟩ := hxr
    exact Or.inl ⟨y, hV₀C hx, rfl⟩
  refine ⟨S, ⟨?_, ?_⟩, hpS, ?_⟩
  · apply isClosed_of_closure_subset
    rw [show S = f '' C ∪ {p} from rfl, closure_union, isClosed_singleton.closure_eq]
    refine union_subset ?_ subset_union_right
    intro x hx
    by_cases hxp : x = p
    · exact Or.inr hxp
    have hxr : x ∈ range f := by
      by_contra hxnr
      exact (hCclW hx).2 ⟨hxnr, hxp⟩
    obtain ⟨y, rfl⟩ := hxr
    have hy : y ∈ closure C := by
      rw [hf.closure_eq_preimage_closure_image]
      exact hx
    exact Or.inl ⟨y, hC.isClosed.closure_subset hy, rfl⟩
  · have heq : S = f '' C ∪ V₀ := by
      apply subset_antisymm
      · exact union_subset subset_union_left (singleton_subset_iff.2 (Or.inr hpV₀))
      · exact union_subset subset_union_left hV₀S
    rw [heq]
    exact (hf'.isOpenMap C hC.isOpen).union hV₀
  · exact union_subset (subset_closure.trans (hCclW.trans sdiff_subset))
      (singleton_subset_iff.2 hp)

private theorem extension_completelyRegular {X : Type*} [TopologicalSpace X] [T3Space X]
    {f : Plank → X} (hf : IsEmbedding f) (hFin : (range f)ᶜ.Finite) :
    CompletelyRegularSpace X := by
  classical
  apply completelyRegularSpace_iff_isOpen.2
  intro p U hU hp
  obtain ⟨C, hC, hpC, hCU⟩ := extension_clopen hf hFin hU hp
  let g : X → Set.Icc (0 : ℝ) 1 := C.piecewise (fun _ => 0) (fun _ => 1)
  have hg : Continuous g := Continuous.piecewise
    (by rw [hC.frontier_eq]; simp) continuous_const continuous_const
  exact ⟨g, hg, by simp [g, hpC], fun x hx => by simp [g, show x ∉ C from fun h => hx (hCU h)]⟩

end OMA.Thomas405182

open OMA.S_mo_405182 OMA.Thomas405182

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405182.main) := by
  rintro ⟨t, h⟩
  letI := t
  obtain ⟨hf, ht3, hnot⟩ := h
  haveI := ht3
  have hFin : (range (Sum.inl : Plank → Plank ⊕ Bool))ᶜ.Finite := by
    apply ((finite_univ : (Set.univ : Set Bool).Finite).image Sum.inr).subset
    rintro (x | b) hx
    · exact (hx (mem_range_self x)).elim
    · exact ⟨b, mem_univ b, rfl⟩
  exact hnot (extension_completelyRegular hf hFin)
