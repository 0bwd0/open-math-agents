import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R2
-- Credit: @Oceanswave
/-! Uniform averaging over all 4-colorings of `S = I.biUnion (fun i => (E i).biUnion W)`: each index constrains at most `16` disjointly partitioned vertices, retaining at least a `4 ^ (-16)` fraction. -/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R2.H1 := by
  classical
  intro α β ι I E W hI
  let S : Finset β := I.biUnion (fun i => (E i).biUnion W)
  let ext : (↥S → Fin 4) → β → Fin 4 := fun c a => if h : a ∈ S then c ⟨a, h⟩ else 0
  let good : (↥S → Fin 4) → ι → Prop := fun c i =>
    ∃ label : α → Fin 4, Set.InjOn label (E i) ∧
      ∀ p ∈ E i, ∀ a ∈ W p, ext c a = label p
  let Ω : Finset (↥S → Fin 4) := Finset.univ
  have hΩcard : Ω.card = 4 ^ S.card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hper : ∀ i ∈ I, Ω.card ≤ 4 ^ 16 * (Ω.filter (fun c => good c i)).card := by
    intro i hi
    obtain ⟨hEcard, hdisj, hWcard⟩ := hI i hi
    let T : Finset β := (E i).biUnion W
    have hTS : T ⊆ S := Finset.subset_biUnion_of_mem (fun j => (E j).biUnion W) hi
    have hTcard : T.card ≤ 16 := calc
      T.card ≤ ∑ p ∈ E i, (W p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ E i, 4 := Finset.sum_le_sum hWcard
      _ = (E i).card * 4 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * 4 := Nat.mul_le_mul_right 4 hEcard
      _ = 16 := rfl
    let eqv : ↥(E i) ≃ Fin (E i).card := (E i).equivFin
    let label : α → Fin 4 := fun p =>
      if hp : p ∈ E i then Fin.castLE hEcard (eqv ⟨p, hp⟩) else 0
    have hlabel_inj : Set.InjOn label (E i) := by
      intro p hp q hq hEq
      have hp' : p ∈ E i := Finset.mem_coe.mp hp
      have hq' : q ∈ E i := Finset.mem_coe.mp hq
      dsimp only [label] at hEq
      rw [dif_pos hp', dif_pos hq'] at hEq
      have h1 : eqv ⟨p, hp'⟩ = eqv ⟨q, hq'⟩ := Fin.castLE_injective hEcard hEq
      exact congrArg Subtype.val (eqv.injective h1)
    let g : ↥T → Fin 4 := fun x => label (Finset.mem_biUnion.mp x.2).choose
    have hg : ∀ p (hp : p ∈ E i), ∀ a (ha : a ∈ W p),
        g ⟨a, Finset.mem_biUnion.mpr ⟨p, hp, ha⟩⟩ = label p := by
      intro p hp a ha
      let haT : a ∈ T := Finset.mem_biUnion.mpr ⟨p, hp, ha⟩
      have hspec := (Finset.mem_biUnion.mp haT).choose_spec
      have hqp : (Finset.mem_biUnion.mp haT).choose = p := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (hdisj (Finset.mem_coe.mpr hspec.1) (Finset.mem_coe.mpr hp) hne) hspec.2 ha
      dsimp only [g]
      exact congrArg label hqp
    let φ : (↥(S \ T) → Fin 4) → (↥S → Fin 4) := fun f x =>
      if hx : x.1 ∈ T then g ⟨x.1, hx⟩
      else f ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
    have hmaps : Set.MapsTo φ (Finset.univ : Finset (↥(S \ T) → Fin 4))
        (Ω.filter (fun c => good c i)) := by
      intro f _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, label, hlabel_inj, fun p hp a ha => ?_⟩
      have haT : a ∈ T := Finset.mem_biUnion.mpr ⟨p, hp, ha⟩
      dsimp only [ext, φ]
      rw [dif_pos (hTS haT), dif_pos haT]
      exact hg p hp a ha
    have hinj : Set.InjOn φ (Finset.univ : Finset (↥(S \ T) → Fin 4)) := by
      intro f₁ _ f₂ _ hEq
      funext y
      have hy := Finset.mem_sdiff.mp y.2
      have hfy := congrFun hEq ⟨y.1, hy.1⟩
      dsimp only [φ] at hfy
      rw [dif_neg hy.2, dif_neg hy.2] at hfy
      exact hfy
    have hle := Finset.card_le_card_of_injOn φ hmaps hinj
    have hdom : (Finset.univ : Finset (↥(S \ T) → Fin 4)).card = 4 ^ (S \ T).card := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have hsplit : (S \ T).card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hTS
    have hpow : 4 ^ T.card ≤ 4 ^ 16 := pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 4) hTcard
    calc Ω.card = 4 ^ S.card := hΩcard
      _ = 4 ^ ((S \ T).card + T.card) := by rw [hsplit]
      _ = 4 ^ T.card * 4 ^ (S \ T).card := by rw [pow_add, mul_comm]
      _ ≤ 4 ^ 16 * 4 ^ (S \ T).card := Nat.mul_le_mul_right _ hpow
      _ ≤ 4 ^ 16 * (Ω.filter (fun c => good c i)).card :=
          Nat.mul_le_mul_left _ (hdom ▸ hle)
  have hsum : I.card * Ω.card ≤ 4 ^ 16 * ∑ c ∈ Ω, (I.filter (fun i => good c i)).card := by
    calc I.card * Ω.card
        = ∑ _i ∈ I, Ω.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ I, 4 ^ 16 * (Ω.filter (fun c => good c i)).card := Finset.sum_le_sum hper
      _ = 4 ^ 16 * ∑ i ∈ I, (Ω.filter (fun c => good c i)).card := by rw [Finset.mul_sum]
      _ = 4 ^ 16 * ∑ i ∈ I, ∑ c ∈ Ω, if good c i then 1 else 0 := by
          simp_rw [Finset.card_filter]
      _ = 4 ^ 16 * ∑ c ∈ Ω, ∑ i ∈ I, if good c i then 1 else 0 := by
          rw [Finset.sum_comm]
      _ = 4 ^ 16 * ∑ c ∈ Ω, (I.filter (fun i => good c i)).card := by
          simp_rw [Finset.card_filter]
  have hΩne : Ω.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨c₀, _, hmax⟩ :=
    Finset.exists_max_image Ω (fun c => (I.filter (fun i => good c i)).card) hΩne
  have htop : ∑ c ∈ Ω, (I.filter (fun i => good c i)).card ≤
      Ω.card * (I.filter (fun i => good c₀ i)).card := by
    calc ∑ c ∈ Ω, (I.filter (fun i => good c i)).card
        ≤ ∑ _c ∈ Ω, (I.filter (fun i => good c₀ i)).card := Finset.sum_le_sum hmax
      _ = Ω.card * (I.filter (fun i => good c₀ i)).card := by rw [Finset.sum_const, smul_eq_mul]
  have hmul : I.card * Ω.card ≤ (4 ^ 16 * (I.filter (fun i => good c₀ i)).card) * Ω.card := by
    calc I.card * Ω.card
        ≤ 4 ^ 16 * ∑ c ∈ Ω, (I.filter (fun i => good c i)).card := hsum
      _ ≤ 4 ^ 16 * (Ω.card * (I.filter (fun i => good c₀ i)).card) := Nat.mul_le_mul_left _ htop
      _ = (4 ^ 16 * (I.filter (fun i => good c₀ i)).card) * Ω.card := by ring
  refine ⟨ext c₀, I.filter (fun i => good c₀ i), Finset.filter_subset _ _,
    le_of_mul_le_mul_right hmul (Finset.card_pos.mpr hΩne), fun i hi => (Finset.mem_filter.mp hi).2⟩
