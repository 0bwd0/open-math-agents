import OMAStatements.S_mo_469167
import Mathlib

open OMA.S_mo_469167

private abbrev Vec (n : ℕ) := Fin n → ZMod 3

private lemma three_smul_eq_zero {n : ℕ} (x : Vec n) : x + x + x = 0 := by
  ext i
  have h : (3 : ZMod 3) = 0 := rfl
  have hx : x i + x i + x i = (3 : ZMod 3) * x i := by ring
  rw [Pi.add_apply, Pi.add_apply, Pi.zero_apply, hx, h, zero_mul]

private lemma isCapSet_singleton (n : ℕ) (x : Vec n) : IsCapSet n {x} := by
  intro a ha b hb c hc _
  simp only [Finset.mem_singleton] at ha hb hc
  exact ⟨ha.trans hb.symm, hb.trans hc.symm⟩

private lemma maxCapSets_nonempty (n : ℕ) :
    ∃ S : Finset (Vec n), IsCapSet n S ∧ S.card = maxCapSetCard n := by
  classical
  have hne : (Finset.univ.filter (IsCapSet n)).Nonempty :=
    ⟨{0}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCapSet_singleton n 0⟩⟩
  obtain ⟨S, hS, hcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨S, (Finset.mem_filter.mp hS).2, hcard.symm⟩

private lemma card_le_maxCapSetCard {n : ℕ} {S : Finset (Vec n)} (hS : IsCapSet n S) :
    S.card ≤ maxCapSetCard n := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

private lemma one_le_maxCapSetCard (n : ℕ) : 1 ≤ maxCapSetCard n := by
  simpa using card_le_maxCapSetCard (isCapSet_singleton n 0)

private lemma isCapSet_threeAPFree {n : ℕ} {S : Finset (Vec n)} (hS : IsCapSet n S) :
    ThreeAPFree (S : Set (Vec n)) := by
  intro a ha b hb c hc habc
  have hsum : a + b + c = 0 := by
    have h1 : a + c + b = b + b + b := by rw [habc]
    rw [three_smul_eq_zero] at h1
    simpa [add_assoc, add_comm, add_left_comm] using h1
  exact (hS a ha b hb c hc hsum).1

private lemma maxCapSetCard_lt_of_roth (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (maxCapSetCard n : ℝ) < ε * (3 : ℝ) ^ n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (cornersTheoremBound ε)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨S, hS, hcard⟩ := maxCapSets_nonempty n
  rw [← hcard]
  by_contra hle
  push_neg at hle
  have hcardG : Fintype.card (Vec n) = 3 ^ n := by
    simp [Vec]
  have hbound : cornersTheoremBound ε ≤ Fintype.card (Vec n) := by
    rw [hcardG]
    have h1 : (N : ℕ) ≤ 3 ^ n := le_trans hn (Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 3)))
    exact le_of_lt (lt_of_lt_of_le hN (by exact_mod_cast h1))
  have hAε : ε * Fintype.card (Vec n) ≤ (S.card : ℝ) := by
    rw [hcardG]
    simpa using hle
  exact roth_3ap_theorem ε hε hbound S hAε (isCapSet_threeAPFree hS)

private lemma isCapSet_translate {n : ℕ} {S : Finset (Vec n)} (hS : IsCapSet n S) (v : Vec n) :
    IsCapSet n (S.image (· + v)) := by
  intro x hx y hy z hz hxyz
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
  rcases Finset.mem_image.mp hz with ⟨c, hc, rfl⟩
  have habc : a + b + c = 0 := by
    have h1 : (a + b + c) + (v + v + v) = 0 := by
      simpa [add_assoc, add_comm, add_left_comm] using hxyz
    rwa [three_smul_eq_zero, add_zero] at h1
  obtain ⟨h1, h2⟩ := hS a ha b hb c hc habc
  exact ⟨congrArg (· + v) h1, congrArg (· + v) h2⟩

private lemma translate_inj_of_nonempty {n : ℕ} {S : Finset (Vec n)}
    (hS : IsCapSet n S) (hne : S.Nonempty) :
    Function.Injective (fun v : Vec n => S.image (· + v)) := by
  intro v₁ v₂ hv
  dsimp only at hv
  set u : Vec n := v₁ - v₂
  have hu : S.image (· + u) = S := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      have hmem : a + v₁ ∈ S.image (· + v₂) := by
        rw [← hv]
        exact Finset.mem_image_of_mem _ ha
      rcases Finset.mem_image.mp hmem with ⟨b, hb, hba⟩
      have heq : a + u = b := by
        dsimp [u]
        have := congrArg (· - v₂) hba.symm
        simpa [add_sub_assoc] using this
      rwa [heq]
    · intro hx
      have hmem : x + v₂ ∈ S.image (· + v₁) := by
        rw [hv]
        exact Finset.mem_image_of_mem _ hx
      rcases Finset.mem_image.mp hmem with ⟨a, ha, hab⟩
      refine Finset.mem_image.mpr ⟨a, ha, ?_⟩
      dsimp [u]
      have := congrArg (· - v₂) hab
      simpa [add_sub_assoc] using this
  obtain ⟨x, hx⟩ := hne
  have hx1 : x + u ∈ S := by
    rw [← hu]
    exact Finset.mem_image_of_mem _ hx
  have hx2 : x + u + u ∈ S := by
    rw [← hu]
    exact Finset.mem_image_of_mem _ hx1
  have hsum : x + (x + u) + (x + u + u) = 0 := by
    calc x + (x + u) + (x + u + u)
        = (x + x + x) + (u + u + u) := by abel
      _ = 0 + 0 := by rw [three_smul_eq_zero, three_smul_eq_zero]
      _ = 0 := add_zero 0
  have heq : x = x + u := (hS x hx (x + u) hx1 (x + u + u) hx2 hsum).1
  have hu0 : u = 0 := by
    have := congrArg (· - x) heq.symm
    simpa using this
  exact sub_eq_zero.mp hu0

private lemma part1_div_and_le (n : ℕ) :
    3 ^ n ∣ numMaxCapSets n ∧ 3 ^ n ≤ numMaxCapSets n := by
  classical
  let M : Finset (Finset (Vec n)) :=
    Finset.univ.filter (fun S => IsCapSet n S ∧ S.card = maxCapSetCard n)
  let orb : Finset (Vec n) → Finset (Finset (Vec n)) :=
    fun S => Finset.univ.image (fun v : Vec n => S.image (· + v))
  let O : Finset (Finset (Finset (Vec n))) := M.image orb
  have hcard_eq : numMaxCapSets n = M.card := by
    simp [numMaxCapSets, M]
  have horb_sub : ∀ S ∈ M, orb S ⊆ M := by
    intro S hS T hT
    rcases Finset.mem_filter.mp hS with ⟨_, hScap, hScard⟩
    rcases Finset.mem_image.mp hT with ⟨v, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, isCapSet_translate hScap v, ?_⟩
    rw [Finset.card_image_of_injective _ (add_left_injective v), hScard]
  have horb_mem_self : ∀ S : Finset (Vec n), S ∈ orb S := by
    intro S
    refine Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩
    simp
  have horb_eq_of_mem : ∀ S T : Finset (Vec n), T ∈ orb S → orb T = orb S := by
    intro S T hT
    rcases Finset.mem_image.mp hT with ⟨v, _, rfl⟩
    ext U
    simp only [orb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨v + w, ?_⟩
      ext x
      simp [add_assoc]
    · rintro ⟨w, rfl⟩
      refine ⟨w - v, ?_⟩
      rw [Finset.image_image]
      congr 1; ext x; dsimp; abel
  have hdisj : (O : Set (Finset (Finset (Vec n)))).PairwiseDisjoint id := by
    intro A hA B hB hne
    rw [Function.onFun, Finset.disjoint_left]
    intro T hTA hTB
    rcases Finset.mem_image.mp hA with ⟨S₁, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨S₂, _, rfl⟩
    have h1 : orb T = orb S₁ := horb_eq_of_mem S₁ T hTA
    have h2 : orb T = orb S₂ := horb_eq_of_mem S₂ T hTB
    exact hne (h1.symm.trans h2)
  have hbiUnion : O.biUnion id = M := by
    ext T
    simp only [Finset.mem_biUnion, id_eq, O, Finset.mem_image]
    constructor
    · rintro ⟨A, ⟨S, hS, rfl⟩, hTA⟩
      exact horb_sub S hS hTA
    · intro hT
      exact ⟨orb T, ⟨T, hT, rfl⟩, horb_mem_self T⟩
  have horb_card : ∀ A ∈ O, A.card = 3 ^ n := by
    intro A hA
    rcases Finset.mem_image.mp hA with ⟨S, hS, rfl⟩
    rcases Finset.mem_filter.mp hS with ⟨_, hScap, hScard⟩
    have hne : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; exact one_le_maxCapSetCard n)
    rw [Finset.card_image_of_injective _ (translate_inj_of_nonempty hScap hne), Finset.card_univ]
    simp [Vec]
  have hM_card : M.card = O.card * 3 ^ n := by
    rw [← hbiUnion, Finset.card_biUnion hdisj]
    have hsum : ∑ A ∈ O, A.card = ∑ _ ∈ O, 3 ^ n := Finset.sum_congr rfl horb_card
    simpa [Finset.sum_const, smul_eq_mul] using hsum
  have hO_pos : 1 ≤ O.card := by
    obtain ⟨S, hScap, hScard⟩ := maxCapSets_nonempty n
    have hSM : S ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hScap, hScard⟩
    exact Finset.card_pos.mpr ⟨orb S, Finset.mem_image_of_mem orb hSM⟩
  rw [hcard_eq, hM_card]
  exact ⟨dvd_mul_left (3 ^ n) O.card, Nat.le_mul_of_pos_left (3 ^ n) hO_pos⟩

private lemma maxCapSet_span_top {n : ℕ} {S : Finset (Vec n)}
    (hS : IsCapSet n S) (hcard : S.card = maxCapSetCard n) {s₀ : Vec n} (hs₀ : s₀ ∈ S) :
    Submodule.span (ZMod 3) ((S.image (· - s₀)) : Set (Vec n)) = ⊤ := by
  by_contra hne
  have hlt : Submodule.span (ZMod 3) ((S.image (· - s₀)) : Set (Vec n)) < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  obtain ⟨φ, hφ0, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  have hex : ∃ w : Vec n, φ w ≠ 0 := by
    by_contra h
    push_neg at h
    exact hφ0 (LinearMap.ext h)
  obtain ⟨w, hw⟩ := hex
  set v : Vec n := (φ w)⁻¹ • w
  have hφv : φ v = 1 := by
    simp [v, map_smul, inv_mul_cancel₀ hw]
  have hφS : ∀ x ∈ S, φ x = φ s₀ := by
    intro x hx
    have hmem : x - s₀ ∈ Submodule.span (ZMod 3) ((S.image (· - s₀)) : Set (Vec n)) :=
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
    have h0 : φ (x - s₀) = 0 := hker hmem
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  let S' : Finset (Vec n) := S ∪ S.image (· + v)
  have hdisj : Disjoint S (S.image (· + v)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rcases Finset.mem_image.mp hx' with ⟨y, hy, rfl⟩
    have h1 : φ (y + v) = φ s₀ := hφS (y + v) hx
    have h2 : φ y = φ s₀ := hφS y hy
    rw [map_add, h2, hφv] at h1
    have : (1 : ZMod 3) = 0 := by
      have := congrArg (· - φ s₀) h1
      simpa using this
    exact one_ne_zero this
  have hcap' : IsCapSet n S' := by
    intro x hx y hy z hz hxyz
    have hmem_val : ∀ u ∈ S', φ u = φ s₀ ∨ φ u = φ s₀ + 1 := by
      intro u hu
      rcases Finset.mem_union.mp hu with huS | huT
      · exact Or.inl (hφS u huS)
      · rcases Finset.mem_image.mp huT with ⟨a, ha, rfl⟩
        exact Or.inr (by rw [map_add, hφS a ha, hφv])
    have hsumφ : φ x + φ y + φ z = 0 := by
      have := congrArg φ hxyz
      simpa [map_add, map_zero] using this
    have hzmod : ∀ a b c d : ZMod 3,
        (b = a ∨ b = a + 1) → (c = a ∨ c = a + 1) → (d = a ∨ d = a + 1) →
        b + c + d = 0 → (b = a ∧ c = a ∧ d = a) ∨ (b = a + 1 ∧ c = a + 1 ∧ d = a + 1) := by
      decide
    have hcase := hzmod (φ s₀) (φ x) (φ y) (φ z)
      (hmem_val x hx) (hmem_val y hy) (hmem_val z hz) hsumφ
    have hS_of_eq : ∀ u ∈ S', φ u = φ s₀ → u ∈ S := by
      intro u hu hφu
      rcases Finset.mem_union.mp hu with huS | huT
      · exact huS
      · rcases Finset.mem_image.mp huT with ⟨a, ha, rfl⟩
        rw [map_add, hφS a ha, hφv] at hφu
        have : (1 : ZMod 3) = 0 := by
          have := congrArg (· - φ s₀) hφu
          simpa using this
        exact absurd this one_ne_zero
    have hT_of_eq : ∀ u ∈ S', φ u = φ s₀ + 1 → u ∈ S.image (· + v) := by
      intro u hu hφu
      rcases Finset.mem_union.mp hu with huS | huT
      · rw [hφS u huS] at hφu
        have : (1 : ZMod 3) = 0 := by
          have := congrArg (· - φ s₀) hφu.symm
          simpa using this
        exact absurd this one_ne_zero
      · exact huT
    rcases hcase with ⟨hx0, hy0, hz0⟩ | ⟨hx1, hy1, hz1⟩
    · exact hS x (hS_of_eq x hx hx0) y (hS_of_eq y hy hy0) z (hS_of_eq z hz hz0) hxyz
    · exact isCapSet_translate hS v x (hT_of_eq x hx hx1) y (hT_of_eq y hy hy1) z
        (hT_of_eq z hz hz1) hxyz
  have hle : S'.card ≤ maxCapSetCard n := card_le_maxCapSetCard hcap'
  have hS'_card : S'.card = 2 * S.card := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (add_left_injective v), two_mul]
  have hpos : 1 ≤ S.card := by rw [hcard]; exact one_le_maxCapSetCard n
  omega

private lemma gl_mul_le_numMaxCapSets (n : ℕ) :
    Nat.card (GL (Fin n) (ZMod 3)) * 3 ^ n ≤
      numMaxCapSets n * (maxCapSetCard n) ^ (n + 1) := by
  classical
  obtain ⟨S, hScap, hScard⟩ := maxCapSets_nonempty n
  have hSne : S.Nonempty := Finset.card_pos.mp (by rw [hScard]; exact one_le_maxCapSetCard n)
  obtain ⟨s₀, hs₀⟩ := hSne
  have hspan : Submodule.span (ZMod 3) ((S.image (· - s₀)) : Set (Vec n)) = ⊤ :=
    maxCapSet_span_top hScap hScard hs₀
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ :=
    exists_linearIndependent (ZMod 3) ((S.image (· - s₀)) : Set (Vec n))
  rw [hspan] at hb_span
  have : Fintype b := Set.Finite.fintype (Set.Finite.subset (Finset.finite_toSet _) hb_sub)
  have hb_card : Fintype.card b = n := by
    have hbas : Module.Basis b (ZMod 3) (Vec n) :=
      Module.Basis.mk hb_li (by rw [Subtype.range_coe]; exact le_of_eq hb_span.symm)
    have hfr := Module.finrank_eq_card_basis hbas
    rw [Module.finrank_fin_fun] at hfr
    exact hfr.symm
  have hb_mem_S : ∀ x : b, (x : Vec n) + s₀ ∈ S := by
    intro x
    have hx : (x : Vec n) ∈ (S.image (· - s₀) : Set (Vec n)) := hb_sub x.2
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨a, ha, hax⟩
    have : (x : Vec n) + s₀ = a := by rw [← hax, sub_add_cancel]
    rwa [this]
  let M : Finset (Finset (Vec n)) :=
    Finset.univ.filter (fun T => IsCapSet n T ∧ T.card = maxCapSetCard n)
  let F : GL (Fin n) (ZMod 3) × Vec n → Finset (Vec n) :=
    fun p => S.image (fun x => p.1.val.mulVec x + p.2)
  have hmulVec_inj : ∀ A : GL (Fin n) (ZMod 3), Function.Injective (fun x => A.val.mulVec x) := by
    intro A x y hxy
    have h := congrArg (fun z => (A⁻¹ : GL (Fin n) (ZMod 3)).val.mulVec z) hxy
    simpa [Matrix.mulVec_mulVec] using h
  have hF_mem : ∀ p : GL (Fin n) (ZMod 3) × Vec n, F p ∈ M := by
    intro ⟨A, v⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro x hx y hy z hz hxyz
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b', hb', rfl⟩
      rcases Finset.mem_image.mp hz with ⟨c, hc, rfl⟩
      have h1 : A.val.mulVec (a + b' + c) = 0 := by
        have h2 : A.val.mulVec a + A.val.mulVec b' + A.val.mulVec c + (v + v + v) = 0 := by
          simpa [add_assoc, add_comm, add_left_comm] using hxyz
        rw [three_smul_eq_zero, add_zero, ← Matrix.mulVec_add, ← Matrix.mulVec_add] at h2
        exact h2
      have h0 : a + b' + c = 0 := by
        apply hmulVec_inj A
        dsimp only
        rw [h1, Matrix.mulVec_zero]
      obtain ⟨h1', h2'⟩ := hScap a ha b' hb' c hc h0
      exact ⟨by rw [h1'], by rw [h2']⟩
    · dsimp only [F]
      have hinj : Function.Injective (fun x : Vec n => A.val.mulVec x + v) :=
        (add_left_injective v).comp (hmulVec_inj A)
      rw [Finset.card_image_of_injective _ hinj, hScard]
  have hfiber : ∀ T ∈ M, (Finset.univ.filter (fun p => F p = T)).card ≤ (maxCapSetCard n) ^ (n + 1) := by
    intro T hT
    have hTcard : T.card = maxCapSetCard n := (Finset.mem_filter.mp hT).2.2
    let φ : { p : GL (Fin n) (ZMod 3) × Vec n // F p = T } →
        ({ x : Vec n // x ∈ T } × (b → { x : Vec n // x ∈ T })) :=
      fun ⟨⟨A, v⟩, hFT⟩ =>
        (⟨A.val.mulVec s₀ + v, by rw [← hFT]; exact Finset.mem_image_of_mem _ hs₀⟩,
         fun x => ⟨A.val.mulVec ((x : Vec n) + s₀) + v, by
           rw [← hFT]; exact Finset.mem_image_of_mem _ (hb_mem_S x)⟩)
    have hφ_inj : Function.Injective φ := by
      rintro ⟨⟨A₁, v₁⟩, h₁⟩ ⟨⟨A₂, v₂⟩, h₂⟩ heq
      have h0 : A₁.val.mulVec s₀ + v₁ = A₂.val.mulVec s₀ + v₂ :=
        congrArg (fun z => z.1.1) heq
      have hbx : ∀ x : b, A₁.val.mulVec (x : Vec n) = A₂.val.mulVec (x : Vec n) := by
        intro x
        have hx : A₁.val.mulVec ((x : Vec n) + s₀) + v₁ = A₂.val.mulVec ((x : Vec n) + s₀) + v₂ :=
          congrArg (fun z => (z.2 x).1) heq
        rw [Matrix.mulVec_add, Matrix.mulVec_add, add_assoc, add_assoc, h0] at hx
        exact add_right_cancel hx
      have hmul_eq : ∀ u : Vec n, A₁.val.mulVec u = A₂.val.mulVec u := by
        intro u
        have hu : u ∈ Submodule.span (ZMod 3) b := by rw [hb_span]; trivial
        refine Submodule.span_induction (fun x hx => hbx ⟨x, hx⟩) (by simp)
          (fun x y _ _ hx hy => by simp [Matrix.mulVec_add, hx, hy])
          (fun c x _ hx => by simp [Matrix.mulVec_smul, hx]) hu
      have hA_val : A₁.val = A₂.val := by
        ext i j
        have := congrFun (hmul_eq (Pi.single j 1)) i
        simpa [Matrix.mulVec_single] using this
      have hA : A₁ = A₂ := Units.ext hA_val
      subst hA
      have hv : v₁ = v₂ := add_left_cancel h0
      subst hv
      rfl
    have hle := Fintype.card_le_of_injective φ hφ_inj
    have hdom : Fintype.card { p : GL (Fin n) (ZMod 3) × Vec n // F p = T } =
        (Finset.univ.filter (fun p => F p = T)).card := by
      rw [Fintype.card_subtype]
    have hcod : Fintype.card ({ x : Vec n // x ∈ T } × (b → { x : Vec n // x ∈ T })) =
        T.card ^ (n + 1) := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, hb_card, pow_succ']
    rw [hdom, hcod, hTcard] at hle
    exact hle
  have hsum : (Finset.univ : Finset (GL (Fin n) (ZMod 3) × Vec n)).card =
      ∑ T ∈ M, (Finset.univ.filter (fun p => F p = T)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := F) (t := M) (fun p _ => hF_mem p)]
  have hle_sum : (Finset.univ : Finset (GL (Fin n) (ZMod 3) × Vec n)).card ≤
      M.card * (maxCapSetCard n) ^ (n + 1) := by
    rw [hsum]
    calc ∑ T ∈ M, (Finset.univ.filter (fun p => F p = T)).card
        ≤ ∑ _ ∈ M, (maxCapSetCard n) ^ (n + 1) := Finset.sum_le_sum hfiber
      _ = M.card * (maxCapSetCard n) ^ (n + 1) := by simp [Finset.sum_const]
  have hM_eq : M.card = numMaxCapSets n := by simp [numMaxCapSets, M]
  have huniv : (Finset.univ : Finset (GL (Fin n) (ZMod 3) × Vec n)).card =
      Nat.card (GL (Fin n) (ZMod 3)) * 3 ^ n := by
    rw [Finset.card_univ, Fintype.card_prod, Nat.card_eq_fintype_card]
    simp [Vec]
  rwa [huniv, hM_eq] at hle_sum

private lemma prod_one_sub_ge_one_sub_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := h0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := h1 x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hih := ih hs0 hs1
    have hsum_nonneg : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
    have hprod_ge : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left hih (by linarith)
    nlinarith

private lemma three_pow_sq_le_two_mul_card_GL (n : ℕ) :
    (3 : ℝ) ^ (n ^ 2) ≤ 2 * (Nat.card (GL (Fin n) (ZMod 3)) : ℝ) := by
  have hcard := Matrix.card_GL_field (n := n) (𝔽 := ZMod 3)
  have hq : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  rw [hq] at hcard
  rw [hcard, Nat.cast_prod]
  have hcast : ∀ i : Fin n, ((3 ^ n - 3 ^ (i : ℕ) : ℕ) : ℝ) =
      (3 : ℝ) ^ n * (1 - (3 : ℝ) ^ ((i : ℕ) : ℤ) / (3 : ℝ) ^ n) := by
    intro i
    have hle : 3 ^ (i : ℕ) ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (le_of_lt i.2)
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, zpow_natCast]
    have h3 : (3 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h3]
  have hprod_eq : (∏ i : Fin n, ((3 ^ n - 3 ^ (i : ℕ) : ℕ) : ℝ)) =
      (3 : ℝ) ^ (n ^ 2) * ∏ i : Fin n, (1 - (3 : ℝ) ^ ((i : ℕ) : ℤ) / (3 : ℝ) ^ n) := by
    trans ∏ i : Fin n, ((3 : ℝ) ^ n * (1 - (3 : ℝ) ^ ((i : ℕ) : ℤ) / (3 : ℝ) ^ n))
    · exact Finset.prod_congr rfl (fun i _ => hcast i)
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul, sq]
  rw [hprod_eq]
  have hprod_lb : (1 / 2 : ℝ) ≤ ∏ i : Fin n, (1 - (3 : ℝ) ^ ((i : ℕ) : ℤ) / (3 : ℝ) ^ n) := by
    have h1 := prod_one_sub_ge_one_sub_sum Finset.univ
      (fun i : Fin n => (3 : ℝ) ^ ((i : ℕ) : ℤ) / (3 : ℝ) ^ n)
      (fun i _ => by positivity)
      (fun i _ => by
        rw [zpow_natCast, div_le_one (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (le_of_lt i.2))
    have hsum_le : ∑ i : Fin n, (3 : ℝ) ^ ((i : ℕ) : ℤ) / (3 : ℝ) ^ n ≤ 1 / 2 := by
      have hgeom : ∑ i ∈ Finset.range n, (3 : ℝ) ^ i = ((3 : ℝ) ^ n - 1) / 2 := by
        have := geom_sum_eq (show (3 : ℝ) ≠ 1 by norm_num) n
        linarith
      have hsum_eq : ∑ i : Fin n, (3 : ℝ) ^ ((i : ℕ) : ℤ) / (3 : ℝ) ^ n =
          (∑ i ∈ Finset.range n, (3 : ℝ) ^ i) / (3 : ℝ) ^ n := by
        rw [Finset.sum_div, ← Fin.sum_univ_eq_sum_range (fun i => (3 : ℝ) ^ i / (3 : ℝ) ^ n)]
        exact Finset.sum_congr rfl (fun i _ => by rw [zpow_natCast])
      rw [hsum_eq, hgeom]
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
      rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have h3pos : (0 : ℝ) ≤ (3 : ℝ) ^ (n ^ 2) := by positivity
  nlinarith

private lemma part2_superexp_lower (C : ℝ) (hC : 0 < C) :
    ∃ N : ℕ, ∀ n ≥ N, C ^ n ≤ (numMaxCapSets n : ℝ) := by
  set B : ℝ := max C 1
  have hB1 : 1 ≤ B := le_max_right C 1
  have hBC : C ≤ B := le_max_left C 1
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  set ε : ℝ := 1 / (2 * B)
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := maxCapSetCard_lt_of_roth ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hMlt : (maxCapSetCard n : ℝ) ≤ ε * (3 : ℝ) ^ n := le_of_lt (hN n hn)
  have hgl := three_pow_sq_le_two_mul_card_GL n
  have hfib : (Nat.card (GL (Fin n) (ZMod 3)) : ℝ) * (3 : ℝ) ^ n ≤
      (numMaxCapSets n : ℝ) * (maxCapSetCard n : ℝ) ^ (n + 1) := by
    exact_mod_cast gl_mul_le_numMaxCapSets n
  have h3n_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hmain1 : (3 : ℝ) ^ (n ^ 2) * (3 : ℝ) ^ n ≤
      2 * (numMaxCapSets n : ℝ) * (maxCapSetCard n : ℝ) ^ (n + 1) := by
    calc (3 : ℝ) ^ (n ^ 2) * (3 : ℝ) ^ n
        ≤ (2 * (Nat.card (GL (Fin n) (ZMod 3)) : ℝ)) * (3 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right hgl (le_of_lt h3n_pos)
      _ = 2 * ((Nat.card (GL (Fin n) (ZMod 3)) : ℝ) * (3 : ℝ) ^ n) := by ring
      _ ≤ 2 * ((numMaxCapSets n : ℝ) * (maxCapSetCard n : ℝ) ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left hfib (by norm_num)
      _ = 2 * (numMaxCapSets n : ℝ) * (maxCapSetCard n : ℝ) ^ (n + 1) := by ring
  have hpow_le : (maxCapSetCard n : ℝ) ^ (n + 1) ≤ (ε * (3 : ℝ) ^ n) ^ (n + 1) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hMlt (n + 1)
  have hmain2 : ((3 : ℝ) ^ n) ^ (n + 1) ≤
      (2 * (numMaxCapSets n : ℝ) * ε ^ (n + 1)) * ((3 : ℝ) ^ n) ^ (n + 1) := by
    have h3eq : ((3 : ℝ) ^ n) ^ (n + 1) = (3 : ℝ) ^ (n ^ 2) * (3 : ℝ) ^ n := by
      rw [← pow_mul, mul_add, mul_one, pow_add, sq]
    calc ((3 : ℝ) ^ n) ^ (n + 1)
        = (3 : ℝ) ^ (n ^ 2) * (3 : ℝ) ^ n := h3eq
      _ ≤ 2 * (numMaxCapSets n : ℝ) * (maxCapSetCard n : ℝ) ^ (n + 1) := hmain1
      _ ≤ 2 * (numMaxCapSets n : ℝ) * (ε * (3 : ℝ) ^ n) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (2 * (numMaxCapSets n : ℝ) * ε ^ (n + 1)) * ((3 : ℝ) ^ n) ^ (n + 1) := by
          rw [mul_pow]; ring
  have h3npow_pos : (0 : ℝ) < ((3 : ℝ) ^ n) ^ (n + 1) := by positivity
  have hcancel : 1 ≤ 2 * (numMaxCapSets n : ℝ) * ε ^ (n + 1) :=
    le_of_mul_le_mul_right (by simpa [one_mul] using hmain2) h3npow_pos
  have hε_inv : (2 * B) ^ (n + 1) * ε ^ (n + 1) = 1 := by
    rw [← mul_pow]
    have : 2 * B * ε = 1 := by
      dsimp [ε]
      field_simp
    rw [this, one_pow]
  have hnum_ge : (2 * B) ^ (n + 1) ≤ 2 * (numMaxCapSets n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hcancel (by positivity : (0 : ℝ) ≤ (2 * B) ^ (n + 1))
    calc (2 * B) ^ (n + 1)
        = (2 * B) ^ (n + 1) * 1 := (mul_one _).symm
      _ ≤ (2 * B) ^ (n + 1) * (2 * (numMaxCapSets n : ℝ) * ε ^ (n + 1)) := this
      _ = 2 * (numMaxCapSets n : ℝ) * ((2 * B) ^ (n + 1) * ε ^ (n + 1)) := by ring
      _ = 2 * (numMaxCapSets n : ℝ) := by rw [hε_inv, mul_one]
  have hCB : C ^ n ≤ B * (2 * B) ^ n := by
    have h1 : C ^ n ≤ B ^ n := pow_le_pow_left₀ (le_of_lt hC) hBC n
    have h2 : B ^ n ≤ (2 * B) ^ n := pow_le_pow_left₀ (le_of_lt hBpos) (by linarith) n
    have h3 : (2 * B) ^ n ≤ B * (2 * B) ^ n := le_mul_of_one_le_left (by positivity) hB1
    exact le_trans (le_trans h1 h2) h3
  have hpow_split : (2 * B) ^ (n + 1) = 2 * (B * (2 * B) ^ n) := by
    rw [pow_succ']
    ring
  linarith

private lemma part3_subexp_upper (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, (numMaxCapSets n : ℝ) ≤ (1 + δ) ^ (3 ^ n) := by
  set t : ℝ := min (δ / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ht_lt_δ : 1 + t < 1 + δ := by
    have : t ≤ δ / 2 := min_le_left _ _
    linarith
  have hlogt_neg : Real.log t < 0 := Real.log_neg ht_pos ht_lt_one
  have hratio_gt_one : 1 < (1 + δ) / (1 + t) := by
    rw [one_lt_div (by linarith)]
    exact ht_lt_δ
  have hlogr_pos : 0 < Real.log ((1 + δ) / (1 + t)) := Real.log_pos hratio_gt_one
  set ε : ℝ := Real.log ((1 + δ) / (1 + t)) / (-Real.log t)
  have hε : 0 < ε := div_pos hlogr_pos (neg_pos.mpr hlogt_neg)
  have ht_rpow_ε : t ^ ε = (1 + t) / (1 + δ) := by
    rw [Real.rpow_def_of_pos ht_pos]
    have hne : Real.log t ≠ 0 := ne_of_lt hlogt_neg
    have harg : Real.log t * ε = -Real.log ((1 + δ) / (1 + t)) := by
      dsimp [ε]
      field_simp [hne]
    rw [harg, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  obtain ⟨N, hN⟩ := maxCapSetCard_lt_of_roth ε hε
  refine ⟨N, fun n hn => ?_⟩
  have hnum_le_choose : numMaxCapSets n ≤ (3 ^ n).choose (maxCapSetCard n) := by
    classical
    have hsub : Finset.univ.filter (fun S : Finset (Vec n) =>
        IsCapSet n S ∧ S.card = maxCapSetCard n) ⊆
        Finset.powersetCard (maxCapSetCard n) (Finset.univ : Finset (Vec n)) := by
      intro S hS
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ S, (Finset.mem_filter.mp hS).2.2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_powersetCard, Finset.card_univ] at hle
    have hcardG : Fintype.card (Vec n) = 3 ^ n := by simp [Vec]
    rw [hcardG] at hle
    simpa [numMaxCapSets] using hle
  have hM_le_3n : maxCapSetCard n ≤ 3 ^ n := by
    obtain ⟨S, _, hcard⟩ := maxCapSets_nonempty n
    rw [← hcard]
    have hle := Finset.card_le_univ S
    have hcardG : Fintype.card (Vec n) = 3 ^ n := by simp [Vec]
    rwa [hcardG] at hle
  have hchoose_mul : ((3 ^ n).choose (maxCapSetCard n) : ℝ) * t ^ (maxCapSetCard n) ≤
      (1 + t) ^ (3 ^ n) := by
    have hbin : (t + 1) ^ (3 ^ n) =
        ∑ m ∈ Finset.range (3 ^ n + 1), t ^ m * 1 ^ (3 ^ n - m) * ((3 ^ n).choose m : ℝ) :=
      add_pow t 1 (3 ^ n)
    have hmem : maxCapSetCard n ∈ Finset.range (3 ^ n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hM_le_3n)
    have hterm := Finset.single_le_sum
      (f := fun m => t ^ m * 1 ^ (3 ^ n - m) * ((3 ^ n).choose m : ℝ))
      (fun m _ => by positivity) hmem
    rw [← hbin, add_comm] at hterm
    simpa [one_pow, mul_one, mul_comm] using hterm
  have hM_lt : (maxCapSetCard n : ℝ) ≤ ε * (3 : ℝ) ^ n := le_of_lt (hN n hn)
  have ht_pow_ge : (t ^ ε) ^ (3 ^ n) ≤ t ^ (maxCapSetCard n) := by
    rw [← Real.rpow_natCast t (maxCapSetCard n), ← Real.rpow_natCast (t ^ ε) (3 ^ n),
      ← Real.rpow_mul (le_of_lt ht_pos)]
    have hcast : ((3 ^ n : ℕ) : ℝ) = (3 : ℝ) ^ n := by norm_cast
    rw [hcast]
    exact Real.rpow_le_rpow_of_exponent_ge ht_pos (le_of_lt ht_lt_one) hM_lt
  have hnum_real : (numMaxCapSets n : ℝ) * (t ^ ε) ^ (3 ^ n) ≤ (1 + t) ^ (3 ^ n) := by
    calc (numMaxCapSets n : ℝ) * (t ^ ε) ^ (3 ^ n)
        ≤ ((3 ^ n).choose (maxCapSetCard n) : ℝ) * (t ^ ε) ^ (3 ^ n) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hnum_le_choose) (by positivity)
      _ ≤ ((3 ^ n).choose (maxCapSetCard n) : ℝ) * t ^ (maxCapSetCard n) :=
          mul_le_mul_of_nonneg_left ht_pow_ge (Nat.cast_nonneg _)
      _ ≤ (1 + t) ^ (3 ^ n) := hchoose_mul
  have htε_pos : 0 < (t ^ ε) ^ (3 ^ n) := by positivity
  rw [← le_div_iff₀ htε_pos, ← div_pow, ht_rpow_ε, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ (by linarith : (1 + t : ℝ) ≠ 0)] at hnum_real
  exact hnum_real

theorem OMA.solution : type_of% @OMA.S_mo_469167.main := by
  exact ⟨part1_div_and_le, part2_superexp_lower, part3_subexp_upper⟩
