import OMAStatements.S_mo_363869
import Mathlib

open OMA.S_mo_363869

noncomputable section

private lemma lower_bound_recovery
    (k m n : ℕ) (_hk : 2 ≤ k) (hm : 2 * k ≤ m) (hn : n < 2 * k)
    (A : Matrix (Fin n) (Fin m) ℝ) :
    ∃ x₁ x₂ : Fin m → ℝ,
      x₁ ≠ x₂ ∧
      (supp x₁).card ≤ k ∧
      (supp x₂).card ≤ k ∧
      Matrix.mulVec A x₁ = Matrix.mulVec A x₂ := by
  let ext : (Fin (2 * k) → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun w j => if h : (j : ℕ) < 2 * k then w ⟨j, h⟩ else 0
      map_add' := fun w₁ w₂ => by
        ext j
        by_cases h : (j : ℕ) < 2 * k <;> simp [h]
      map_smul' := fun c w => by
        ext j
        by_cases h : (j : ℕ) < 2 * k <;> simp [h] }
  let L : (Fin (2 * k) → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    (Matrix.mulVecLin A).comp ext
  have hnotinj : ¬ Function.Injective L := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_fin] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnotinj
  push Not at hnotinj
  obtain ⟨w, hw0, hw_ne⟩ := hnotinj
  let v : Fin m → ℝ := ext w
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hw_ne
    ext i
    have hi : (i : ℕ) < 2 * k := i.isLt
    have him : (i : ℕ) < m := lt_of_lt_of_le hi hm
    have hvi : v ⟨i, him⟩ = 0 := congrFun hv0 ⟨i, him⟩
    simpa [v, ext, hi] using hvi
  have hv_mul : Matrix.mulVec A v = 0 := hw0
  let x₁ : Fin m → ℝ := fun j => if (j : ℕ) < k then v j else 0
  let x₂ : Fin m → ℝ := x₁ - v
  refine ⟨x₁, x₂, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hv_ne
    have hsub : x₁ - x₂ = 0 := sub_eq_zero.mpr h
    simpa [x₂, sub_sub_cancel] using hsub
  · have hsub : supp x₁ ⊆ Finset.univ.image (fun i : Fin k => Fin.castLE (by omega) i) := by
      intro j hj
      rw [supp, Finset.mem_filter] at hj
      have hj_lt : (j : ℕ) < k := by
        by_contra hge
        exact hj.2 (by simp [x₁, hge])
      exact Finset.mem_image.mpr ⟨⟨j, hj_lt⟩, Finset.mem_univ _, by ext; rfl⟩
    calc (supp x₁).card
        ≤ (Finset.univ.image (fun i : Fin k => Fin.castLE (by omega) i)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Finset.card_fin k
  · have hsub : supp x₂ ⊆ Finset.univ.image (fun i : Fin k => ⟨k + i, by omega⟩) := by
      intro j hj
      rw [supp, Finset.mem_filter] at hj
      have hj_ge : k ≤ (j : ℕ) := by
        by_contra hlt
        apply hj.2
        simp [x₂, x₁, show (j : ℕ) < k by omega]
      have hj_lt : (j : ℕ) < 2 * k := by
        by_contra hge
        apply hj.2
        have hvj : v j = 0 := by simp [v, ext, show ¬ (j : ℕ) < 2 * k by omega]
        simp [x₂, x₁, show ¬ (j : ℕ) < k by omega, hvj]
      exact Finset.mem_image.mpr ⟨⟨(j : ℕ) - k, by omega⟩, Finset.mem_univ _, by
        ext; simp; omega⟩
    calc (supp x₂).card
        ≤ (Finset.univ.image (fun i : Fin k => (⟨k + i, by omega⟩ : Fin m))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := Finset.card_fin k
  · have hdiff : Matrix.mulVec A x₁ - Matrix.mulVec A x₂ = 0 := by
      rw [← Matrix.mulVec_sub]
      have : x₁ - x₂ = v := by simp [x₂]
      rw [this, hv_mul]
    exact sub_eq_zero.mp hdiff

private noncomputable def vandermondeSensing (n m : ℕ) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of (fun i j => ((j : ℕ) : ℝ) ^ (i : ℕ))

private lemma vandermondeSensing_spark
    (n m : ℕ) (hnm : n ≤ m) (v : Fin m → ℝ)
    (hsupp : (supp v).card ≤ n) (hmul : Matrix.mulVec (vandermondeSensing n m) v = 0) :
    v = 0 := by
  classical
  have hex : ∃ T : Finset (Fin m), supp v ⊆ T ∧ T.card = n := by
    obtain ⟨T, hsub, hcard⟩ := Finset.exists_superset_card_eq hsupp (by simpa using hnm)
    exact ⟨T, hsub, hcard⟩
  obtain ⟨T, hsub, hcard⟩ := hex
  let e' : Fin n ≃ T := (Equiv.cast (congrArg Fin hcard.symm)).trans T.equivFin.symm
  let c : Fin n → ℝ := fun l => ((e' l : Fin m) : ℕ)
  have hc_inj : Function.Injective c := by
    intro l₁ l₂ h
    have hnat : ((e' l₁ : Fin m) : ℕ) = ((e' l₂ : Fin m) : ℕ) := Nat.cast_injective h
    have hfin : (e' l₁ : Fin m) = (e' l₂ : Fin m) := Fin.ext hnat
    exact e'.injective (Subtype.ext hfin)
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun i l => vandermondeSensing n m i (e' l).1)
  have hM_trans : M.transpose = Matrix.vandermonde c := by
    ext l i
    simp [M, vandermondeSensing, c, Matrix.vandermonde_apply]
  have hM_det : M.det ≠ 0 := by
    rw [← Matrix.det_transpose, hM_trans, Matrix.det_vandermonde_ne_zero_iff]
    exact hc_inj
  let u : Fin n → ℝ := fun l => v (e' l).1
  have hu_mul : Matrix.mulVec M u = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, M, u, Pi.zero_apply, Matrix.of_apply]
    have hsum1 : ∑ l : Fin n, vandermondeSensing n m i (e' l).1 * v (e' l).1 =
        ∑ t : T, vandermondeSensing n m i t.1 * v t.1 := by
      exact Equiv.sum_comp e' (fun t : T => vandermondeSensing n m i t.1 * v t.1)
    rw [hsum1, Finset.univ_eq_attach]
    have hsum2 : ∑ t ∈ T.attach, vandermondeSensing n m i t.1 * v t.1 =
        ∑ t ∈ T, vandermondeSensing n m i t * v t := by
      exact Finset.sum_attach T (fun t => vandermondeSensing n m i t * v t)
    rw [hsum2]
    have hsum3 : ∑ t ∈ T, vandermondeSensing n m i t * v t =
        ∑ t : Fin m, vandermondeSensing n m i t * v t := by
      apply Finset.sum_subset (Finset.subset_univ T)
      intro t _ htT
      have hvt : v t = 0 := by
        by_contra hne
        have hmem : t ∈ supp v := by simp [supp, hne]
        exact htT (hsub hmem)
      simp [hvt]
    rw [hsum3]
    exact congrFun hmul i
  have hu0 : u = 0 := Matrix.eq_zero_of_mulVec_eq_zero hM_det hu_mul
  ext t
  by_cases ht : t ∈ T
  · obtain ⟨l, hl⟩ := e'.surjective ⟨t, ht⟩
    have hvt : v t = u l := by simp [u, hl]
    rw [hvt, hu0]
    rfl
  · by_contra hne
    simp only [Pi.zero_apply] at hne
    exact ht (hsub (by simp [supp, hne]))

open Classical in
private noncomputable def candSupports (k m : ℕ) (y : Fin (2 * k - 1) → ℝ) :
    Finset (Finset (Fin m)) :=
  Finset.univ.filter (fun T =>
    0 < T.card ∧ T.card ≤ k ∧
    ∃ x : Fin m → ℝ, supp x = T ∧ Matrix.mulVec (vandermondeSensing (2 * k - 1) m) x = y)

private lemma candSupports_disjoint
    (k m : ℕ) (hk : 2 ≤ k) (hm : 2 * k ≤ m)
    (y : Fin (2 * k - 1) → ℝ)
    {T₁ T₂ : Finset (Fin m)}
    (h₁ : T₁ ∈ candSupports k m y) (h₂ : T₂ ∈ candSupports k m y) (hne : T₁ ≠ T₂) :
    T₁.card = k ∧ T₂.card = k ∧ Disjoint T₁ T₂ := by
  classical
  rw [candSupports, Finset.mem_filter] at h₁ h₂
  obtain ⟨_, _, hcard₁, x₁, hsupp₁, hmul₁⟩ := h₁
  obtain ⟨_, _, hcard₂, x₂, hsupp₂, hmul₂⟩ := h₂
  have hx_ne : x₁ ≠ x₂ := by
    intro h
    apply hne
    rw [← hsupp₁, ← hsupp₂, h]
  have hmul_sub : Matrix.mulVec (vandermondeSensing (2 * k - 1) m) (x₁ - x₂) = 0 := by
    rw [Matrix.mulVec_sub, hmul₁, hmul₂, sub_self]
  have hnot_le : ¬ (supp (x₁ - x₂)).card ≤ 2 * k - 1 := by
    intro hle
    have h0 := vandermondeSensing_spark (2 * k - 1) m (by omega) (x₁ - x₂) hle hmul_sub
    exact hx_ne (sub_eq_zero.mp h0)
  have hsupp_sub : supp (x₁ - x₂) ⊆ T₁ ∪ T₂ := by
    intro t ht
    rw [supp, Finset.mem_filter] at ht
    by_contra hnot
    rw [Finset.mem_union, not_or] at hnot
    have hx1 : x₁ t = 0 := by
      by_contra h
      exact hnot.1 (hsupp₁ ▸ by simp [supp, h])
    have hx2 : x₂ t = 0 := by
      by_contra h
      exact hnot.2 (hsupp₂ ▸ by simp [supp, h])
    exact ht.2 (by simp [hx1, hx2])
  have hunion_ge : 2 * k ≤ (T₁ ∪ T₂).card := by
    have := Finset.card_le_card hsupp_sub
    omega
  have hinc_exc := Finset.card_union_add_card_inter T₁ T₂
  have hinter0 : (T₁ ∩ T₂).card = 0 := by omega
  refine ⟨by omega, by omega, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)⟩

open Classical in
private noncomputable def decR (k m : ℕ) (y : Fin (2 * k - 1) → ℝ) : ℕ :=
  if h : (candSupports k m y).Nonempty then (Classical.choose h).card else 1

private lemma decR_pos (k m : ℕ) (y : Fin (2 * k - 1) → ℝ) : 0 < decR k m y := by
  classical
  unfold decR
  split_ifs with h
  · have hmem := Classical.choose_spec h
    unfold candSupports at hmem
    rw [Finset.mem_filter] at hmem
    exact hmem.2.1
  · omega

private lemma decR_eq_card
    (k m : ℕ) (hk : 2 ≤ k) (hm : 2 * k ≤ m)
    (y : Fin (2 * k - 1) → ℝ) {T : Finset (Fin m)} (hT : T ∈ candSupports k m y) :
    decR k m y = T.card := by
  classical
  have hne : (candSupports k m y).Nonempty := ⟨T, hT⟩
  simp only [decR, dif_pos hne]
  set T₀ := Classical.choose hne
  have hT₀ : T₀ ∈ candSupports k m y := Classical.choose_spec hne
  by_cases heq : T₀ = T
  · rw [heq]
  · obtain ⟨h1, h2, _⟩ := candSupports_disjoint k m hk hm y hT₀ hT heq
    rw [h1, h2]

open Classical in
private noncomputable def decP (k m : ℕ) (hk : 2 ≤ k) (hm : 2 * k ≤ m)
    (y : Fin (2 * k - 1) → ℝ) (t : Fin m) : Fin (decR k m y) :=
  if ht : ∃ T ∈ candSupports k m y, t ∈ T then
    let T := Classical.choose ht
    have hspec := Classical.choose_spec ht
    Fin.cast (decR_eq_card k m hk hm y hspec.1).symm (T.equivFin ⟨t, hspec.2⟩)
  else
    ⟨0, decR_pos k m y⟩

theorem OMA.solution : type_of% @OMA.S_mo_363869.main := by
  classical
  intro k m hk hm
  refine ⟨?_, ?_⟩
  · intro n hn A
    exact lower_bound_recovery k m n hk hm hn A
  · refine ⟨vandermondeSensing (2 * k - 1) m, decR k m, decP k m hk hm, ?_⟩
    intro x₀ hx₀_pos hx₀_le
    set y := Matrix.mulVec (vandermondeSensing (2 * k - 1) m) x₀
    have hmem : supp x₀ ∈ candSupports k m y := by
      rw [candSupports, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hx₀_pos, hx₀_le, x₀, rfl, rfl⟩
    have hcard : decR k m y = (supp x₀).card := decR_eq_card k m hk hm y hmem
    refine ⟨hcard, ?_⟩
    intro i
    have hunique : ∀ (t : Fin m) (ht : t ∈ supp x₀),
        decP k m hk hm y t = i ↔
          (supp x₀).equivFin ⟨t, ht⟩ = Fin.cast hcard i := by
      intro t ht
      have hex : ∃ T ∈ candSupports k m y, t ∈ T := ⟨supp x₀, hmem, ht⟩
      simp only [decP, dif_pos hex]
      have hspec := Classical.choose_spec hex
      have hTeq : Classical.choose hex = supp x₀ := by
        by_contra hne
        have hdisj := (candSupports_disjoint k m hk hm y hspec.1 hmem hne).2.2
        exact Finset.disjoint_left.mp hdisj hspec.2 ht
      have hcast_eq : ∀ (T₁ T₂ : Finset (Fin m)) (h12 : T₁ = T₂)
          (ht1 : t ∈ T₁) (ht2 : t ∈ T₂) (hc1 : decR k m y = T₁.card) (hc2 : decR k m y = T₂.card),
          Fin.cast hc1.symm (T₁.equivFin ⟨t, ht1⟩) = Fin.cast hc2.symm (T₂.equivFin ⟨t, ht2⟩) := by
        rintro T₁ _ rfl ht1 ht2 hc1 hc2
        rfl
      rw [hcast_eq (Classical.choose hex) (supp x₀) hTeq hspec.2 ht (decR_eq_card k m hk hm y hspec.1) hcard]
      constructor
      · intro h
        have h' := congrArg (Fin.cast hcard) h
        simpa using h'
      · intro h
        have h' := congrArg (Fin.cast hcard.symm) h
        simpa using h'
    let t₀ : supp x₀ := (supp x₀).equivFin.symm (Fin.cast hcard i)
    have hfilt : (supp x₀).filter (fun t => decP k m hk hm y t = i) = {t₀.1} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, hp⟩
        have heq := (hunique t ht).mp hp
        have heq2 : (⟨t, ht⟩ : supp x₀) = t₀ := by
          apply (supp x₀).equivFin.injective
          simpa [t₀] using heq
        exact congrArg Subtype.val heq2
      · rintro rfl
        refine ⟨t₀.2, (hunique t₀.1 t₀.2).mpr ?_⟩
        simp [t₀]
    rw [hfilt, Finset.card_singleton]

end
