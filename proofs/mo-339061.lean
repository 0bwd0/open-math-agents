import OMAStatements.S_mo_339061
import Mathlib

open OMA.S_mo_339061

namespace OMA.P_mo_339061

open MvPolynomial

private lemma renDeriv_X (k : ℕ) :
    renDeriv (X k : MvPolynomial ℕ ℕ) = X (k + 1) :=
  mkDerivation_X ℕ (fun m => X (m + 1)) k

private lemma renDeriv_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    renDeriv (∏ i ∈ s, (X (f i) : MvPolynomial ℕ ℕ)) =
      ∑ i ∈ s, X (f i + 1) * ∏ j ∈ s.erase i, X (f j) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [Derivation.map_one_eq_zero]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, renDeriv_X]
    simp only [smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_insert ha, Finset.erase_insert ha, add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ a := fun h => ha (h ▸ hi)
      have ha_not : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert ha_not]
      ring

private lemma renOp_monomial_prod {n : ℕ} (c : ℕ) (d : Fin n → ℕ) :
    renOp (X c * ∏ i : Fin n, (X (d i) : MvPolynomial ℕ ℕ)) =
      X 0 * (X (c + 1) * ∏ i : Fin n, X (d i)) +
      ∑ i : Fin n, X 0 * (X c * (X (d i + 1) * ∏ j ∈ Finset.univ.erase i, X (d j))) := by
  unfold renOp
  rw [Derivation.leibniz, renDeriv_X, renDeriv_prod]
  simp only [smul_eq_mul, mul_add, Finset.mul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma fin_eq_or_succAbove {n : ℕ} (k x : Fin (n + 1)) :
    x = k ∨ ∃ j : Fin n, k.succAbove j = x := by
  rcases eq_or_ne x k with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Fin.exists_succAbove_eq h)

private def insertMaxFun {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Fin (n + 1) → Fin (n + 1) :=
  k.insertNth (Fin.last n) (fun j => (σ j).castSucc)

private lemma insertMaxFun_injective {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Function.Injective (insertMaxFun k σ) := by
  intro a b hab
  rcases fin_eq_or_succAbove k a with ha | ⟨ja, rfl⟩
  · rw [ha] at hab ⊢
    rcases fin_eq_or_succAbove k b with hb | ⟨jb, rfl⟩
    · exact hb.symm
    · simp only [insertMaxFun, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
      exact absurd hab.symm (Fin.castSucc_lt_last _).ne
  · rcases fin_eq_or_succAbove k b with hb | ⟨jb, rfl⟩
    · rw [hb] at hab
      simp only [insertMaxFun, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
      exact absurd hab (Fin.castSucc_lt_last _).ne
    · simp only [insertMaxFun, Fin.insertNth_apply_succAbove] at hab
      have h1 : σ ja = σ jb := Fin.castSucc_injective _ hab
      rw [σ.injective h1]

private noncomputable def insertMax {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (insertMaxFun k σ)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨insertMaxFun_injective k σ, rfl⟩)

private lemma insertMax_apply_same {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    insertMax k σ k = Fin.last n := by
  simp [insertMax, insertMaxFun]

private lemma insertMax_apply_succAbove {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (j : Fin n) : insertMax k σ (k.succAbove j) = (σ j).castSucc := by
  simp [insertMax, insertMaxFun]

private noncomputable def insertMaxEquiv (n : ℕ) :
    Fin (n + 1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n + 1)) where
  toFun p := insertMax p.1 p.2
  invFun τ :=
    let k := τ.symm (Fin.last n)
    have hne : ∀ j : Fin n, τ (k.succAbove j) ≠ Fin.last n := by
      intro j hj
      have hkj : k.succAbove j = k := τ.injective (hj.trans (τ.apply_symm_apply _).symm)
      exact k.succAbove_ne j hkj
    let f : Fin n → Fin n := fun j => ⟨(τ (k.succAbove j)).1,
      lt_of_le_of_ne (Fin.is_le _) (fun h => hne j (Fin.ext h))⟩
    have hf : Function.Injective f := by
      intro a b hab
      have hval : (f a).1 = (f b).1 := congrArg Fin.val hab
      exact Fin.succAbove_right_injective (τ.injective (Fin.ext hval))
    (k, Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf, rfl⟩))
  left_inv p := by
    rcases p with ⟨k, σ⟩
    ext1
    · simp only
      exact (insertMax k σ).symm_apply_eq.mpr (insertMax_apply_same k σ).symm
    · ext j
      have hk : (insertMax k σ).symm (Fin.last n) = k :=
        (insertMax k σ).symm_apply_eq.mpr (insertMax_apply_same k σ).symm
      simp [hk, insertMax_apply_succAbove]
  right_inv τ := by
    ext x
    set k := τ.symm (Fin.last n)
    rcases fin_eq_or_succAbove k x with hx | ⟨j, rfl⟩
    · subst hx
      simp [insertMax_apply_same, k]
    · change (insertMax k _ (k.succAbove j)).1 = (τ (k.succAbove j)).1
      rw [insertMax_apply_succAbove]
      simp [k]

private lemma ltrMinCount_insertMax_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ltrMinCount (insertMax 0 σ) = ltrMinCount σ + 1 := by
  unfold ltrMinCount
  have hmem0 : (0 : Fin (n + 1)) ∈ Finset.univ.filter
      (fun j : Fin (n + 1) => ∀ m : Fin (n + 1), m < j → insertMax 0 σ j < insertMax 0 σ m) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro m hm
    exact absurd hm (Fin.not_lt_zero m)
  rw [← Finset.card_erase_add_one hmem0]
  congr 1
  symm
  refine Finset.card_bij (fun j _ => j.succ) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Fin.succ_ne_zero, not_false_eq_true]
    intro m hm
    rcases fin_eq_or_succAbove 0 m with rfl | ⟨j', rfl⟩
    · rw [← Fin.succAbove_zero, insertMax_apply_succAbove, insertMax_apply_same]
      exact Fin.castSucc_lt_last _
    · simp only [Fin.succAbove_zero] at hm ⊢
      rw [← Fin.succAbove_zero, insertMax_apply_succAbove, insertMax_apply_succAbove]
      exact Fin.castSucc_lt_castSucc_iff.mpr (hj j' (Fin.succ_lt_succ_iff.mp hm))
  · intro a _ b _ hab
    exact Fin.succ_injective _ hab
  · intro m hm
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm.1
    refine ⟨j, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro j' hj'
    have hlt := hm.2 j'.succ (Fin.succ_lt_succ_iff.mpr hj')
    rw [← Fin.succAbove_zero, insertMax_apply_succAbove, insertMax_apply_succAbove] at hlt
    exact Fin.castSucc_lt_castSucc_iff.mp hlt

private lemma ltrMinCount_insertMax_succ {n : ℕ} (i₀ : Fin n) (σ : Equiv.Perm (Fin n)) :
    ltrMinCount (insertMax i₀.succ σ) = ltrMinCount σ := by
  unfold ltrMinCount
  symm
  refine Finset.card_bij (fun j _ => i₀.succ.succAbove j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    intro m hm
    rcases fin_eq_or_succAbove i₀.succ m with rfl | ⟨j', rfl⟩
    · rw [insertMax_apply_succAbove, insertMax_apply_same]
      exact Fin.castSucc_lt_last _
    · rw [insertMax_apply_succAbove, insertMax_apply_succAbove]
      exact Fin.castSucc_lt_castSucc_iff.mpr (hj j' (Fin.succAbove_lt_succAbove_iff.mp hm))
  · intro a _ b _ hab
    exact Fin.succAbove_right_injective hab
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases fin_eq_or_succAbove i₀.succ m with rfl | ⟨j, rfl⟩
    · exfalso
      have h0 : (0 : Fin (n + 1)) < i₀.succ := Fin.succ_pos i₀
      have hlt := hm 0 h0
      rw [insertMax_apply_same] at hlt
      exact (not_lt_of_ge (Fin.le_last _)) hlt
    · refine ⟨j, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro j' hj'
      have hlt := hm (i₀.succ.succAbove j') (Fin.succAbove_lt_succAbove_iff.mpr hj')
      rw [insertMax_apply_succAbove, insertMax_apply_succAbove] at hlt
      exact Fin.castSucc_lt_castSucc_iff.mp hlt

private lemma rightChildCount_insertMax_same {n : ℕ} (k : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    rightChildCount (insertMax k σ) k = 0 := by
  unfold rightChildCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro m _ ⟨_, hlt, _⟩
  rw [insertMax_apply_same] at hlt
  exact (not_lt_of_ge (Fin.le_last _)) hlt

private lemma rightChildCount_insertMax_zero_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    rightChildCount (insertMax 0 σ) i.succ = rightChildCount σ i := by
  unfold rightChildCount
  symm
  refine Finset.card_bij (fun j _ => j.succ) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    refine ⟨Fin.succ_lt_succ_iff.mpr hj.1, ?_, ?_⟩
    · rw [← Fin.succAbove_zero, insertMax_apply_succAbove, insertMax_apply_succAbove]
      exact Fin.castSucc_lt_castSucc_iff.mpr hj.2.1
    · intro m hm1 hm2
      have hm0 : m ≠ 0 := (lt_trans (Fin.succ_pos i) hm1).ne'
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hm0
      rw [← Fin.succAbove_zero, insertMax_apply_succAbove, insertMax_apply_succAbove]
      exact Fin.castSucc_lt_castSucc_iff.mpr
        (hj.2.2 j' (Fin.succ_lt_succ_iff.mp hm1) (Fin.succ_lt_succ_iff.mp hm2))
  · intro a _ b _ hab
    exact Fin.succ_injective _ hab
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hm0 : m ≠ 0 := (lt_trans (Fin.succ_pos i) hm.1).ne'
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm0
    refine ⟨j, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Fin.succ_lt_succ_iff.mp hm.1, ?_, ?_⟩
    · have hlt := hm.2.1
      rw [← Fin.succAbove_zero, insertMax_apply_succAbove, insertMax_apply_succAbove] at hlt
      exact Fin.castSucc_lt_castSucc_iff.mp hlt
    · intro j' hj1 hj2
      have hlt := hm.2.2 j'.succ (Fin.succ_lt_succ_iff.mpr hj1) (Fin.succ_lt_succ_iff.mpr hj2)
      rw [← Fin.succAbove_zero, insertMax_apply_succAbove, insertMax_apply_succAbove] at hlt
      exact Fin.castSucc_lt_castSucc_iff.mp hlt

private lemma rightChildCount_insertMax_succ_succAbove {n : ℕ} (i₀ i : Fin n)
    (σ : Equiv.Perm (Fin n)) :
    rightChildCount (insertMax i₀.succ σ) (i₀.succ.succAbove i) =
      if i = i₀ then rightChildCount σ i₀ + 1 else rightChildCount σ i := by
  unfold rightChildCount
  have hmem_k : i₀.succ ∈ Finset.univ.filter (fun j : Fin (n + 1) =>
      i₀.succ.succAbove i < j ∧
      insertMax i₀.succ σ (i₀.succ.succAbove i) < insertMax i₀.succ σ j ∧
      ∀ m : Fin (n + 1), i₀.succ.succAbove i < m → m < j →
        insertMax i₀.succ σ j < insertMax i₀.succ σ m) ↔ i = i₀ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, insertMax_apply_succAbove,
      insertMax_apply_same, Fin.castSucc_lt_last, true_and]
    constructor
    · rintro ⟨hlt, hfor⟩
      have hle : i ≤ i₀ := by
        by_contra hgt
        push Not at hgt
        have hge : i₀.succ ≤ i.succ := Fin.succ_le_succ_iff.mpr hgt.le
        have heq : i₀.succ.succAbove i = i.succ := Fin.succAbove_of_le_castSucc _ _ (by
          simpa [Fin.castSucc_le_castSucc_iff] using hgt)
        rw [heq] at hlt
        exact not_lt_of_ge hge hlt
      rcases eq_or_lt_of_le hle with rfl | hlt_i
      · rfl
      · exfalso
        have h1 : i₀.succ.succAbove i < i₀.succ.succAbove i₀ :=
          Fin.succAbove_lt_succAbove_iff.mpr hlt_i
        have h2 : i₀.succ.succAbove i₀ < i₀.succ := by
          rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
          exact Fin.castSucc_lt_succ
        have hbad := hfor (i₀.succ.succAbove i₀) h1 h2
        rw [insertMax_apply_succAbove] at hbad
        exact (not_lt_of_ge (Fin.le_last _)) hbad
    · intro hi
      rw [hi]
      have hlt : i₀.succ.succAbove i₀ < i₀.succ := by
        rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
        exact Fin.castSucc_lt_succ
      refine ⟨hlt, fun m hm1 hm2 => ?_⟩
      rw [Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ] at hm1
      exfalso
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hm1 hm2
      omega
  split_ifs with heq
  · have hk_in : i₀.succ ∈ _ := hmem_k.mpr heq
    rw [heq] at hk_in ⊢
    rw [← Finset.card_erase_add_one hk_in]
    congr 1
    symm
    refine Finset.card_bij (fun j _ => i₀.succ.succAbove j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        Fin.succAbove_ne, not_false_eq_true]
      refine ⟨Fin.succAbove_lt_succAbove_iff.mpr hj.1, ?_, ?_⟩
      · rw [insertMax_apply_succAbove, insertMax_apply_succAbove]
        exact Fin.castSucc_lt_castSucc_iff.mpr hj.2.1
      · intro m hm1 hm2
        rcases fin_eq_or_succAbove i₀.succ m with rfl | ⟨j', rfl⟩
        · rw [insertMax_apply_succAbove, insertMax_apply_same]
          exact Fin.castSucc_lt_last _
        · rw [insertMax_apply_succAbove, insertMax_apply_succAbove]
          exact Fin.castSucc_lt_castSucc_iff.mpr
            (hj.2.2 j' (Fin.succAbove_lt_succAbove_iff.mp hm1)
              (Fin.succAbove_lt_succAbove_iff.mp hm2))
    · intro a _ b _ hab
      exact Fin.succAbove_right_injective hab
    · intro m hm
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hm
      rcases fin_eq_or_succAbove i₀.succ m with rfl | ⟨j, rfl⟩
      · exact absurd rfl hm.1
      · refine ⟨j, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Fin.succAbove_lt_succAbove_iff.mp hm.2.1, ?_, ?_⟩
        · have hlt := hm.2.2.1
          rw [insertMax_apply_succAbove, insertMax_apply_succAbove] at hlt
          exact Fin.castSucc_lt_castSucc_iff.mp hlt
        · intro j' hj1 hj2
          have hlt := hm.2.2.2 (i₀.succ.succAbove j')
            (Fin.succAbove_lt_succAbove_iff.mpr hj1) (Fin.succAbove_lt_succAbove_iff.mpr hj2)
          rw [insertMax_apply_succAbove, insertMax_apply_succAbove] at hlt
          exact Fin.castSucc_lt_castSucc_iff.mp hlt
  · symm
    refine Finset.card_bij (fun j _ => i₀.succ.succAbove j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      refine ⟨Fin.succAbove_lt_succAbove_iff.mpr hj.1, ?_, ?_⟩
      · rw [insertMax_apply_succAbove, insertMax_apply_succAbove]
        exact Fin.castSucc_lt_castSucc_iff.mpr hj.2.1
      · intro m hm1 hm2
        rcases fin_eq_or_succAbove i₀.succ m with rfl | ⟨j', rfl⟩
        · rw [insertMax_apply_succAbove, insertMax_apply_same]
          exact Fin.castSucc_lt_last _
        · rw [insertMax_apply_succAbove, insertMax_apply_succAbove]
          exact Fin.castSucc_lt_castSucc_iff.mpr
            (hj.2.2 j' (Fin.succAbove_lt_succAbove_iff.mp hm1)
              (Fin.succAbove_lt_succAbove_iff.mp hm2))
    · intro a _ b _ hab
      exact Fin.succAbove_right_injective hab
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      rcases fin_eq_or_succAbove i₀.succ m with rfl | ⟨j, rfl⟩
      · exact absurd (hmem_k.mp (by simpa using hm)) heq
      · refine ⟨j, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨Fin.succAbove_lt_succAbove_iff.mp hm.1, ?_, ?_⟩
        · have hlt := hm.2.1
          rw [insertMax_apply_succAbove, insertMax_apply_succAbove] at hlt
          exact Fin.castSucc_lt_castSucc_iff.mp hlt
        · intro j' hj1 hj2
          have hlt := hm.2.2 (i₀.succ.succAbove j')
            (Fin.succAbove_lt_succAbove_iff.mpr hj1) (Fin.succAbove_lt_succAbove_iff.mpr hj2)
          rw [insertMax_apply_succAbove, insertMax_apply_succAbove] at hlt
          exact Fin.castSucc_lt_castSucc_iff.mp hlt

private lemma perm_weight_insertMax_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (X (ltrMinCount (insertMax 0 σ)) *
      ∏ i : Fin (n + 1), (X (rightChildCount (insertMax 0 σ) i) : MvPolynomial ℕ ℕ)) =
      X 0 * (X (ltrMinCount σ + 1) * ∏ i : Fin n, X (rightChildCount σ i)) := by
  rw [ltrMinCount_insertMax_zero, Fin.prod_univ_succ, rightChildCount_insertMax_same]
  have hprod : (∏ i : Fin n, (X (rightChildCount (insertMax 0 σ) i.succ) : MvPolynomial ℕ ℕ)) =
      ∏ i : Fin n, X (rightChildCount σ i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [rightChildCount_insertMax_zero_succ]
  rw [hprod]
  ring

private lemma perm_weight_insertMax_succ {n : ℕ} (i₀ : Fin n) (σ : Equiv.Perm (Fin n)) :
    (X (ltrMinCount (insertMax i₀.succ σ)) *
      ∏ i : Fin (n + 1), (X (rightChildCount (insertMax i₀.succ σ) i) : MvPolynomial ℕ ℕ)) =
      X 0 * (X (ltrMinCount σ) *
        (X (rightChildCount σ i₀ + 1) * ∏ j ∈ Finset.univ.erase i₀, X (rightChildCount σ j))) := by
  rw [ltrMinCount_insertMax_succ]
  have hprod : (∏ i : Fin (n + 1), (X (rightChildCount (insertMax i₀.succ σ) i) : MvPolynomial ℕ ℕ)) =
      X 0 * (X (rightChildCount σ i₀ + 1) * ∏ j ∈ Finset.univ.erase i₀, X (rightChildCount σ j)) := by
    rw [Fin.prod_univ_succAbove (fun i : Fin (n + 1) =>
      (X (rightChildCount (insertMax i₀.succ σ) i) : MvPolynomial ℕ ℕ)) i₀.succ,
      rightChildCount_insertMax_same]
    congr 1
    have hsub : (∏ i : Fin n, (X (rightChildCount (insertMax i₀.succ σ) (i₀.succ.succAbove i)) :
        MvPolynomial ℕ ℕ)) =
        ∏ i : Fin n, (if i = i₀ then X (rightChildCount σ i₀ + 1) else X (rightChildCount σ i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [rightChildCount_insertMax_succ_succAbove]
      split_ifs <;> rfl
    rw [hsub, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [if_neg (Finset.mem_erase.mp hj).1]
  rw [hprod]
  ring

end OMA.P_mo_339061

theorem OMA.solution : type_of% @OMA.S_mo_339061.main := by
  intro n
  induction n with
  | zero =>
    simp [renPoly, ltrMinCount]
  | succ n ih =>
    change renOp^[n + 1] (MvPolynomial.X 0) = _
    rw [Function.iterate_succ_apply', ← show renPoly n = renOp^[n] (MvPolynomial.X 0) from rfl, ih]
    simp only [renOp, map_sum, Finset.mul_sum]
    have hstep : ∀ σ : Equiv.Perm (Fin n),
        renOp (MvPolynomial.X (ltrMinCount σ) *
          ∏ i : Fin n, MvPolynomial.X (rightChildCount σ i)) =
        (MvPolynomial.X (ltrMinCount (OMA.P_mo_339061.insertMax 0 σ)) *
          ∏ i : Fin (n + 1), MvPolynomial.X (rightChildCount (OMA.P_mo_339061.insertMax 0 σ) i)) +
        ∑ i₀ : Fin n,
          (MvPolynomial.X (ltrMinCount (OMA.P_mo_339061.insertMax i₀.succ σ)) *
            ∏ i : Fin (n + 1),
              MvPolynomial.X (rightChildCount (OMA.P_mo_339061.insertMax i₀.succ σ) i)) := by
      intro σ
      rw [OMA.P_mo_339061.renOp_monomial_prod, OMA.P_mo_339061.perm_weight_insertMax_zero]
      congr 1
      refine Finset.sum_congr rfl fun i₀ _ => ?_
      exact (OMA.P_mo_339061.perm_weight_insertMax_succ i₀ σ).symm
    have hsum : (∑ σ : Equiv.Perm (Fin n),
        renOp (MvPolynomial.X (ltrMinCount σ) *
          ∏ i : Fin n, MvPolynomial.X (rightChildCount σ i))) =
        ∑ p : Fin (n + 1) × Equiv.Perm (Fin n),
          MvPolynomial.X (ltrMinCount (OMA.P_mo_339061.insertMax p.1 p.2)) *
            ∏ i : Fin (n + 1),
              MvPolynomial.X (rightChildCount (OMA.P_mo_339061.insertMax p.1 p.2) i) := by
      simp_rw [hstep, Finset.sum_add_distrib]
      rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
      congr 1
      exact Finset.sum_comm
    change (∑ σ : Equiv.Perm (Fin n),
        renOp (MvPolynomial.X (ltrMinCount σ) *
          ∏ i : Fin n, MvPolynomial.X (rightChildCount σ i))) = _
    rw [hsum]
    exact Fintype.sum_equiv (OMA.P_mo_339061.insertMaxEquiv n) _ _ (fun _ => rfl)
