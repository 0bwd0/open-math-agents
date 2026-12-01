import OMAStatements.S_mo_282050

namespace OMA.P_mo_282050

open scoped BigOperators Matrix
open OMA.S_mo_282050

private noncomputable def detPoly (i j k : Labels) : CoordinatePolynomial :=
  let X := fun (l : Labels) (c : Coord) => MvPolynomial.X (R := ℂ) (l, c)
  X i 0 * X j 1 * X k 2 - X i 0 * X j 2 * X k 1 - X i 1 * X j 0 * X k 2 +
    X i 1 * X j 2 * X k 0 + X i 2 * X j 0 * X k 1 - X i 2 * X j 1 * X k 0

private def row3 {α : Type*} (u₀ u₁ u₂ : α) (i : Coord) : α :=
  if i = 0 then u₀ else if i = 1 then u₁ else u₂

private lemma row3_zero {α : Type*} (u₀ u₁ u₂ : α) : row3 u₀ u₁ u₂ 0 = u₀ := rfl
private lemma row3_one {α : Type*} (u₀ u₁ u₂ : α) : row3 u₀ u₁ u₂ 1 = u₁ := rfl
private lemma row3_two {α : Type*} (u₀ u₁ u₂ : α) : row3 u₀ u₁ u₂ 2 = u₂ := rfl

private def evalMat (p : Lifts) (i j k : Labels) : Matrix Coord Coord ℂ :=
  Matrix.of (row3 (p i) (p j) (p k))

private lemma eval_detPoly (p : Lifts) (i j k : Labels) :
    MvPolynomial.eval (fun ij => p ij.1 ij.2) (detPoly i j k) = (evalMat p i j k).det := by
  dsimp [detPoly, evalMat]
  rw [Matrix.det_fin_three]
  simp only [map_sub, map_add, map_mul, MvPolynomial.eval_X, Matrix.of_apply,
    row3_zero, row3_one, row3_two]

private lemma det_moment (t : Labels → ℂ) (i j k : Labels) :
    let p : Lifts := fun l => row3 1 (t l) (t l ^ 2)
    (evalMat p i j k).det = (t j - t i) * (t k - t i) * (t k - t j) := by
  intro p
  dsimp [evalMat, p]
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, row3_zero, row3_one, row3_two]
  ring

private lemma det_smul_rows (c₀ c₁ c₂ : ℂ) (u₀ u₁ u₂ : Coord → ℂ) :
    (Matrix.of (row3 (c₀ • u₀) (c₁ • u₁) (c₂ • u₂))).det =
      c₀ * c₁ * c₂ * (Matrix.of (row3 u₀ u₁ u₂)).det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, row3_zero, row3_one, row3_two, Pi.smul_apply, smul_eq_mul]
  ring

private lemma det_linMap_rows (g : CoordinateEquiv) (u₀ u₁ u₂ : Coord → ℂ) :
    let M := LinearMap.toMatrix (Pi.basisFun ℂ Coord) (Pi.basisFun ℂ Coord) g.toLinearMap
    (Matrix.of (row3 (g u₀) (g u₁) (g u₂))).det = (Matrix.of (row3 u₀ u₁ u₂)).det * M.det := by
  intro M
  have hM : ∀ u : Coord → ℂ, M.mulVec u = g u := fun u =>
    LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℂ Coord) (Pi.basisFun ℂ Coord) g.toLinearMap u
  have heq : Matrix.of (row3 (g u₀) (g u₁) (g u₂)) = Matrix.of (row3 u₀ u₁ u₂) * Mᵀ := by
    ext r c
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, Matrix.transpose_apply]
    fin_cases r
    · dsimp [row3]; rw [← hM u₀]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
    · dsimp [row3]; rw [← hM u₁]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
    · dsimp [row3]; rw [← hM u₂]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  rw [heq, Matrix.det_mul, Matrix.det_transpose]

private lemma perm_five_witness (σ : Equiv.Perm Labels) (hσ : σ ≠ 1) :
    ∃ a b c d e : Labels,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
      σ b ≠ a ∧ σ b ≠ b ∧ σ b ≠ c ∧ σ b ≠ d ∧ σ b ≠ e := by
  have hex_b : ∃ b : Labels, σ b ≠ b := by
    by_contra h
    push Not at h
    exact hσ (Equiv.ext h)
  obtain ⟨b, hb⟩ := hex_b
  let R := (Finset.univ : Finset Labels) \ {b, σ b}
  have hR_card : 5 ≤ R.card := by
    have hcard : ({b, σ b} : Finset Labels).card ≤ 2 := Finset.card_le_two
    have hs : ({b, σ b} : Finset Labels) ⊆ Finset.univ := Finset.subset_univ _
    have hsd : R.card + ({b, σ b} : Finset Labels).card = 7 := by
      dsimp [R]
      rw [Finset.card_sdiff_add_card_eq_card hs, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  have hR1 : (R.erase a).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨c, hc⟩ := hR1
  have hR2 : ((R.erase a).erase c).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem ha]
    omega
  obtain ⟨d, hd⟩ := hR2
  have hR3 : (((R.erase a).erase c).erase d).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hd, Finset.card_erase_of_mem hc, Finset.card_erase_of_mem ha]
    omega
  obtain ⟨e, he⟩ := hR3
  have hc_mem : c ∈ R := (Finset.mem_erase.mp hc).2
  have hd_er : d ∈ R.erase a := (Finset.mem_erase.mp hd).2
  have hd_mem : d ∈ R := (Finset.mem_erase.mp hd_er).2
  have he_er2 : e ∈ (R.erase a).erase c := (Finset.mem_erase.mp he).2
  have he_er1 : e ∈ R.erase a := (Finset.mem_erase.mp he_er2).2
  have he_mem : e ∈ R := (Finset.mem_erase.mp he_er1).2
  have hca : c ≠ a := (Finset.mem_erase.mp hc).1
  have hdc : d ≠ c := (Finset.mem_erase.mp hd).1
  have hda : d ≠ a := (Finset.mem_erase.mp hd_er).1
  have hed : e ≠ d := (Finset.mem_erase.mp he).1
  have hec : e ≠ c := (Finset.mem_erase.mp he_er2).1
  have hea : e ≠ a := (Finset.mem_erase.mp he_er1).1
  have hb_notin : ∀ x ∈ R, x ≠ b ∧ x ≠ σ b := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx
    tauto
  obtain ⟨hab, hasb⟩ := hb_notin a ha
  obtain ⟨hcb, hcsb⟩ := hb_notin c hc_mem
  obtain ⟨hdb, hdsb⟩ := hb_notin d hd_mem
  obtain ⟨heb, hesb⟩ := hb_notin e he_mem
  exact ⟨a, b, c, d, e, hab, hca.symm, hda.symm, hea.symm, hcb.symm, hdb.symm, heb.symm,
    hdc.symm, hec.symm, hed.symm, hasb.symm, hb, hcsb.symm, hdsb.symm, hesb.symm⟩

private noncomputable def obsFive (σ : Equiv.Perm Labels) :
    Labels × Labels × Labels × Labels × Labels :=
  if hσ : σ = 1 then (0, 1, 2, 3, 4)
  else
    let h := perm_five_witness σ hσ
    let a := Classical.choose h
    let b := Classical.choose (Classical.choose_spec h)
    let c := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    let d := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
    let e := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))))
    (a, b, c, d, e)

private lemma obsFive_spec (σ : Equiv.Perm Labels) (hσ : σ ≠ 1) :
    let t := obsFive σ
    let a := t.1; let b := t.2.1; let c := t.2.2.1; let d := t.2.2.2.1; let e := t.2.2.2.2
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e ∧
    σ b ≠ a ∧ σ b ≠ b ∧ σ b ≠ c ∧ σ b ≠ d ∧ σ b ≠ e := by
  dsimp [obsFive]
  rw [dif_neg hσ]
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (perm_five_witness σ hσ)))))

private noncomputable def obsPoly (σ : Equiv.Perm Labels) : CoordinatePolynomial :=
  if σ = 1 then 1
  else
    let a := (obsFive σ).1; let b := (obsFive σ).2.1; let c := (obsFive σ).2.2.1
    let d := (obsFive σ).2.2.2.1; let e := (obsFive σ).2.2.2.2
    detPoly a b d * detPoly a c e * detPoly (σ a) (σ b) (σ e) * detPoly (σ a) (σ c) (σ d) -
    detPoly a b e * detPoly a c d * detPoly (σ a) (σ b) (σ d) * detPoly (σ a) (σ c) (σ e)

private noncomputable def detProd : CoordinatePolynomial :=
  ∏ i : Labels, ∏ j : Labels, ∏ k : Labels,
    if i ≠ j ∧ i ≠ k ∧ j ≠ k then detPoly i j k else 1

private noncomputable def mainPoly : CoordinatePolynomial :=
  detProd * ∏ σ : Equiv.Perm Labels, obsPoly σ

private lemma detProd_ne_zero : detProd ≠ 0 := by
  let t : Labels → ℂ := fun l => (l : ℂ)
  let p : Lifts := fun l => row3 1 (t l) (t l ^ 2)
  have hev : MvPolynomial.eval (fun ij => p ij.1 ij.2) detProd ≠ 0 := by
    dsimp [detProd]
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    split_ifs with hijk
    · rw [eval_detPoly, det_moment]
      have hne : ∀ x y : Labels, x ≠ y → t y - t x ≠ 0 := by
        intro x y hxy heq
        apply hxy
        dsimp [t] at heq
        have hnat : (y : ℕ) = (x : ℕ) := by
          have : ((y : ℕ) : ℂ) = ((x : ℕ) : ℂ) := sub_eq_zero.mp heq
          exact_mod_cast this
        exact Fin.ext hnat.symm
      exact mul_ne_zero (mul_ne_zero (hne i j hijk.1) (hne i k hijk.2.1)) (hne j k hijk.2.2)
    · simp
  intro h0
  apply hev
  simp [h0]

private lemma obsPoly_ne_zero (σ : Equiv.Perm Labels) : obsPoly σ ≠ 0 := by
  by_cases hσ : σ = 1
  · simp [obsPoly, hσ]
  · obtain ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, hsba, hsbb, hsbc, hsbd, hsbe⟩ :=
      obsFive_spec σ hσ
    set a := (obsFive σ).1; set b := (obsFive σ).2.1; set c := (obsFive σ).2.2.1
    set d := (obsFive σ).2.2.2.1; set e := (obsFive σ).2.2.2.2
    let t : Labels → ℂ := fun l => if l = σ b then ((σ d : ℕ) : ℂ) else ((l : ℕ) : ℂ)
    let p : Lifts := fun l => row3 1 (t l) (t l ^ 2)
    have hnat_ne : ∀ x y : Labels, x ≠ y → ((x : ℕ) : ℂ) ≠ ((y : ℕ) : ℂ) := by
      intro x y hxy h
      apply hxy
      have hn : (x : ℕ) = (y : ℕ) := by exact_mod_cast h
      exact Fin.ext hn
    have hta : t a = (a : ℂ) := if_neg hsba.symm
    have htb : t b = (b : ℂ) := if_neg hsbb.symm
    have htc : t c = (c : ℂ) := if_neg hsbc.symm
    have htd : t d = (d : ℂ) := if_neg hsbd.symm
    have hte : t e = (e : ℂ) := if_neg hsbe.symm
    have htsa : t (σ a) = ((σ a : ℕ) : ℂ) := if_neg (fun h => hab (σ.injective h))
    have htsb : t (σ b) = ((σ d : ℕ) : ℂ) := if_pos rfl
    have htsc : t (σ c) = ((σ c : ℕ) : ℂ) := if_neg (fun h => hbc (σ.injective h).symm)
    have htsd : t (σ d) = ((σ d : ℕ) : ℂ) := if_neg (fun h => hbd (σ.injective h).symm)
    have htse : t (σ e) = ((σ e : ℕ) : ℂ) := if_neg (fun h => hbe (σ.injective h).symm)
    have hdet_ne : ∀ i j k : Labels, t i ≠ t j → t i ≠ t k → t j ≠ t k →
        MvPolynomial.eval (fun ij => p ij.1 ij.2) (detPoly i j k) ≠ 0 := by
      intro i j k hij hik hjk
      rw [eval_detPoly, det_moment]
      exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hij.symm) (sub_ne_zero.mpr hik.symm))
        (sub_ne_zero.mpr hjk.symm)
    have h1 : MvPolynomial.eval (fun ij => p ij.1 ij.2) (detPoly a b d) ≠ 0 := by
      refine hdet_ne _ _ _ ?_ ?_ ?_ <;> simp only [hta, htb, htd]
      · exact hnat_ne a b hab
      · exact hnat_ne a d had
      · exact hnat_ne b d hbd
    have h2 : MvPolynomial.eval (fun ij => p ij.1 ij.2) (detPoly a c e) ≠ 0 := by
      refine hdet_ne _ _ _ ?_ ?_ ?_ <;> simp only [hta, htc, hte]
      · exact hnat_ne a c hac
      · exact hnat_ne a e hae
      · exact hnat_ne c e hce
    have h3 : MvPolynomial.eval (fun ij => p ij.1 ij.2) (detPoly (σ a) (σ b) (σ e)) ≠ 0 := by
      refine hdet_ne _ _ _ ?_ ?_ ?_ <;> simp only [htsa, htsb, htse]
      · exact hnat_ne (σ a) (σ d) (fun h => had (σ.injective h))
      · exact hnat_ne (σ a) (σ e) (fun h => hae (σ.injective h))
      · exact hnat_ne (σ d) (σ e) (fun h => hde (σ.injective h))
    have h4 : MvPolynomial.eval (fun ij => p ij.1 ij.2) (detPoly (σ a) (σ c) (σ d)) ≠ 0 := by
      refine hdet_ne _ _ _ ?_ ?_ ?_ <;> simp only [htsa, htsc, htsd]
      · exact hnat_ne (σ a) (σ c) (fun h => hac (σ.injective h))
      · exact hnat_ne (σ a) (σ d) (fun h => had (σ.injective h))
      · exact hnat_ne (σ c) (σ d) (fun h => hcd (σ.injective h))
    have h0 : MvPolynomial.eval (fun ij => p ij.1 ij.2) (detPoly (σ a) (σ b) (σ d)) = 0 := by
      rw [eval_detPoly, det_moment, htsb, htsd, sub_self, mul_zero]
    have hev : MvPolynomial.eval (fun ij => p ij.1 ij.2) (obsPoly σ) ≠ 0 := by
      dsimp only [obsPoly]
      rw [if_neg hσ]
      simp only [map_sub, map_mul]
      dsimp only [a, b, c, d, e] at h0 h1 h2 h3 h4 ⊢
      rw [h0, mul_zero, zero_mul, sub_zero]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
    intro hzero
    apply hev
    simp [hzero]

private lemma mainPoly_ne_zero : mainPoly ≠ 0 := by
  dsimp [mainPoly]
  refine mul_ne_zero detProd_ne_zero ?_
  rw [Finset.prod_ne_zero_iff]
  intro σ _
  exact obsPoly_ne_zero σ

private lemma rigidity_of_eval_ne_zero (p : Lifts)
    (hp_eval : MvPolynomial.eval (fun ij => p ij.1 ij.2) mainPoly ≠ 0) :
    ∃ hp : ∀ i, p i ≠ 0, ProjectiveRigidity p hp := by
  dsimp [mainPoly] at hp_eval
  rw [map_mul, MvPolynomial.eval_prod] at hp_eval
  have hdetProd_ne : MvPolynomial.eval (fun ij => p ij.1 ij.2) detProd ≠ 0 :=
    left_ne_zero_of_mul hp_eval
  have hobs_ne : ∀ σ : Equiv.Perm Labels,
      MvPolynomial.eval (fun ij => p ij.1 ij.2) (obsPoly σ) ≠ 0 := by
    have hprod := right_ne_zero_of_mul hp_eval
    rw [Finset.prod_ne_zero_iff] at hprod
    exact fun σ => hprod σ (Finset.mem_univ σ)
  have hdet_ne : ∀ i j k : Labels, i ≠ j → i ≠ k → j ≠ k → (evalMat p i j k).det ≠ 0 := by
    intro i j k hij hik hjk
    dsimp [detProd] at hdetProd_ne
    simp only [MvPolynomial.eval_prod, Finset.prod_ne_zero_iff] at hdetProd_ne
    have hijk := hdetProd_ne i (Finset.mem_univ _) j (Finset.mem_univ _) k (Finset.mem_univ _)
    rw [if_pos ⟨hij, hik, hjk⟩, eval_detPoly] at hijk
    exact hijk
  have hp_nz : ∀ i : Labels, p i ≠ 0 := by
    intro i hi0
    let R := (Finset.univ : Finset Labels).erase i
    have hR : 6 ≤ R.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hj]; omega : 0 < (R.erase j).card)
    have hij : i ≠ j := ((Finset.mem_erase.mp hj).1).symm
    have hjk : j ≠ k := ((Finset.mem_erase.mp hk).1).symm
    have hik : i ≠ k := ((Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1).symm
    have h0 : (evalMat p i j k).det = 0 := by
      dsimp [evalMat]
      rw [Matrix.det_fin_three]
      simp [hi0, row3]
    exact hdet_ne i j k hij hik hjk h0
  refine ⟨hp_nz, ?_⟩
  intro g ⟨σ, hσ_act⟩
  have hscale : ∀ i : Labels, ∃ c : ℂ, c ≠ 0 ∧ c • p (σ i) = g (p i) := by
    intro i
    have hi := hσ_act i
    dsimp [projectiveAction] at hi
    rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff] at hi
    obtain ⟨u, hu⟩ := hi
    exact ⟨(u : ℂ), u.ne_zero, hu⟩
  choose c hc_nz hc_eq using hscale
  have hσ_id : σ = 1 := by
    by_contra hσ_ne
    obtain ⟨hab, hac, had, hae, hbc, hbd, hbe, hcd, hce, hde, _⟩ := obsFive_spec σ hσ_ne
    set a := (obsFive σ).1; set b := (obsFive σ).2.1; set c' := (obsFive σ).2.2.1
    set d := (obsFive σ).2.2.2.1; set e := (obsFive σ).2.2.2.2
    let M := LinearMap.toMatrix (Pi.basisFun ℂ Coord) (Pi.basisFun ℂ Coord) g.toLinearMap
    have htr : ∀ i j k : Labels,
        c i * c j * c k * (evalMat p (σ i) (σ j) (σ k)).det = (evalMat p i j k).det * M.det := by
      intro i j k
      dsimp [evalMat]
      rw [← det_smul_rows, hc_eq i, hc_eq j, hc_eq k, det_linMap_rows]
    have hobs_zero : MvPolynomial.eval (fun ij => p ij.1 ij.2) (obsPoly σ) = 0 := by
      have hscale_ne : (c a ^ 2 * c b * c c' * c d * c e) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (hc_nz a))
          (hc_nz b)) (hc_nz c')) (hc_nz d)) (hc_nz e)
      apply mul_left_cancel₀ hscale_ne
      rw [mul_zero]
      dsimp only [obsPoly]
      rw [if_neg hσ_ne]
      simp only [map_sub, map_mul, eval_detPoly]
      have h_abd := htr a b d
      have h_ace := htr a c' e
      have h_abe := htr a b e
      have h_acd := htr a c' d
      dsimp only [a, b, c', d, e] at h_abd h_ace h_abe h_acd ⊢
      have h12 :
          (c (obsFive σ).1 * c (obsFive σ).2.1 * c (obsFive σ).2.2.2.2 *
              (evalMat p (σ (obsFive σ).1) (σ (obsFive σ).2.1) (σ (obsFive σ).2.2.2.2)).det) *
            (c (obsFive σ).1 * c (obsFive σ).2.2.1 * c (obsFive σ).2.2.2.1 *
              (evalMat p (σ (obsFive σ).1) (σ (obsFive σ).2.2.1) (σ (obsFive σ).2.2.2.1)).det) =
          ((evalMat p (obsFive σ).1 (obsFive σ).2.1 (obsFive σ).2.2.2.2).det * M.det) *
            ((evalMat p (obsFive σ).1 (obsFive σ).2.2.1 (obsFive σ).2.2.2.1).det * M.det) := by
        rw [h_abe, h_acd]
      have h34 :
          (c (obsFive σ).1 * c (obsFive σ).2.1 * c (obsFive σ).2.2.2.1 *
              (evalMat p (σ (obsFive σ).1) (σ (obsFive σ).2.1) (σ (obsFive σ).2.2.2.1)).det) *
            (c (obsFive σ).1 * c (obsFive σ).2.2.1 * c (obsFive σ).2.2.2.2 *
              (evalMat p (σ (obsFive σ).1) (σ (obsFive σ).2.2.1) (σ (obsFive σ).2.2.2.2)).det) =
          ((evalMat p (obsFive σ).1 (obsFive σ).2.1 (obsFive σ).2.2.2.1).det * M.det) *
            ((evalMat p (obsFive σ).1 (obsFive σ).2.2.1 (obsFive σ).2.2.2.2).det * M.det) := by
        rw [h_abd, h_ace]
      linear_combination
        (evalMat p (obsFive σ).1 (obsFive σ).2.1 (obsFive σ).2.2.2.1).det *
          (evalMat p (obsFive σ).1 (obsFive σ).2.2.1 (obsFive σ).2.2.2.2).det * h12 -
        (evalMat p (obsFive σ).1 (obsFive σ).2.1 (obsFive σ).2.2.2.2).det *
          (evalMat p (obsFive σ).1 (obsFive σ).2.2.1 (obsFive σ).2.2.2.1).det * h34
    exact hobs_ne σ hobs_zero
  subst hσ_id
  simp only [Equiv.Perm.one_apply] at hc_eq
  let A : Matrix Coord Coord ℂ := evalMat p 0 1 2
  have hA_det : A.det ≠ 0 := hdet_ne 0 1 2 (by decide) (by decide) (by decide)
  have hAT_det : IsUnit Aᵀ.det := isUnit_iff_ne_zero.mpr (by rw [Matrix.det_transpose]; exact hA_det)
  have hAT_mul : Aᵀ * Aᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv Aᵀ hAT_det
  have hmul_AT : ∀ y : Coord → ℂ, Aᵀ.mulVec y = y 0 • p 0 + y 1 • p 1 + y 2 • p 2 := by
    intro y
    ext r
    simp only [Matrix.mulVec, dotProduct, A, evalMat, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_three, row3_zero, row3_one, row3_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  let v : Coord → ℂ := Aᵀ⁻¹.mulVec (p 3)
  have hp3_eq : v 0 • p 0 + v 1 • p 1 + v 2 • p 2 = p 3 := by
    rw [← hmul_AT v]
    dsimp [v]
    rw [Matrix.mulVec_mulVec, hAT_mul, Matrix.one_mulVec]
  have hv0 : v 0 ≠ 0 := by
    intro hv0_eq
    have h0 : (evalMat p 3 1 2).det = 0 := by
      have hp3' : p 3 = v 1 • p 1 + v 2 • p 2 := by
        rw [← hp3_eq, hv0_eq, zero_smul, zero_add]
      dsimp [evalMat]
      rw [hp3', Matrix.det_fin_three]
      simp only [Matrix.of_apply, row3_zero, row3_one, row3_two, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    exact hdet_ne 3 1 2 (by decide) (by decide) (by decide) h0
  have hv1 : v 1 ≠ 0 := by
    intro hv1_eq
    have h0 : (evalMat p 0 3 2).det = 0 := by
      have hp3' : p 3 = v 0 • p 0 + v 2 • p 2 := by
        rw [← hp3_eq, hv1_eq, zero_smul, add_zero]
      dsimp [evalMat]
      rw [hp3', Matrix.det_fin_three]
      simp only [Matrix.of_apply, row3_zero, row3_one, row3_two, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    exact hdet_ne 0 3 2 (by decide) (by decide) (by decide) h0
  have hv2 : v 2 ≠ 0 := by
    intro hv2_eq
    have h0 : (evalMat p 0 1 3).det = 0 := by
      have hp3' : p 3 = v 0 • p 0 + v 1 • p 1 := by
        rw [← hp3_eq, hv2_eq, zero_smul, add_zero]
      dsimp [evalMat]
      rw [hp3', Matrix.det_fin_three]
      simp only [Matrix.of_apply, row3_zero, row3_one, row3_two, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
    exact hdet_ne 0 1 3 (by decide) (by decide) (by decide) h0
  have hgp3 : g (p 3) = (v 0 * c 0) • p 0 + (v 1 * c 1) • p 1 + (v 2 * c 2) • p 2 := by
    rw [← hp3_eq, map_add, map_add, map_smul, map_smul, map_smul, ← hc_eq 0, ← hc_eq 1, ← hc_eq 2]
    simp only [smul_smul]
  have hcp3 : c 3 • p 3 = (v 0 * c 3) • p 0 + (v 1 * c 3) • p 1 + (v 2 * c 3) • p 2 := by
    rw [← hp3_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
      mul_comm (c 3) (v 0), mul_comm (c 3) (v 1), mul_comm (c 3) (v 2)]
  let f : Coord → ℂ := fun i => v i * (c ⟨i.1, by omega⟩ - c 3)
  have hf0 : f 0 = v 0 * (c 0 - c 3) := rfl
  have hf1 : f 1 = v 1 * (c 1 - c 3) := rfl
  have hf2 : f 2 = v 2 * (c 2 - c 3) := rfl
  have hdiff : Aᵀ.mulVec f = 0 := by
    rw [hmul_AT, hf0, hf1, hf2]
    have heq0 : g (p 3) - c 3 • p 3 = 0 := by rw [hc_eq 3, sub_self]
    rw [hgp3, hcp3] at heq0
    ext r
    have hr := congrFun heq0 r
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr ⊢
    linear_combination hr
  have hker : f = 0 := by
    have hmul := congrArg (Aᵀ⁻¹.mulVec) hdiff
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Aᵀ hAT_det, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hmul
    exact hmul
  have hc0 : c 0 = c 3 := sub_eq_zero.mp (mul_left_cancel₀ hv0 (by simpa [hf0] using congrFun hker 0))
  have hc1 : c 1 = c 3 := sub_eq_zero.mp (mul_left_cancel₀ hv1 (by simpa [hf1] using congrFun hker 1))
  have hc2 : c 2 = c 3 := sub_eq_zero.mp (mul_left_cancel₀ hv2 (by simpa [hf2] using congrFun hker 2))
  have hg_all : ∀ u : Coord → ℂ, g u = c 3 • u := by
    intro u
    let y : Coord → ℂ := Aᵀ⁻¹.mulVec u
    have hu : y 0 • p 0 + y 1 • p 1 + y 2 • p 2 = u := by
      rw [← hmul_AT y]
      dsimp [y]
      rw [Matrix.mulVec_mulVec, hAT_mul, Matrix.one_mulVec]
    calc
      g u = g (y 0 • p 0 + y 1 • p 1 + y 2 • p 2) := by rw [hu]
      _ = y 0 • g (p 0) + y 1 • g (p 1) + y 2 • g (p 2) := by simp [map_add, map_smul]
      _ = y 0 • (c 0 • p 0) + y 1 • (c 1 • p 1) + y 2 • (c 2 • p 2) := by
          rw [hc_eq 0, hc_eq 1, hc_eq 2]
      _ = c 3 • (y 0 • p 0 + y 1 • p 1 + y 2 • p 2) := by
          rw [hc0, hc1, hc2, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
            mul_comm (y 0) (c 3), mul_comm (y 1) (c 3), mul_comm (y 2) (c 3),
            ← smul_smul, ← smul_smul, ← smul_smul]
      _ = c 3 • u := by rw [hu]
  intro x
  induction x using Projectivization.ind with
  | h v hv =>
    dsimp [projectiveAction]
    rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 (c 3) (hc_nz 3), (hg_all v).symm⟩

theorem solve :
    ∃ P : CoordinatePolynomial,
      P ≠ 0 ∧ (∃ p : Lifts, MvPolynomial.eval (fun ij => p ij.1 ij.2) P ≠ 0) ∧
      ∀ p : Lifts, MvPolynomial.eval (fun ij => p ij.1 ij.2) P ≠ 0 →
        ∃ hp : ∀ i, p i ≠ 0, ProjectiveRigidity p hp := by
  refine ⟨mainPoly, mainPoly_ne_zero, ?_, rigidity_of_eval_ne_zero⟩
  by_contra h
  push Not at h
  apply mainPoly_ne_zero
  exact MvPolynomial.funext fun x => h (fun i j => x (i, j))

end OMA.P_mo_282050

theorem OMA.solution : type_of% @OMA.S_mo_282050.main :=
  OMA.P_mo_282050.solve
