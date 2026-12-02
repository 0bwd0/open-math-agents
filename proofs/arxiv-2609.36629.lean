import OMAStatements.S_arxiv_2609_36629
import Mathlib

open scoped MatrixGroups

namespace OMA.S_arxiv_2609_36629

open Matrix

lemma card_dvd_index_of_inj {G K : Type*} [Group G] [Group K] [Fintype K]
    (H : Subgroup G) [H.FiniteIndex] (htf : ∀ h ∈ H, IsOfFinOrder h → h = 1)
    (φ : K →* G) (hφ : Function.Injective φ) :
    Fintype.card K ∣ H.index := by
  classical
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  have : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let _instAct : MulAction K (G ⧸ H) := MulAction.compHom (G ⧸ H) φ
  have hfree : ∀ (k : K) (x : G ⧸ H), k • x = x → k = 1 := by
    intro k x hkx
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    change QuotientGroup.mk (φ k * g) = QuotientGroup.mk g at hkx
    rw [QuotientGroup.eq] at hkx
    have hmem : g⁻¹ * φ k * g ∈ H := by
      have h1 : (φ k * g)⁻¹ * g ∈ H := hkx
      have h2 : ((φ k * g)⁻¹ * g)⁻¹ ∈ H := H.inv_mem h1
      simpa [mul_assoc] using h2
    have hfinK : IsOfFinOrder k := isOfFinOrder_of_finite k
    have hfinG : IsOfFinOrder (g⁻¹ * φ k * g) := by
      rw [isOfFinOrder_iff_pow_eq_one] at hfinK ⊢
      obtain ⟨n, hn, hpow⟩ := hfinK
      refine ⟨n, hn, ?_⟩
      have hconj : ∀ m : ℕ, (g⁻¹ * φ k * g) ^ m = g⁻¹ * φ (k ^ m) * g := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ih, pow_succ, map_mul]
          group
      rw [hconj n, hpow, map_one]
      group
    have h1 := htf _ hmem hfinG
    have h2 : φ k = 1 := by
      calc φ k = g * (g⁻¹ * φ k * g) * g⁻¹ := by group
        _ = g * 1 * g⁻¹ := by rw [h1]
        _ = 1 := by group
    exact hφ (by rw [h2, map_one])
  have hcard : Fintype.card (G ⧸ H) =
      ∑ q : Quotient (MulAction.orbitRel K (G ⧸ H)),
        Fintype.card {x : G ⧸ H // Quotient.mk (MulAction.orbitRel K (G ⧸ H)) x = q} := by
    rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk (MulAction.orbitRel K (G ⧸ H)))),
      Fintype.card_sigma]
  have hfiber : ∀ q : Quotient (MulAction.orbitRel K (G ⧸ H)),
      Fintype.card {x : G ⧸ H // Quotient.mk (MulAction.orbitRel K (G ⧸ H)) x = q} =
        Fintype.card K := by
    intro q
    obtain ⟨x₀, rfl⟩ := Quotient.exists_rep q
    let e : K ≃ {x : G ⧸ H // Quotient.mk (MulAction.orbitRel K (G ⧸ H)) x =
        Quotient.mk (MulAction.orbitRel K (G ⧸ H)) x₀} :=
      Equiv.ofBijective (fun k => ⟨k • x₀, Quotient.sound ⟨k, rfl⟩⟩) ⟨by
        intro k1 k2 h
        have h1 : k1 • x₀ = k2 • x₀ := congrArg Subtype.val h
        have h2 : (k2⁻¹ * k1) • x₀ = x₀ := by
          rw [mul_smul, h1, inv_smul_smul]
        have h3 := hfree (k2⁻¹ * k1) x₀ h2
        calc k1 = k2 * (k2⁻¹ * k1) := by group
          _ = k2 * 1 := by rw [h3]
          _ = k2 := mul_one k2,
        by
        rintro ⟨x, hx⟩
        obtain ⟨k, hk⟩ := Quotient.exact hx
        exact ⟨k, Subtype.ext hk⟩⟩
    exact (Fintype.card_congr e).symm
  rw [Subgroup.index, Nat.card_eq_fintype_card, hcard]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact dvd_mul_left _ _

private def gi : GaussianInt := ⟨0, 1⟩
private def matA : SL(2, GaussianInt) := ⟨!![gi, 0; 0, -gi], by decide⟩
private def matB : SL(2, GaussianInt) := ⟨!![0, -1; 1, 0], by decide⟩
private def matC : SL(2, GaussianInt) := ⟨!![0, -1; 1, 1], by decide⟩
private def matT : SL(2, GaussianInt) := ⟨!![1, 1; 0, 1], by decide⟩
private def matNegI : SL(2, GaussianInt) := ⟨!![-1, 0; 0, -1], by decide⟩

private lemma negI_mem_center : matNegI ∈ Subgroup.center SL(2, GaussianInt) := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  change (g.1 * matNegI.1) i j = (matNegI.1 * g.1) i j
  fin_cases i <;> fin_cases j <;>
    simp [matNegI, Matrix.mul_apply, Fin.sum_univ_two]

private lemma not_center_of_ne_comm (M : SL(2, GaussianInt)) (h : matT * M ≠ M * matT) :
    M ∉ Subgroup.center SL(2, GaussianInt) := by
  intro hmem
  rw [Subgroup.mem_center_iff] at hmem
  exact h (hmem matT)

private lemma mk_eq_one_iff (M : SL(2, GaussianInt)) :
    (QuotientGroup.mk M : PSL(2, GaussianInt)) = 1 ↔
      M ∈ Subgroup.center SL(2, GaussianInt) :=
  QuotientGroup.eq_one_iff M

lemma solution_aux : ∀ H : Subgroup PSL(2, GaussianInt), H.FiniteIndex →
    (∀ h ∈ H, IsOfFinOrder h → h = 1) → 12 ∣ H.index := by
  intro H hfi htf
  have : H.FiniteIndex := hfi
  let a : PSL(2, GaussianInt) := QuotientGroup.mk matA
  let b : PSL(2, GaussianInt) := QuotientGroup.mk matB
  let c : PSL(2, GaussianInt) := QuotientGroup.mk matC
  have ha2 : a * a = 1 := by
    change QuotientGroup.mk (matA * matA) = 1
    rw [mk_eq_one_iff]
    have : matA * matA = matNegI := by apply Subtype.ext; decide
    rw [this]; exact negI_mem_center
  have hb2 : b * b = 1 := by
    change QuotientGroup.mk (matB * matB) = 1
    rw [mk_eq_one_iff]
    have : matB * matB = matNegI := by apply Subtype.ext; decide
    rw [this]; exact negI_mem_center
  have hab : b * a = a * b := by
    change QuotientGroup.mk (matB * matA) = QuotientGroup.mk (matA * matB)
    rw [QuotientGroup.eq]
    have : (matB * matA)⁻¹ * (matA * matB) = matNegI := by
      have hmul : (matB * matA) * matNegI = matA * matB := by apply Subtype.ext; decide
      calc (matB * matA)⁻¹ * (matA * matB) = (matB * matA)⁻¹ * ((matB * matA) * matNegI) := by rw [hmul]
        _ = matNegI := by group
    rw [this]; exact negI_mem_center
  have ha_ne : a ≠ 1 := by
    rw [ne_eq, mk_eq_one_iff]
    exact not_center_of_ne_comm matA (by decide)
  have hb_ne : b ≠ 1 := by
    rw [ne_eq, mk_eq_one_iff]
    exact not_center_of_ne_comm matB (by decide)
  have hab_ne : a * b ≠ 1 := by
    change QuotientGroup.mk (matA * matB) ≠ 1
    rw [ne_eq, mk_eq_one_iff]
    exact not_center_of_ne_comm (matA * matB) (by decide)
  have hc3 : c * c * c = 1 := by
    change QuotientGroup.mk (matC * matC * matC) = 1
    rw [mk_eq_one_iff]
    have : matC * matC * matC = matNegI := by apply Subtype.ext; decide
    rw [this]; exact negI_mem_center
  have hc_ne : c ≠ 1 := by
    rw [ne_eq, mk_eq_one_iff]
    exact not_center_of_ne_comm matC (by decide)
  have z2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have z3_cases : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have h11_2 : (1 : ZMod 2) + 1 = 0 := by decide
  have h11_3 : (1 : ZMod 3) + 1 = 2 := by decide
  have h12_3 : (1 : ZMod 3) + 2 = 0 := by decide
  have h21_3 : (2 : ZMod 3) + 1 = 0 := by decide
  have h22_3 : (2 : ZMod 3) + 2 = 1 := by decide
  let f4 : ZMod 2 × ZMod 2 → PSL(2, GaussianInt) := fun x =>
    (if x.1 = 0 then 1 else a) * (if x.2 = 0 then 1 else b)
  have hf4_mul : ∀ x y : ZMod 2 × ZMod 2, f4 (x + y) = f4 x * f4 y := by
    have h_bab : b * (a * b) = a := by
      calc b * (a * b) = (b * a) * b := by group
        _ = (a * b) * b := by rw [hab]
        _ = a * (b * b) := by group
        _ = a := by rw [hb2, mul_one]
    have h_aba : a * b * a = b := by
      calc a * b * a = a * (b * a) := by group
        _ = a * (a * b) := by rw [hab]
        _ = (a * a) * b := by group
        _ = b := by rw [ha2, one_mul]
    have h_abb : a * b * b = a := by
      calc a * b * b = a * (b * b) := by group
        _ = a := by rw [hb2, mul_one]
    have h_aab : a * (a * b) = b := by
      calc a * (a * b) = (a * a) * b := by group
        _ = b := by rw [ha2, one_mul]
    have h_abab : a * b * (a * b) = 1 := by
      calc a * b * (a * b) = a * (b * a) * b := by group
        _ = a * (a * b) * b := by rw [hab]
        _ = (a * a) * (b * b) := by group
        _ = 1 := by rw [ha2, hb2, mul_one]
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩
    rcases z2_cases x1 with rfl | rfl <;> rcases z2_cases x2 with rfl | rfl <;>
      rcases z2_cases y1 with rfl | rfl <;> rcases z2_cases y2 with rfl | rfl <;>
      simp [f4, h11_2, ha2, hb2, hab, h_bab, h_aba, h_abb, h_aab, h_abab]
  have hf4_inj : Function.Injective f4 := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩ hxy
    rcases z2_cases x1 with rfl | rfl <;> rcases z2_cases x2 with rfl | rfl <;>
      rcases z2_cases y1 with rfl | rfl <;> rcases z2_cases y2 with rfl | rfl
    all_goals try rfl
    all_goals simp [f4] at hxy
    all_goals
      first
      | exact absurd hxy.symm hb_ne
      | exact absurd hxy hb_ne
      | exact absurd hxy.symm ha_ne
      | exact absurd hxy ha_ne
      | exact absurd hxy.symm hab_ne
      | exact absurd hxy hab_ne
      | (exfalso; apply hab_ne; rw [hxy, hb2])
      | (exfalso; apply hab_ne; rw [← hxy, hb2])
  let φ4 : Multiplicative (ZMod 2 × ZMod 2) →* PSL(2, GaussianInt) :=
    { toFun := fun p => f4 (Multiplicative.toAdd p)
      map_one' := by simp [f4]
      map_mul' := fun p q => hf4_mul (Multiplicative.toAdd p) (Multiplicative.toAdd q) }
  have hφ4_inj : Function.Injective φ4 := fun p q hpq =>
    Multiplicative.toAdd.injective (hf4_inj hpq)
  have hdvd4 : 4 ∣ H.index := by
    have h := card_dvd_index_of_inj H htf φ4 hφ4_inj
    simpa using h
  have h20_3 : (2 : ZMod 3) ≠ 0 := by decide
  have h21_3_ne : (2 : ZMod 3) ≠ 1 := by decide
  let f3 : ZMod 3 → PSL(2, GaussianInt) := fun x =>
    if x = 0 then 1 else if x = 1 then c else c * c
  have hf3_mul : ∀ x y : ZMod 3, f3 (x + y) = f3 x * f3 y := by
    have h_cc2 : c * (c * c) = 1 := by rw [← mul_assoc, hc3]
    have h_c2c2 : (c * c) * (c * c) = c := by
      calc (c * c) * (c * c) = (c * c * c) * c := by group
        _ = c := by rw [hc3, one_mul]
    intro x y
    rcases z3_cases x with rfl | rfl | rfl <;> rcases z3_cases y with rfl | rfl | rfl <;>
      simp [f3, h11_3, h12_3, h21_3, h22_3, h20_3, h21_3_ne, hc3, h_cc2, h_c2c2]
  have hf3_inj : Function.Injective f3 := by
    intro x y hxy
    rcases z3_cases x with rfl | rfl | rfl <;> rcases z3_cases y with rfl | rfl | rfl
    all_goals try rfl
    all_goals simp [f3, h20_3, h21_3_ne] at hxy
    all_goals
      first
      | exact absurd hxy hc_ne
      | exact absurd hxy.symm hc_ne
      | exact absurd (by calc c = c * 1 := (mul_one c).symm
          _ = c * (c * c) := by rw [hxy]
          _ = 1 := by rw [← mul_assoc, hc3]) hc_ne
  let φ3 : Multiplicative (ZMod 3) →* PSL(2, GaussianInt) :=
    { toFun := fun p => f3 (Multiplicative.toAdd p)
      map_one' := by simp [f3]
      map_mul' := fun p q => hf3_mul (Multiplicative.toAdd p) (Multiplicative.toAdd q) }
  have hφ3_inj : Function.Injective φ3 := fun p q hpq =>
    Multiplicative.toAdd.injective (hf3_inj hpq)
  have hdvd3 : 3 ∣ H.index := by
    have h := card_dvd_index_of_inj H htf φ3 hφ3_inj
    simpa using h
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 4 3) hdvd4 hdvd3

end OMA.S_arxiv_2609_36629

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_36629.main := OMA.S_arxiv_2609_36629.solution_aux
