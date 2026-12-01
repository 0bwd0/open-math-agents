import OMAStatements.S_mo_210206
import Mathlib

open OMA.S_mo_210206

private lemma rank_add_finrank_ker {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = n := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols, Module.finrank_fin_fun] at h
  exact h

private lemma linearIndependent_row_of_rank_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.rank = m) : LinearIndependent ℝ A.row := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  have h := Matrix.rank_eq_finrank_span_row A
  rw [hA] at h
  exact h

private lemma col_snoc_transpose {n k : ℕ} (Z : Matrix (Fin n) (Fin k) ℝ) (v : Fin n → ℝ) :
    (Matrix.of (Fin.snoc Z.transpose v)).transpose.col = Fin.snoc Z.col v := by
  funext c r
  refine Fin.lastCases ?_ ?_ c
  · simp [Matrix.col]
  · intro j
    simp [Matrix.col]

private lemma row_snoc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : Fin n → ℝ) :
    (Matrix.of (Fin.snoc A r)).row = Fin.snoc A.row r := by
  funext i j
  refine Fin.lastCases ?_ ?_ i
  · simp [Matrix.row]
  · intro t
    simp [Matrix.row]

private lemma dotProduct_eq_linearMap {n : ℕ} (φ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (v : Fin n → ℝ) :
    dotProduct (fun t => φ (Pi.single t 1)) v = φ v := by
  have hv : v = ∑ t : Fin n, v t • Pi.single t (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp [dotProduct, map_smul, mul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_210206.main := by
  constructor
  · intro m k A Z i hA hZ
    set Ad : Matrix (Fin m) (Fin (m + k + 1)) ℝ := A.submatrix i.succAbove id
    have hker_le : LinearMap.ker A.mulVecLin ≤ LinearMap.ker Ad.mulVecLin := by
      intro v hv
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
      ext j
      have hj : A.mulVec v (i.succAbove j) = 0 := congrFun hv (i.succAbove j)
      simpa [Ad, Matrix.mulVec, dotProduct] using hj
    have hli_rows : LinearIndependent ℝ A.row := linearIndependent_row_of_rank_eq A hA
    have hAd_rows : Ad.row = A.row ∘ i.succAbove := by
      funext j t
      rfl
    have hli_Ad_rows : LinearIndependent ℝ Ad.row := by
      rw [hAd_rows]
      exact hli_rows.comp i.succAbove i.succAbove_right_injective
    have hAd_rank : Ad.rank = m := by
      rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hli_Ad_rows, Fintype.card_fin]
    have hfinA : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = k := by
      have h := rank_add_finrank_ker A
      omega
    have hfinAd : Module.finrank ℝ (LinearMap.ker Ad.mulVecLin) = k + 1 := by
      have h := rank_add_finrank_ker Ad
      omega
    have hker_lt : LinearMap.ker A.mulVecLin < LinearMap.ker Ad.mulVecLin :=
      Submodule.lt_of_le_of_finrank_lt_finrank hker_le (by omega)
    have hex : ∃ v, v ∈ LinearMap.ker Ad.mulVecLin ∧ v ∉ LinearMap.ker A.mulVecLin := by
      by_contra h
      push Not at h
      exact hker_lt.ne (le_antisymm hker_le h)
    obtain ⟨v, hvAd, hvA⟩ := hex
    refine ⟨v, ?_, ?_⟩
    · rw [col_snoc_transpose]
      exact hZ.1.finSnoc (by rwa [hZ.2])
    · set Z' : Matrix (Fin (m + k + 1)) (Fin (k + 1)) ℝ :=
        (Matrix.of (Fin.snoc Z.transpose v)).transpose
      have hcol : Z'.col = Fin.snoc Z.col v := col_snoc_transpose Z v
      have hli' : LinearIndependent ℝ Z'.col := by
        rw [hcol]
        exact hZ.1.finSnoc (by rwa [hZ.2])
      have hspan_le : Submodule.span ℝ (Set.range Z'.col) ≤ LinearMap.ker Ad.mulVecLin := by
        rw [Submodule.span_le]
        rintro _ ⟨c, rfl⟩
        rw [hcol]
        refine Fin.lastCases ?_ ?_ c
        · simpa [Fin.snoc_last] using hvAd
        · intro j
          rw [Fin.snoc_castSucc]
          exact hker_le (hZ.2 ▸ Submodule.subset_span ⟨j, rfl⟩)
      have hfin_span : Module.finrank ℝ (Submodule.span ℝ (Set.range Z'.col)) = k + 1 := by
        rw [finrank_span_eq_card hli', Fintype.card_fin]
      exact Submodule.eq_of_le_of_finrank_eq hspan_le (by omega)
  · intro m k A hA ⟨Z, hZ, hadd⟩
    let b := Module.Basis.span hZ.1
    let ψ : Submodule.span ℝ (Set.range Z.col) →ₗ[ℝ] ℝ := b.constr ℝ (fun _ => (1 : ℝ))
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend ψ
    have hφZ : ∀ c : Fin (k + 2), φ (Z.col c) = 1 := by
      intro c
      have h1 : φ (Z.col c) = ψ ⟨Z.col c, Submodule.subset_span ⟨c, rfl⟩⟩ :=
        LinearMap.congr_fun hφ ⟨Z.col c, Submodule.subset_span ⟨c, rfl⟩⟩
      have h2 : ⟨Z.col c, Submodule.subset_span ⟨c, rfl⟩⟩ = b c :=
        (Module.Basis.span_apply hZ.1 c).symm
      rw [h1, h2]
      simp [ψ]
    let r : Fin (m + k + 2) → ℝ := fun t => φ (Pi.single t 1)
    have hdot : ∀ v : Fin (m + k + 2) → ℝ, dotProduct r v = φ v :=
      dotProduct_eq_linearMap φ
    have hli_rows : LinearIndependent ℝ A.row := linearIndependent_row_of_rank_eq A hA
    have hr_notMem : r ∉ Submodule.span ℝ (Set.range A.row) := by
      intro hr
      have hzero : dotProduct r (Z.col 0) = 0 := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
        · rintro _ ⟨i, rfl⟩
          have hz : Z.col 0 ∈ LinearMap.ker A.mulVecLin :=
            hZ.2 ▸ Submodule.subset_span ⟨0, rfl⟩
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz
          have hi : A.mulVec (Z.col 0) i = 0 := congrFun hz i
          simpa [Matrix.mulVec, Matrix.row] using hi
        · simp [dotProduct]
        · intro x y _ _ hx hy
          rw [add_dotProduct, hx, hy, add_zero]
        · intro a x _ hx
          rw [smul_dotProduct, hx, smul_zero]
      rw [hdot, hφZ 0] at hzero
      norm_num at hzero
    set Aa : Matrix (Fin (m + 1)) (Fin (m + k + 2)) ℝ := Matrix.of (Fin.snoc A r)
    have hli_Aa : LinearIndependent ℝ Aa.row := by
      rw [row_snoc]
      exact hli_rows.finSnoc hr_notMem
    have hAa_rank : Aa.rank = m + 1 := by
      rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hli_Aa, Fintype.card_fin]
    obtain ⟨j, hZj⟩ := hadd r hAa_rank
    have hcol0 : (Z.submatrix id j.succAbove).col 0 ∈ LinearMap.ker Aa.mulVecLin :=
      hZj.2 ▸ Submodule.subset_span ⟨0, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hcol0
    have hlast : Aa.mulVec ((Z.submatrix id j.succAbove).col 0) (Fin.last m) = 0 :=
      congrFun hcol0 (Fin.last m)
    have hcol_eq : (Z.submatrix id j.succAbove).col 0 = Z.col (j.succAbove 0) := by
      funext t
      rfl
    rw [hcol_eq] at hlast
    have hval : Aa.mulVec (Z.col (j.succAbove 0)) (Fin.last m) = dotProduct r (Z.col (j.succAbove 0)) := by
      have hrow : Aa.row (Fin.last m) = r := by
        rw [row_snoc, Fin.snoc_last]
      simpa [Matrix.mulVec, Matrix.row] using congrArg (fun u => dotProduct u (Z.col (j.succAbove 0))) hrow
    rw [hval, hdot, hφZ (j.succAbove 0)] at hlast
    norm_num at hlast
