import OMAStatements.S_mo_32164
import Mathlib

namespace W237

open Matrix

abbrev I (m n : ℕ) := Fin m ⊕ Fin n

noncomputable def sg (m n : ℕ) : I m n → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

lemma sg_sq (m n : ℕ) (k : I m n) : sg m n k * sg m n k = 1 := by
  cases k <;> simp [sg]

lemma J_eq (m n : ℕ) : OMA.S_mo_32164.J m n = diagonal (sg m n) := rfl

lemma orth_apply (m n : ℕ) (B : Matrix (I m n) (I m n) ℝ) (i j : I m n) :
    (B.transpose * OMA.S_mo_32164.J m n * B) i j = ∑ r, B r i * sg m n r * B r j := by
  rw [J_eq, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]

lemma diag_orth (m n : ℕ) (d : I m n → ℝ) (hd : ∀ k, d k * d k = 1) :
    OMA.S_mo_32164.IsOrth m n (diagonal d) := by
  unfold OMA.S_mo_32164.IsOrth
  rw [J_eq, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext k
  have := hd k
  calc d k * sg m n k * d k = (d k * d k) * sg m n k := by ring
    _ = sg m n k := by rw [this, one_mul]

/-- reflection matrix -/
noncomputable def R (m n : ℕ) (v : I m n → ℝ) (c : ℝ) : Matrix (I m n) (I m n) ℝ :=
  fun i j => (if i = j then 1 else 0) - c * v i * (sg m n j * v j)

lemma R_orth (m n : ℕ) (v : I m n → ℝ) (c : ℝ)
    (hc : c * c * (∑ r, v r * sg m n r * v r) = 2 * c) :
    OMA.S_mo_32164.IsOrth m n (R m n v c) := by
  unfold OMA.S_mo_32164.IsOrth
  ext i j
  rw [orth_apply, J_eq]
  set q := ∑ r, v r * sg m n r * v r with hq
  have key : ∀ r, R m n v c r i * sg m n r * R m n v c r j =
      ((if r = i then 1 else 0) * ((if r = j then 1 else 0) * sg m n r))
      - c * (sg m n j * v j) * ((if r = i then 1 else 0) * (sg m n r * v r))
      - c * (sg m n i * v i) * ((if r = j then 1 else 0) * (sg m n r * v r))
      + c * c * (sg m n i * v i) * (sg m n j * v j) * (v r * sg m n r * v r) := by
    intro r
    simp only [R]
    rcases eq_or_ne r i with rfl | h1 <;> rcases eq_or_ne r j with rfl | h2 <;>
      simp [*, Ne.symm] <;> ring
  rw [Finset.sum_congr rfl (fun r _ => key r)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← hq]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [Matrix.diagonal_apply]
  have e2 : c * c * (sg m n i * v i) * (sg m n j * v j) * q
      = (c * c * q) * (sg m n i * v i) * (sg m n j * v j) := by ring
  rw [e2, hc]
  by_cases hij : i = j
  · subst hij; simp; ring
  · have : ¬ j = i := fun h => hij h.symm
    simp [hij]; ring

theorem center (m n : ℕ) (h : 1 ≤ m + n) :
    {A : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ |
        OMA.S_mo_32164.IsOrth m n A ∧ ∀ B, OMA.S_mo_32164.IsOrth m n B → A * B = B * A} = {1, -1} ∧
      (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) ≠ -1 := by
  have hne : Nonempty (I m n) := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · have : 0 < n := by omega
      exact ⟨Sum.inr ⟨0, this⟩⟩
    · exact ⟨Sum.inl ⟨0, hm⟩⟩
  obtain ⟨i0⟩ := hne
  refine ⟨?_, ?_⟩
  · ext A
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hA, hC⟩
      -- off diagonal zero
      have off : ∀ k l, k ≠ l → A k l = 0 := by
        intro k l hkl
        let d : I m n → ℝ := fun i => if i = k then -1 else 1
        have hd : ∀ i, d i * d i = 1 := by intro i; simp only [d]; split_ifs <;> norm_num
        have := congrFun (congrFun (hC _ (diag_orth m n d hd)) k) l
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
        have hl : d l = 1 := by simp [d, Ne.symm hkl]
        have hk : d k = -1 := by simp [d]
        rw [hl, hk] at this
        linarith
      have hAd : A = diagonal (fun k => A k k) := by
        ext k l
        by_cases hkl : k = l
        · subst hkl; simp
        · rw [off k l hkl, Matrix.diagonal_apply_ne _ hkl]
      -- square one
      have sq : ∀ k, A k k * A k k = 1 := by
        intro k
        have := congrFun (congrFun hA k) k
        rw [orth_apply, Finset.sum_eq_single k] at this
        · rw [J_eq, Matrix.diagonal_apply_eq] at this
          have h2 := sg_sq m n k
          have : (A k k * A k k - 1) * sg m n k = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · linarith
          · rw [h] at h2; norm_num at h2
        · intro r _ hr; rw [off r k hr]; ring
        · simp
      -- all equal
      have eq : ∀ k, A k k = A i0 i0 := by
        intro k
        by_cases hk : k = i0
        · rw [hk]
        let v : I m n → ℝ := fun r => (if r = k then 1 else 0) + (if r = i0 then 2 else 0)
        have hq : ∑ r, v r * sg m n r * v r = sg m n k + 4 * sg m n i0 := by
          have : ∀ r, v r * sg m n r * v r =
              (if r = k then sg m n k else 0) + (if r = i0 then 4 * sg m n i0 else 0) := by
            intro r
            simp only [v]
            by_cases h1 : r = k <;> by_cases h2 : r = i0
            · exact absurd (h1.symm.trans h2) hk
            · subst h1; simp [h2]
            · subst h2; simp [h1]; ring
            · simp [h1, h2]
          rw [Finset.sum_congr rfl (fun r _ => this r), Finset.sum_add_distrib]
          simp
        have hqne : sg m n k + 4 * sg m n i0 ≠ 0 := by
          cases k <;> cases i0 <;> simp [sg] <;> norm_num
        set q := sg m n k + 4 * sg m n i0
        have hc : (2 / q) * (2 / q) * (∑ r, v r * sg m n r * v r) = 2 * (2 / q) := by
          rw [hq]; field_simp
        have := congrFun (congrFun (hC _ (R_orth m n v (2 / q) hc)) k) i0
        rw [hAd] at this
        rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at this
        have hR : R m n v (2 / q) k i0 ≠ 0 := by
          simp only [R, v, hk, if_false, if_true]
          have hs : sg m n i0 ≠ 0 := by cases i0 <;> simp [sg]
          simp [hs, hqne, Ne.symm hk]
        have h3 : (A k k - A i0 i0) * R m n v (2 / q) k i0 = 0 := by linarith
        rcases mul_eq_zero.mp h3 with h | h
        · linarith
        · exact absurd h hR
      rcases mul_self_eq_one_iff.mp (sq i0) with h1 | h1
      · left
        rw [hAd]; ext k l
        rw [Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with hkl
        · rw [eq k, h1]
        · rfl
      · right
        rw [hAd]; ext k l
        rw [Matrix.neg_apply, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs with hkl
        · rw [eq k, h1]
        · simp
    · rintro (rfl | rfl)
      · refine ⟨?_, fun B _ => by simp⟩
        unfold OMA.S_mo_32164.IsOrth; simp
      · refine ⟨?_, fun B _ => by simp⟩
        unfold OMA.S_mo_32164.IsOrth; simp
  · intro h1
    have := congrFun (congrFun h1 i0) i0
    simp at this
    norm_num at this

end W237

theorem OMA.solution : type_of% @OMA.S_mo_32164.main := W237.center
