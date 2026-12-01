import OMAStatements.S_mo_114290
import Mathlib
open OMA.S_mo_114290 Filter
private lemma paired (A : Set ℤ) (h : ∀ i : ℕ, hit A i + hit A (-1-(i:ℤ)) = 1) : Tendsto (freq A) atTop (nhds (1/2:ℝ)) := by
  have ht : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have hz : Tendsto (fun n : ℕ => (1:ℝ)/(2*(n:ℝ)+1)) atTop (nhds 0) := tendsto_const_nhds.div_atTop ht
  have hl := (tendsto_const_nhds (x := (1/2:ℝ)) (f := (atTop : Filter ℕ))).sub hz
  have hu := (tendsto_const_nhds (x := (1/2:ℝ)) (f := (atTop : Filter ℕ))).add hz
  simp only [sub_zero, add_zero] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu <;> apply Eventually.of_forall <;> intro n <;> simp [freq,h] <;> have hd : 0 < 2*(n:ℝ)+1 := by positivity
  all_goals unfold hit; split <;> field_simp <;> linarith

theorem OMA.solution : type_of% @OMA.S_mo_114290.main := by
  intro r hr
  let A : Set ℤ := {n | n / r % 2 = 0}
  let B : Set ℤ := {n | 0 ≤ n}
  have ha : Tendsto (freq A) atTop (nhds (1/2:ℝ)) := by
    apply paired
    intro i
    have hq : (-1-(i:ℤ))/r = -1-(i:ℤ)/r := by
      have hm := Int.emod_nonneg (i:ℤ) (ne_of_gt hr)
      have hb := Int.emod_lt_of_pos (i:ℤ) hr
      have he := Int.emod_add_mul_ediv (i:ℤ) r
      have H := (Int.ediv_emod_unique (a := -1-(i:ℤ)) (b := r)
        (r := r - 1 - (i:ℤ) % r) (q := -1-(i:ℤ)/r) hr).mpr
      apply H ⟨?_, ?_, ?_⟩ |>.1
      · linarith only [he]
      · omega
      · omega
    simp only [hit, A, Set.mem_ofPred_eq, hq]
    split <;> split <;> norm_num <;> omega
  have hb : Tendsto (freq B) atTop (nhds (1/2:ℝ)) := by
    apply paired
    intro i
    simp [hit, B] <;> omega
  have ea : starts A r = ∅ := by
    ext n
    constructor
    · intro h
      rcases h with ⟨h0, h1, _⟩
      have q1 : (n+r)/r = n/r+1 := by
        rw [Int.add_ediv_of_dvd_right (dvd_refl r)]
        simp [ne_of_gt hr]
      dsimp [A] at h0 h1
      omega
    · simp
  have eb : starts B r = B := by
    ext n
    constructor
    · intro h
      exact h.1
    · intro hn
      refine ⟨hn, ?_, ?_⟩
      · dsimp [B] at hn ⊢
        omega
      · dsimp [B] at hn ⊢
        omega
  refine ⟨A, B, ha, hb, ?_, ?_⟩
  · rw [ea]
    have hz : freq (∅ : Set ℤ) = fun _ => (0:ℝ) := by
      funext N
      simp [freq, hit]
    rw [hz]
    exact tendsto_const_nhds
  · rw [eb]
    exact hb
