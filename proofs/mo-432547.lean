import OMAStatements.S_mo_432547
import Mathlib
open OMA.S_mo_432547 Filter Topology
open scoped Matrix.Norms.Operator
private abbrev D := M 2
private def smallSet : Set D := {A | ‖A‖ ≤ 1/2 ∨ ∃ (r : ℝ) (N : D), 0 ≤ r ∧ r < 1 ∧ ‖N‖ ≤ 1/2 ∧ N*N = 0 ∧ A = r • 1 + N}
private lemma parts {A : D} (h : A ∈ smallSet) : ∃ (r : ℝ) (N : D), ‖N‖ ≤ 1/2 ∧ A = r • 1 + N := by
  rcases h with h | ⟨r,N,_,_,h,_,e⟩
  · exact ⟨0,A,h,by simp⟩
  · exact ⟨r,N,h,e⟩
private lemma bracket {A B : D} (a : A ∈ smallSet) (b : B ∈ smallSet) : A*B-B*A ∈ smallSet := by
  obtain ⟨r,N,hn,rfl⟩ := parts a
  obtain ⟨s,T,ht,rfl⟩ := parts b
  have he : (r • (1:D) + N) * (s • 1 + T) - (s • 1 + T) * (r • 1 + N) = N*T-T*N := by
    simp only [add_mul,mul_add, Matrix.mul_smul, Matrix.smul_mul, one_mul,mul_one,smul_smul,mul_comm r s]
    abel
  left
  rw [he]
  calc
    ‖N*T-T*N‖ ≤ ‖N*T‖ + ‖T*N‖ := norm_sub_le ..
    _ ≤ ‖N‖*‖T‖ + ‖T‖*‖N‖ := add_le_add (norm_mul_le ..) (norm_mul_le ..)
    _ ≤ 1/2 := by
      calc
        ‖N‖*‖T‖ + ‖T‖*‖N‖ ≤ (1/2)*‖T‖ + (1/2)*‖N‖ := by gcongr
        _ ≤ 1/2 := by nlinarith
private lemma actLim {f : ℕ → D} (h : Tendsto f atTop (𝓝 0)) (v : Fin 2 → ℝ) : Tendsto (fun k => (f k).mulVec v) atTop (𝓝 0) := by
  have hc : Continuous (fun A : D => A.mulVec v) := by fun_prop
  simpa only [Function.comp_def,Matrix.zero_mulVec] using (hc.tendsto 0).comp h
private lemma powStable {r : ℝ} {N : D} (hr : 0 ≤ r) (hr' : r < 1) (hz : N*N=0) : Stable (r • (1:D) + N) := by
  have hp (k : ℕ) : (r • (1:D) + N)^(k+1) = r^(k+1) • 1 + (((k+1:ℕ):ℝ)*r^k) • N := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ _ (k+1), ih]
      simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, hz, smul_zero, add_zero, smul_smul, Nat.cast_succ, pow_succ]
      module
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr'
  have hk := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := r) (by rwa [Real.norm_eq_abs,abs_of_nonneg hr])).tendsto_atTop_zero
  simp only [pow_one] at hk
  intro v
  apply actLim
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp_rw [hp]
  have h1 := ((tendsto_add_atTop_iff_nat 1).mpr hl).smul_const (1:D)
  have h2 := (hk.add hl).smul_const N
  simpa only [Nat.cast_succ,add_mul,one_mul,zero_add,zero_smul,add_zero] using h1.add h2
private lemma stableAll {A : D} (h : A ∈ smallSet) : Stable A := by
  rcases h with h | ⟨r,N,hr,hr',hn,hz,rfl⟩
  · intro v
    apply actLim
    exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one (lt_of_le_of_lt h (by norm_num))
  · exact powStable hr hr' hz
private def J : D := !![1,1; -1,-1]
private lemma jsq : J*J=0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [J,Matrix.mul_apply,Fin.sum_univ_two]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_432547.main) := by
  intro h
  obtain ⟨P,hP⟩ := h 2 (by decide) smallSet (fun _ a => stableAll a) (fun _ a _ b => bracket a b)
  let Q : D := (↑P⁻¹ : D) * J * (P : D)
  let t : ℝ := 1 / (2*(1+‖Q‖))
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : t ≤ 1/2 := by dsimp [t]; rw [div_le_iff₀ (by positivity)]; linarith [norm_nonneg Q]
  let r := 1-t/2
  have hs : r • (1:D) + t • Q ∈ smallSet := by
    right
    refine ⟨r,t • Q,by dsimp [r]; linarith,by dsimp [r]; linarith,?_,?_,rfl⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      dsimp [t]; rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
    · simp [Q,mul_assoc,← mul_assoc J J,jsq]
  have hc := hP _ hs 0 0 le_rfl
  have eqn : (P:D) * (r • 1 + t • Q) * (↑P⁻¹ : D) = r • 1 + t • J := by
    simp only [Q, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_assoc,
      Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  rw [eqn] at hc
  simp [J,abs_lt] at hc
  dsimp [r] at hc
  linarith
