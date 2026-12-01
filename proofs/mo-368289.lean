import OMAStatements.S_mo_368289
import Mathlib
open OMA.S_mo_368289 Finset Filter Topology
private lemma scale {n : ℕ} (t : ℝ) (f g : Fin n → ℝ) : ip (t • f) (t • g) = t^2 * ip f g := by
  simp only [ip, Pi.smul_apply, smul_eq_mul, mul_div_assoc', Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring
private lemma quad {n : ℕ} (t : ℝ) (f g h k : Fin n → ℝ) :
    ip (f+t • g) (h+t • k) + ip (f+(-t) • g) (h+(-t) • k) = 2*ip f h + 2*t^2*ip g k := by
  simp only [ip, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_div_assoc', ← add_div, ← Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring
private lemma oneSide {n : ℕ} (hn : 0<n) {K α : ℝ} (hK : 1 ≤ K) (ha : 0 ≤ α)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (s : ℝ)
    (H : ∀ f, ip f f = 1 → (∀ i, |f i| ≤ K) → s * ip f (A f) ≤ α) :
    ∃ Y : Finset (Fin n), (Y.card : ℝ) * K^2 ≤ n ∧ ∀ h : Fin n → ℝ, (∀ i ∈ Y, h i = 0) → s * ip h (A h) ≤ 2*α*ip h h := by
  classical
  let F := fun f : Fin n → ℝ => s * ip f (A f) - 2*α*ip f f
  let B : Set (Fin n → ℝ) := Set.Icc (fun _ => -K) (fun _ => K)
  have h0 : (0 : Fin n → ℝ) ∈ B := ⟨fun _ => by simp; linarith, fun _ => by simp; linarith⟩
  have cont : Continuous F := by
    have cA := A.continuous_of_finiteDimensional
    dsimp [F, ip]
    fun_prop
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩ cont.continuousOn
  change ∀ ⦃z⦄, z ∈ B → F z ≤ F x at hm
  have nonneg : 0 ≤ F x := by simpa [F,ip] using hm h0
  have normx : ip x x ≤ 1 ∨ F x = 0 := by
    by_cases hx1 : ip x x ≤ 1
    · exact Or.inl hx1
    right
    let t := Real.sqrt (ip x x)
    have ht : t^2 = ip x x := Real.sq_sqrt (by linarith)
    have ht0 : 1 ≤ t := by have := Real.sqrt_nonneg (ip x x); dsimp [t] at *; nlinarith
    have ht' : t ≠ 0 := by linarith
    have hnrm : ip (t⁻¹ • x) (t⁻¹ • x) = 1 := by rw [scale, ← ht]; field_simp
    have bnd (i) : |(t⁻¹ • x) i| ≤ K := by
      simp only [Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos (show 0<t by linarith)]
      rw [inv_mul_eq_div, div_le_iff₀ (by linarith : 0<t)]
      exact le_trans (abs_le.mpr ⟨hx.1 i,hx.2 i⟩) (by nlinarith)
    have hh := H _ hnrm bnd
    rw [map_smul,scale] at hh
    field_simp [ht'] at hh
    dsimp [F] at *
    nlinarith [mul_nonneg ha (show 0 ≤ ip x x by linarith)]
  let z := if ip x x ≤ 1 then x else 0
  have hz : z ∈ B := by dsimp [z]; split <;> assumption
  have hzn : ip z z ≤ 1 := by dsimp [z]; split <;> simp_all [ip]
  have maxz {w} (hw : w ∈ B) : F w ≤ F z := by
    dsimp [z]; split
    · exact hm hw
    · have he := normx.resolve_left (by assumption); simpa [F,ip] using (hm hw).trans_eq he
  let Y := Finset.univ.filter (fun i => |z i| = K)
  refine ⟨Y, ?_, ?_⟩
  · have he : ∑ i ∈ Y, z i * z i = ∑ _i ∈ Y, K^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      have e : |z i| = K := (Finset.mem_filter.mp hi).2
      rw [← e,sq_abs,pow_two]
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Y) (f := fun i => z i*z i) (fun i _ _ => mul_self_nonneg _)
    change (∑ i, z i*z i)/(n:ℝ) ≤ 1 at hzn
    rw [div_le_iff₀ (by exact_mod_cast hn)] at hzn
    simpa [he] using hh.trans hzn
  · intro h hh
    have ev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, |z i + t*h i| ≤ K ∧ |z i + -t*h i| ≤ K := by
      apply eventually_all.mpr
      intro i
      by_cases hi : i ∈ Y
      · filter_upwards with t
        simp [hh i hi,abs_le.mpr ⟨hz.1 i,hz.2 i⟩]
      have hlt : |z i| < K := lt_of_le_of_ne (abs_le.mpr ⟨hz.1 i,hz.2 i⟩) (by simpa [Y] using hi)
      have a : ∀ᶠ t : ℝ in 𝓝 0, |z i+t*h i| < K := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hlt)
      have b : ∀ᶠ t : ℝ in 𝓝 0, |z i+ -t*h i| < K := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using hlt)
      filter_upwards [a,b] with t a b using ⟨a.le,b.le⟩
    obtain ⟨t,ht,bt⟩ := ev.exists_gt
    have p := maxz (w := z+t • h) ⟨fun i => (abs_le.mp (bt i).1).1,fun i => (abs_le.mp (bt i).1).2⟩
    have m := maxz (w := z+(-t) • h) ⟨fun i => (abs_le.mp (bt i).2).1,fun i => (abs_le.mp (bt i).2).2⟩
    dsimp only [F] at p m
    simp only [map_add,map_smul] at p m
    have e := quad t z h (A z) (A h)
    have d := quad t z h z h
    have hh' : t^2 * (s*ip h (A h)-2*α*ip h h) ≤ 0 := by linarith only [p,m,congrArg (s * ·) e,congrArg ((2*α) * ·) d]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hh' (sq_pos_of_pos ht))
theorem OMA.solution : type_of% @OMA.S_mo_368289.main := by
  classical
  refine ⟨2, by norm_num, ?_⟩
  intro n hn K α hk ha A _ _ H
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  by_cases hK : 1 ≤ K
  · obtain ⟨Y,hY,bY⟩ := oneSide hn hK ha A 1 (by intro f h b; simpa using (le_abs_self _).trans (H f h b))
    obtain ⟨Z,hZ,bZ⟩ := oneSide hn hK ha A (-1) (by intro f h b; simpa using (neg_le_abs _).trans (H f h b))
    refine ⟨Y ∪ Z, ?_, ?_⟩
    · rw [div_le_div_iff₀ hn' hk]
      have hc : ((Y ∪ Z).card : ℝ) ≤ (Y.card : ℝ) + Z.card := by exact_mod_cast Finset.card_union_le Y Z
      nlinarith [mul_le_mul_of_nonneg_right hc hk.le, mul_nonneg (show 0 ≤ (Y.card:ℝ) by positivity) (show 0 ≤ K^2-K by nlinarith), mul_nonneg (show 0 ≤ (Z.card:ℝ) by positivity) (show 0 ≤ K^2-K by nlinarith)]
    · intro f hf
      let g := cut (Y ∪ Z) f
      have p := bY g (by intro i hi; simp [g,cut,hi])
      have m := bZ g (by intro i hi; simp [g,cut,hi])
      have hg : ip g g ≤ 1 := by
        rw [← hf]; unfold ip
        apply div_le_div_of_nonneg_right _ hn'.le
        apply Finset.sum_le_sum
        intro i _
        dsimp [g,cut]; split <;> simp [mul_self_nonneg]
      apply abs_le.mpr
      change - (10*α) ≤ ip g (A g) ∧ ip g (A g) ≤ 10*α
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hg ha]
  · refine ⟨Finset.univ, ?_, ?_⟩
    · simp only [Finset.card_univ,Fintype.card_fin,div_self hn'.ne']
      rw [le_div_iff₀ hk]; linarith
    · intro f _; simp [cut,ip,ha]
