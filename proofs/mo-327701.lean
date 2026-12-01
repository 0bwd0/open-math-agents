import OMAStatements.S_mo_327701
import Mathlib
open OMA.S_mo_327701 Filter MeasureTheory Set Topology
open scoped NNReal
private noncomputable def wrap (f : ℝ≥0 → ℝ) (h : Continuous f) : OMA.S_mo_327701.Path ℝ :=
  ⟨f, fun t => h.continuousAt.continuousWithinAt, fun t _ => ⟨f t, h.continuousAt.continuousWithinAt⟩⟩
private noncomputable def p (n : ℕ) : OMA.S_mo_327701.Path ℝ := wrap (fun t => max 0 (1 - |((n:ℝ)+1)*(t:ℝ)-1|)) (by fun_prop)
private noncomputable def z : OMA.S_mo_327701.Path ℝ := wrap (fun _ => 0) continuous_const
private lemma van (t : ℝ≥0) : ∀ᶠ n in atTop, (p n).1 t = 0 := by
  by_cases ht : t = 0
  · subst t; simp [p, wrap]
  have hp : 0 < (t:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr ht)
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / (t:ℝ))
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hh := (div_lt_iff₀ hp).mp hN
  change max 0 (1 - |((n:ℝ)+1)*(t:ℝ)-1|) = 0
  rw [abs_of_nonneg (by nlinarith [mul_le_mul_of_nonneg_right h hp.le] : 0 ≤ ((n:ℝ)+1)*(t:ℝ)-1)]
  apply max_eq_left
  nlinarith [mul_le_mul_of_nonneg_right h hp.le]
private lemma cset {α β : Type} [MeasurableSpace α] (b : β) (U : Set β) : MeasurableSet {a : α | b ∈ U} := by
  by_cases h : b ∈ U <;> simp [h]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_327701.main) := by
  intro H
  let P : Measure ℝ := Measure.dirac 0
  letI : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  specialize H ℝ ℝ P (fun n _ => p n) (fun _ => z) (fun U _ => ⟨fun n => cset (p n) U, cset z U⟩) (fun _ => continuous_const) (by
    intro k t _ _ U _
    refine ⟨fun n => cset _ U, cset _ U, ?_⟩
    have he := eventually_all.mpr (fun i => van (t i))
    have heq : (fun n => P {ω : ℝ | (fun i => (p n).1 (t i)) ∈ U}) =ᶠ[atTop] (fun _ => P {ω : ℝ | (fun _ : Fin (k+1) => (0:ℝ)) ∈ U}) := by
      filter_upwards [he] with n hn
      simp only [hn]
    rw [liminf_congr heq, liminf_const]
    exact le_rfl)
  let V : Set (OMA.S_mo_327701.Path ℝ) := {x | ∃ T : ℝ≥0, 1 < T ∧ ∃ b : ℝ, b < 1 ∧ ∀ t ≤ T, x.1 t ≤ b}
  have ho : JOpen V := by
    intro y x hy hx
    obtain ⟨T,hT,b,hb,hx⟩ := hx
    obtain ⟨l,hl⟩ := hy
    let S : ℝ≥0 := (1+T)/2
    have hs : 1 < S := by dsimp [S]; exact (lt_div_iff₀ (by norm_num)).mpr (by linarith)
    have hsT : S < T := by dsimp [S]; exact (div_lt_iff₀ (by norm_num)).mpr (by linarith)
    let e := min (((T:ℝ)-(S:ℝ))/2) ((1-b)/2)
    have hST : (S:ℝ) < T := hsT
    have ep : 0 < e := lt_min (by linarith) (by linarith)
    filter_upwards [hl T e ep] with n hn
    refine ⟨S,hs,b+e,by dsimp [e]; linarith [min_le_right (((T:ℝ)-(S:ℝ))/2) ((1-b)/2)],?_⟩
    intro t ht
    have hD := (hn T le_rfl).1
    change dist ((l n T : ℝ≥0):ℝ) (T:ℝ) < e at hD
    rw [Real.dist_eq, abs_lt] at hD
    have hLT : S ≤ l n T := by change (S:ℝ) ≤ (l n T:ℝ≥0); dsimp [e] at hD; linarith [min_le_left (((T:ℝ)-(S:ℝ))/2) ((1-b)/2)]
    have hpre : (l n).symm t ≤ T := (l n).symm_apply_le.mpr (ht.trans hLT)
    have hd := (hn _ hpre).2
    rw [OrderIso.apply_symm_apply, Real.dist_eq, abs_lt] at hd
    linarith [hx _ hpre]
  have hz : z ∈ V := ⟨2,by norm_num,0,by norm_num,fun _ _ => le_rfl⟩
  have hp (n : ℕ) : p n ∉ V := by
    rintro ⟨T,hT,b,hb,h⟩
    let t : ℝ≥0 := 1 / ((n:ℝ≥0)+1)
    have ht : t ≤ 1 := by dsimp [t]; apply (div_le_iff₀ (by positivity)).mpr; simp
    have hval := h t (ht.trans hT.le)
    change max 0 (1 - |((n:ℝ)+1)*(1/((n:ℝ)+1))-1|) ≤ b at hval
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    rw [mul_one_div_cancel hn] at hval
    norm_num at hval
    linarith
  have hf := H V ho
  simp [Set.preimage, hz, hp, liminf_const] at hf
