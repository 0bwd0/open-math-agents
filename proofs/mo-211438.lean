import OMAStatements.S_mo_211438
import Mathlib
open MeasureTheory Filter OMA.S_mo_211438
private lemma constant_walk {G : Type*} [Group G] (b : G) (n : ℕ) : walk (fun _ => b) n = b ^ n := by
  induction n with
  | zero => simp [walk]
  | succ n ih => simp [walk, ih, pow_succ']
private lemma dir_test {G : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G]
    (f : G → ℝ) (b : G) (h : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => Measure.dirac b), Tendsto (fun n : ℕ => f (walk x n) / n) atTop (nhds 0)) : Tendsto (fun n : ℕ => f (b^n) / n) atTop (nhds 0) := by
  have hc : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ => Measure.dirac b), ∀ i, x i = b := by
    apply ae_all_iff.mpr
    intro i
    have hh : ∀ᵐ y ∂(Measure.infinitePi (fun _ : ℕ => Measure.dirac b)).map (fun x => x i), y = b := by
      rw [Measure.infinitePi_map_eval]
      simp
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable hh
  obtain ⟨x, hx, hx'⟩ := (hc.and h).exists
  have he : x = fun _ => b := funext hx
  simpa [he, constant_walk] using hx'
private lemma linear_bound (u : ℕ → ℝ) (hu : Tendsto (fun n : ℕ => u n / n) atTop (nhds 0)) (d : ℝ) (hd : 0 < d) : ∃ B : ℝ, ∀ n : ℕ, u n ≤ n*d + B := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.eventually_lt_const hd)
  let B := ∑ i ∈ Finset.range (N+1), |u i|
  refine ⟨B, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have h := Finset.single_le_sum (f := fun i => |u i|) (fun i _ => abs_nonneg (u i)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    have h' : u n ≤ B := (le_abs_self _).trans h
    have : 0 ≤ (n:ℝ)*d := by positivity
    linarith
  · have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h := (div_lt_iff₀ hp).mp (hN n (by omega))
    have hb : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith [mul_comm d (n:ℝ)]

theorem OMA.solution : type_of% @OMA.S_mo_211438.main := by
  classical
  intro G _ _ _ S _ hv f hf hwalk ε hε
  obtain ⟨a,R,hR⟩ := hv
  choose r hr k hk using hR
  let C : ℕ := 1 + ∑ p ∈ R ×ˢ S, (k (p.1*p.2)).natAbs
  have hC : 0 < C := by dsimp [C]; omega
  have step (u : G) (hu : u ∈ R) (s : G) (hs : s ∈ S) : (k (u*s)).natAbs ≤ C := by
    have hm : (u,s) ∈ R ×ˢ S := Finset.mem_product.mpr ⟨hu, hs⟩
    have h := Finset.single_le_sum (f := fun p : G × G => (k (p.1*p.2)).natAbs) (fun _ _ => Nat.zero_le _) hm
    dsimp [C]; exact h.trans (Nat.le_add_left _ _)
  have rep (w : List G) (hw : ∀ s ∈ w, s ∈ S) : ∃ u ∈ R, ∃ j : ℤ, w.prod = a^j * u ∧ j.natAbs ≤ (k 1).natAbs + w.length*C := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨r 1, hr 1, k 1, hk 1, by simp⟩
    | append_singleton w s ih =>
      obtain ⟨u,hu,j,hj,hb⟩ := ih (fun x hx => hw x (by simp [hx]))
      have hs := step u hu s (hw s (by simp))
      refine ⟨r (u*s), hr _, j+k (u*s), ?_, ?_⟩
      · simp only [List.prod_append,List.prod_cons,List.prod_nil,mul_one,hj,zpow_add,mul_assoc]
        rw [← hk (u*s)]
      · simp only [List.length_append,List.length_singleton,Nat.add_mul,one_mul]
        have h := Int.natAbs_add_le j (k (u*s)); omega
  have hlim (b : G) := dir_test f b (hwalk (Measure.dirac b) ⟨{b}, by simp⟩)
  let d := ε / (2*(C:ℝ))
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨B,hB⟩ := linear_bound _ (hlim a) d hd
  obtain ⟨D,hD⟩ := linear_bound _ (hlim a⁻¹) d hd
  have power (j : ℤ) : f (a^j) ≤ (j.natAbs:ℝ)*d + max B D := by
    cases j with
    | ofNat n => simpa using (hB n).trans (add_le_add_right (le_max_left B D) _)
    | negSucc n => simpa [zpow_negSucc,inv_pow] using (hD (n+1)).trans (add_le_add_right (le_max_right B D) _)
  let F := ∑ u ∈ R, |f u|
  obtain ⟨N,hN⟩ := exists_nat_ge (((k 1).natAbs*d + max B D + F)/(ε/2))
  refine ⟨N, fun w hw hn => ?_⟩
  obtain ⟨u,hu,j,hj,hb⟩ := rep w hw
  have h1 := hf (a^j) u
  have h2 := power j
  have h3 : f u ≤ F := (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (f i)) hu)
  have hb' : (j.natAbs:ℝ) ≤ (k 1).natAbs + (w.length:ℝ)*C := by exact_mod_cast hb
  have hd' : (C:ℝ)*d = ε/2 := by dsimp [d]; field_simp
  have h4 := mul_le_mul_of_nonneg_right hb' hd.le
  rw [add_mul,mul_assoc,hd'] at h4
  have hn' : (N:ℝ) ≤ w.length := by exact_mod_cast hn
  have h5 := (div_le_iff₀ (by positivity : 0 < ε/2)).mp (hN.trans hn')
  rw [hj]; linarith
