import OMAStatements.S_mo_344844
import Mathlib
open OMA.S_mo_344844 Filter Topology Set TrivSqZeroExt
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private abbrev K := ℚ_[2]
private abbrev D := TrivSqZeroExt K K
private def box (r : ℝ) : Set D := {x | ‖x.fst‖ ≤ r ∧ ‖x.snd‖ ≤ r}
private noncomputable def S : Subring D where
  carrier := box 1
  zero_mem' := by simp [box]
  one_mem' := by simp [box]
  add_mem' := by intro x y hx hy; exact ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.1 hy.1), (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx.2 hy.2)⟩
  neg_mem' := by intro x hx; simpa [box] using hx
  mul_mem' := by
    intro x y hx hy
    change ‖x.fst*y.fst‖ ≤ 1 ∧ ‖x.fst*y.snd+x.snd*y.fst‖ ≤ 1
    rw [norm_mul]; refine ⟨mul_le_one₀ hx.1 (norm_nonneg _) hy.1, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)⟩ <;> rw [norm_mul]
    · exact mul_le_one₀ hx.1 (norm_nonneg _) hy.2
    · exact mul_le_one₀ hx.2 (norm_nonneg _) hy.1
private noncomputable def u : Dˣ := Units.map (inlHom K K).toMonoidHom (Units.mk0 (2:K) (by norm_num))
private lemma scale (n : ℕ) (x : D) : ((u:D)^n*x).fst = (2:K)^n*x.fst ∧ ((u:D)^n*x).snd = (2:K)^n*x.snd := by
  change ((inl (2:K) : D)^n*x).fst = _ ∧ ((inl (2:K) : D)^n*x).snd = _
  rw [inl_pow]; simp [snd_mul,smul_eq_mul]
private lemma htwo : ‖(2:K)‖ = 1/2 := by simpa [one_div] using Padic.norm_p (p:=2)
private lemma basisD : (𝓝 (0:D)).HasBasis (fun _ : ℕ => True) (fun n => (fun x : D => (u:D)^n*x) '' (S : Set D)) := by
  apply Metric.nhds_basis_closedBall.to_hasBasis
  · intro r hr
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < r/2 by positivity) (show (1/2:ℝ) < 1 by norm_num)
    refine ⟨n,trivial,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [Metric.mem_closedBall,dist_zero_right,TrivSqZeroExt.norm_def,(scale n x).1,(scale n x).2,norm_mul,norm_mul,norm_pow,htwo]
    have ha := mul_le_mul_of_nonneg_left hx.1 (show 0 ≤ (1/2:ℝ)^n by positivity)
    have hb := mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ (1/2:ℝ)^n by positivity)
    linarith
  · intro n _
    let c := (2:K)^n
    have hc : c ≠ 0 := pow_ne_zero n (by norm_num)
    refine ⟨‖c‖, norm_pos_iff.mpr hc, ?_⟩
    intro x hx
    rw [Metric.mem_closedBall,dist_zero_right,TrivSqZeroExt.norm_def] at hx
    let y : D := ⟨x.fst/c,x.snd/c⟩
    refine ⟨y, ?_, ?_⟩
    · change ‖x.fst/c‖ ≤ 1 ∧ ‖x.snd/c‖ ≤ 1
      simp only [norm_div,div_le_one (norm_pos_iff.mpr hc)]
      constructor <;> linarith [norm_nonneg x.fst,norm_nonneg x.snd]
    · apply TrivSqZeroExt.ext
      · rw [(scale n y).1]; change c*(x.fst/c) = _; field_simp
      · rw [(scale n y).2]; change c*(x.snd/c) = _; field_simp
private lemma openS : IsOpen (S : Set D) := by
  apply S.toAddSubgroup.isOpen_of_mem_nhds
  simpa using basisD.mem_of_mem (i := 0) trivial
private lemma boundedS : OMA.S_mo_344844.BoundedSub S := by
  intro U hU
  obtain ⟨n, -, hn⟩ := basisD.mem_iff.mp hU
  refine ⟨_, basisD.mem_of_mem (i := n) trivial, ?_⟩
  rintro _ ⟨x,hx,rfl⟩ s hs
  exact hn ⟨x*s, S.mul_mem hx hs, (mul_assoc ..).symm⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344844.main) := by
  intro h
  obtain ⟨B, -, hb, hr⟩ := h D S u ⟨openS,boundedS, by change ‖(2:K)‖ ≤ 1 ∧ ‖(0:K)‖ ≤ 1; rw [htwo]; norm_num, basisD⟩
  obtain ⟨V,hV,hVB⟩ := hb _ (openS.mem_nhds S.zero_mem)
  obtain ⟨n,-,hn⟩ := basisD.mem_iff.mp hV
  let z : D := inr ((1/2:K)/(2:K)^n)
  have hz : z ∈ B := hr z 2 (by decide) (by simpa [z,pow_two] using B.zero_mem)
  have hh := hVB _ (hn ⟨1,S.one_mem,rfl⟩) z hz
  have hh' : ‖(((u:D)^n*1)*z).snd‖ ≤ 1 := hh.2
  rw [mul_one, (scale n z).2] at hh'
  change ‖(2:K)^n *((1/2:K)/2^n)‖ ≤ 1 at hh'
  have he : (2:K)^n *((1/2:K)/2^n) = 1/2 := by field_simp
  rw [he,norm_div,norm_one,htwo] at hh'
  norm_num at hh'
