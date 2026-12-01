import OMAStatements.S_mo_64417
import Mathlib
open OMA.S_mo_64417
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_64417.main := by
  intro n hn A μ hv
  obtain ⟨v, hv, hAv⟩ := hv
  let x := (‖v‖ : ℂ)⁻¹ • v
  have hx : ‖x‖ = 1 := by simp [x, norm_smul, hv]
  have hAx : A x = μ • x := by
    dsimp only [x]
    rw [A.map_smul,hAv,smul_comm]
  have hm : μ ∈ field A := ⟨x, hx, by simp [hAx, inner_self_eq_norm_sq_to_K, hx]⟩
  have hb : ∀ z ∈ field A, ‖z‖ ≤ ‖A‖ := by
    rintro z ⟨w, hw, rfl⟩
    simpa [hw] using (norm_inner_le_norm w (A w)).trans (mul_le_mul_of_nonneg_left (A.le_opNorm w) (norm_nonneg w))
  exact le_of_forall_pos_le_add fun ε hε => by
    let u : ℂ := if μ = 0 then 1 else (‖μ‖ : ℂ)⁻¹ * μ
    have hu : ‖u‖ = 1 := by by_cases h : μ = 0 <;> simp [u,h,norm_mul]
    have hμ : (‖μ‖ : ℂ) * u = μ := by by_cases h : μ = 0 <;> simp [u,h,← mul_assoc]
    let r := ‖A‖ - ‖μ‖ + ε
    have hr : 0 ≤ r := by dsimp [r]; linarith [hb μ hm]
    let z := μ + (r : ℂ) * u
    have hz : z ∉ field A := by
      intro h
      have he : z = ((‖μ‖ + r : ℝ) : ℂ) * u := by simp [z,add_mul,hμ]
      have := hb z h
      rw [he,norm_mul,hu,mul_one,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at this
      dsimp [r] at this
      linarith
    have hd : z ∈ Metric.closedBall μ r := by simp [Metric.mem_closedBall, dist_eq_norm,z,hu,abs_of_nonneg hr]
    obtain ⟨p,hp,he⟩ := exists_mem_frontier_infDist_compl_eq_dist hm (by intro h; exact hz (h ▸ Set.mem_univ z))
    calc
      _ ≤ dist μ p := Metric.infDist_le_dist_of_mem hp
      _ = Metric.infDist μ (field A)ᶜ := he.symm
      _ ≤ dist μ z := Metric.infDist_le_dist_of_mem hz
      _ ≤ _ := by rw [dist_comm]; exact Metric.mem_closedBall.mp hd
