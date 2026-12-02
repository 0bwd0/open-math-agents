import OMAStatements.S_mo_436650
import Mathlib

namespace W220A
open Filter
open scoped Topology

noncomputable def g (x y : ℝ) : ℝ := if y = 0 then x else 1

lemma g_onto : ∀ t, ∃ x y, g x y = t := fun t => ⟨t, 0, by simp [g]⟩

lemma tendsto_coe_iff (u : ℕ → ℝ) (a : ℝ) :
    Tendsto (fun n => (u n : OnePoint ℝ)) atTop (𝓝 (a : OnePoint ℝ)) ↔ Tendsto u atTop (𝓝 a) :=
  (OnePoint.isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff).symm

end W220A

open Filter W220A in
theorem OMA.solution : type_of% @OMA.S_mo_436650.main := by
  intro h
  let X : Set (OnePoint ℝ) :=
    OMA.S_mo_436650.extend g {((0:ℝ) : OnePoint ℝ)} {((0:ℝ) : OnePoint ℝ)}
  have hNum : OMA.S_mo_436650.Number X :=
    OMA.S_mo_436650.Number.apply g g_onto (OMA.S_mo_436650.Number.point _)
      (OMA.S_mo_436650.Number.point _)
  have h0 : ((0:ℝ) : OnePoint ℝ) ∈ X := by
    refine ⟨_, rfl, _, rfl, fun _ => 0, fun _ => 0, tendsto_const_nhds, tendsto_const_nhds, ?_⟩
    simp only [g]; exact tendsto_const_nhds
  have h1 : ((1:ℝ) : OnePoint ℝ) ∈ X := by
    refine ⟨_, rfl, _, rfl, fun _ => 0, fun n => 1 / ((n:ℝ) + 1), tendsto_const_nhds, ?_, ?_⟩
    · rw [tendsto_coe_iff]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    · have : ∀ n : ℕ, g 0 (1 / ((n:ℝ) + 1)) = 1 := by
        intro n
        simp only [g]
        rw [if_neg]
        positivity
      simp only [this]
      exact tendsto_const_nhds
  have h2 : ((2:ℝ) : OnePoint ℝ) ∉ X := by
    rintro ⟨a, ha, b, hb, u, v, hu, hv, hz⟩
    rw [Set.mem_singleton_iff] at ha hb
    subst ha hb
    rw [tendsto_coe_iff] at hu hz
    have e1 := (hu.eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/2)))
    have e2 := (hz.eventually (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1/2)))
    obtain ⟨n, hn1, hn2⟩ := (e1.and e2).exists
    simp only [Real.dist_eq] at hn1 hn2
    simp only [g] at hn2
    split_ifs at hn2
    · rw [abs_lt] at hn1 hn2; linarith
    · rw [abs_lt] at hn2; linarith
  have hX : X ∈ {X : Set (OnePoint ℝ) | OMA.S_mo_436650.Number X ∧ ¬ ∃ a, X = {a}} := by
    refine ⟨hNum, ?_⟩
    rintro ⟨a, ha⟩
    have e0 := h0; have e1 := h1
    rw [ha, Set.mem_singleton_iff] at e0 e1
    have : ((0:ℝ) : OnePoint ℝ) = ((1:ℝ) : OnePoint ℝ) := e0.trans e1.symm
    exact absurd (OnePoint.coe_injective this) (by norm_num)
  rw [h, Set.mem_singleton_iff] at hX
  exact h2 (hX ▸ Set.mem_univ _)
