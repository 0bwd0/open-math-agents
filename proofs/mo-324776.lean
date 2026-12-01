import OMAStatements.S_mo_324776
import Mathlib
open OMA.S_mo_324776 MeasureTheory Filter Set Topology

private theorem fullRatio {p d : ℕ} [Fact p.Prime] {s : Set (ℕ → ZMod p)}
    (h : trunc p d '' s = univ) : ratio p s d = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  simp [ratio, h, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card, hp.ne']

theorem OMA.solution : type_of% @OMA.S_mo_324776.main := by
  intro p hp'
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  constructor
  · intro s
    have hb (d : ℕ) : 0 ≤ ratio p s d := by unfold ratio; positivity
    have hm : Antitone (ratio p s) := by
      apply antitone_nat_of_succ_le
      intro d
      let f (x : Fin (d+1) → ZMod p) := ((fun i : Fin d => x i.castSucc), x (Fin.last d))
      have h := Set.ncard_le_ncard_of_injOn (s := trunc p (d+1) '' s)
        (t := (trunc p d '' s) ×ˢ (univ : Set (ZMod p))) f (by
          rintro _ ⟨a, ha, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, mem_univ _⟩) (by
          intro x _ y _ e
          funext i
          apply Fin.lastCases (motive := fun i => x i = y i) _ _ i
          · exact congrArg Prod.snd e
          · intro j; exact congrFun (congrArg Prod.fst e) j)
      simp only [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card] at h
      unfold ratio
      rw [pow_succ, div_mul_eq_div_div, div_right_comm]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply (div_le_iff₀ hpr).2
      exact_mod_cast h
    have hbb : BddBelow (range (ratio p s)) := ⟨0, by rintro _ ⟨d,rfl⟩; exact hb d⟩
    refine ⟨_, ⟨le_ciInf hb, (ciInf_le hbb 0).trans ?_⟩, tendsto_atTop_ciInf hm hbb⟩
    have h := (trunc p 0 '' s).ncard_le_card
    simpa [ratio, Nat.card_eq_fintype_card] using (show ((trunc p 0 '' s).ncard : ℝ) ≤ Nat.card (Fin 0 → ZMod p) by exact_mod_cast h)
  · rintro ⟨μ, hμ, h⟩
    let s : Set (ℕ → ZMod p) := ⋃ N : ℕ, ⋂ k : ℕ, {x | x (N+k) = 0}
    have hs : MeasurableSet s := MeasurableSet.iUnion fun N => MeasurableSet.iInter fun k =>
      (measurable_pi_apply (N+k)) (measurableSet_singleton 0)
    let extn (d : ℕ) (a : Fin d → ZMod p) (b : ZMod p) (n : ℕ) := if h : n < d then a ⟨n,h⟩ else b
    have ht (d a b) : trunc p d (extn d a b) = a := by ext i; simp [trunc, extn, i.isLt]
    have h1 (d : ℕ) : ratio p s d = 1 := by
      apply fullRatio; apply eq_univ_of_forall
      intro a
      refine ⟨extn d a 0, mem_iUnion.mpr ⟨d, mem_iInter.mpr ?_⟩, ht ..⟩
      intro k
      change (if h : d+k < d then a ⟨_,h⟩ else 0) = 0
      simp
    have h2 (d : ℕ) : ratio p sᶜ d = 1 := by
      apply fullRatio; apply eq_univ_of_forall
      intro a
      refine ⟨extn d a 1, ?_, ht ..⟩
      intro hm
      obtain ⟨N, hN⟩ := mem_iUnion.mp hm
      have hk := mem_iInter.mp hN d
      change (if h : N+d < d then a ⟨_,h⟩ else 1) = 0 at hk
      simp at hk
    have he (t : Set (ℕ → ZMod p)) (hm : MeasurableSet t) (e : ∀ d, ratio p t d = 1) : μ.real t = 1 :=
      tendsto_nhds_unique (h t hm) (by simpa only [funext e] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)))
    have hadd := measureReal_add_measureReal_compl (μ := μ) hs
    rw [he s hs h1, he _ hs.compl h2] at hadd
    norm_num [Measure.real] at hadd
