import OMAStatements.S_arxiv_2007_14653
import Mathlib

namespace OMA.W200_2007

open OMA.S_arxiv_2007_14653 Filter Set
open scoped Topology

noncomputable def Lsw : (Vec 2 × Vec 1) →L[ℝ] Vec 1 :=
  ContinuousLinearMap.pi fun _ =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).comp
      (ContinuousLinearMap.fst ℝ (Vec 2) (Vec 1))

noncomputable def Lu : (Vec 2 × Vec 1) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Vec 2) (Vec 1)) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ (Vec 2) (Vec 1))

@[simp] lemma Lu_apply (p : Vec 2 × Vec 1) : Lu p = p.1 0 - p.2 0 := by
  simp [Lu]

@[simp] lemma Lsw_apply (p : Vec 2 × Vec 1) : Lsw p = fun _ => p.1 1 := by
  ext i; simp [Lsw]

def cvec : Vec 2 := fun i => if i = 0 then 1 else 0
def dvec : Vec 2 := fun i => if i = 0 then 0 else 1

noncomputable def gin (p : Vec 2 × Vec 1) : Vec 2 := Lu p • cvec - (Lu p * Lu p) • dvec

lemma gin_contDiff : ContDiff ℝ 1 gin := by
  unfold gin
  exact (Lu.contDiff.smul contDiff_const).sub ((Lu.contDiff.mul Lu.contDiff).smul contDiff_const)

lemma gin_fderiv : fderiv ℝ gin ((0 : Vec 2), (0 : Vec 1)) = Lu.smulRight cvec := by
  have h1 := (Lu.hasFDerivAt (x := ((0 : Vec 2), (0 : Vec 1)))).smul_const cvec
  have h2 := ((Lu.hasFDerivAt (x := ((0 : Vec 2), (0 : Vec 1)))).mul
    (Lu.hasFDerivAt (x := ((0 : Vec 2), (0 : Vec 1))))).smul_const dvec
  have := h1.sub h2
  have e : gin = ((fun y => Lu y • cvec) - fun y => (⇑Lu * ⇑Lu) y • dvec) := rfl
  rw [e, this.fderiv, show Lu ((0 : Vec 2), (0 : Vec 1)) = 0 by simp]
  simp

lemma gin_apply0 (p : Vec 2 × Vec 1) : gin p 0 = p.1 0 - p.2 0 := by
  simp [gin, cvec, dvec]

lemma gin_apply1 (p : Vec 2 × Vec 1) : gin p 1 = -((p.1 0 - p.2 0) * (p.1 0 - p.2 0)) := by
  simp [gin, cvec, dvec]

noncomputable def P0 : Problem 2 1 0 2 where
  decisionDomain := Set.univ
  switchDomain := Set.univ
  decisionOpen := isOpen_univ
  switchOpen := isOpen_univ
  switchSymmetric := fun _ _ _ _ => Set.mem_univ _
  eqs := fun _ => 0
  ineqs := gin
  switches := Lsw
  eqsSmooth := contDiffOn_const
  ineqsSmooth := gin_contDiff.contDiffOn
  switchesSmooth := Lsw.contDiff.contDiffOn
  triangular := by
    intro a _ i j _
    rw [Lsw.fderiv]
    simp

lemma mem_feasible (q : Vec 2 × Vec 1) :
    q ∈ P0.feasible ↔ q.1 0 = |q.2 0| ∧ q.1 1 = q.2 0 := by
  simp only [Problem.feasible, P0, Set.mem_ofPred_eq, Set.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    have a0 := h1 0
    have a1 := h1 1
    rw [gin_apply0] at a0
    rw [gin_apply1] at a1
    have h3 := congrFun h2 0
    simp only [Lsw_apply] at h3
    simp only [absVec] at a0 a1
    refine ⟨?_, h3⟩
    nlinarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · simp [gin_apply0, absVec, h1]
      · simp [gin_apply1, absVec, h1]
    · ext i
      fin_cases i
      simp [h2]

lemma absVec_zero {n : ℕ} : absVec (0 : Vec n) = 0 := by
  ext i; simp [absVec]

lemma absDir_zero {n : ℕ} (v : Vec n) : absDir 0 v = absVec v := by
  ext i; simp [absDir, absVec]

lemma mem_lin (v : Vec 2 × Vec 1) :
    v ∈ P0.linearized ((0 : Vec 2), (0 : Vec 1)) ↔ |v.2 0| ≤ v.1 0 ∧ v.1 1 = v.2 0 := by
  simp only [Problem.linearized, P0, Set.mem_ofPred_eq, absVec_zero, absDir_zero, gin_fderiv]
  constructor
  · rintro ⟨-, h1, h2⟩
    have a0 := h1 0 (by simp [gin_apply0])
    have h3 := congrFun h2 0
    simp [cvec, absVec] at a0 h3
    exact ⟨by linarith, h3⟩
  · rintro ⟨h1, h2⟩
    refine ⟨Subsingleton.elim _ _, ?_, ?_⟩
    · intro i _
      fin_cases i
      · simp [cvec, absVec]; linarith
      · simp [cvec]
    · ext i
      fin_cases i
      simp [h2]

lemma tangent_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S C : Set E)
    (hC : IsClosed C) (hS : ∀ q ∈ S, ∀ r : ℝ, 0 < r → r • q ∈ C) : tangent S 0 ⊆ C := by
  rintro v ⟨τ, q, hτ, -, -, hq, -, hlim⟩
  apply hC.mem_of_tendsto hlim (Eventually.of_forall fun k => ?_)
  simpa using hS _ (hq k) _ (inv_pos.mpr (hτ k))

lemma ray_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Set E) (u : E)
    (hS : ∀ r : ℝ, 0 < r → r • u ∈ S) : u ∈ tangent S 0 := by
  refine ⟨fun k => 1 / ((k : ℝ) + 1), fun k => (1 / ((k : ℝ) + 1)) • u, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; positivity
  · apply strictAnti_nat_of_succ_lt
    intro k
    apply one_div_lt_one_div_of_lt (by positivity)
    push_cast; linarith
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · intro k; exact hS _ (by positivity)
  · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const u
    simpa using this
  · apply tendsto_const_nhds.congr
    intro k
    have : (1 / ((k : ℝ) + 1)) ≠ 0 := by positivity
    simp only [sub_zero, smul_smul, inv_mul_cancel₀ this, one_smul]

end OMA.W200_2007

open OMA.S_arxiv_2007_14653 OMA.W200_2007 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2007_14653.main) := by
  intro h
  set p : (Vec 2 × Vec 1) × (Vec 2 × Vec 2) := (((0 : Vec 2), (0 : Vec 1)), ((0 : Vec 2), (0 : Vec 2)))
    with hp
  have hpf : p ∈ P0.slackFeasible := by
    refine ⟨(mem_feasible _).mpr ⟨by simp [hp], by simp [hp]⟩, ?_, rfl⟩
    ext i
    fin_cases i
    · simp [hp, P0, gin_apply0, absVec]
    · simp [hp, P0, gin_apply1, absVec]
  have hT : positiveDual (tangent P0.feasible p.1) = positiveDual (P0.linearized p.1) := by
    have e1 : p.1 = 0 := rfl
    have e2 : p.1 = ((0 : Vec 2), (0 : Vec 1)) := rfl
    ext f
    constructor
    · intro hf v hv
      rw [e2, mem_lin] at hv
      obtain ⟨h1, h2⟩ := hv
      have rp : ((fun i => if i = 0 then 1 else 1 : Vec 2), (fun _ => 1 : Vec 1)) ∈
          tangent P0.feasible p.1 := by
        rw [e1]
        apply ray_mem
        intro r hr
        rw [mem_feasible]
        simp [abs_of_pos hr]
      have rm : ((fun i => if i = 0 then 1 else -1 : Vec 2), (fun _ => -1 : Vec 1)) ∈
          tangent P0.feasible p.1 := by
        rw [e1]
        apply ray_mem
        intro r hr
        rw [mem_feasible]
        simp [abs_of_pos hr]
      have hv : v = ((v.1 0 + v.1 1) / 2) • ((fun i => if i = 0 then 1 else 1 : Vec 2),
          (fun _ => 1 : Vec 1)) + ((v.1 0 - v.1 1) / 2) •
          ((fun i => if i = 0 then 1 else -1 : Vec 2), (fun _ => -1 : Vec 1)) := by
        ext i
        · fin_cases i <;> simp <;> ring
        · fin_cases i; simp; linarith
      have ha : 0 ≤ (v.1 0 + v.1 1) / 2 := by
        have := neg_abs_le (v.2 0); linarith
      have hb : 0 ≤ (v.1 0 - v.1 1) / 2 := by
        have := le_abs_self (v.2 0); linarith
      rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have := hf _ rp
      have := hf _ rm
      positivity
    · intro hf v hv
      apply hf
      rw [e2, mem_lin]
      have hsub := tangent_subset P0.feasible
        {v : Vec 2 × Vec 1 | v.1 0 = |v.2 0| ∧ v.1 1 = v.2 0}
        (by
          apply IsClosed.inter
          · exact isClosed_eq (by fun_prop) (by fun_prop)
          · exact isClosed_eq (by fun_prop) (by fun_prop))
        (by
          intro q hq r hr
          rw [mem_feasible] at hq
          simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
            smul_eq_mul, abs_mul, abs_of_pos hr, hq.1, hq.2]
          exact ⟨trivial, trivial⟩)
      rw [e1] at hv
      obtain ⟨h1, h2⟩ := hsub hv
      exact ⟨h1.ge, h2⟩
  have hc := h 2 1 0 2 P0 p hpf hT
  let f : ((Vec 2 × Vec 1) × (Vec 2 × Vec 2)) →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
      ((LinearMap.snd ℝ (Vec 2) (Vec 2)).comp (LinearMap.snd ℝ (Vec 2 × Vec 1) (Vec 2 × Vec 2)))
  have hf1 : f ∈ positiveDual (tangent P0.slackFeasible p) := by
    intro v hv
    have hsub := tangent_subset P0.slackFeasible
      {v : (Vec 2 × Vec 1) × (Vec 2 × Vec 2) | v.2.2 0 = 0}
      (isClosed_eq (by fun_prop) (by fun_prop))
      (by
        intro q hq r hr
        obtain ⟨hq1, hq2, -⟩ := hq
        rw [mem_feasible] at hq1
        have := congrFun hq2 0
        change gin _ 0 = _ at this
        rw [gin_apply0] at this
        simp only [absVec] at this
        simp only [Set.mem_ofPred_eq, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        rw [hq1.1] at this
        have : |q.2.2 0| = 0 := by rw [← this]; ring
        rw [abs_eq_zero.mp this, mul_zero])
    have := hsub (show v ∈ tangent P0.slackFeasible 0 from hv)
    simp only [Set.mem_ofPred_eq] at this
    simp [f, this]
  rw [hc] at hf1
  have hmem : ((((fun i => if i = 0 then 1 else 0 : Vec 2), (0 : Vec 1)),
      ((fun i => if i = 0 then -1 else 0 : Vec 2), (fun i => if i = 0 then -1 else 0 : Vec 2))) :
        (Vec 2 × Vec 1) × (Vec 2 × Vec 2)) ∈ P0.slackLinearized p := by
    refine ⟨(mem_lin _).mpr ⟨by simp, by simp⟩, rfl, ?_⟩
    show fderiv ℝ gin ((0 : Vec 2), absVec (0 : Vec 1)) _ = _
    rw [absVec_zero, gin_fderiv, absDir_zero, absDir_zero]
    ext i
    fin_cases i <;> simp [cvec, absVec]
  have := hf1 _ hmem
  simp [f] at this
  linarith
