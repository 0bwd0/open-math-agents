import OMAStatements.S_mo_489897
import Mathlib
open OMA.S_mo_489897
private theorem graph_sat (f : R) : Saturated (graph f) := by
  intro r hr v hv
  change r*v.2 = (r*v.1)*f at hv
  change v.2 = v.1*f
  rw [mul_assoc] at hv
  exact mul_left_cancel₀ hr hv
private theorem sep (f : R) (hf : f ≠ 0) : Disjoint (graph 0) (graph f) := by
  rw [disjoint_iff_inf_le]
  intro v hv
  obtain ⟨ha,hb⟩ := Submodule.mem_inf.mp hv
  change v.2 = v.1*0 at ha
  change v.2 = v.1*f at hb
  rw [mul_zero] at ha
  have h := mul_eq_zero.mp (hb.symm.trans ha)
  have he : v = 0 := Prod.ext (h.resolve_right hf) ha
  rw [he]
  exact Submodule.zero_mem _
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489897.main) := by
  intro H
  let b : Fin 3 → ℂ := ![1,0,0]
  have hz (i : Fin 3) : chartForm 0 i = 0 := by fin_cases i <;> simp [chartForm]
  have hb (i : Fin 3) : chartForm b i ≠ 0 := by fin_cases i <;> simp [chartForm,b,MvPolynomial.X_ne_zero]
  have hh := H 0 b (fun _ => graph_sat _) (fun _ => graph_sat _) (fun i => by rw [hz]; exact sep _ (hb i)) 1
  let x : R := MvPolynomial.X 0
  have hx : chartForm b 1 = x := by simp [chartForm,b,x]
  rw [hz,hx] at hh
  have hm : x • ((0,1) : R × R) ∈ graph 0 ⊔ graph x := by
    apply Submodule.mem_sup.mpr
    refine ⟨(-1,0), ?_, (1,x), ?_, ?_⟩
    · change (0:R) = -1*0; simp
    · change x = 1*x; simp
    · ext <;> simp
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp (hh x (MvPolynomial.X_ne_zero _) (0,1) hm)
  change u.2 = u.1*0 at hu
  change v.2 = v.1*x at hv
  have e := congrArg Prod.snd he
  change u.2 + v.2 = 1 at e
  rw [hu,mul_zero,zero_add,hv] at e
  have bad := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0:ℂ))) e
  simpa [x] using bad
