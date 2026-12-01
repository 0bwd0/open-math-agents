import OMAStatements.S_mo_401206
import Mathlib

open OMA.S_mo_401206 Filter Topology

private def line (c t : ℂ) : Fin 3 → ℂ := ![1,c*t,t]

private lemma line_ne (c t : ℂ) : line c t ≠ 0 := by
  intro e
  simpa [line] using congrFun e 0

private lemma line_aff (c t : ℂ) (ht : t ≠ 0) :
    Projectivization.mk ℂ (line c t) (line_ne c t) = aff t⁻¹ c := by
  apply (Projectivization.mk_eq_mk_iff ..).2
  refine ⟨Units.mk0 t ht, ?_⟩
  change t • ![t⁻¹,c,1] = line c t
  funext i
  fin_cases i <;> simp [line, Pi.smul_apply, smul_eq_mul, ht, mul_comm]

private lemma prop_pair {a b c : ℂ} {h k} (e : pair a b h = pair c 1 k) : a = c*b := by
  obtain ⟨s,hs⟩ := (Projectivization.mk_eq_mk_iff ..).1 e
  have h0 := congrFun hs 0
  have h1 := congrFun hs 1
  change s * c = a at h0
  change s * 1 = b at h1
  rw [← h0, ← h1]; ring

private lemma cont_line (c : ℂ) : Continuous (line c) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [line] <;> fun_prop

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401206.main) := by
  intro all
  obtain ⟨F,hr,hF⟩ := all (MvPolynomial.X 1) 1 (by simp)
  let v : Fin 3 → ℂ := ![1,0,0]
  have hv : v ≠ 0 := by intro h; simpa [v] using congrFun h 0
  obtain ⟨D,A,B,_,_,_,_,_,hd,loc⟩ := hr v hv
  have eqn (c : ℂ) : MvPolynomial.eval v A = c * MvPolynomial.eval v B := by
    have lv : line c 0 = v := by simp [line,v]
    have ct (p : Form 3) : Continuous (fun t => MvPolynomial.eval (line c t) p) :=
      (MvPolynomial.continuous_eval p).comp (cont_line c)
    have near : ∀ᶠ t in 𝓝 (0 : ℂ), MvPolynomial.eval (line c t) D ≠ 0 :=
      (ct D).continuousAt.eventually_ne (by rwa [lv])
    have ev : (fun t => MvPolynomial.eval (line c t) A) =ᶠ[𝓝[≠] (0 : ℂ)] (fun t => c * MvPolynomial.eval (line c t) B) := by
      filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hD ht
      obtain ⟨h,hval⟩ := loc _ (line_ne c t) hD
      rw [line_aff c t ht] at hval
      apply prop_pair (k := Or.inr one_ne_zero)
      calc
        _ = F (aff t⁻¹ c) := hval.symm
        _ = _ := by simpa using hF t⁻¹ c
    have limA := (ct A).continuousAt.continuousWithinAt (x := (0 : ℂ)) (s := ({0}ᶜ : Set ℂ))
    have limB := (continuous_const.mul (ct B) : Continuous (fun t => c * MvPolynomial.eval (line c t) B)).continuousAt.continuousWithinAt (x := (0 : ℂ)) (s := ({0}ᶜ : Set ℂ))
    simpa [lv] using tendsto_nhds_unique (limA.tendsto.congr' ev) limB.tendsto
  obtain ⟨h,_⟩ := loc v hv hd
  have ha := eqn 0
  have hb := eqn 1
  simp only [zero_mul,one_mul] at ha hb
  rcases h with h | h
  · exact h ha
  · exact h (hb.symm.trans ha)
