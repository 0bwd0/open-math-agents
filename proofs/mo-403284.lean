import OMAStatements.S_mo_403284
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403284.main := by
  intro K _ _ n hn f hf
  have hne : ∃ b : Fin n → K, MvPolynomial.eval b f ≠ MvPolynomial.eval 0 f := by
    by_contra h
    push Not at h
    have heq : f = MvPolynomial.C (MvPolynomial.eval 0 f) := by
      apply MvPolynomial.funext
      intro x
      rw [MvPolynomial.eval_C, h x]
    exact hf (MvPolynomial.eval 0 f) heq
  rcases hne with ⟨b, hb⟩
  let p : Polynomial K :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (b i) * Polynomial.X) f
  have hp0 : p.eval 0 = MvPolynomial.eval 0 f := by
    change ((Polynomial.evalRingHom 0).comp
      (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (b i) * Polynomial.X))) f =
      MvPolynomial.eval 0 f
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp
  have hp1 : p.eval 1 = MvPolynomial.eval b f := by
    change ((Polynomial.evalRingHom 1).comp
      (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (b i) * Polynomial.X))) f =
      MvPolynomial.eval b f
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; simp
  have hp_deg : 1 ≤ p.natDegree := by
    by_contra h
    have h0 : p.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hp0 hp1
    simp only [Polynomial.eval_C] at hp0 hp1
    exact hb (hp1.symm.trans hp0)
  let q : Polynomial K := p.comp (Polynomial.X ^ 2)
  have hq_deg : 2 ≤ q.natDegree := by
    have h1 : q.natDegree = p.natDegree * (Polynomial.X ^ 2 : Polynomial K).natDegree :=
      Polynomial.natDegree_comp
    rw [Polynomial.natDegree_X_pow] at h1
    omega
  let L := AlgebraicClosure K
  let qL : Polynomial L := q.map (algebraMap K L)
  have hqL_deg : 2 ≤ qL.natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap K L))]
    exact hq_deg
  have hqL_ne_zero : qL ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hqL_deg
    omega
  have hqL_deg_ne : qL.degree ≠ 0 := by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root qL hqL_deg_ne
  obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hlin_deg : (Polynomial.X - Polynomial.C r).natDegree = 1 :=
    Polynomial.natDegree_X_sub_C r
  have hlin_ne : Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
  have hs_ne : s ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hs
    exact hqL_ne_zero hs
  have hs_deg : 1 ≤ s.natDegree := by
    have hmul : qL.natDegree = (Polynomial.X - Polynomial.C r).natDegree + s.natDegree := by
      rw [hs, Polynomial.natDegree_mul hlin_ne hs_ne]
    omega
  let idx0 : Fin n := ⟨0, by omega⟩
  refine ⟨fun i => MvPolynomial.C (b i) * (MvPolynomial.X idx0) ^ 2, ?_⟩
  dsimp only
  let x0 : MvPolynomial (Fin n) L := MvPolynomial.X idx0
  let ι : Polynomial L →+* MvPolynomial (Fin n) L := Polynomial.eval₂RingHom MvPolynomial.C x0
  let φ : MvPolynomial (Fin n) L →+* Polynomial L :=
    MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)
  have hφ_ι : ∀ t : Polynomial L, φ (ι t) = t := by
    intro t
    change (φ.comp ι) t = RingHom.id (Polynomial L) t
    congr 1
    apply Polynomial.ringHom_ext'
    · ext c
      simp [φ, ι]
    · simp [φ, ι, x0]
  have hv_eq :
      MvPolynomial.map (algebraMap K L)
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i => MvPolynomial.C (b i) * (MvPolynomial.X idx0) ^ 2) f) = ι qL := by
    have h1 : ι qL = Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap K L)) x0 q := by
      change Polynomial.eval₂ MvPolynomial.C x0 (q.map (algebraMap K L)) = _
      rw [Polynomial.eval₂_map]
      rfl
    have h2 : Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap K L)) x0 q =
        Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap K L)) (x0 ^ 2) p := by
      change Polynomial.eval₂ (MvPolynomial.C.comp (algebraMap K L)) x0 (p.comp (Polynomial.X ^ 2)) = _
      rw [Polynomial.eval₂_comp]
      simp [Polynomial.eval₂_X_pow]
    rw [h1, h2]
    change (MvPolynomial.map (algebraMap K L)).comp
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i => MvPolynomial.C (b i) * (MvPolynomial.X idx0) ^ 2)) f =
      (Polynomial.eval₂RingHom (MvPolynomial.C.comp (algebraMap K L)) (x0 ^ 2)).comp
        (MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (b i) * Polynomial.X)) f
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp [x0]
  rw [hv_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    apply hqL_ne_zero
    rw [← hφ_ι qL, h0, map_zero]
  · intro hu
    have huq : IsUnit qL := by
      rw [← hφ_ι qL]
      exact hu.map φ
    have := Polynomial.natDegree_eq_zero_of_isUnit huq
    omega
  · intro hirr
    have hfac : ι qL = ι (Polynomial.X - Polynomial.C r) * ι s := by
      rw [← map_mul, ← hs]
    rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
    · have : IsUnit (Polynomial.X - Polynomial.C r) := by
        rw [← hφ_ι (Polynomial.X - Polynomial.C r)]
        exact hu1.map φ
      have := Polynomial.natDegree_eq_zero_of_isUnit this
      omega
    · have : IsUnit s := by
        rw [← hφ_ι s]
        exact hu2.map φ
      have := Polynomial.natDegree_eq_zero_of_isUnit this
      omega
