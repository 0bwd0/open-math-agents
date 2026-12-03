import OMAStatements.S_arxiv_2405_11725
import Mathlib

private def projD (n : ℕ) : DihedralGroup (2 * n) →* DihedralGroup n where
  toFun
    | DihedralGroup.r i => DihedralGroup.r (ZMod.castHom (dvd_mul_left n 2) (ZMod n) i)
    | DihedralGroup.sr i => DihedralGroup.sr (ZMod.castHom (dvd_mul_left n 2) (ZMod n) i)
  map_one' := by
    change DihedralGroup.r (ZMod.castHom (dvd_mul_left n 2) (ZMod n) 0) = DihedralGroup.r 0
    simp
  map_mul' x y := by
    cases x <;> cases y <;>
      simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr]

private lemma zmod2_sub_eq_add (x y : ZMod 2) : y - x = x + y := by
  fin_cases x <;> fin_cases y <;> decide

private def sigmaD (n : ℕ) : DihedralGroup (2 * n) →* Multiplicative (ZMod 2) where
  toFun
    | DihedralGroup.r i => Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) i)
    | DihedralGroup.sr i => Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) i)
  map_one' := by
    change Multiplicative.ofAdd (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) 0) = 1
    simp
  map_mul' x y := by
    cases x <;> cases y <;>
      simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, ← ofAdd_add, zmod2_sub_eq_add]

private def epsD (n : ℕ) : DihedralGroup n →* Multiplicative (ZMod 2) where
  toFun
    | DihedralGroup.r _ => Multiplicative.ofAdd (0 : ZMod 2)
    | DihedralGroup.sr _ => Multiplicative.ofAdd (1 : ZMod 2)
  map_one' := rfl
  map_mul' x y := by
    cases x <;> cases y <;>
      simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, ← ofAdd_add]
    decide

private lemma eq_one_of_projD_sigmaD {n : ℕ} (hn : Odd n) (g : DihedralGroup (2 * n))
    (h1 : projD n g = 1) (h2 : sigmaD n g = 1) : g = 1 := by
  have hnpos : 0 < n := hn.pos
  have : NeZero (2 * n) := ⟨by omega⟩
  cases g with
  | sr i =>
      change DihedralGroup.sr _ = DihedralGroup.r 0 at h1
      cases h1
  | r i =>
      change DihedralGroup.r _ = DihedralGroup.r 0 at h1
      have hi1 : ZMod.castHom (dvd_mul_left n 2) (ZMod n) i = 0 := by
        injection h1
      have hi2 : ZMod.castHom (dvd_mul_right 2 n) (ZMod 2) i = 0 := by
        simpa [sigmaD] using h2
      have hcast1 : ((i.val : ℕ) : ZMod n) = 0 := by
        rw [← map_natCast (ZMod.castHom (dvd_mul_left n 2) (ZMod n)), ZMod.natCast_zmod_val, hi1]
      have hcast2 : ((i.val : ℕ) : ZMod 2) = 0 := by
        rw [← map_natCast (ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)), ZMod.natCast_zmod_val, hi2]
      have hdvdn : n ∣ i.val := (ZMod.natCast_eq_zero_iff i.val n).mp hcast1
      have hdvd2 : 2 ∣ i.val := (ZMod.natCast_eq_zero_iff i.val 2).mp hcast2
      have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hn
      have hdvd : 2 * n ∣ i.val := hcop.mul_dvd_of_dvd_of_dvd hdvd2 hdvdn
      have hlt : i.val < 2 * n := ZMod.val_lt i
      have hval0 : i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      have hi0 : i = 0 := by
        rw [← ZMod.natCast_zmod_val i, hval0, Nat.cast_zero]
      rw [hi0]
      rfl

private lemma projD_psiF (n : ℕ) (w : FreeGroup (Fin 2)) :
    (projD n (OMA.S_arxiv_2405_11725.ψF (2 * n) w).1,
      projD n (OMA.S_arxiv_2405_11725.ψF (2 * n) w).2.1,
      projD n (OMA.S_arxiv_2405_11725.ψF (2 * n) w).2.2) =
    OMA.S_arxiv_2405_11725.ψF n w := by
  let f : DihedralGroup (2 * n) × DihedralGroup (2 * n) × DihedralGroup (2 * n) →*
      DihedralGroup n × DihedralGroup n × DihedralGroup n :=
    MonoidHom.prodMap (projD n) (MonoidHom.prodMap (projD n) (projD n))
  change (f.comp (OMA.S_arxiv_2405_11725.ψF (2 * n))) w = OMA.S_arxiv_2405_11725.ψF n w
  have hhom : f.comp (OMA.S_arxiv_2405_11725.ψF (2 * n)) = OMA.S_arxiv_2405_11725.ψF n := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;>
      simp [f, OMA.S_arxiv_2405_11725.ψF, projD]
  rw [hhom]

private lemma sigmaD_psiF_relations (n : ℕ) (w : FreeGroup (Fin 2)) :
    sigmaD n (OMA.S_arxiv_2405_11725.ψF (2 * n) w).1 =
      epsD n (OMA.S_arxiv_2405_11725.ψF n w).2.1 * epsD n (OMA.S_arxiv_2405_11725.ψF n w).1 ∧
    sigmaD n (OMA.S_arxiv_2405_11725.ψF (2 * n) w).2.1 =
      epsD n (OMA.S_arxiv_2405_11725.ψF n w).1 ∧
    sigmaD n (OMA.S_arxiv_2405_11725.ψF (2 * n) w).2.2 =
      epsD n (OMA.S_arxiv_2405_11725.ψF n w).1 := by
  let p1 {k : ℕ} : DihedralGroup k × DihedralGroup k × DihedralGroup k →* DihedralGroup k :=
    MonoidHom.fst _ _
  let p2 {k : ℕ} : DihedralGroup k × DihedralGroup k × DihedralGroup k →* DihedralGroup k :=
    (MonoidHom.fst _ _).comp (MonoidHom.snd _ _)
  let p3 {k : ℕ} : DihedralGroup k × DihedralGroup k × DihedralGroup k →* DihedralGroup k :=
    (MonoidHom.snd _ _).comp (MonoidHom.snd _ _)
  let aHom : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
    (epsD n).comp (p2.comp (OMA.S_arxiv_2405_11725.ψF n))
  let bHom : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
    (epsD n).comp (p1.comp (OMA.S_arxiv_2405_11725.ψF n))
  have h1 : (sigmaD n).comp (p1.comp (OMA.S_arxiv_2405_11725.ψF (2 * n))) = aHom * bHom := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;>
      simp [aHom, bHom, p1, p2, OMA.S_arxiv_2405_11725.ψF, sigmaD, epsD,
        DihedralGroup.r_mul_sr]
  have h2 : (sigmaD n).comp (p2.comp (OMA.S_arxiv_2405_11725.ψF (2 * n))) = bHom := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;>
      simp [bHom, p1, p2, OMA.S_arxiv_2405_11725.ψF, sigmaD, epsD, DihedralGroup.r_mul_sr]
  have h3 : (sigmaD n).comp (p3.comp (OMA.S_arxiv_2405_11725.ψF (2 * n))) = bHom := by
    apply FreeGroup.ext_hom
    intro i
    fin_cases i <;>
      simp [bHom, p1, p3, OMA.S_arxiv_2405_11725.ψF, sigmaD, epsD, DihedralGroup.r_mul_sr]
  refine ⟨?_, ?_, ?_⟩
  · exact congrFun (congrArg DFunLike.coe h1) w
  · exact congrFun (congrArg DFunLike.coe h2) w
  · exact congrFun (congrArg DFunLike.coe h3) w

theorem OMA.solution : type_of% @OMA.S_arxiv_2405_11725.main := by
  intro n _ hn
  ext x
  simp only [MonoidHom.mem_ker, OMA.S_arxiv_2405_11725.ψ, MonoidHom.comp_apply,
    MonoidHom.coe_fst]
  constructor
  · intro hx
    have hproj := projD_psiF n x.1
    rw [hx] at hproj
    obtain ⟨hs1, hs2, hs3⟩ := sigmaD_psiF_relations n x.1
    have hc1 : (OMA.S_arxiv_2405_11725.ψF n x.1).1 = 1 := by rw [hx]; rfl
    have hc2 : (OMA.S_arxiv_2405_11725.ψF n x.1).2.1 = 1 := by rw [hx]; rfl
    have hp1 : projD n (OMA.S_arxiv_2405_11725.ψF (2 * n) x.1).1 = 1 := by
      simpa using congrArg Prod.fst hproj
    have hp2 : projD n (OMA.S_arxiv_2405_11725.ψF (2 * n) x.1).2.1 = 1 := by
      simpa using congrArg (fun p => p.2.1) hproj
    have hp3 : projD n (OMA.S_arxiv_2405_11725.ψF (2 * n) x.1).2.2 = 1 := by
      simpa using congrArg (fun p => p.2.2) hproj
    rw [hc1, hc2, map_one, mul_one] at hs1
    rw [hc1, map_one] at hs2 hs3
    have he1 := eq_one_of_projD_sigmaD hn _ hp1 hs1
    have he2 := eq_one_of_projD_sigmaD hn _ hp2 hs2
    have he3 := eq_one_of_projD_sigmaD hn _ hp3 hs3
    exact Prod.ext he1 (Prod.ext he2 he3)
  · intro hx
    have hproj := projD_psiF n x.1
    rw [hx] at hproj
    change OMA.S_arxiv_2405_11725.ψF n x.1 = (1, 1, 1)
    simpa [map_one] using hproj.symm
