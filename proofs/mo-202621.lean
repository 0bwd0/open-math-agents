import OMAStatements.S_mo_202621
import Mathlib

open OMA.S_mo_202621 MvPolynomial
noncomputable section

private abbrev x : R 2 := X 0
private abbrev y : R 2 := X 1
private abbrev A := Ideal.span ({x} : Set (R 2))
private abbrev B := Ideal.span ({y} : Set (R 2))

private lemma not_dvd : ¬ x ∣ y := by
  intro h
  have hh := map_dvd (eval (fun i : Fin 2 => if i = 0 then (0 : ℚ) else 1)) h
  simpa [x,y] using hh

private lemma nonprinc (g : R 2) (hg : Ideal.span {g} = A ⊔ B) : False := by
  have hx : g ∣ x := Ideal.span_singleton_le_span_singleton.mp (hg ▸ le_sup_left)
  have hy : g ∣ y := Ideal.span_singleton_le_span_singleton.mp (hg ▸ le_sup_right)
  obtain ⟨p,hp⟩ := hx
  have hx0 : x ≠ 0 := X_ne_zero _
  have hgp : g ≠ 0 := by intro h; simp [h,hx0] at hp
  have hpp : p ≠ 0 := by intro h; simp [h,hx0] at hp
  have hd := totalDegree_mul_of_isDomain hgp hpp
  rw [← hp] at hd
  have h1 : x.totalDegree = 1 := totalDegree_X _
  have constunit (a : R 2) (ha : a ≠ 0) (h : a.totalDegree = 0) : IsUnit a := by
    have he := totalDegree_eq_zero_iff_eq_C.mp h
    have hn : a.coeff 0 ≠ 0 := by intro hz; exact ha (he.trans (by simp [hz]))
    exact he.symm ▸ (isUnit_iff_ne_zero.mpr hn).map C
  by_cases h : p.totalDegree = 0
  · have hu := constunit p hpp h
    apply not_dvd
    rw [hp]
    exact (associated_mul_unit_left g p hu).dvd_iff_dvd_left.mpr hy
  · have hu := constunit g hgp (by omega)
    have ht := Ideal.span_singleton_eq_top.mpr hu
    rw [hg] at ht
    let K := RingHom.ker (eval (fun _ : Fin 2 => (0 : ℚ)))
    have hle : A ⊔ B ≤ K := sup_le ((Ideal.span_singleton_le_iff_mem K).mpr (by simp [K,x,RingHom.mem_ker])) ((Ideal.span_singleton_le_iff_mem K).mpr (by simp [K,y,RingHom.mem_ker]))
    rw [ht] at hle
    have hk := hle (show (1 : R 2) ∈ ⊤ from trivial)
    simpa [K,RingHom.mem_ker] using hk

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202621.main) := by
  intro h
  have ha : OneTerm A 1 := ⟨x,X_ne_zero _,isHomogeneous_X _ _,rfl⟩
  have hb : OneTerm B 1 := ⟨y,X_ne_zero _,isHomogeneous_X _ _,rfl⟩
  have he := h 2 (by decide) A A A B 1 1 ha ha ha hb
  rw [sup_idem] at he
  obtain ⟨e,_⟩ := he
  let u : A := ⟨x,Ideal.subset_span (Set.mem_singleton _)⟩
  apply nonprinc (e u)
  apply le_antisymm ((Ideal.span_singleton_le_iff_mem _).mpr (e u).property)
  intro z hz
  obtain ⟨w,hw⟩ := e.surjective ⟨z,hz⟩
  obtain ⟨k,hk⟩ := Ideal.mem_span_singleton.mp w.property
  have heq : w = k • u := Subtype.ext (by simpa [u,mul_comm] using hk)
  rw [heq,map_smul] at hw
  exact Ideal.mem_span_singleton.mpr ⟨k,by simpa [mul_comm] using (congrArg Subtype.val hw).symm⟩
