import OMAStatements.S_mo_94072
import Mathlib
open OMA.S_mo_94072 MvPolynomial
private noncomputable def par (a : Fin 2 → ℂ) : Fin 3 → ℂ := ![a 0, a 0 * a 1, a 1]
private def V := Set.range par
private noncomputable def sub : Fin 3 → MvPolynomial (Fin 2) ℂ := ![X 0, X 0 * X 1, X 1]
private lemma ev (a : Fin 2 → ℂ) (p : MvPolynomial (Fin 3) ℂ) : aeval a (bind₁ sub p) = aeval (par a) p := by
  rw [aeval_bind₁]
  apply congrArg (fun t : Fin 3 → ℂ => aeval t p)
  funext i
  fin_cases i <;> simp [sub, par]
private lemma rel (p : MvPolynomial (Fin 3) ℂ) : p ∈ vanishingIdeal ℂ V ↔ bind₁ sub p = 0 := by
  constructor
  · intro h
    apply MvPolynomial.funext
    intro a
    change aeval a (bind₁ sub p) = aeval a 0
    rw [ev, map_zero]
    exact (mem_vanishingIdeal_iff.mp h) _ ⟨a,rfl⟩
  · intro h
    apply mem_vanishingIdeal_iff.mpr
    rintro x ⟨a,rfl⟩
    rw [← ev, h, map_zero]
private lemma closedV : zeroLocus ℂ (vanishingIdeal ℂ V) = V := by
  apply Set.Subset.antisymm _ (fun x hx => mem_zeroLocus_iff.mpr fun p hp => mem_vanishingIdeal_iff.mp hp x hx)
  intro x hx
  have h := mem_zeroLocus_iff.mp hx (X 1 - X 0 * X 2) ((rel _).2 (by simp [sub]))
  simp only [map_sub, map_mul, aeval_X, sub_eq_zero] at h
  refine ⟨![x 0,x 2], ?_⟩
  funext i
  fin_cases i <;> simp [par,h]
private lemma primeV : (vanishingIdeal ℂ V).IsPrime := by
  constructor
  · intro h
    have := (rel 1).1 (h ▸ Submodule.mem_top)
    simpa using this
  · intro p q h
    rw [rel, rel]
    simpa only [map_mul, mul_eq_zero] using (rel _).1 h

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_94072.main) := by
  classical
  intro H
  let f := proj (by decide : 2 ≤ 3) (F := ℂ)
  let P := par ![1,0]
  let Q := par ![0,0]
  have A := H ℂ 3 2 (by decide) V ⟨P, ![1,0], rfl⟩ closedV primeV (f P) ⟨P,⟨![1,0],rfl⟩,rfl⟩
  have B := H ℂ 3 2 (by decide) V ⟨P, ![1,0], rfl⟩ closedV primeV (f Q) ⟨Q,⟨![0,0],rfl⟩,rfl⟩
  have sing : {z ∈ V | f z = f P} = {P} := by
    ext z
    constructor
    · rintro ⟨⟨a,rfl⟩,ha⟩
      have h0 := congrFun ha 0
      have h1 := congrFun ha 1
      change a 0 = 1 at h0
      change a 0 * a 1 = 1 * 0 at h1
      rw [h0,one_mul,one_mul] at h1
      simp [P,par,h0,h1]
    · rintro rfl
      exact ⟨⟨![1,0],rfl⟩,rfl⟩
  have small : dim ({P} : Set (Fin 3 → ℂ)) = 0 := by
    apply Nat.eq_zero_of_le_zero
    unfold dim
    apply Finset.sup_le
    intro d hd
    split_ifs with h
    · by_contra! hp
      obtain ⟨e,he⟩ := h
      let i : Fin d := ⟨0,hp⟩
      have hz := he (X i - C (P (e i))) (by simp)
      have evz := congrArg (aeval (R := ℂ) (fun _ : Fin d => P (e i) + 1)) hz
      simpa using evz
    · rfl
  have large : 1 ≤ dim {z ∈ V | f z = f Q} := by
    unfold dim
    apply le_trans _ (Finset.le_sup (b := 1) (by decide))
    split_ifs with h
    · rfl
    · exfalso
      apply h
      refine ⟨⟨fun _ => 2, fun i j _ => Subsingleton.elim i j⟩, ?_⟩
      intro p hp
      apply MvPolynomial.funext
      intro a
      let z := par ![0,a 0]
      have hz : z ∈ {z ∈ V | f z = f Q} := by
        refine ⟨⟨![0,a 0],rfl⟩,?_⟩
        funext i
        fin_cases i <;> simp [f,proj,Q,z,par]
      have he := hp z hz
      rw [map_zero]
      change aeval a p = 0
      change aeval (fun _ : Fin 1 => z 2) p = 0 at he
      have ha : a = fun _ : Fin 1 => z 2 := by
        funext i
        fin_cases i
        rfl
      rwa [ha]
  change dim {z ∈ V | f z = f P} = _ at A
  change dim {z ∈ V | f z = f Q} = _ at B
  rw [sing,small] at A
  omega
