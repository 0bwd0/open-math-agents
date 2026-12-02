import OMAStatements.S_mo_488706
import Mathlib

namespace OMA.S_mo_488706.W250

open Finset

def Extd {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Finset (Cell n)) : Prop := ∀ c ∈ s, π c.1 = c.2

theorem adm_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Admissible π ↔ ∀ d ∈ patterns n, ¬ Extd π d := by
  classical
  constructor
  · rintro ⟨h1, h2⟩ d hd hE
    simp only [patterns, mem_filter, mem_univ, true_and, Forbidden] at hd
    rcases hd with ⟨i, rfl⟩ | ⟨i, j, u, v, hij, huv, rfl⟩
    · exact h1 i (hE (i, i) (by simp))
    · have hu : π i = u := hE (i, u) (by simp)
      have hv : π j = v := hE (j, v) (by simp)
      have := h2 i j hij
      rw [hu, hv] at this
      unfold Nat.dist at this
      omega
  · intro h
    refine ⟨fun i hi => h {(i, i)} (by simp [patterns, Forbidden]) (by simp [Extd, hi]), ?_⟩
    intro i j hij
    by_contra hc
    push_neg at hc
    have hne : (π i).val ≠ (π j).val := by
      intro he
      have := π.injective (Fin.ext he)
      rw [this] at hij; omega
    have hor : (π i).val + 1 = (π j).val ∨ (π j).val + 1 = (π i).val := by
      unfold Nat.dist at hc
      omega
    apply h {(i, π i), (j, π j)}
    · simp only [patterns, mem_filter, mem_univ, true_and, Forbidden]
      exact Or.inr ⟨i, j, π i, π j, hij, hor, rfl⟩
    · intro c hc
      simp at hc
      rcases hc with rfl | rfl <;> rfl

open Classical in
theorem card_fix {n : ℕ} (A : Finset (Fin n)) :
    (univ.filter fun τ : Equiv.Perm (Fin n) => ∀ a ∈ A, τ a = a).card = (n - A.card).factorial := by
  classical
  have e := Equiv.Perm.subtypeEquivSubtypePerm (fun x : Fin n => x ∉ A)
  have h1 : (univ.filter fun τ : Equiv.Perm (Fin n) => ∀ a ∈ A, τ a = a).card =
      Fintype.card { f : Equiv.Perm (Fin n) // ∀ a, ¬ (a ∉ A) → f a = a } := by
    rw [Fintype.card_subtype]
    congr 1
    ext τ; simp
  rw [h1, ← Fintype.card_congr e, Fintype.card_perm]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_fin]
  simp

theorem compat_of_ext {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Finset (Cell n)) (h : Extd π s) :
    Compatible s := by
  constructor
  · intro p q hpq
    apply Subtype.ext
    apply Prod.ext hpq
    rw [← h p.1 p.2, ← h q.1 q.2]
    simp only at hpq
    rw [hpq]
  · intro p q hpq
    apply Subtype.ext
    simp only at hpq
    have : p.val.1 = q.val.1 := by
      apply π.injective
      rw [h p.1 p.2, h q.1 q.2, hpq]
    exact Prod.ext this hpq

theorem exists_ext {n : ℕ} (s : Finset (Cell n)) (hs : Compatible s) :
    ∃ σ : Equiv.Perm (Fin n), Extd σ s := by
  classical
  let A := s.image Prod.fst
  let B := s.image Prod.snd
  have b1 : Function.Bijective (fun c : s => (⟨c.1.1, mem_image_of_mem _ c.2⟩ : {x // x ∈ A})) := by
    constructor
    · intro p q hpq
      apply hs.1
      simpa using hpq
    · rintro ⟨a, ha⟩
      obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
      exact ⟨⟨c, hc⟩, rfl⟩
  have b2 : Function.Bijective (fun c : s => (⟨c.1.2, mem_image_of_mem _ c.2⟩ : {x // x ∈ B})) := by
    constructor
    · intro p q hpq
      apply hs.2
      simpa using hpq
    · rintro ⟨a, ha⟩
      obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
      exact ⟨⟨c, hc⟩, rfl⟩
  let e1 := Equiv.ofBijective _ b1
  let e2 := Equiv.ofBijective _ b2
  let e : {x // x ∈ A} ≃ {x // x ∈ B} := e1.symm.trans e2
  refine ⟨e.extendSubtype, ?_⟩
  intro c hc
  rw [Equiv.extendSubtype_apply_of_mem e c.1 (mem_image_of_mem _ hc)]
  have : e1.symm ⟨c.1, mem_image_of_mem _ hc⟩ = ⟨c, hc⟩ := by
    apply e1.injective
    rw [Equiv.apply_symm_apply]
    rfl
  simp only [e, Equiv.trans_apply, this]
  rfl

open Classical in
theorem card_ext {n : ℕ} (s : Finset (Cell n)) :
    ((univ.filter fun π : Equiv.Perm (Fin n) => Extd π s).card : ℤ) = weight s := by
  classical
  unfold weight
  split_ifs with hs
  · obtain ⟨σ, hσ⟩ := exists_ext s hs
    have hA : (s.image Prod.fst).card = s.card := by
      apply card_image_of_injOn
      intro p hp q hq hpq
      have := hs.1 (a₁ := ⟨p, hp⟩) (a₂ := ⟨q, hq⟩) hpq
      simpa using this
    rw [← hA, ← card_fix (s.image Prod.fst)]
    congr 1
    apply card_bij (fun π _ => σ⁻¹ * π)
    · intro π hπ
      simp only [mem_filter, mem_univ, true_and] at hπ ⊢
      intro a ha
      obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
      rw [Equiv.Perm.mul_apply, hπ c hc, Equiv.Perm.inv_eq_iff_eq, hσ c hc]
    · intro a _ b _ hab
      simpa using hab
    · intro τ hτ
      refine ⟨σ * τ, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hτ ⊢
      intro c hc
      rw [Equiv.Perm.mul_apply, hτ c.1 (mem_image_of_mem _ hc), hσ c hc]
  · rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro π _ hπ
    exact hs (compat_of_ext π s hπ)

end OMA.S_mo_488706.W250

open OMA.S_mo_488706 OMA.S_mo_488706.W250 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_488706.main := by
  classical
  intro n
  have step1 : (count n : ℤ) = ∑ π : Equiv.Perm (Fin n),
      ∏ d ∈ patterns n, ((-1 : ℤ) * (if Extd π d then 1 else 0) + 1) := by
    unfold count
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    apply sum_congr rfl
    intro π _
    by_cases h : Admissible π
    · rw [if_pos h]
      rw [prod_eq_one]
      · simp
      intro d hd
      have := (adm_iff π).mp h d hd
      simp [this]
    · rw [if_neg h]
      have : ∃ d ∈ patterns n, Extd π d := by
        by_contra hc; push_neg at hc
        exact h ((adm_iff π).mpr hc)
      obtain ⟨d, hd, hE⟩ := this
      symm
      apply prod_eq_zero hd
      simp [hE]
  rw [step1]
  simp_rw [prod_add, prod_const_one, mul_one, prod_mul_distrib, prod_const, prod_boole]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← mul_sum, ← card_ext]
  congr 1
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  apply sum_congr rfl
  intro π _
  have : (∀ d ∈ t, Extd π d) ↔ Extd π (t.biUnion id) := by
    simp only [Extd, mem_biUnion, id]
    constructor
    · rintro h c ⟨d, hd, hc⟩; exact h d hd c hc
    · intro h d hd c hc; exact h c ⟨d, hd, hc⟩
  simp only [this]
  split_ifs <;> simp
