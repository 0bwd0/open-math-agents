import OMAStatements.S_mo_488706
import Mathlib

open OMA.S_mo_488706
namespace OMA.S_mo_488706

private def Good {n k : ℕ} (p : ℕ) (s a : Finset (Fin n)) (f : Fin k → Fin n) :=
  Function.Injective f ∧ (∀ i, f i ∈ s ∧ (f i).val ≠ p+i.val ∧ (i.val = 0 → f i ∈ a)) ∧
  ∀ i j : Fin k, j.val = i.val+1 → far (f i) (f j)

private theorem splitGood {n k p : ℕ} {s a : Finset (Fin n)} (f : Fin (k+1) → Fin n) :
    Good p s a f ↔ f 0 ∈ choices p s a ∧ Good (p+1) (s.erase (f 0)) (neighbors (f 0)) (fun i : Fin k => f i.succ) := by
  classical
  constructor
  · rintro ⟨hi, hm, hd⟩
    have h := hm 0
    refine ⟨by simpa [choices, and_assoc, and_left_comm, and_comm] using (show f 0 ∈ s ∧ f 0 ∈ a ∧ (f 0).val ≠ p from ⟨h.1,h.2.2 rfl,by simpa using h.2.1⟩), hi.comp (Fin.succ_injective k), ?_, ?_⟩
    · intro i
      obtain ⟨hs,hp,_⟩ := hm i.succ
      refine ⟨Finset.mem_erase.mpr ⟨fun e => Fin.succ_ne_zero i (hi e),hs⟩, ?_, ?_⟩
      · simpa [Fin.val_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp
      · intro hz
        simpa [neighbors] using hd 0 i.succ (by simp [Fin.val_succ, hz])
    · intro i j h
      exact hd i.succ j.succ (by simp [Fin.val_succ,h])
  · rintro ⟨hc,hi,hm,hd⟩
    obtain ⟨⟨hs,ha⟩,hp⟩ := (Finset.mem_filter.mp hc).imp_left Finset.mem_inter.mp
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun v => ?_) j
      · simp
      · intro e
        exact False.elim ((Finset.mem_erase.mp (hm v).1).1 e.symm)
      · intro e
        exact False.elim ((Finset.mem_erase.mp (hm u).1).1 e)
      · intro e
        exact congrArg Fin.succ (hi e)
    · refine Fin.cases ?_ (fun i => ?_)
      · simpa using (show f 0 ∈ s ∧ (f 0).val ≠ p ∧ f 0 ∈ a from ⟨hs,hp,ha⟩)
      · obtain ⟨he,hp',_⟩ := hm i
        exact ⟨(Finset.mem_erase.mp he).2, by simpa [Fin.val_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hp', by simp⟩
    · intro i
      refine Fin.cases ?_ (fun u => ?_) i <;> intro j <;> refine Fin.cases ?_ (fun v => ?_) j
      · simp
      · intro e
        have hz : v.val = 0 := by simpa using e
        exact (Finset.mem_filter.mp ((hm v).2.2 hz)).2
      · simp
      · intro e
        exact hd u v (by simpa [Fin.val_succ] using e)

private theorem countGood {n : ℕ} (k p : ℕ) (s a : Finset (Fin n)) :
    Nat.card {f : Fin k → Fin n // Good p s a f} = dp k p s a := by
  classical
  induction k generalizing p s a with
  | zero =>
    have h : ∀ f : Fin 0 → Fin n, Good p s a f := by simp [Good, Function.Injective]
    simp [h, dp, Nat.card_eq_fintype_card]
  | succ k ih =>
    let E : {f : Fin (k+1) → Fin n // Good p s a f} ≃
        (Σ x : choices p s a, {g : Fin k → Fin n // Good (p+1) (s.erase x.val) (neighbors x.val) g}) := {
      toFun := fun f => ⟨⟨f.val 0, ((splitGood _).mp f.2).1⟩, ⟨_, ((splitGood _).mp f.2).2⟩⟩
      invFun := fun ⟨x,g⟩ => ⟨Fin.cons x.val g.val, (splitGood _).mpr (by simpa using And.intro x.property g.property)⟩
      left_inv := fun f => Subtype.ext (by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl)
      right_inv := fun ⟨x,g⟩ => rfl }
    rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_sigma, dp]
    exact Finset.sum_congr rfl (fun x _ => by rw [← Nat.card_eq_fintype_card, ih])
end OMA.S_mo_488706

theorem OMA.solution : type_of% @OMA.S_mo_488706.main := by
  classical
  intro n
  rw [← countGood]
  let P := fun σ : Equiv.Perm (Fin n) => (∀ i, σ i ≠ i) ∧ (∀ i j : Fin n, j.val = i.val + 1 → far (σ i) (σ j))
  change (Finset.univ.filter P).card = _
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine { toFun := fun σ => ⟨σ.val, σ.val.injective, ?_, σ.property.2⟩
           invFun := fun f => ⟨Equiv.ofBijective f.val (Finite.injective_iff_bijective.mp f.property.1), ?_⟩
           left_inv := fun σ => Subtype.ext (Equiv.ext (fun _ => rfl))
           right_inv := fun f => Subtype.ext rfl }
  · intro i
    simpa [Fin.ext_iff] using σ.property.1 i
  · refine ⟨fun i e => (f.property.2.1 i).2.1 ?_, f.property.2.2⟩
    simpa using congrArg Fin.val e
