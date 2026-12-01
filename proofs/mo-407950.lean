import OMAStatements.S_mo_407950
import Mathlib

open OMA.S_mo_407950
namespace Counting
abbrev Ix (n : ℕ) := Fin (n / 3)
abbrev Triple (n : ℕ) := Ix n × Ix n × Ix n
private def idx {n : ℕ} (i : Ix n) (k : Fin 3) : Fin n := ⟨3 * i.val + k.val, by have hi := i.isLt; have hk := k.isLt; omega⟩
private def enc {n : ℕ} (t : Triple n) : Clause n :=
  ((idx t.1 0,true),(idx t.2.1 1,true),(idx t.2.2 2,true))
private def test {n : ℕ} (t : Triple n) (i : Fin n) : Bool :=
  decide (i ≠ idx t.1 0 ∧ i ≠ idx t.2.1 1 ∧ i ≠ idx t.2.2 2)
private theorem hits {n : ℕ} (t u : Triple n) : Holds (test t) (enc u) ↔ u ≠ t := by
  rcases t with ⟨a,b,c⟩
  rcases u with ⟨x,y,z⟩
  simp [Holds, test, enc, idx, Fin.ext_iff, Prod.mk.injEq] <;> omega
private def form {n : ℕ} (s : Finset (Triple n)) := s.image enc
private theorem probe {n : ℕ} (t : Triple n) (s : Finset (Triple n)) : test t ∈ models (form s) ↔ t ∉ s := by
  change (∀ c ∈ form s, Holds (test t) c) ↔ _
  constructor
  · intro h ht
    have hc : enc t ∈ form s := Finset.mem_image.mpr ⟨t, ht, rfl⟩
    have hh := h (enc t) hc
    exact (hits t t).mp hh rfl
  · intro h c hc
    rcases Finset.mem_image.mp hc with ⟨u, hu, rfl⟩
    apply (hits t u).mpr
    intro e
    apply h
    exact e ▸ hu
private theorem inj {n : ℕ} : Function.Injective (fun s : Finset (Triple n) => models (form s)) := by
  intro s r h
  ext t
  change models (form s) = models (form r) at h
  have e : test t ∈ models (form s) ↔ test t ∈ models (form r) := by rw [h]
  simpa only [probe, not_iff_not] using e
end Counting
open Counting
theorem OMA.solution : type_of% @OMA.S_mo_407950.main := by
  classical
  intro n hn
  let U := Finset.univ.image (@models n)
  let f (s : Finset (Triple n)) : ↥U := ⟨models (form s), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hi : Function.Injective f := fun _ _ h => inj (congrArg Subtype.val h)
  have lo := Fintype.card_le_of_injective f hi
  have up : U.card ≤ (Finset.univ : Finset (Finset (Clause n))).card := Finset.card_image_le
  change _ ≤ U.card ∧ U.card ≤ _
  constructor
  · simpa [Triple, Ix, Fintype.card_finset, Fintype.card_prod, pow_succ, mul_assoc] using lo
  · calc
      _ ≤ _ := up
      _ = _ := by simp [Clause, Lit, Fintype.card_finset, Fintype.card_prod, pow_succ, mul_comm, mul_left_comm, mul_assoc]
