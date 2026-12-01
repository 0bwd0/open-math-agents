import Mathlib

/-! # How large a subset of a finite vector space can determine all determinants?
https://mathoverflow.net/questions/346972

An exact (exponential-size) inclusion-exclusion formula. The index r counts deleted vectors.
-/
namespace OMA.S_mo_346972
open Finset
abbrev V (K : Type*) (d : ℕ) := Fin d → K
abbrev Mat (K : Type*) (d : ℕ) := Matrix (Fin d) (Fin d) K
noncomputable def cols {K : Type*} {d : ℕ} (A : Mat K d) : Finset (V K d) := by
  classical exact univ.image (fun j i => A i j)
noncomputable def fiber {K : Type*} [Field K] [Fintype K] (d : ℕ) (a : K) : Finset (Mat K d) := by
  classical exact univ.filter (fun A => A.det = a)
noncomputable def score {K : Type*} [Field K] [Fintype K] (d r : ℕ) (a : K) : ℤ := by
  classical exact ∑ T ∈ (fiber d a).powerset, (-1 : ℤ)^T.card * ((Fintype.card K ^ d - (T.biUnion cols).card).choose r : ℕ)
noncomputable def answer (K : Type*) [Field K] [Fintype K] (d : ℕ) : ℕ := by
  classical exact (range (Fintype.card K ^ d + 1)).sup (fun r => if ∃ a : K, score d r a ≠ 0 then Fintype.card K ^ d - r else 0)
def misses {K : Type*} [Field K] {d : ℕ} (P : Finset (V K d)) : Prop :=
  ∃ a : K, ¬ ∃ A : Mat K d, (∀ j, (fun i => A i j) ∈ P) ∧ A.det = a
theorem main : ∀ (K : Type*) [Field K] [Fintype K] (d : ℕ), 0 < d →
    IsGreatest {n : ℕ | ∃ P : Finset (V K d), misses P ∧ P.card = n} (answer K d) := by sorry
end OMA.S_mo_346972
