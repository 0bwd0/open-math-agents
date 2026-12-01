import Mathlib

/-!
Source: https://mathoverflow.net/questions/273528

Does the character support have a power-law lower bound? The field K is an
algebraic closure of the rationals. A character is a group homomorphism into
its units, and a Galois automorphism acts by composition on character values.
The groups and character sets vary with the index. The Vinogradov lower
bounds use positive constants independent of the index. The finite set of
values is fixed throughout the sequence, while every supported coefficient
is nonzero and may depend on the index. The proposed positive exponent may
depend on the sequence.
There was no posted answer on MathOverflow when this was formalized.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_273528

open Filter
abbrev K := AlgebraicClosure ℚ
abbrev Character (A : Type) [CommGroup A] := A →* Kˣ

noncomputable def conjugate {A : Type} [CommGroup A] (σ : K ≃ₐ[ℚ] K) (χ : Character A) : Character A :=
  (Units.map σ.toRingEquiv.toMonoidHom).comp χ

theorem main : ∀ (G : ℕ → Type) [∀ i, CommGroup (G i)] [∀ i, Fintype (G i)]
    (S : ∀ i, Finset (Character (G i))) (ε : ℝ), 0 < ε →
    Tendsto (fun i => Fintype.card (G i)) atTop atTop →
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c * (Fintype.card (G i) : ℝ) ^ (1-ε) ≤
      Nat.card (Subgroup.closure (S i : Set (Character (G i))))) →
    (∀ i (σ : K ≃ₐ[ℚ] K) χ, χ ∈ S i → conjugate σ χ ∈ S i) →
    (∃ T : Finset K, ∀ i, ∃ a : Character (G i) → K, (∀ χ ∈ S i, a χ ≠ 0) ∧
      ∀ x : G i, (∑ χ ∈ S i, a χ * (χ x : K)) ∈ T) →
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ᶠ i in atTop, c * (Fintype.card (G i) : ℝ) ^ δ ≤
      (S i).card := by
  sorry

end OMA.S_mo_273528
