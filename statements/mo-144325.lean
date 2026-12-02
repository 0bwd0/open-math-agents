import Mathlib

/-!
# Trace-zero subspaces and the shallow Hecke algebra in characteristic three

Source: https://mathoverflow.net/questions/144325
Question by paul Monsky, CC BY-SA. Formalization: @brentglasgow.

The series F is the reduction of q * product_(r >= 1) (1-q^r)^24.
Its coefficient of degree m is computed using only the first m factors.
The coefficient formula for T_n is the usual weight-12 formula; modulo 3,
all even integral weights give the same operator when n is prime to 3.
The integral closure and field trace are taken inside the fraction field
of F_3[[q]]. Stability under all the stated generators is equivalent to
stability under the shallow Hecke algebra they generate.
-/

open scoped BigOperators

namespace OMA.S_mo_144325

abbrev Series := PowerSeries (ZMod 3)
abbrev Ambient := FractionRing Series

/-- The mod-three discriminant series, defined by its Euler product. -/
noncomputable def F : Series :=
  PowerSeries.mk fun m => PowerSeries.coeff m
    (PowerSeries.X * ∏ j ∈ Finset.range m,
      (1 - (PowerSeries.X : Series) ^ (j + 1)) ^ 24)

/-- Substitution q -> q^N in F. -/
noncomputable def G (N : ℕ) : Series :=
  PowerSeries.mk fun m => if N ∣ m then PowerSeries.coeff (m / N) F else 0

/-- The natural embedding of formal power series in their fraction field. -/
noncomputable def embed (a : Series) : Ambient := algebraMap Series Ambient a

/-- The rational function field F_3(G). -/
noncomputable def Base (N : ℕ) : IntermediateField (ZMod 3) Ambient :=
  IntermediateField.adjoin (ZMod 3) {embed (G N)}

/-- The field F_3(G)(F). -/
noncomputable def Extension (N : ℕ) : IntermediateField (Base N) Ambient :=
  IntermediateField.adjoin (Base N) {embed F}

/-- Elements of the integral closure with field trace zero. -/
def TraceZero (N : ℕ) (a : Series) : Prop :=
  IsIntegral (Algebra.adjoin (ZMod 3) ({embed (G N)} : Set Ambient)) (embed a) ∧
    ∃ h : embed a ∈ Extension N,
      Algebra.trace (Base N) (Extension N) ⟨embed a, h⟩ = 0

/-- The formal Hecke operator on q-expansions (away from characteristic 3). -/
noncomputable def hecke (n : ℕ) (a : Series) : Series :=
  PowerSeries.mk fun m => ∑ d ∈ (Nat.gcd n m).divisors,
    (d : ZMod 3) ^ 11 * PowerSeries.coeff (n * m / d ^ 2) a

/-- Monsky's main stability question, for every prime level other than 3. -/
theorem main : ∀ N : ℕ, N.Prime → N ≠ 3 →
    ∀ n : ℕ, 0 < n → Nat.Coprime n (3 * N) →
      ∀ a : Series, TraceZero N a → TraceZero N (hecke n a) := by
  sorry

end OMA.S_mo_144325