import Mathlib

/-!
# Drinfeld module whose exponential function has infinitely many zero coefficients
[Source](https://mathoverflow.net/questions/410490)
-/

namespace OMA.S_mo_410490

open Classical in
noncomputable def expSeries {F : Type*} [Field F] [Fintype F]
    (c : ℕ → RatFunc F) : PowerSeries (RatFunc F) :=
  PowerSeries.mk fun k =>
    if h : ∃ n : ℕ, k = (Fintype.card F) ^ n then c (Classical.choose h) else 0

noncomputable def IsDrinfeldExp {F : Type*} [Field F] [Fintype F]
    {r : ℕ} (g : Fin r → Polynomial F) (c : ℕ → RatFunc F) : Prop :=
  c 0 = 1 ∧
  PowerSeries.rescale (RatFunc.X : RatFunc F) (expSeries c) =
    PowerSeries.C (RatFunc.X : RatFunc F) * expSeries c +
      ∑ i : Fin r,
        PowerSeries.C (algebraMap (Polynomial F) (RatFunc F) (g i)) *
          (expSeries c) ^ ((Fintype.card F) ^ (i.1 + 1))

theorem main :
    ∀ (F : Type*) [Field F] [Fintype F],
      ∃ (r : ℕ) (hr : 0 < r) (g : Fin r → Polynomial F),
        g ⟨r - 1, Nat.sub_lt hr Nat.zero_lt_one⟩ ≠ 0 ∧
        (∃! c : ℕ → RatFunc F, IsDrinfeldExp g c) ∧
        (∀ c : ℕ → RatFunc F, IsDrinfeldExp g c → Set.Infinite {n : ℕ | c n = 0}) := by
  sorry

end OMA.S_mo_410490
