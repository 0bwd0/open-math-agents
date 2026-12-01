import Mathlib
/-! # Combining (generalized) Polya enumeration with invariant properties
https://mathoverflow.net/questions/463049
-/
namespace OMA.S_mo_463049

def move {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (k : G × H) (f : X → Y) : X → Y := fun x => k.2 • f (k.1⁻¹ • x)

def admissibleAction {G H X Y : Type*} [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (P : (X → Y) → Prop) (stable : ∀ k : G × H, ∀ f, P f → P (move k f)) : MulAction (G × H) {f // P f} where
  smul k f := ⟨move k f.val, stable k _ f.property⟩
  one_smul f := Subtype.ext (funext fun x => by change move (1 : G × H) f.val x = f.val x; simp [move])
  mul_smul a b f := Subtype.ext (funext fun x => by change move (a*b) f.val x = move a (move b f.val) x; simp [move, mul_smul])

open scoped Classical in
theorem main : ∀ (G H X Y : Type*) [Fintype G] [Fintype H] [Fintype X] [Fintype Y]
    [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (P : (X → Y) → Prop) (stable : ∀ k : G × H, ∀ f, P f → P (move k f)),
    letI := admissibleAction P stable
    Nat.card (Quotient (MulAction.orbitRel (G × H) {f // P f})) =
      (∑ k : G × H, ∑ f : X → Y,
        if P f ∧ (∀ x, f (k.1 • x) = k.2 • f x) then 1 else 0) / Fintype.card (G × H) := by sorry
end OMA.S_mo_463049
