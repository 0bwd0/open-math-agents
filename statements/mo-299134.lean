import Mathlib

/-! # On the compactification of partial semigroups
https://mathoverflow.net/questions/299134

For discrete carriers we use the compact Hausdorff space of ultrafilters as β,
with canonical embedding `pure`. `I` uses the domains in the inherited operation
on `Idiamond`, regarded as subsets of the ambient Cartesian power.
-/
namespace OMA.S_mo_299134

structure PartialOp (S : Type) where
  mul : S → S → S → Prop
  functional : ∀ {a b x y}, mul a b x → mul a b y → x = y
  assoc : ∀ a b c z, (∃ t, mul a b t ∧ mul t c z) ↔ ∃ u, mul b c u ∧ mul a u z

def phi {S : Type} (r : S → S → S → Prop) (x : S) : Set S := {y | ∃ z, r x y z}

def Adeq {S : Type} (r : S → S → S → Prop) (A : Set S) : Prop :=
  ∀ F : Finset S, (∀ x ∈ F, x ∈ A) → ∃ y ∈ A, ∀ x ∈ F, y ∈ phi r x

def SubAdeq {S : Type} (r : S → S → S → Prop) (A B : Set S) : Prop :=
  A ⊆ B ∧ (∀ x ∈ A, ∀ y ∈ A, ∀ z, r x y z → z ∈ A) ∧ Adeq r A ∧
  ∀ F : Finset S, (∀ x ∈ F, x ∈ B) → ∃ H : Finset S, (∀ x ∈ H, x ∈ A) ∧
    ∀ y ∈ A, (∀ x ∈ H, y ∈ phi r x) → ∀ x ∈ F, y ∈ phi r x

def ProdOp {S : Type} (p : PartialOp S) (l : ℕ) (x y z : Fin l → S) : Prop :=
  ∀ i, p.mul (x i) (y i) (z i)

def delta {S : Type} (p : PartialOp S) : Set (Ultrafilter S) :=
  ⋂ x : S, closure (pure '' phi p.mul x)

def I {S : Type} (p : PartialOp S) (l : ℕ) (Idiamond : Set (Fin l → S)) : Set (Ultrafilter (Fin l → S)) :=
  ⋂ x ∈ Idiamond, closure (pure '' (Idiamond ∩ phi (ProdOp p l) x))

def Config {S : Type} (p : PartialOp S) (l : ℕ) (E J : Set (Fin l → S)) : Prop :=
  SubAdeq (ProdOp p l) E Set.univ ∧ (∀ a : S, (fun _ => a) ∈ E) ∧
  SubAdeq (ProdOp p l) J E ∧ ∀ x ∈ E, ∀ y ∈ E, ∀ z, ProdOp p l x y z → (x ∈ J ∨ y ∈ J) → z ∈ J

theorem main : (∀ l : ℕ, 0 < l → ¬ (∀ (S : Type) (p : PartialOp S) (E Idiamond : Set (Fin l → S)),
    Adeq p.mul Set.univ → Config p l E Idiamond → pure '' Idiamond ⊆ I p l Idiamond)) ∧
  (∀ (S : Type) (p : PartialOp S), (pure ⁻¹' delta p = ⋂ x, phi p.mul x) ∧
    (Set.range pure ⊆ delta p ↔ ∀ x y, ∃ z, p.mul x y z)) := by sorry
end OMA.S_mo_299134
