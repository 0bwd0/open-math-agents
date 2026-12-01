import Mathlib
/-! # How to detect covering graphs
https://mathoverflow.net/questions/291886

For finite simple undirected graphs, exhaustively search vertex labelings. A successful
labeling gives the base graph on the used labels and the projection onto it.
-/
namespace OMA.S_mo_291886
abbrev V (n : Nat) := Fin n
def Cover {A B : Type} (G : SimpleGraph A) (C : SimpleGraph B) (f : A → B) : Prop :=
 Function.Surjective f ∧ ¬ Function.Injective f ∧
 (∀ x y, G.Adj x y → C.Adj (f x) (f y)) ∧
 ∀ x b, C.Adj (f x) b → ∃! y, G.Adj x y ∧ f y = b

def base {n} (G : SimpleGraph (V n)) (f : V n → V n) : SimpleGraph (Set.range f) where
 Adj a b := a.val ≠ b.val ∧ ∃ x y, G.Adj x y ∧ f x = a.val ∧ f y = b.val
 symm := ⟨by rintro a b ⟨hne,x,y,h,hx,hy⟩; exact ⟨hne.symm,y,x,h.symm,hy,hx⟩⟩
 loopless := ⟨fun _ h => h.1 rfl⟩
def label {n} (f : V n → V n) (x : V n) : Set.range f := ⟨f x,x,rfl⟩
def Good {n} (G : SimpleGraph (V n)) (f : V n → V n) : Prop :=
 (∃ x y, x ≠ y ∧ f x = f y) ∧ (∀ x y, G.Adj x y → f x ≠ f y) ∧
 ∀ x u v, G.Adj u v → f u = f x → ∃! y, G.Adj x y ∧ f y = f v
instance {n} (G : SimpleGraph (V n)) [DecidableRel G.Adj] (f : V n → V n) : Decidable (Good G f) := by
 unfold Good ExistsUnique
 dsimp only
 infer_instance
def maps (n : Nat) : (k : Nat) → List (Fin k → Fin n)
 | 0 => [default]
 | k+1 => (List.finRange n).flatMap fun a => (maps n k).map (Fin.cons a)
def detect {n} (G : SimpleGraph (V n)) [DecidableRel G.Adj] := (maps n n).find? fun f => decide (Good G f)
theorem main : ∀ {n} (G : SimpleGraph (V n)) [DecidableRel G.Adj],
 (∀ f, detect G = some f → Cover G (base G f) (label f)) ∧
 (detect G = none ↔ ¬ ∃ (B : Type) (C : SimpleGraph B) (p : V n → B), Cover G C p) := by sorry
end OMA.S_mo_291886
