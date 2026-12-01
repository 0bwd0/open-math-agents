import Mathlib

/-! Distributive law of the non-empty list comonad over the non-empty list monad
https://mathoverflow.net/questions/455373 -/
namespace OMA.S_mo_455373

abbrev L (α : Type) := α × List α
def lm {α β : Type} (f : α → β) (v : L α) : L β := (f v.1, v.2.map f)
def one {α : Type} (x : α) : L α := (x, [])
def join {α : Type} (x : L (L α)) : L α := (x.1.1, x.1.2 ++ x.2.flatMap (fun v => v.1 :: v.2))
def suffix {α : Type} : List α → List (L α)
| [] => []
| a :: t => (a,t) :: suffix t
def dup {α : Type} (x : L α) : L (L α) := (x, suffix x.2)

structure Mixed (M : Type → Type) (m : ∀ {α β : Type}, (α → β) → M α → M β)
    (η : ∀ {α : Type}, α → M α) (μ : ∀ {α : Type}, M (M α) → M α) where
  law : ∀ {α}, L (M α) → M (L α)
  natural : ∀ {α β} (f : α → β) x, m (lm f) (law x) = law (lm (m f) x)
  unitLaw : ∀ {α} (x : L α), law (lm η x) = η x
  multLaw : ∀ {α} (x : L (M (M α))), law (lm μ x) = μ (m law (law x))
  counit : ∀ {α} (x : L (M α)), m Prod.fst (law x) = x.1
  comult : ∀ {α} (x : L (M α)), m dup (law x) = law (lm law (dup x))

abbrev P (α : Type) := {s : Set α // s.Nonempty}
def pm {α β} (f : α → β) (s : P α) : P β := ⟨f '' s.val, s.property.image f⟩
def po {α} (a : α) : P α := ⟨{a}, Set.singleton_nonempty _⟩
def pj {α} (s : P (P α)) : P α := ⟨{a | ∃ t ∈ s.val, a ∈ t.val}, by
  obtain ⟨t, ht⟩ := s.property
  obtain ⟨a, ha⟩ := t.property
  exact ⟨a,t,ht,ha⟩⟩

theorem main : Nonempty (Mixed L (@lm) (@one) (@join)) ∧ ¬ Nonempty (Mixed P (@pm) (@po) (@pj)) := by sorry
end OMA.S_mo_455373
