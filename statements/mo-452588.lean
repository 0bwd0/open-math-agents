import Mathlib
/-! # Projective dimension and certain subideals
https://mathoverflow.net/questions/452588

Hochster-formula model for edge ideals over the two-element field.
A binary simplicial chain is the subset of faces with coefficient one.
-/
namespace OMA.S_mo_452588
abbrev Vert (n : ℕ) := Finset (Fin n)
def faces {n} (E : Finset (Vert n)) (W : Vert n) (q : ℕ) :=
  (W.powersetCard q).filter (fun A => ∀ e ∈ E, ¬ e ⊆ A)
def bd {n} (E : Finset (Vert n)) (W : Vert n) (q : ℕ) (c : Finset (Vert n)) :=
  (faces E W q).filter (fun A => (c.filter (fun B => A ⊆ B)).card % 2 = 1)
def someFace {α} (s : Finset α) (p : α → Bool) : Bool := decide (∃ a ∈ s, p a = true)
/-- Nonvanishing of the multigraded ideal Betti number, by reduced homology
of the independence complex (including its augmented chain group). -/
def betti {n} (E : Finset (Vert n)) (W : Vert n) (i : ℕ) : Bool := Id.run do
  let q := W.card - i - 1
  return decide (i < W.card) && someFace (faces E W q).powerset (fun c =>
    (decide (q = 0) || decide (bd E W (q-1) c = ∅)) &&
    !someFace (faces E W (q+1)).powerset (fun b => decide (bd E W q b = c)))
/-- Projective dimension on a vertex set, obtained by maximizing the
homological indices in Hochster's formula. Only nonzero ideals are compared. -/
def pd {n} (E : Finset (Vert n)) (S : Vert n) : ℕ :=
  ((Finset.range (n+1)).filter (fun i => someFace S.powerset (fun W => betti E W i))).sup id
theorem main : ∀ (n : ℕ) (E : Finset (Vert n)) (S : Vert n),
    (∀ e ∈ E, e.card = 2) → S ⊂ Finset.univ → (∃ e ∈ E, e ⊆ S) →
    betti E Finset.univ (pd E Finset.univ) = true → pd E S < pd E Finset.univ := by sorry
end OMA.S_mo_452588
