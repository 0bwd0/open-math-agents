import Mathlib
/-! # Number of standard Young tableaux with fixed corner entry
https://mathoverflow.net/questions/160791
-/
namespace OMA.S_mo_160791
abbrev Box := ℕ × ℕ
/-- The boxes weakly northwest of a box form the Young diagram condition. -/
def Diagram (s : Finset Box) : Prop :=
  ∀ a ∈ s, ∀ i ≤ a.1, ∀ j ≤ a.2, (i,j) ∈ s
/-- A box precedes another when it is immediately comparable in a row or column. -/
def Precedes (a b : Box) : Prop :=
  (a.1 = b.1 ∧ a.2 < b.2) ∨ (a.2 = b.2 ∧ a.1 < b.1)
noncomputable def Corners (s : Finset Box) := by
  classical
  exact s.filter (fun a => ∀ b ∈ s, ¬ Precedes a b)
/-- A tableau is listed by boxes in decreasing order of their entries. -/
noncomputable def tabs (s : Finset Box) (c : Box) (d : ℕ) : Finset (List Box) := by
  classical
  exact s.toList.permutations.toFinset.filter
    (fun l => l.Pairwise (fun a b => ¬ Precedes a b) ∧ l[d]? = some c)
theorem main : ∀ (s : Finset Box) (c : Box) (d : ℕ), Diagram s → c ∈ Corners s → d+1 < s.card →
    (tabs s c (d+1)).card = ∑ b ∈ (Corners s).erase c, (tabs (s.erase b) c d).card := by sorry
end OMA.S_mo_160791
