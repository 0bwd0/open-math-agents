import Mathlib

/-! # Can a Feynman graph be an empty set?
https://mathoverflow.net/questions/479255

Levels and slots are numbered from zero. The bijections of the separate projections
are onto their respective images, which must partition the remaining vertices.
-/
namespace OMA.S_mo_479255

abbrev Leg {p : ℕ} (m : Fin p → ℕ) := Σ k, Fin (m k)
abbrev V {p : ℕ} {m : Fin p → ℕ} (E : Finset (Leg m)) := {v : Leg m // v ∉ E}
abbrev Lines {p : ℕ} {m : Fin p → ℕ} (E : Finset (Leg m)) := Finset (V E × V E)

def endpoint {p : ℕ} {m : Fin p → ℕ} {E : Finset (Leg m)} (L : Lines E)
    (a : L × Bool) : V E := if a.2 then a.1.val.2 else a.1.val.1

def graph {p : ℕ} {m : Fin p → ℕ} {E : Finset (Leg m)} (L : Lines E) : Prop :=
  (∀ e ∈ L, e.1.val.1 < e.2.val.1) ∧ Function.Bijective (endpoint L)

def removed : Finset (Leg (fun _ : Fin 3 => 2)) := {⟨0,0⟩, ⟨1,0⟩}

theorem main : (∀ (p : ℕ) (_ : 0 < p) (m : Fin p → ℕ) (_ : ∀ k, 0 < m k)
    (E : Finset (Leg m)) (_ : Nonempty (V E)),
    (∀ L : Lines E, Function.Bijective (endpoint L) ↔
      ∃ A B : Set (V E), Disjoint A B ∧ A ∪ B = Set.univ ∧
        Set.BijOn Prod.fst (L : Set (V E × V E)) A ∧
        Set.BijOn Prod.snd (L : Set (V E × V E)) B) ∧
    ¬ graph (∅ : Lines E) ∧
    ((Odd (Fintype.card (V E)) ∨ ∃ k : Fin p,
      Fintype.card (V E) < 2 * Fintype.card {v : V E // v.val.1 = k}) →
      IsEmpty {L : Lines E // graph L} ∧
      ∀ (w : Lines E → ℝ), ∀ [Fintype {L : Lines E // graph L}],
        (∑ G : {L : Lines E // graph L}, w G.val) = 0)) ∧
    (removed.filter (fun v => v.1 = 0)).card > (removed.filter (fun v => v.1 = 2)).card ∧
    ∃ L : Lines removed, graph L := by
  sorry
end OMA.S_mo_479255
