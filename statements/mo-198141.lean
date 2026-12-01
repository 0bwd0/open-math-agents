import Mathlib

/-!
# Ticket lottery -- distributing $n$ tickets among $N$ people fairly
[Source](https://mathoverflow.net/questions/198141)
-/

namespace OMA.S_mo_198141

/-- A group `G` occupies the contiguous block of positions `[a, a + G.card)` under `π`. -/
abbrev GroupStartsAt {N : ℕ} (G : Finset (Fin N)) (π : Equiv.Perm (Fin N)) (a : ℕ) : Prop :=
  ∀ x : Fin N, x ∈ G ↔ a ≤ (π x).val ∧ (π x).val < a + G.card

/-- A probability distribution `w` on linear orders of `Fin N` is a fair consecutive ordering
for a partition `P` of `Fin N` into groups if every person has probability `1 / N` of occupying
each position and every group in `P` appears in consecutive positions in every ordering with
nonzero probability. -/
def IsFairConsecutiveOrder {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N)))
    (w : Equiv.Perm (Fin N) → ℝ) : Prop :=
  (∀ π, 0 ≤ w π) ∧
  (∑ π, w π = 1) ∧
  (∀ π, w π ≠ 0 → ∀ G ∈ P.parts, ∃ a : ℕ, GroupStartsAt G π a) ∧
  (∀ x j : Fin N, (∑ π ∈ Finset.univ.filter (fun π => π x = j), w π) = 1 / (N : ℝ))

theorem main :
    ∀ (N : ℕ), 0 < N →
    ∀ (P : Finpartition (Finset.univ : Finset (Fin N))) (w : Equiv.Perm (Fin N) → ℝ),
      IsFairConsecutiveOrder P w →
      ∀ G ∈ P.parts,
        G.card ∣ N ∧
        ∀ a : ℕ, a < N →
          (∑ π ∈ Finset.univ.filter (fun π => GroupStartsAt G π a), w π) =
            if G.card ∣ a then (G.card : ℝ) / (N : ℝ) else 0 := by
  sorry

end OMA.S_mo_198141
