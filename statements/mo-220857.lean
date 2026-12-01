import Mathlib

/-! # Finding closest set of K disjoint hyperspheres to a point in ℝⁿ with uniform radius
https://mathoverflow.net/questions/220857

Tangency is allowed (the overlap test uses a strict inequality). Scan the distinct
center distances, testing each induced conflict graph for independent K-subsets.
-/
namespace OMA.S_mo_220857

abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Separated {n N : ℕ} (c : Fin N → Point n) (r : ℝ) (s : Finset (Fin N)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2*r ≤ dist (c i) (c j)

noncomputable def choices {n N : ℕ} (c : Fin N → Point n) (p : Point n)
    (r : ℝ) (K : ℕ) (t : ℝ) : Finset (Finset (Fin N)) := by
  classical
  exact ((Finset.univ.filter (fun i => dist (c i) p ≤ t)).powersetCard K).filter (Separated c r)

noncomputable def levels {n N : ℕ} (c : Fin N → Point n) (p : Point n)
    (r : ℝ) (K : ℕ) : Finset ℝ := by
  classical
  exact (Finset.univ.image (fun i => dist (c i) p)).filter (fun t => (choices c p r K t).Nonempty)

theorem main : ∀ (n N K : ℕ), 0 < n → 0 < K → K ≤ N →
    ∀ (c : Fin N → Point n) (p : Point n) (r : ℝ), 0 < r →
    ((levels c p r K).Nonempty ↔ ∃ s : Finset (Fin N), s.card = K ∧ Separated c r s) ∧
    ∀ h : (levels c p r K).Nonempty,
      let t := (levels c p r K).min' h
      (choices c p r K t).Nonempty ∧
      ∀ s ∈ choices c p r K t, ∃ hs : s.Nonempty,
        s.card = K ∧ Separated c r s ∧ s.sup' hs (fun i => dist (c i) p) = t ∧
        ∀ (a : Finset (Fin N)) (ha : a.Nonempty), a.card = K → Separated c r a →
          t ≤ a.sup' ha (fun i => dist (c i) p) := by sorry

end OMA.S_mo_220857
