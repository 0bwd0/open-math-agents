import OMAStatements.S_mo_70812
import Mathlib

namespace OMA.W225

open Function

noncomputable def G1 (f : ℕ → ℕ → ℕ → ℕ → ENNReal) (p : ℕ × ℕ × ℕ) : ENNReal :=
  if 2 * p.2.2 ≤ p.1 + p.2.1 then f p.1 p.2.1 p.2.2 (p.1 + p.2.1 - 2 * p.2.2) else 0

noncomputable def G2 (f : ℕ → ℕ → ℕ → ℕ → ENNReal) (q : ℕ × ℕ × ℕ) : ENNReal :=
  if q.2.2 ≤ 2 * q.2.1 + q.1 then f q.2.2 (2 * q.2.1 + q.1 - q.2.2) q.2.1 q.1 else 0

def S1 : Set (ℕ × ℕ × ℕ) := {p | 2 * p.2.2 ≤ p.1 + p.2.1}
def S2 : Set (ℕ × ℕ × ℕ) := {q | q.2.2 ≤ 2 * q.2.1 + q.1}

def E : S1 ≃ S2 where
  toFun p := ⟨(p.1.1 + p.1.2.1 - 2 * p.1.2.2, p.1.2.2, p.1.1), by
    have := p.2; simp only [S1, S2, Set.mem_ofPred_eq] at this ⊢; omega⟩
  invFun q := ⟨(q.1.2.2, 2 * q.1.2.1 + q.1.1 - q.1.2.2, q.1.2.1), by
    have := q.2; simp only [S1, S2, Set.mem_ofPred_eq] at this ⊢; omega⟩
  left_inv p := by
    obtain ⟨⟨n, m, μ⟩, h⟩ := p
    simp only [S1, Set.mem_ofPred_eq] at h
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    simp only [true_and, and_true]
    omega
  right_inv q := by
    obtain ⟨⟨l, μ, n⟩, h⟩ := q
    simp only [S2, Set.mem_ofPred_eq] at h
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    simp only [true_and, and_true]
    omega

theorem key (f : ℕ → ℕ → ℕ → ℕ → ENNReal) : ∑' p, G1 f p = ∑' q, G2 f q := by
  have h1 : support (G1 f) ⊆ S1 := by
    intro p hp
    by_contra h
    apply hp
    simp only [G1, S1, Set.mem_ofPred_eq] at h ⊢
    simp [h]
  have h2 : support (G2 f) ⊆ S2 := by
    intro p hp
    by_contra h
    apply hp
    simp only [G2, S2, Set.mem_ofPred_eq] at h ⊢
    simp [h]
  rw [← tsum_subtype_eq_of_support_subset h1, ← tsum_subtype_eq_of_support_subset h2,
    ← E.tsum_eq]
  congr 1
  funext p
  obtain ⟨⟨n, m, μ⟩, h⟩ := p
  simp only [S1, Set.mem_ofPred_eq] at h
  show G1 f (n, m, μ) = G2 f (n + m - 2 * μ, μ, n)
  unfold G1 G2
  rw [if_pos h, if_pos (by dsimp only; omega)]
  congr 1
  dsimp only
  omega

end OMA.W225

theorem OMA.solution : type_of% @OMA.S_mo_70812.main := by
  intro f
  have L : (∑' n : ℕ, ∑' m : ℕ, ∑ μ ∈ Finset.range ((m + n) / 2 + 1), f n m μ (n + m - 2 * μ))
      = ∑' p, OMA.W225.G1 f p := by
    rw [ENNReal.tsum_prod']
    congr 1; funext n
    rw [ENNReal.tsum_prod']
    congr 1; funext m
    rw [tsum_eq_sum (s := Finset.range ((m + n) / 2 + 1))]
    · apply Finset.sum_congr rfl
      intro μ hμ
      simp only [Finset.mem_range] at hμ
      simp only [OMA.W225.G1]
      split_ifs with hh
      · rfl
      · exfalso; omega
    · intro μ hμ
      simp only [Finset.mem_range] at hμ
      simp only [OMA.W225.G1]
      split_ifs with hh
      · exfalso; omega
      · rfl
  have R : (∑' l : ℕ, ∑' μ : ℕ, ∑ n ∈ Finset.range (2 * μ + l + 1), f n (2 * μ + l - n) μ l)
      = ∑' q, OMA.W225.G2 f q := by
    rw [ENNReal.tsum_prod']
    congr 1; funext l
    rw [ENNReal.tsum_prod']
    congr 1; funext μ
    rw [tsum_eq_sum (s := Finset.range (2 * μ + l + 1))]
    · apply Finset.sum_congr rfl
      intro n hn
      simp only [Finset.mem_range] at hn
      simp only [OMA.W225.G2]
      split_ifs with hh
      · rfl
      · exfalso; omega
    · intro n hn
      simp only [Finset.mem_range] at hn
      simp only [OMA.W225.G2]
      split_ifs with hh
      · exfalso; omega
      · rfl
  rw [L, R]
  exact OMA.W225.key f

