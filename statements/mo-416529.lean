import Mathlib

/-! # Is identifying the best in randomly chosen n elements equivalent to identifying one from the best half of randomly chosen 2n elements?
https://mathoverflow.net/questions/416529

A kernel on a numbered finite universe gives the conditional law of the output given the uniformly sampled subset. The error estimate uses the average least successful score and the average sample maximum; it does not require knowing either kernel.
-/
namespace OMA.S_mo_416529
abbrev Kernel (N : ℕ) := Finset (Fin N) → Fin N → ℝ
def samples (N k : ℕ) := (Finset.univ : Finset (Fin N)).powersetCard k
def Law {N : ℕ} (k : ℕ) (p : Kernel N) : Prop := ∀ s ∈ samples N k,
  (∀ x, 0 ≤ p s x) ∧ (∑ x, p s x) = 1 ∧ (∀ x ∉ s, p s x = 0)
noncomputable def avg {N : ℕ} (k : ℕ) (g : Finset (Fin N) → ℝ) := (∑ s ∈ samples N k, g s) / (samples N k).card
noncomputable def mean {N : ℕ} (k : ℕ) (p : Kernel N) (g : Finset (Fin N) → Fin N → ℝ) := avg k (fun s => ∑ x, p s x * g s x)
noncomputable def success {N : ℕ} (k : ℕ) (p : Kernel N) (P : Finset (Fin N) → Fin N → Prop) := by
  classical exact mean k p (fun s x => if P s x then 1 else 0)
def best {N : ℕ} (f : Fin N → ℝ) (s : Finset (Fin N)) (x : Fin N) := ∀ y ∈ s, f y ≤ f x
noncomputable def upper {N : ℕ} (n : ℕ) (f : Fin N → ℝ) (s : Finset (Fin N)) (x : Fin N) : Prop := n ≤ (s.filter fun y => f y < f x).card
def valid {N : ℕ} (n : ℕ) (δ : ℝ) (f : Fin N → ℝ) (p q : Kernel N) :=
  0 < n ∧ 2*n ≤ N ∧ 0 < δ ∧ δ < 1 ∧ (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ Law n p ∧ Law (2*n) q ∧
  1-δ ≤ success n p (best f) ∧ 1-δ ≤ success (2*n) q (upper n f)
noncomputable def ceiling {N : ℕ} (f : Fin N → ℝ) (s : Finset (Fin N)) := (insert 0 (s.image f)).max' (Finset.insert_nonempty ..)
noncomputable def floorScore {N : ℕ} (f : Fin N → ℝ) (P : Finset (Fin N) → Fin N → Prop) (s : Finset (Fin N)) : ℝ := by
  classical exact (insert 1 ((s.filter (P s)).image f)).min' (Finset.insert_nonempty ..)

theorem main :
    (¬ ∀ (N n : ℕ) (δ : ℝ) (f : Fin N → ℝ) (p q : Kernel N), valid n δ f p q →
      mean n p (fun _ => f) = mean (2*n) q (fun _ => f)) ∧
    (∀ (N n : ℕ) (δ : ℝ) (f : Fin N → ℝ) (p q : Kernel N), valid n δ f p q →
      |mean n p (fun _ => f) - mean (2*n) q (fun _ => f)| ≤ δ + max
        (avg n (ceiling f) - avg (2*n) (floorScore f (upper n f)))
        (avg (2*n) (ceiling f) - avg n (floorScore f (best f)))) := by sorry
end OMA.S_mo_416529
