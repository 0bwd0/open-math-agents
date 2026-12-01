import Mathlib

/-! # Linear complementarity problem: principal pivoting algorithm
https://mathoverflow.net/questions/77390 -/
namespace OMA.S_mo_77390
open Matrix
abbrev Vec (n : ℕ) := Fin n → ℝ

def Sol {n} (M : Matrix (Fin n) (Fin n) ℝ) (q z : Vec n) : Prop :=
  ∀ i, 0 ≤ z i ∧ 0 ≤ (M.mulVec z + q) i ∧ z i * (M.mulVec z + q) i = 0

/- The tableau is represented in original coordinates at the current drive value.
`none` denotes Step 1; `some r` denotes Step 2 driving z_r. The direction is the
tableau column: increase z_r at unit speed fixing all other nonbasics. -/
def Direction {n} (M : Matrix (Fin n) (Fin n) ℝ) (a : Set (Fin n)) (r : Fin n) (d : Vec n) : Prop :=
  d r = 1 ∧ (∀ i, i ∉ a → i ≠ r → d i = 0) ∧ (∀ i ∈ a, M.mulVec d i = 0)

noncomputable def advance {n} (z d : Vec n) (t : ℝ) : Vec n := fun i => z i + t * d i

def Ratio {n} (M : Matrix (Fin n) (Fin n) ℝ) (q z d : Vec n) (a : Set (Fin n)) (r s : Fin n) (t : ℝ) : Prop :=
  (s = r ∧ 0 < M.mulVec d r ∧ t = -(M.mulVec z + q) r / M.mulVec d r) ∨
  (s ∈ a ∧ d s < 0 ∧ t = -z s / d s)

def Block {n} (M : Matrix (Fin n) (Fin n) ℝ) (q z d : Vec n) (a : Set (Fin n)) (r s : Fin n) (t : ℝ) : Prop :=
  Ratio M q z d a r s t ∧ (∀ j u, Ratio M q z d a r j u → t ≤ u) ∧
    (Ratio M q z d a r r t → s = r)

inductive Run {n} (M : Matrix (Fin n) (Fin n) ℝ) (q : Vec n) : Set (Fin n) → Option (Fin n) → Vec n → Prop where
  | init : Run M q ∅ none 0
  | select {a r z} : Run M q a none z → r ∉ a → (M.mulVec z + q) r < 0 →
      (∀ j, j ∉ a → (M.mulVec z + q) r ≤ (M.mulVec z + q) j) → Run M q a (some r) z
  | finish {a r z d t} : Run M q a (some r) z → Direction M a r d → Block M q z d a r r t →
      Run M q (insert r a) none (advance z d t)
  | release {a r s z d t} : Run M q a (some r) z → Direction M a r d → s ≠ r → Block M q z d a r s t →
      Run M q (a \ {s}) (some r) (advance z d t)

noncomputable def exampleM : Matrix (Fin 3) (Fin 3) ℝ := !![60,26,37;26,36,29;37,29,30]

theorem main : (∀ (n : ℕ), 0 < n → ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.IsSymm → M.PosSemidef →
    ∀ (q z : Vec n) (a : Set (Fin n)), Run M q a none z →
    (∀ i, i ∉ a → 0 ≤ (M.mulVec z + q) i) → Sol M q z) ∧
    Sol exampleM (fun _ => -1) ![0, 1/239, 7/239] ∧
    ¬ ∃ z : Vec 3, Run exampleM (fun _ => -1) Set.univ none z := by sorry
end OMA.S_mo_77390
