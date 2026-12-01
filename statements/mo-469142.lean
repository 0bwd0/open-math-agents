import Mathlib

/-! # Some ideas about parking functions and integer partitions
https://mathoverflow.net/questions/469142 -/
namespace OMA.S_mo_469142

def words (m : ℕ) : ℕ → Finset (List (Fin m))
  | 0 => {[]}
  | n+1 => Finset.univ.biUnion fun a => (words m n).image (List.cons a)

def allowed {m : ℕ} (sep : Bool) : Option (Fin m) → List (Fin m) → Prop
  | _, [] => True
  | p, a :: w => (sep = false ∨ p ≠ some a) ∧ allowed sep (some a) w

noncomputable def counted {m : ℕ} (sep : Bool) (n : ℕ) (c : Fin m → ℕ) (p : Option (Fin m)) := by
  classical
  exact (words m n).filter fun w => (∀ i, w.count i = c i) ∧ allowed sep p w

def remOne {m : ℕ} (c : Fin m → ℕ) (a i : Fin m) := if a = i then c i - 1 else c i

def ways {m : ℕ} (sep : Bool) : ℕ → (Fin m → ℕ) → Option (Fin m) → ℕ
  | 0, c, _ => if ∀ i, c i = 0 then 1 else 0
  | n+1, c, p => ∑ a : Fin m, if 0 < c a ∧ (sep = false ∨ p ≠ some a) then ways sep n (remOne c a) (some a) else 0

def distinctTypes (n m : ℕ) := (Finset.univ : Finset (Fin m → Fin (n+1))).filter fun c =>
  StrictAnti c ∧ (∀ i, 0 < (c i).val) ∧ ∑ i, (c i).val = n

theorem main : (∀ (n m : ℕ) (c : Fin m → ℕ), 0 < m → Antitone c → (∀ i, 0 < c i) → (∑ i, c i) = n →
    (counted true n c none).card = ways true n c none) ∧
  (∀ n : ℕ, 0 < n → (∑ m ∈ Finset.Icc 1 n, ∑ c ∈ distinctTypes n m, (counted false n (fun i => (c i).val) none).card) =
    ∑ m ∈ Finset.Icc 1 n, ∑ c ∈ distinctTypes n m, ways false n (fun i => (c i).val) none) := by sorry

end OMA.S_mo_469142
