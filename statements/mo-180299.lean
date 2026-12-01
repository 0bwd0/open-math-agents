import Mathlib
/-! # More 3-connected cubic graphs with all 2-factors of same cycle type?
https://mathoverflow.net/questions/180299

The symmetry question: the partition in this existence result has a single part.
Graphs are encoded by their neighbor lists. The flood from a vertex iteratively
adds its neighbors; `spans` tests connectivity by reachability in at most n steps.
-/
namespace OMA.S_mo_180299
abbrev Graph (n : ℕ) := Fin n → List (Fin n)
def flood {n} (g : Graph n) : ℕ → List (Fin n) → List (Fin n)
 | 0, s => s
 | k+1, s => let t := (s ++ s.flatMap g).eraseDups
             if t.length = s.length then t else flood g k t
def spans {n} (g : Graph n) (vs : List (Fin n)) : Bool :=
 match vs with
 | [] => true
 | v :: _ => vs.all fun w => w ∈ flood g n [v]
def survives {n} (g : Graph n) (d : List (Fin n)) : Bool :=
 spans (fun v => (g v).filter (fun w => !(d.contains w))) ((List.finRange n).filter (fun w => !(d.contains w)))
def matching {n} (g : Graph n) (f : Fin n → Fin n) : Prop := ∀ v, f v ∈ g v ∧ f (f v) = v
theorem main : ∃ (n : ℕ) (g : Graph n), 4 ≤ n ∧
 (∀ v, (g v).Nodup ∧ (g v).length = 3 ∧ v ∉ g v) ∧
 (∀ v w, w ∈ g v ↔ v ∈ g w) ∧
 survives g [] = true ∧ (∀ a, survives g [a] = true) ∧
 (∀ a b, survives g [a,b] = true) ∧
 (∃ f, matching g f) ∧
 (∀ f, matching g f → spans (fun v => (g v).erase (f v)) (List.finRange n) = true) ∧
 ∃ (s : Fin n → Fin n) (k : ℕ), 8 ≤ k ∧
 (∀ v w, w ∈ g v ↔ s w ∈ g (s v)) ∧
 (∀ v, s^[k] v = v) ∧ ∀ j, 0 < j → j < k → ∃ v, s^[j] v ≠ v := by sorry
end OMA.S_mo_180299
