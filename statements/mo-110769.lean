import Mathlib

/-!
# Constructing balanced bucket rankings

Source: https://mathoverflow.net/questions/110769
Credit: @lozeio, with prior discrepancy results by @strickvl in project PR #131954

Each item ranks every bucket once and goes to its first live bucket. The gap
is the difference between the largest and smallest live loads. The theorem
characterizes every realizable integer load profile and gives a finite search
that returns actual rows for any allowed gap. Exact balance occurs precisely
at the multiples of lcm(1,...,n). With n² items and n ≥ 6, a table achieves
gap at most one after any two bucket failures. This includes 1024 items on
32 buckets. The prior proposal proves that some three failures force a gap
above one in that instance.
-/

namespace OMA.S_mo_110769

open Finset

abbrev Bucket (n : ℕ) := Fin n
abbrev Row (n : ℕ) := List (Bucket n)
abbrev Traffic (n : ℕ) := Finset (Bucket n) → Bucket n → ℤ

def First {n : ℕ} (live : Finset (Bucket n)) (row : Row n) : Option (Bucket n) :=
  row.find? (fun b => decide (b ∈ live))

def Table {n : ℕ} (m : ℕ) (rows : List (Row n)) : Prop :=
  rows.length = m ∧ ∀ w ∈ rows, w.Nodup ∧ w.toFinset = univ

def votes {n : ℕ} (rows : List (Row n)) (live : Finset (Bucket n)) (a : Bucket n) : ℤ :=
  (rows.countP (fun w => decide (First live w = some a)) : ℕ)

def outgoing {n : ℕ} (f : Traffic n) (s : Finset (Bucket n)) : ℤ := ∑ a, f s a

def incoming {n : ℕ} (f : Traffic n) (s : Finset (Bucket n)) : ℤ :=
  ∑ a, if a ∈ s then 0 else f (insert a s) a

def Flow {n : ℕ} (m : ℕ) (f : Traffic n) : Prop :=
  (∀ s a, 0 ≤ f s a) ∧ (∀ s a, a ∉ s → f s a = 0) ∧
  ∀ s, outgoing f s - incoming f s = (if s=univ then (m:ℤ) else 0) - (if s=∅ then m else 0)

def load {n : ℕ} (f : Traffic n) (live : Finset (Bucket n)) (a : Bucket n) : ℤ :=
  ∑ s : Finset (Bucket n), if live ⊆ s then f s a else 0

end OMA.S_mo_110769

namespace OMA.S_mo_110769
open Finset

def unitEdge {n : ℕ} (v : Finset (Bucket n)) (a : Bucket n) : Traffic n :=
  fun s b => if v=s ∧ a=b then 1 else 0

def rowEdges {n : ℕ} : Row n → Traffic n
  | [] => 0
  | a::w => unitEdge (insert a w.toFinset) a + rowEdges w

/-- Follow a positive outgoing edge at each step, in bucket-index order. -/
def follow {n : ℕ} (f : Traffic n) (s : Finset (Bucket n)) : ℕ → Row n
  | 0 => []
  | k+1 => match (List.finRange n).find? (fun a => decide (0 < f s a)) with
    | none => []
    | some a => a :: follow f (s.erase a) k

/-- Repeatedly extract one permutation and subtract its unit flow. -/
def realize {n : ℕ} (m : ℕ) (f : Traffic n) : List (Row n) :=
  match m with
  | 0 => []
  | k+1 => let w := follow f univ n; w :: realize k (f + -rowEdges w)

end OMA.S_mo_110769

namespace OMA.S_mo_110769
open Finset

/-- Recover each remaining-set/next-bucket multiplicity from proposed first-choice
loads, starting with the complete live set and descending through its subsets. -/
def recover {n : ℕ} (z : Traffic n) (s : Finset (Bucket n)) (a : Bucket n) : ℤ :=
  if a ∈ s then z s a - ∑ t : {t : Finset (Bucket n) // s ⊂ t}, recover z t.val a else 0
termination_by n-s.card
decreasing_by
  have ht := Finset.card_lt_card t.property
  have hu : t.val.card≤n := by simpa using card_le_univ t.val
  omega

end OMA.S_mo_110769

namespace OMA.S_mo_110769
open Finset

abbrev Profile (n m : ℕ) := Finset (Bucket n) → Bucket n → Fin (m+1)

def profileLoad {n m : ℕ} (z : Profile n m) : Traffic n := fun s a => (z s a).val

def gapAtMost {n : ℕ} (z : Traffic n) (g : ℕ) : Prop :=
  ∀ (s : Finset (Bucket n)) (a b : Bucket n), a∈s → b∈s → |z s a-z s b|≤g

def acceptable {n m : ℕ} (g : ℕ) (z : Profile n m) : Prop :=
  Flow m (recover (profileLoad z)) ∧ gapAtMost (profileLoad z) g

instance {n m : ℕ} (g : ℕ) (z : Profile n m) : Decidable (acceptable g z) := by
  unfold acceptable Flow gapAtMost
  infer_instance

/-- A finite decision procedure for every choice of the row count, bucket count,
and gap. Each candidate profile has at most n·2^n entries, independent of m. -/
def feasible (n m g : ℕ) : Bool := decide (∃ z : Profile n m, acceptable g z)

end OMA.S_mo_110769

namespace OMA.S_mo_110769
open Finset

abbrev Slot (n : ℕ) := Finset (Bucket n) × Bucket n

def slots (n : ℕ) : List (Slot n) :=
  ((List.finRange n).sublists.map List.toFinset).product (List.finRange n)

def assignments {K : Type*} [DecidableEq K] (m : ℕ) : List K → List (K → Fin (m+1))
  | [] => [fun _ => 0]
  | k::ks => (List.finRange (m+1)).flatMap fun b =>
      (assignments m ks).map fun z => Function.update z k b

def profileList (n m : ℕ) : List (Profile n m) :=
  (assignments m (slots n)).map fun z s a => z (s,a)

/-- Search the finite space of bounded load profiles and trace an accepted
profile back to its actual bucket orderings. -/
def build (n m g : ℕ) : Option (List (Row n)) :=
  ((profileList n m).find? (fun z => decide (acceptable g z))).map fun z => realize m (recover (profileLoad z))

end OMA.S_mo_110769

namespace OMA.S_mo_110769
open Finset

theorem main :
    (∀ (n m : ℕ), 0<n → ∀ z : Traffic n,
      ((∃ ws : List (Row n), Table m ws ∧ ∀ s a, a∈s → votes ws s a=z s a) ↔ Flow m (recover z)) ∧
      (Flow m (recover z) → let ws := realize m (recover z)
        Table m ws ∧ ∀ s a, a∈s → votes ws s a=z s a)) ∧
    (∀ (n m g : ℕ), 0<n →
      ((build n m g).isSome ↔ ∃ ws : List (Row n), Table m ws ∧ gapAtMost (votes ws) g) ∧
      ∀ ws, build n m g=some ws → Table m ws ∧ gapAtMost (votes ws) g) ∧
    (∀ (n m : ℕ), 0<n → ((∃ ws : List (Row n), Table m ws ∧
      ∀ s a b, a∈s → b∈s → votes ws s a=votes ws s b) ↔ (range n).lcm (fun j => j+1) ∣ m)) ∧
    (∀ n : ℕ, 6≤n → ∃ ws : List (Row n), Table (n*n) ws ∧ ∀ D : Finset (Bucket n), D.card≤2 →
      ∀ a b, a∉D → b∉D → |votes ws Dᶜ a-votes ws Dᶜ b|≤1) := by
  sorry

end OMA.S_mo_110769
