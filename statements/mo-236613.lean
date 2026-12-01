import Mathlib
/-! # Covering a graph by trees with depth constraint
https://mathoverflow.net/questions/236613

Edge-list representation of a finite undirected graph. A rooted tree is represented recursively;
its labels must be distinct for it to embed as a subgraph.
-/
namespace OMA.S_mo_236613
inductive Tree (α : Type) where
 | node : α → List (Tree α) → Tree α

def Tree.root {α : Type} : Tree α → α | .node a _ => a
inductive Occurs (α : Type) (a : α) : Tree α → Prop where
 | here (cs) : Occurs α a (.node a cs)
 | down {b : α} {cs : List (Tree α)} {t : Tree α} : t ∈ cs → Occurs α a t → Occurs α a (.node b cs)
inductive Arc (α : Type) (a b : α) : Tree α → Prop where
 | child {cs : List (Tree α)} {t : Tree α} : t ∈ cs → Tree.root t = b → Arc α a b (.node a cs)
 | down {c : α} {cs : List (Tree α)} {t : Tree α} : t ∈ cs → Arc α a b t → Arc α a b (.node c cs)
inductive Fits {α : Type} : Nat → Tree α → Prop where
 | leaf {h} {a : α} : Fits h (.node a [])
 | step {h} {a : α} {cs : List (Tree α)} : (∀ t ∈ cs, Fits h t) → Fits (h+1) (.node a cs)
inductive Distinct {α : Type} : Tree α → Prop where
 | node {a : α} {cs : List (Tree α)} : (∀ t ∈ cs, Distinct t) → (∀ t ∈ cs, ¬ Occurs α a t) → cs.Pairwise (fun s t => ∀ x, ¬ (Occurs α x s ∧ Occurs α x t)) → Distinct (.node a cs)

def Cover {α : Type} (v : List α) (e : List (α × α)) (h : Nat) (ts : List (Tree α)) :=
 (∀ t ∈ ts, Fits h t ∧ Distinct t ∧ (∀ x, Occurs α x t → x ∈ v) ∧ (∀ x y, Arc α x y t → (x,y) ∈ e ∨ (y,x) ∈ e)) ∧
 (∀ x ∈ v, ∃ t ∈ ts, Occurs α x t) ∧ (∀ p ∈ e, ∃ t ∈ ts, Arc α p.1 p.2 t ∨ Arc α p.2 p.1 t)

def leaf {α : Type} (a : α) : Tree α := .node a []
def twig {α : Type} (p : α × α) : Tree α := .node p.1 [leaf p.2]
/-- Linear-time edge-list algorithm, including the zero-height case. -/
def solve {α : Type} (v : List α) (e : List (α × α)) (h : Nat) : Option (List (Tree α)) :=
 if h = 0 ∧ !e.isEmpty then none else some (v.map leaf ++ e.map twig)

theorem main : ∀ (α : Type) (v : List α) (e : List (α × α)) (h : Nat),
 (∀ p ∈ e, p.1 ∈ v ∧ p.2 ∈ v ∧ p.1 ≠ p.2) →
 match solve v e h with
 | none => ¬ ∃ ts, Cover v e h ts
 | some ts => Cover v e h ts ∧ ts.length = v.length + e.length := by sorry
end OMA.S_mo_236613
