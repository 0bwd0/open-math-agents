import Mathlib

/-!
# Warehouse rearrangement contains the grid Hamiltonian path problem

Source: https://mathoverflow.net/questions/255507 by karu, CC BY-SA 3.0.
License: https://creativecommons.org/licenses/by-sa/3.0/
Credit: @thomasharvey94

One mover carries one article per step. Walking empty and loaded both count.
The start and end are free. Each item has its own three shelves, with unlimited
permission to revisit any of them. This special instance has no shared-shelf
capacity conflict. The objective is the number of moves plus Manhattan travel.
Itai, Papadimitriou and Szwarcfiter (1982) prove NP-completeness of Hamiltonian
path in finite induced grid graphs, including unspecified endpoints.
-/
namespace OMA.S_mo_255507
open List
abbrev Point := ℤ × ℤ
def taxi (p q : Point) := |p.1-q.1| + |p.2-q.2|
def walk : List Point → ℤ
  | a::b::xs => taxi a b+walk (b::xs)
  | _ => 0
abbrev Stage := Fin 3
abbrev Shelf (n : ℕ) := Fin n × Stage
structure Move (n : ℕ) where
  item : Fin n
  src : Stage
  dst : Stage
def valid {n} (loc : Fin n → Stage) : List (Move n) → Prop
  | [] => ∀ i, loc i=1
  | m::ms => loc m.item=m.src ∧ valid (Function.update loc m.item m.dst) ms
def trace {n} : List (Move n) → List (Shelf n)
  | [] => []
  | m::ms => (m.item,m.src)::(m.item,m.dst)::trace ms
def scaled (n : ℕ) (p : Point) : Point := (4*n*p.1,4*n*p.2)
def shelf {n} (P : Fin n → Point) (s : Shelf n) : Point :=
  ((scaled n (P s.1)).1+s.2.val,(scaled n (P s.1)).2)
def cost {n} (P : Fin n → Point) (ms : List (Move n)) : ℤ :=
  ms.length+walk ((trace ms).map (shelf P))
def Hamilton {n} (P : Fin n → Point) :=
  ∃ l : List (Fin n), l.Nodup ∧ (∀ i, i ∈ l) ∧ l.IsChain (fun i j => taxi (P i) (P j)=1)

theorem main : ∀ (n : ℕ), 0<n → ∀ (P : Fin n → Point), Function.Injective P →
    (Hamilton P ↔ ∃ ms : List (Move n), valid (fun _ => 0) ms ∧ cost P ms < 4*(n:ℤ)^2+n) := by
  sorry
end OMA.S_mo_255507
