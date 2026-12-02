import OMAStatements.S_mo_378207
import Mathlib


namespace OMA.W282c
open OMA.S_mo_378207

theorem cost_eq {n m : ℕ} (X : Fin m → Fin n → Bool) (part : Fin m → Bool)
    (c : Bool → Fin n → Bool) :
    cost X part c = ∑ j, (mismatches X part j false (c false j) +
      mismatches X part j true (c true j)) := by
  unfold cost OMA.S_mo_378207.dist mismatches
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : part i <;> simp

theorem part1 {n m : ℕ} (X : Fin m → Fin n → Bool) (part : Fin m → Bool) :
    (∃ c, cost X part c = minorityCost X part) ∧
      ∀ c, minorityCost X part ≤ cost X part c := by
  refine ⟨⟨fun l j => if mismatches X part j l false ≤ mismatches X part j l true then false else true, ?_⟩, ?_⟩
  · rw [cost_eq]; unfold minorityCost
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1 <;> split_ifs with h <;> omega
  · intro c
    rw [cost_eq]; unfold minorityCost
    refine Finset.sum_le_sum fun j _ => ?_
    apply Nat.add_le_add
    · cases c false j
      · exact min_le_left _ _
      · exact min_le_right _ _
    · cases c true j
      · exact min_le_left _ _
      · exact min_le_right _ _

end OMA.W282c

namespace OMA.W282c
open OMA.S_mo_378207

def Xc : Fin 5 → Fin 6 → Bool :=
  ![ ![false, false, false, true, false, false], ![false, false, true, false, true, false],
    ![true, false, false, false, true, false], ![false, true, false, false, true, false],
    ![false, false, true, false, false, true]]

def Yc : Fin 5 → Fin 6 → Bool :=
  ![ ![false, false, true, false, false, false], ![false, true, false, true, false, false],
    ![true, true, true, true, false, false], ![true, false, false, true, false, false],
    ![false, true, false, false, true, false]]

theorem lowY : ∀ b0 b1 b2 b3 b4 : Bool, 6 ≤ minorityCost Yc ![b0, b1, b2, b3, b4] := by
  decide

theorem costX : cost Xc ![false, false, false, false, true]
    (fun l => if l then Xc 4 else ![false, false, false, false, true, false]) = 5 := by
  decide

end OMA.W282c

theorem OMA.solution : type_of% @OMA.S_mo_378207.main := by
  refine ⟨fun n m X part => OMA.W282c.part1 X part, 6, 5, OMA.W282c.Xc, OMA.W282c.Yc,
    by decide, by decide, by decide, ![false, false, false, false, true],
    (fun l => if l then OMA.W282c.Xc 4 else ![false, false, false, false, true, false]),
    ?_, ?_⟩
  · intro b
    cases b
    · exact ⟨0, rfl⟩
    · exact ⟨4, rfl⟩
  · intro part' c'
    rw [OMA.W282c.costX]
    have hp : part' = ![part' 0, part' 1, part' 2, part' 3, part' 4] := by
      funext i; fin_cases i <;> rfl
    have h1 := (OMA.W282c.part1 OMA.W282c.Yc part').2 c'
    have h2 := OMA.W282c.lowY (part' 0) (part' 1) (part' 2) (part' 3) (part' 4)
    rw [← hp] at h2
    omega
