import OMAStatements.S_mo_299073
import Mathlib
open OMA.S_mo_299073

theorem OMA.solution : type_of% @OMA.S_mo_299073.main := by
  intro x y hy hxy s hs
  have hp : 0 < sieveProduct y := by
    unfold sieveProduct
    apply Finset.prod_pos
    intro p h
    exact Nat.Prime.pos (Finset.mem_filter.mp h).2
  have hc : Nat.Coprime (sieveProduct y + 1) (sieveProduct y) := by simp
  let a := fun n : ℕ => if n ∈ s ∨ (x < n ∧ n % 2 = 0) then sieveProduct y + 1 else 1
  refine ⟨a, fun n => by dsimp [a]; split <;> omega, ?_, ?_, ?_⟩
  · intro N
    let n := 2*(N+x+1)+1
    have hn : x < n := by dsimp [n]; omega
    have hns : n ∉ s := fun h => (not_le.mpr hn) (Finset.mem_Icc.mp (hs h)).2
    refine ⟨n, by dsimp [n]; omega, ?_⟩
    have hm : n % 2 ≠ 0 := by dsimp [n]; omega
    simp [a,hns,hm]
  · intro N
    let n := 2*(N+x+1)
    have hn : x < n := by dsimp [n]; omega
    have hm : n % 2 = 0 := by dsimp [n]; omega
    exact ⟨n, by dsimp [n]; omega, by simp [a,hn,hm,hp]⟩
  · ext n
    by_cases h : n ∈ s
    · simp [Finset.mem_filter, h, hs h, a, hp, hc]
    · by_cases hi : n ∈ Finset.Icc 1 x
      · have hn := (Finset.mem_Icc.mp hi).2
        simp [Finset.mem_filter,a,h,not_lt.mpr hn]
      · simp [Finset.mem_filter,hi,h]
