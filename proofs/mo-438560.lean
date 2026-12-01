import OMAStatements.S_mo_438560

namespace OMA.P_mo_438560

open OMA.S_mo_438560

private lemma part1 (p : ℕ) (hp : p.Prime) (U : Submodule (ZMod p) (Fin 2 → ZMod p))
    (hfull : CoordFull U) : ∃ x ∈ U, FullySupported x := by
  have : Fact p.Prime := ⟨hp⟩
  have h10 : (1 : ZMod p) ≠ 0 := one_ne_zero
  obtain ⟨x, hxU, hx0⟩ := hfull 0 1
  obtain ⟨y, hyU, hy1⟩ := hfull 1 1
  by_cases hx1 : x 1 = 0
  · by_cases hy0 : y 0 = 0
    · refine ⟨x + y, U.add_mem hxU hyU, ?_⟩
      intro i
      fin_cases i
      · simp [hx0, hy0, h10]
      · simp [hx1, hy1, h10]
    · refine ⟨y, hyU, ?_⟩
      intro i
      fin_cases i
      · exact hy0
      · simp [hy1, h10]
  · refine ⟨x, hxU, ?_⟩
    intro i
    fin_cases i
    · simp [hx0, h10]
    · exact hx1

private lemma part2 (p : ℕ) (hp : p.Prime) (n : ℕ) (U : Submodule (ZMod p) (Fin n → ZMod p))
    (hrank : Module.finrank (ZMod p) U = 1) (hfull : CoordFull U) :
    ∃ x ∈ U, FullySupported x := by
  have : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < Module.finrank (ZMod p) U := by omega
  have hnt : Nontrivial U := Module.finrank_pos_iff.mp hpos
  obtain ⟨⟨v, hvU⟩, hv0⟩ := exists_ne (0 : U)
  have hv_ne : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  let S : Submodule (ZMod p) (Fin n → ZMod p) := Submodule.span (ZMod p) {v}
  have hS_le : S ≤ U := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvU)
  have hS_rank : Module.finrank (ZMod p) S = 1 := finrank_span_singleton hv_ne
  have hS_eq : S = U := Submodule.eq_of_le_of_finrank_eq hS_le (by omega)
  refine ⟨v, hvU, ?_⟩
  intro i hvi0
  obtain ⟨u, huU, hui⟩ := hfull i 1
  have huS : u ∈ S := hS_eq ▸ huU
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp huS
  have heq : (c • v) i = 1 := by rw [hc, hui]
  simp only [Pi.smul_apply, smul_eq_mul, hvi0, mul_zero] at heq
  exact zero_ne_one heq

private lemma part3 :
    let U : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
      Submodule.span (ZMod 2) {![1, 1, 0], ![0, 1, 1]}
    CoordFull U ∧ ∀ x ∈ U, ¬ FullySupported x := by
  intro U
  have hv1 : (![1, 1, 0] : Fin 3 → ZMod 2) ∈ U := Submodule.subset_span (by simp)
  have hv2 : (![0, 1, 1] : Fin 3 → ZMod 2) ∈ U := Submodule.subset_span (by simp)
  constructor
  · intro i c
    fin_cases i <;> fin_cases c
    · exact ⟨0, U.zero_mem, rfl⟩
    · exact ⟨![1, 1, 0], hv1, rfl⟩
    · exact ⟨0, U.zero_mem, rfl⟩
    · exact ⟨![1, 1, 0], hv1, rfl⟩
    · exact ⟨0, U.zero_mem, rfl⟩
    · exact ⟨![0, 1, 1], hv2, rfl⟩
  · intro x hxU hsupp
    have hsum0 : ∀ y ∈ U, y 0 + y 1 + y 2 = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        rcases hz with rfl | rfl <;> decide
      | zero => decide
      | add z₁ z₂ _ _ ih1 ih2 =>
        have h1 := ih1
        have h2 := ih2
        simp only [Pi.add_apply]
        calc
          (z₁ 0 + z₂ 0) + (z₁ 1 + z₂ 1) + (z₁ 2 + z₂ 2)
              = (z₁ 0 + z₁ 1 + z₁ 2) + (z₂ 0 + z₂ 1 + z₂ 2) := by ring
          _ = 0 + 0 := by rw [h1, h2]
          _ = 0 := by decide
      | smul c z _ ih =>
        simp only [Pi.smul_apply, smul_eq_mul]
        calc
          c * z 0 + c * z 1 + c * z 2 = c * (z 0 + z 1 + z 2) := by ring
          _ = c * 0 := by rw [ih]
          _ = 0 := mul_zero c
    have hx_sum := hsum0 x hxU
    have hx_eq1 : ∀ i : Fin 3, x i = 1 := fun i => by
      have hne := hsupp i
      have hlt : (x i).val < 2 := ZMod.val_lt _
      have hnz : (x i).val ≠ 0 := fun h0 => hne ((ZMod.val_eq_zero _).mp h0)
      exact Fin.ext (show (x i).val = (1 : ZMod 2).val by rw [ZMod.val_one]; omega)
    rw [hx_eq1 0, hx_eq1 1, hx_eq1 2] at hx_sum
    revert hx_sum; decide

theorem solve :
    (∀ p : ℕ, p.Prime → ∀ U : Submodule (ZMod p) (Fin 2 → ZMod p),
      CoordFull U → ∃ x ∈ U, FullySupported x) ∧
    (∀ p : ℕ, p.Prime → ∀ n : ℕ, ∀ U : Submodule (ZMod p) (Fin n → ZMod p),
      Module.finrank (ZMod p) U = 1 → CoordFull U → ∃ x ∈ U, FullySupported x) ∧
    (CoordFull (Submodule.span (ZMod 2) {![1, 1, 0], ![0, 1, 1]} :
        Submodule (ZMod 2) (Fin 3 → ZMod 2)) ∧
      ∀ x ∈ (Submodule.span (ZMod 2) {![1, 1, 0], ![0, 1, 1]} :
        Submodule (ZMod 2) (Fin 3 → ZMod 2)), ¬ FullySupported x) :=
  ⟨part1, part2, part3⟩

end OMA.P_mo_438560

theorem OMA.solution : type_of% @OMA.S_mo_438560.main :=
  OMA.P_mo_438560.solve
