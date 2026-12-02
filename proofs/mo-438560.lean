import OMAStatements.S_mo_438560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_438560.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp U hU
    have := Fact.mk hp
    obtain ⟨a, ha, ha0⟩ := hU 0 1
    obtain ⟨b, hb, hb1⟩ := hU 1 1
    by_cases h1 : a 1 = 0
    · by_cases h0 : b 0 = 0
      · refine ⟨a + b, U.add_mem ha hb, ?_⟩
        intro i
        fin_cases i <;> simp [ha0, hb1, h1, h0]
      · refine ⟨b, hb, ?_⟩
        intro i
        fin_cases i <;> simp [hb1, h0]
    · refine ⟨a, ha, ?_⟩
      intro i
      fin_cases i <;> simp [ha0, h1]
  · intro p hp n U hU hC
    have := Fact.mk hp
    obtain ⟨w, hw0, hw⟩ := finrank_eq_one_iff'.mp hU
    refine ⟨(w : Fin n → ZMod p), w.2, ?_⟩
    intro i hi
    obtain ⟨x, hx, hxi⟩ := hC i 1
    obtain ⟨c, hc⟩ := hw ⟨x, hx⟩
    have : (c • (w : Fin n → ZMod p)) i = x i := by
      have := congrArg (fun y : U => (y : Fin n → ZMod p) i) hc
      simpa using this
    rw [hxi] at this
    simp [hi] at this
  · constructor
    · intro i c
      have h1 : (![1, 1, 0] : Fin 3 → ZMod 2) ∈ (Submodule.span (ZMod 2) {![1, 1, 0], ![0, 1, 1]} :
          Submodule (ZMod 2) (Fin 3 → ZMod 2)) := Submodule.subset_span (by simp)
      have h2 : (![0, 1, 1] : Fin 3 → ZMod 2) ∈ (Submodule.span (ZMod 2) {![1, 1, 0], ![0, 1, 1]} :
          Submodule (ZMod 2) (Fin 3 → ZMod 2)) := Submodule.subset_span (by simp)
      fin_cases c
      · exact ⟨0, Submodule.zero_mem _, rfl⟩
      · fin_cases i
        · exact ⟨_, h1, rfl⟩
        · exact ⟨_, h1, rfl⟩
        · exact ⟨_, h2, rfl⟩
    · intro x hx hF
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
      have h0 := hF 0
      have h1 := hF 1
      have h2 := hF 2
      fin_cases a <;> fin_cases b <;> simp at h0 h1 h2 <;> revert h0 h1 h2 <;> decide
