import OMAStatements.S_mo_419092
import Mathlib
open Filter Set Topology
theorem OMA.solution : type_of% @OMA.S_mo_419092.main := by
  classical
  let f : ℚ → ℕ := Encodable.encode
  have hf : Function.Injective f := Encodable.encode_injective
  refine ⟨f, ?_, univ, isClosed_univ, univ_nonempty, ?_⟩
  · intro V _
    refine ⟨fun n => {x | f x = n ∧ n ∈ V}, ?_, ?_⟩
    · intro n
      change IsClosed {x : ℚ | f x = n ∧ n ∈ V}
      by_cases h : ∃ x, f x = n ∧ n ∈ V
      · obtain ⟨x, hx, hn⟩ := h
        have he : {y : ℚ | f y = n ∧ n ∈ V} = {x} := by
          ext y
          simp only [mem_ofPred_eq, mem_singleton_iff]
          exact ⟨fun hy => hf (hy.1.trans hx.symm), fun e => e ▸ ⟨hx, hn⟩⟩
        rw [he]
        exact isClosed_singleton
      · have he : {x : ℚ | f x = n ∧ n ∈ V} = ∅ := by simpa [eq_empty_iff_forall_notMem] using h
        rw [he]
        exact isClosed_empty
    · ext x
      simp
  · intro x _ h
    have hc : ContinuousAt f x := by simpa [ContinuousWithinAt, ContinuousAt] using h
    have he := hc.preimage_mem_nhds ((isOpen_discrete ({f x} : Set ℕ)).mem_nhds (mem_singleton _))
    have hnear : ∀ᶠ y in 𝓝[≠] x, y ∈ f ⁻¹' {f x} := nhdsWithin_le_nhds he
    obtain ⟨y, hy, hn⟩ := (hnear.and (self_mem_nhdsWithin : {x}ᶜ ∈ 𝓝[≠] x)).exists
    exact hn (hf hy)
