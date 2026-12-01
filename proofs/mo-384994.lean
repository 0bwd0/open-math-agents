import OMAStatements.S_mo_384994
import Mathlib

open AlgebraicGeometry CategoryTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_384994.main := by
  intro X S p
  constructor
  · intro h C hC x hx
    obtain ⟨D, hD, e⟩ := h C hC
    exact ⟨D, hD, e ▸ hx.image p.continuous⟩
  · intro h C hC
    have hirr : IsIrreducible C := hC.1
    have hclosed : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
    have hx := hirr.isGenericPoint_genericPoint hclosed
    obtain ⟨D, hD, hy⟩ := h C hC hirr.genericPoint hx
    exact ⟨D, hD, (hx.image p.continuous).def.symm.trans hy.def⟩
