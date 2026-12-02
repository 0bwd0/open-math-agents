import OMAStatements.S_mo_126161

theorem OMA.solution : type_of% @OMA.S_mo_126161.main := by
  intro m n
  refine ⟨Finset.Icc 1 m ×ˢ Finset.Icc 1 n, by simp, ?_⟩
  rintro ⟨x, y⟩ hz
  rcases Finset.mem_product.mp hz with ⟨hx, hy⟩
  rcases Finset.mem_Icc.mp hx with ⟨hx₀, hx₁⟩
  rcases Finset.mem_Icc.mp hy with ⟨hy₀, hy₁⟩
  refine ⟨hx₀, hy₀, ?_⟩
  calc
    (2 * n + 1) * x + (2 * m + 1) * y ≤
        (2 * n + 1) * m + (2 * m + 1) * n :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hx₁) (Nat.mul_le_mul_left _ hy₁)
    _ < (2 * m + 1) * (2 * n + 1) := by
      have h : (2 * m + 1) * (2 * n + 1) =
          ((2 * n + 1) * m + (2 * m + 1) * n) + (m + n + 1) := by ring
      rw [h]
      omega
