import OMAStatements.S_mo_76525

namespace OMA.Aux_mo76525

theorem jac_iff {R : Type*} [Ring R] (x : R) :
    x ∈ Ring.jacobson R ↔ ∀ y : R, IsUnit (y * x + 1) := by
  constructor
  · intro hx y
    have hyx : y * x ∈ Ring.jacobson R := Ideal.mul_mem_left _ y hx
    have key : ∀ r ∈ Ring.jacobson R, ∃ u, u * (1 + r) = 1 := by
      intro r hr
      by_contra hne
      have hlt : Ideal.span {1 + r} ≠ ⊤ := by
        intro h
        have : (1:R) ∈ Ideal.span {1 + r} := by rw [h]; trivial
        rw [Ideal.mem_span_singleton'] at this
        obtain ⟨a, ha⟩ := this
        exact hne ⟨a, ha⟩
      obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hlt
      have h1 : (1 + r) ∈ m := hle (Ideal.subset_span rfl)
      have h2 : r ∈ m := by
        have := (Ring.jacobson_eq_sInf_isMaximal R) ▸ hr
        exact (Ideal.mem_sInf.mp this) hm
      have : (1:R) ∈ m := by
        have := m.sub_mem h1 h2
        simpa using this
      exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr this)
    obtain ⟨u, hu⟩ := key _ hyx
    have hur : u * (y * x) ∈ Ring.jacobson R := Ideal.mul_mem_left _ u hyx
    obtain ⟨v, hv⟩ := key _ ((Ring.jacobson R).neg_mem hur)
    have e1 : u = 1 + -(u * (y * x)) := by
      calc u = u * (1 + y * x) - u * (y * x) := by rw [mul_add, mul_one]; abel
        _ = 1 + -(u * (y * x)) := by rw [hu, sub_eq_add_neg]
    have hvu : v * u = 1 := by rw [e1]; exact hv
    have hv' : v = 1 + y * x := by
      calc v = v * (u * (1 + y * x)) := by rw [hu, mul_one]
        _ = (v * u) * (1 + y * x) := by rw [mul_assoc]
        _ = 1 + y * x := by rw [hvu, one_mul]
    rw [add_comm]
    rw [hv'] at hvu
    exact ⟨⟨1 + y * x, u, hvu, hu⟩, rfl⟩
  · intro h
    rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf]
    intro m hm
    by_contra hx
    have htop : m ⊔ Ideal.span {x} = ⊤ := by
      have hm' : m.IsMaximal := hm
      apply (Ideal.isMaximal_def.mp hm').2
      refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      apply hx
      rw [heq]; exact Ideal.mem_sup_right (Ideal.subset_span rfl)
    have : (1:R) ∈ m ⊔ Ideal.span {x} := by rw [htop]; trivial
    rw [Submodule.mem_sup] at this
    obtain ⟨a, ha, b, hb, hab⟩ := this
    rw [Ideal.mem_span_singleton'] at hb
    obtain ⟨c, rfl⟩ := hb
    have hu := h (-c)
    have : a = (-c) * x + 1 := by
      rw [neg_mul, ← hab]; abel
    rw [← this] at hu
    exact hm.ne_top ((Ideal.eq_top_of_isUnit_mem m ha hu))

theorem mat_eq (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (z : MonoidAlgebra (ZMod p) G) :
    (Matrix.of fun g h : G => z.coeff (g * h⁻¹)) =
      LinearMap.toMatrix (MonoidAlgebra.basis G (ZMod p)) (MonoidAlgebra.basis G (ZMod p))
        (LinearMap.mulLeft (ZMod p) z) := by
  ext g h
  simp [LinearMap.toMatrix_apply, MonoidAlgebra.basis]

theorem unit_iff (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (z : MonoidAlgebra (ZMod p) G) :
    IsUnit (LinearMap.mulLeft (ZMod p) z) ↔ IsUnit z := by
  constructor
  · intro h
    obtain ⟨g, hg1, hg2⟩ := isUnit_iff_exists.mp h
    have h1 : ∀ a, z * g a = a := fun a => by
      have := congrArg (fun f => f a) hg1
      simpa using this
    have h2 : ∀ a, g (z * a) = a := fun a => by
      have := congrArg (fun f => f a) hg2
      simpa using this
    have hr : z * g 1 = 1 := h1 1
    have hl : g 1 * z = 1 := by
      have e : z * (g 1 * z) = z * 1 := by rw [← mul_assoc, hr, one_mul, mul_one]
      have := h2 (g 1 * z)
      rw [e, h2 1] at this
      exact this.symm
    exact ⟨⟨z, g 1, hr, hl⟩, rfl⟩
  · intro h
    have := h.map (Algebra.lmul (ZMod p) (MonoidAlgebra (ZMod p) G))
    exact this

theorem main_aux (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Fintype G] [DecidableEq G]
    (z : MonoidAlgebra (ZMod p) G) :
    (Matrix.of fun g h : G => z.coeff (g * h⁻¹)).det ≠ 0 ↔ IsUnit z := by
  rw [mat_eq, LinearMap.det_toMatrix, ← isUnit_iff_ne_zero, ← LinearMap.isUnit_iff_isUnit_det, unit_iff]

end OMA.Aux_mo76525

theorem OMA.solution : type_of% @OMA.S_mo_76525.main := by
  intro p _ G _ _ _ x
  rw [OMA.Aux_mo76525.jac_iff]
  simp only [OMA.Aux_mo76525.main_aux]
