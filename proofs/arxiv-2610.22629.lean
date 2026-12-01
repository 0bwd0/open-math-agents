import OMAStatements.S_arxiv_2610_22629
-- Credit: @Oceanswave

/-!
Over a field of characteristic not `2`, transposed Poisson brackets on a unital commutative
algebra `A` are in bijection with `K`-derivations `D` via `[x, y] = x * D y - y * D x`
and `D x = [1, x]`.
-/

open OMA.S_arxiv_2610_22629 (IsTransposedPoisson)

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22629.main := by
  intro K A _ _ _ h2 br
  have cancel2 : ∀ a b : A, 2 * a = 2 * b → a = b := by
    intro a b hab
    have h2s : ∀ x : A, (2 : K) • x = 2 * x := fun x => by
      rw [← one_add_one_eq_two, add_smul, one_smul, two_mul]
    have hsmul : (2 : K) • a = (2 : K) • b := by rw [h2s, h2s, hab]
    simpa only [inv_smul_smul₀ h2] using congrArg ((2 : K)⁻¹ • ·) hsmul
  constructor
  · rintro ⟨halt, _, htl⟩
    have hskew : ∀ x y : A, br x y + br y x = 0 := by
      intro x y
      have h0 := halt (x + y)
      rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        halt x, halt y, zero_add, add_zero, add_comm] at h0
      exact h0
    have hstep : ∀ z y : A, 2 * (z * br 1 y) = br z y + br 1 (z * y) := by
      intro z y
      simpa only [mul_one] using htl 1 y z
    have hleib : ∀ a b : A, br 1 (a * b) = a * br 1 b + b * br 1 a := by
      intro a b
      apply cancel2
      have h1 := hstep a b
      have h2' := hstep b a
      have hba := hskew a b
      rw [mul_comm b a] at h2'
      linear_combination -h1 - h2' - hba
    let D : Derivation K A A :=
      { toLinearMap := br 1
        map_one_eq_zero' := halt 1
        leibniz' := fun a b => by simpa only [smul_eq_mul] using hleib a b }
    refine ⟨D, fun x y => ?_, fun D' hD' => ?_⟩
    · have h1 := hstep x y
      have h2' := hleib x y
      change br x y = x * br 1 y - y * br 1 x
      linear_combination -h1 - h2'
    · ext x
      have hx := hD' 1 x
      rw [one_mul, D'.map_one_eq_zero, mul_zero, sub_zero] at hx
      exact hx.symm
  · rintro ⟨D, hbr, _⟩
    have hDmul : ∀ a b : A, D (a * b) = a * D b + b * D a := fun a b => by
      simpa only [smul_eq_mul] using D.leibniz a b
    refine ⟨fun x => ?_, fun x y z => ?_, fun x y z => ?_⟩
    · rw [hbr, sub_self]
    · simp only [hbr, map_sub, hDmul]
      ring
    · simp only [hbr, hDmul]
      ring
