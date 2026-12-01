import OMAStatements.S_mo_376479

namespace OMA.X_mo_376479

open OMA.S_mo_376479

theorem braidAB : a * b * a = b * a * b := by
  simpa only [a, b, freeA, freeB, PresentedGroup.of, map_mul] using
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relators)
      (x := freeA * freeB * freeA) (y := freeB * freeA * freeB) (by simp [relators]))

theorem braidBC : b * c * b = c * b * c := by
  simpa only [b, c, freeB, freeC, PresentedGroup.of, map_mul] using
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relators)
      (x := freeB * freeC * freeB) (y := freeC * freeB * freeC) (by simp [relators]))

theorem braidAC : a * c = c * a := by
  simpa only [a, c, freeA, freeC, PresentedGroup.of, map_mul] using
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := relators)
      (x := freeA * freeC) (y := freeC * freeA) (by simp [relators]))

theorem sphere : a * b * c * c * b * a = 1 := by
  simpa only [a, b, c, freeA, freeB, freeC, PresentedGroup.of, map_mul] using
    (PresentedGroup.one_of_mem (rels := relators)
      (x := freeA * freeB * freeC * freeC * freeB * freeA) (by simp [relators]))

def delta : H4 := a * b * c * (a * b * a)

/-- The half twist reverses the generator indices. -/
theorem delta_a : delta * a = c * delta := by
  calc
    delta * a = a * b * c * (b * a * b) * a := by rw [delta, braidAB]
    _ = a * (b * c * b) * (a * b * a) := by simp only [mul_assoc]
    _ = a * (c * b * c) * (a * b * a) := by rw [braidBC]
    _ = (a * c) * (b * c) * (a * b * a) := by simp only [mul_assoc]
    _ = c * delta := by rw [braidAC]; simp only [delta, mul_assoc]

theorem delta_b : delta * b = b * delta := by
  calc
    delta * b = a * b * c * a * (b * a * b) := by simp only [delta, mul_assoc]
    _ = a * b * c * a * (a * b * a) := by rw [← braidAB]
    _ = a * b * (c * a) * (a * b * a) := by simp only [mul_assoc]
    _ = a * b * (a * c) * (a * b * a) := by rw [braidAC]
    _ = (a * b * a) * c * (a * b * a) := by simp only [mul_assoc]
    _ = b * delta := by
      nth_rw 1 [braidAB]
      simp only [delta, mul_assoc]

theorem delta_c : delta * c = a * delta := by
  calc
    delta * c = a * b * c * a * b * (a * c) := by simp only [delta, mul_assoc]
    _ = a * b * c * a * b * (c * a) := by rw [braidAC]
    _ = a * b * (c * a) * b * c * a := by simp only [mul_assoc]
    _ = a * b * (a * c) * b * c * a := by rw [braidAC]
    _ = (a * b * a) * (c * b * c) * a := by simp only [mul_assoc]
    _ = (a * b * a) * (b * c * b) * a := by rw [← braidBC]
    _ = a * (b * a * b) * c * b * a := by simp only [mul_assoc]
    _ = a * (a * b * a) * c * b * a := by rw [← braidAB]
    _ = a * (a * b) * (a * c) * b * a := by simp only [mul_assoc]
    _ = a * delta := by rw [braidAC]; simp only [delta, mul_assoc]

theorem sphere_reverse : c * b * a * a * b * c = 1 := by
  let e := MulAut.conj delta
  have heA : e a = c := by
    change delta * a * delta⁻¹ = c
    rw [delta_a, mul_inv_cancel_right]
  have heB : e b = b := by
    change delta * b * delta⁻¹ = b
    rw [delta_b, mul_inv_cancel_right]
  have heC : e c = a := by
    change delta * c * delta⁻¹ = a
    rw [delta_c, mul_inv_cancel_right]
  simpa only [map_mul, map_one, heA, heB, heC] using congrArg e sphere

theorem full_twist : (b * a) ^ 3 = delta * delta := by
  have hdelta : delta = (a * b * a) * (c * b * a) := by
    calc
      delta = a * b * (c * a) * (b * a) := by simp only [delta, mul_assoc]
      _ = (a * b * a) * (c * b * a) := by rw [← braidAC]; simp only [mul_assoc]
  calc
    (b * a) ^ 3 = (b * a * b) * (a * b * a) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = (a * b * a) * 1 * (a * b * a) := by rw [← braidAB, mul_one]
    _ = (a * b * a) * (c * b * a * a * b * c) * (a * b * a) := by rw [sphere_reverse]
    _ = delta * delta := by
      nth_rw 1 [hdelta]
      simp only [delta, mul_assoc]

theorem commute_double_of_swap {G : Type*} [Group G] {d x y : G}
    (hx : d * x = y * d) (hy : d * y = x * d) : Commute (d * d) x := by
  show d * d * x = x * (d * d)
  rw [mul_assoc, hx, ← mul_assoc, hy, mul_assoc]

theorem beta_eq_one : beta = 1 := by
  let S : Subgroup H4 := Subgroup.centralizer ({delta * delta} : Set H4)
  have hS (x : H4) : x ∈ S ↔ Commute (delta * delta) x := by
    simp [S, Subgroup.mem_centralizer_iff, Commute, SemiconjBy]
  have all (x : H4) : x ∈ S := by
    refine PresentedGroup.generated_by relators S (fun i => ?_) x
    fin_cases i
    · exact (hS a).mpr (commute_double_of_swap delta_a delta_c)
    · exact (hS b).mpr (commute_double_of_swap delta_b delta_b)
    · exact (hS c).mpr (commute_double_of_swap delta_c delta_a)
  have hc : (delta * delta) * (psi⁻¹ * b * psi) =
      (psi⁻¹ * b * psi) * (delta * delta) :=
    ((hS _).mp (all _)).eq
  simp only [beta, full_twist, hc, mul_inv_cancel_right, mul_inv_cancel]

end OMA.X_mo_376479

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376479.main) := by
  intro h
  exact h (by rw [OMA.X_mo_376479.beta_eq_one, one_pow])
