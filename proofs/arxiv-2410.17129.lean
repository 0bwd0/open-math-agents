import OMAStatements.S_arxiv_2410_17129
import Mathlib

namespace OMA.S_arxiv_2410_17129

private lemma shift_pow {G : Type*} [Group G] (a b : G) :
    ∀ n : ℕ, b * (a * b) ^ n = (b * a) ^ n * b := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ih]
    group

private theorem w_main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ e : PresentedGroup (relDA n) ≃* PresentedGroup (relBS n),
        e (PresentedGroup.of 0) = PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹ ∧
        e (PresentedGroup.of 1) = PresentedGroup.of 1 := by
  intro n _
  let fMap : Fin 2 → PresentedGroup (relBS n) :=
    fun i => if i = 0 then PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹ else PresentedGroup.of 1
  let gMap : Fin 2 → PresentedGroup (relDA n) :=
    fun i => if i = 0 then PresentedGroup.of 0 * PresentedGroup.of 1 else PresentedGroup.of 1
  have hrelBS : (PresentedGroup.of 0 : PresentedGroup (relBS n)) ^ n *
      (PresentedGroup.of 1 * (PresentedGroup.of 0) ^ n * (PresentedGroup.of 1)⁻¹)⁻¹ = 1 := by
    have h := PresentedGroup.one_of_mem (rels := relBS n) (Set.mem_singleton _)
    simp only [map_mul, map_inv, map_pow] at h
    exact h
  have hrelDA : ((PresentedGroup.of 0 : PresentedGroup (relDA n)) * PresentedGroup.of 1) ^ n *
      ((PresentedGroup.of 1 * PresentedGroup.of 0) ^ n)⁻¹ = 1 := by
    have h := PresentedGroup.one_of_mem (rels := relDA n) (Set.mem_singleton _)
    simp only [map_mul, map_inv, map_pow] at h
    exact h
  have hf : ∀ r ∈ relDA n, FreeGroup.lift fMap r = 1 := by
    rintro r rfl
    simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, fMap, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false]
    have h1 : (PresentedGroup.of 0 : PresentedGroup (relBS n)) * (PresentedGroup.of 1)⁻¹ *
        PresentedGroup.of 1 = PresentedGroup.of 0 := by group
    have h2 : (PresentedGroup.of 1 * (PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹) :
        PresentedGroup (relBS n)) ^ n =
        PresentedGroup.of 1 * (PresentedGroup.of 0) ^ n * (PresentedGroup.of 1)⁻¹ := by
      rw [← mul_assoc, conj_pow]
    rw [h1, h2]
    exact hrelBS
  have hg : ∀ r ∈ relBS n, FreeGroup.lift gMap r = 1 := by
    rintro r rfl
    simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, gMap, ite_true,
      show (1 : Fin 2) ≠ 0 by decide, ite_false]
    have h1 : PresentedGroup.of 1 * ((PresentedGroup.of 0 : PresentedGroup (relDA n)) *
        PresentedGroup.of 1) ^ n * (PresentedGroup.of 1)⁻¹ =
        (PresentedGroup.of 1 * PresentedGroup.of 0) ^ n := by
      rw [shift_pow, mul_inv_cancel_right]
    rw [h1]
    exact hrelDA
  let φ : PresentedGroup (relDA n) →* PresentedGroup (relBS n) := PresentedGroup.toGroup hf
  let ψ : PresentedGroup (relBS n) →* PresentedGroup (relDA n) := PresentedGroup.toGroup hg
  have hψφ : ψ.comp φ = MonoidHom.id _ := by
    ext i
    fin_cases i <;> simp [φ, ψ, fMap, gMap]
  have hφψ : φ.comp ψ = MonoidHom.id _ := by
    ext i
    fin_cases i <;> simp [φ, ψ, fMap, gMap]
  let e : PresentedGroup (relDA n) ≃* PresentedGroup (relBS n) :=
    { toFun := φ
      invFun := ψ
      left_inv := fun x => congrFun (congrArg DFunLike.coe hψφ) x
      right_inv := fun x => congrFun (congrArg DFunLike.coe hφψ) x
      map_mul' := φ.map_mul }
  exact ⟨e, by simp [e, φ, fMap], by simp [e, φ, fMap]⟩

end OMA.S_arxiv_2410_17129

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17129.main := OMA.S_arxiv_2410_17129.w_main
