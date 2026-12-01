import OMAStatements.S_mo_378205
import Mathlib
open OMA.S_mo_378205
private def mat (x y z : G) : Matrix (Fin 3) (Fin 3) (ZMod 5) := ![x,y,z]
private lemma det_form (x y z : G) :
    (mat x y z).det = x 0 * y 1 * z 2 - x 0 * y 2 * z 1 - x 1 * y 0 * z 2 +
      x 1 * y 2 * z 0 + x 2 * y 0 * z 1 - x 2 * y 1 * z 0 := by
  exact Matrix.det_fin_three (mat x y z)
private noncomputable def f (x y z : G) : UnitAddCircle := ZMod.toAddCircle (mat x y z).det
private def alt {A : Type*} [AddCommGroup A] (c : G → G → G → A) (x y z : G) : A :=
  c x y z + c y z x + c z x y - c x z y - c z y x - c y x z
private theorem alt_zero (b : G → G → UnitAddCircle) (x y z : G) :
    alt (fun i j k => b j k - b (i+j) k + b i (j+k) - b i j) x y z = 0 := by
  unfold alt
  simp only [add_comm y x, add_comm z y, add_comm z x]
  abel

theorem OMA.solution : type_of% @OMA.S_mo_378205.main := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨f, ?_, ?_, ?_⟩
  · intro w x y z
    unfold f
    rw [← map_sub, ← map_add, ← map_sub, ← map_add, ← map_zero (ZMod.toAddCircle (N := 5))]
    congr 1
    simp only [det_form, Pi.add_apply]
    ring
  · rintro ⟨b,hb⟩
    let x : G := ![1,0,0]
    let y : G := ![0,1,0]
    let z : G := ![0,0,1]
    have h : alt f x y z = 0 := by
      convert alt_zero b x y z using 1
      unfold alt
      simp only [hb]
    unfold alt f at h
    rw [← map_add, ← map_add, ← map_sub, ← map_sub, ← map_sub, ← map_zero (ZMod.toAddCircle (N := 5))] at h
    have hh := ZMod.toAddCircle_injective 5 h
    have bad : (mat x y z).det + (mat y z x).det + (mat z x y).det -
        (mat x z y).det - (mat z y x).det - (mat y x z).det ≠ 0 := by
      simp only [det_form]
      norm_num [x,y,z] <;> decide
    exact bad hh
  · intro S hs
    refine ⟨0, ?_⟩
    intro x y z
    suffices h : (mat x y z).det = 0 by simp [f,h]
    by_contra hn
    let M := mat x y z
    have invM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hn)
    apply hs
    apply top_unique
    intro v _
    have row (i : Fin 3) : M i ∈ S := by
      fin_cases i <;> first | exact x.property | exact y.property | exact z.property
    have lin (a : G) : Matrix.vecMul a M ∈ S := by
      rw [Matrix.vecMul_eq_sum]
      apply S.sum_mem
      intro i _
      have ht := S.nsmul_mem (row i) (a i).val
      convert ht using 1
      ext j
      simp [nsmul_eq_mul]
    have hv := lin (Matrix.vecMul v M⁻¹)
    simpa [Matrix.vecMul_vecMul, invM] using hv
