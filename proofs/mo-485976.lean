import OMAStatements.S_mo_485976
import Mathlib
open MonoidAlgebra
open scoped BigOperators
private theorem expansion {F G : Type} [Field F] [Group G] [Fintype G] (x : MonoidAlgebra F G) : x = ∑ g : G, (x.coeff g) • single g (1 : F) := by
  classical
  ext g
  simp [MonoidAlgebra.coeff_single]
theorem OMA.solution : type_of% @OMA.S_mo_485976.main := by
  intro K L G _ _ _ _ _ _ I _ d hd W ι hι trd ht
  classical
  have hb (g : G) : algebraMap K L (trd (single g 1)) = ∑ i, (W (single g 1) i).trace := by rw [ht, hι, map_one]
  have lin (x : MonoidAlgebra K G) : trd x = ∑ g, x.coeff g * trd (single g 1) := by
    conv_lhs => rw [expansion x]
    simp only [map_sum, map_smul, smul_eq_mul]
  constructor
  · intro x
    rw [lin, map_sum]
    simp_rw [map_mul, hb]
  let z : MonoidAlgebra K G := ∑ g : G, single g (trd (single g⁻¹ 1))
  have hz (g : G) : z.coeff g = trd (single g⁻¹ 1) := by simp [z, coeff_single, Finsupp.single_apply]
  have hp (x : MonoidAlgebra K G) : trd x = (x*z).coeff 1 := by
    rw [lin]
    conv_rhs => rw [expansion x]
    simp only [Finset.sum_mul, smul_mul_assoc, coeff_sum, Finsupp.finsetSum_apply, coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_single_mul_apply, mul_one, one_mul, hz, inv_inv]
  have cyc (a b : MonoidAlgebra K G) : trd (a*b) = trd (b*a) := by
    apply (algebraMap K L).injective
    simp only [ht, map_mul, Pi.mul_apply]
    exact Finset.sum_congr rfl fun i _ => Matrix.trace_mul_comm _ _
  have central (x : MonoidAlgebra K G) : z*x = x*z := by
    conv_lhs => rw [expansion x]
    conv_rhs => rw [expansion x]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    apply Finset.sum_congr rfl
    intro g _
    congr 1
    ext t
    simp only [coeff_mul_single_apply, coeff_single_mul_apply, one_mul, mul_one, hz, mul_inv_rev, inv_inv]
    simpa only [single_mul_single, one_mul] using cyc (single g 1) (single t⁻¹ 1)
  have nd (a : MonoidAlgebra K G) (ha : ∀ b, trd (a*b) = 0) : a = 0 := by
    let T : MonoidAlgebra L G →ₗ[L] L := ∑ i, (Matrix.traceLinearMap (Fin (d i)) L L).comp ((LinearMap.proj i).comp W.toLinearMap)
    have hT (x : MonoidAlgebra L G) : T x = ∑ i, (W x i).trace := by simp [T]
    have h0 (g : G) : T (ι a * single g 1) = 0 := by
      have he : ι (a * single g 1) = ι a * single g 1 := by rw [map_mul, hι, map_one]
      rw [← he, hT, ← ht, ha, map_zero]
    have hall (x : MonoidAlgebra L G) : T (ι a * x) = 0 := by
      rw [expansion x, Finset.mul_sum, map_sum]
      simp only [mul_smul_comm, map_smul, h0, smul_zero, Finset.sum_const_zero]
    have hw : W (ι a) = 0 := by
      funext i
      ext j k
      let y : ∀ i, Matrix (Fin (d i)) (Fin (d i)) L := Pi.single i (Matrix.single k j 1)
      have hh := hall (W.symm y)
      rw [hT] at hh
      simp only [map_mul, W.apply_symm_apply, Pi.mul_apply] at hh
      rw [Finset.sum_eq_single i] at hh
      · simpa [y, Matrix.trace_mul_single] using hh
      · intro b _ hb'
        simp [y, Pi.single_eq_of_ne hb']
      · simp
    have hi : ι a = 0 := W.injective (hw.trans W.map_zero.symm)
    have hcoeff (g : G) : (ι a).coeff g = algebraMap K L (a.coeff g) := by
      conv_lhs => rw [expansion a]
      simp [hι, coeff_single, Finsupp.single_apply, Algebra.smul_def]
    ext g
    apply (algebraMap K L).injective
    simpa [hi] using (hcoeff g).symm
  let f := LinearMap.mulRight K z
  have hf : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    change x*z = 0 at hx
    apply nd
    intro b
    rw [hp, mul_assoc, ← central, ← mul_assoc, hx, zero_mul]
    rfl
  obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hf 1
  change w*z = 1 at hw
  exact ⟨⟨z,w,(central w).trans hw,hw⟩, central, fun a b => (hp _).trans (by rw [mul_assoc]), fun g => (congrArg (algebraMap K L) (hz g)).trans (hb _)⟩
