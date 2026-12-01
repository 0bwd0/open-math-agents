import OMAStatements.S_mo_311790
import Mathlib

open OMA.S_mo_311790

theorem OMA.solution : type_of% @OMA.S_mo_311790.main := by
  intro n
  constructor
  · intro hn
    refine ⟨?_, ?_⟩
    · rw [finrank_euclideanSpace_fin]
      exact hn.two_le
    · rintro ⟨U, W, _, _, _, _, hU, hW, ⟨e⟩⟩
      have hfin : n = Module.finrank ℝ U * Module.finrank ℝ W := by
        have h1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) =
            Module.finrank ℝ (TensorProduct ℝ U W) :=
          LinearEquiv.finrank_eq e
        rw [finrank_euclideanSpace_fin, Module.finrank_tensorProduct] at h1
        exact h1
      have hdvd : Module.finrank ℝ U ∣ n := ⟨Module.finrank ℝ W, hfin⟩
      rcases hn.eq_one_or_self_of_dvd _ hdvd with h1 | h2
      · omega
      · have hmul : Module.finrank ℝ U * 1 = Module.finrank ℝ U * Module.finrank ℝ W := by
          rw [mul_one, ← hfin, h2]
        have hW1 : 1 = Module.finrank ℝ W := Nat.eq_of_mul_eq_mul_left (by omega) hmul
        omega
  · rintro ⟨hn2, hno⟩
    rw [finrank_euclideanSpace_fin] at hn2
    by_contra hnp
    obtain ⟨a, ha_dvd, ha2, ha_lt⟩ := Nat.exists_dvd_of_not_prime2 hn2 hnp
    obtain ⟨b, hab⟩ := ha_dvd
    have hb2 : 2 ≤ b := by
      by_contra hb_lt
      have hb1 : b ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb1 with rfl | rfl <;> omega
    apply hno
    refine ⟨EuclideanSpace ℝ (Fin a), EuclideanSpace ℝ (Fin b), inferInstance, inferInstance,
      inferInstance, inferInstance, ?_, ?_, ?_⟩
    · rw [finrank_euclideanSpace_fin]; exact ha2
    · rw [finrank_euclideanSpace_fin]; exact hb2
    · apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
      rw [finrank_euclideanSpace_fin, Module.finrank_tensorProduct,
        finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, hab]
