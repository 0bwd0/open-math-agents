import OMAStatements.S_mo_459632
import Mathlib
open OMA.S_mo_459632 MvPolynomial UniqueFactorizationMonoid
private theorem sym_assoc {n} {a b : P n} (h : Associated a b) (ha : a.IsSymmetric) : b.IsSymmetric := by
  obtain ⟨u, rfl⟩ := h
  have hu := (MvPolynomial.isUnit_iff.mp u.isUnit).2
  have he : (↑u : P n) = C (coeff 0 (↑u : P n)) := by
    ext m
    by_cases hm : m = 0
    · simp [hm]
    · simp [coeff_C, hm, Ne.symm hm, (isNilpotent_iff_eq_zero.mp (hu m hm))]
  rw [he]
  exact ha.mul (IsSymmetric.C _)

theorem OMA.solution : type_of% @OMA.S_mo_459632.main := by
  classical
  intro n hn c A hv ha hA
  constructor
  · rintro ⟨B,D,hB,hD,ub,ud,rfl⟩
    by_cases hz : num c = 0
    · exact Or.inl hz
    right
    have hb : B ≠ 0 := by rintro rfl; simp_all
    have hh := prod_normalizedFactors hb
    obtain ⟨u,hu⟩ := hh
    let s := normalizedFactors B
    have he : s.prod * ↑u = B := hu
    have hdvd : B ∣ num c := by rw [← hA]; exact dvd_mul_of_dvd_right (dvd_mul_right B D) _
    refine ⟨s, (dvd_iff_normalizedFactors_le_normalizedFactors hb hz).mp hdvd, sym_assoc (Associated.symm ⟨u,he⟩) hB, ?_, ?_, ?_⟩
    · intro h; exact ub (he ▸ h.mul u.isUnit)
    · use ↑u * D; calc
        num c = alt n 0 * (B * D) := hA.symm
        _ = (alt n 0 * s.prod) * (↑u * D) := by conv_lhs => rw [← he];
                                                ring
    · intro h
      have eqn : num c = (alt n 0 * s.prod) * (↑u * D) := by calc
        num c = alt n 0 * (B * D) := hA.symm
        _ = (alt n 0 * s.prod) * (↑u * D) := by conv_lhs => rw [← he];
                                                ring
      obtain ⟨w,hw⟩ := h
      rw [eqn] at hw
      have hne : alt n 0 * s.prod ≠ 0 := by intro hh; simp [hh] at eqn; contradiction
      have eq := mul_left_cancel₀ hne hw
      exact ud (isUnit_of_mul_isUnit_right (eq ▸ w.isUnit))
  · rintro (hz | ⟨s,_,hs,us,⟨D,hD⟩,hna⟩)
    · have h0 : A = 0 := (mul_eq_zero.mp (hA.trans hz)).resolve_left hv
      exact ⟨0,0,IsSymmetric.zero,IsSymmetric.zero,by simp,by simp,by simp [h0]⟩
    · have he : A = s.prod * D := mul_left_cancel₀ hv (by rw [hA,hD]; ring)
      have hne : s.prod ≠ 0 := by intro hh; simp [hh] at hD hna; simp_all
      refine ⟨s.prod,D,hs,?_,us,?_,he⟩
      · intro e
        apply mul_left_cancel₀ hne
        have hh := ha e
        rw [he, map_mul, hs e] at hh
        exact hh
      · rintro ⟨u,hu⟩
        exact hna ⟨u,by rw [hu,hD]⟩
