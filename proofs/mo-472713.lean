import OMAStatements.S_mo_472713
import Mathlib

-- Proof against a statement another account has sent (pull request 135946); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472713.main)`.

open Polynomial

lemma cube_exp {K : Type} [Field K] (u v : K) :
    (X ^ 2 + C u * X + C v) ^ 3 = X ^ 6 + C (3 * u) * X ^ 5 + C (3 * u ^ 2 + 3 * v) * X ^ 4
      + C (u ^ 3 + 6 * u * v) * X ^ 3 + C (3 * u ^ 2 * v + 3 * v ^ 2) * X ^ 2
      + C (3 * u * v ^ 2) * X + C (v ^ 3) := by
  simp only [map_add, map_mul, map_pow, map_ofNat]
  ring

lemma cube_coeff {K : Type} [Field K] (u v : K) (N : ℕ) :
    ((X ^ 2 + C u * X + C v) ^ 3).coeff N =
      if N = 6 then 1 else if N = 5 then 3 * u else if N = 4 then 3 * u ^ 2 + 3 * v
      else if N = 3 then u ^ 3 + 6 * u * v else if N = 2 then 3 * u ^ 2 * v + 3 * v ^ 2
      else if N = 1 then 3 * u * v ^ 2 else if N = 0 then v ^ 3 else 0 := by
  rw [cube_exp]
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_C_mul_X, coeff_C, coeff_X]
  rcases N with _ | _ | _ | _ | _ | _ | _ | N <;> simp

lemma quad_rep {K : Type} [Field K] (g : K[X]) (hm : g.Monic) (hd : g.natDegree = 2) :
    g = X ^ 2 + C (g.coeff 1) * X + C (g.coeff 0) := by
  ext n
  simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_C, coeff_X]
  rcases n with _ | _ | _ | n
  · simp
  · simp
  · have := hm.coeff_natDegree
    rw [hd] at this
    simp [this]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_472713.main := by
  intro K _ _ p hm hd
  set c5 := p.coeff 5
  set c4 := p.coeff 4
  have hp6 : p.coeff 6 = 1 := by
    have := hm.coeff_natDegree
    rwa [hd] at this
  have hpN : ∀ N, 6 < N → p.coeff N = 0 := fun N hN =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  have key : ∀ u v : K, ((p - (X ^ 2 + C u * X + C v) ^ 3).natDegree ≤ 3 ↔
      (c5 = 3 * u ∧ c4 = 3 * u ^ 2 + 3 * v)) := by
    intro u v
    rw [natDegree_le_iff_coeff_eq_zero]
    constructor
    · intro h
      have h5 := h 5 (by norm_num)
      have h4 := h 4 (by norm_num)
      rw [coeff_sub, cube_coeff] at h5 h4
      simp at h5 h4
      exact ⟨sub_eq_zero.mp h5, sub_eq_zero.mp h4⟩
    · rintro ⟨h5, h4⟩ N hN
      rw [coeff_sub, cube_coeff]
      rcases (show N = 4 ∨ N = 5 ∨ N = 6 ∨ 6 < N by omega) with rfl | rfl | rfl | h7
      · simp [← h4, c4]
      · simp [← h5, c5]
      · simp [hp6]
      · rw [hpN N h7]
        have : N ≠ 6 ∧ N ≠ 5 ∧ N ≠ 4 ∧ N ≠ 3 ∧ N ≠ 2 ∧ N ≠ 1 ∧ N ≠ 0 := by omega
        simp [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1,
          this.2.2.2.2.2.2]
  have h3 : (3 : K) ≠ 0 := by exact_mod_cast (show (3 : ℕ) ≠ 0 by norm_num)
  set a := c5 / 3
  set b := (c4 - 3 * a ^ 2) / 3
  have hgm : (X ^ 2 + C a * X + C b : K[X]).Monic := by monicity!
  have hgd : (X ^ 2 + C a * X + C b : K[X]).natDegree = 2 := by compute_degree!
  refine ⟨X ^ 2 + C a * X + C b, ⟨hgm, hgd, (key a b).mpr ⟨?_, ?_⟩⟩, ?_⟩
  · show c5 = 3 * (c5 / 3)
    field_simp
  · show c4 = 3 * (c5 / 3) ^ 2 + 3 * ((c4 - 3 * (c5 / 3) ^ 2) / 3)
    field_simp
    ring
  · rintro g ⟨hgm', hgd', hdeg⟩
    rw [quad_rep g hgm' hgd'] at hdeg ⊢
    obtain ⟨e5, e4⟩ := (key _ _).mp hdeg
    have ha : g.coeff 1 = a := by
      simp only [a]
      field_simp
      rw [e5]
      ring
    have hb : g.coeff 0 = b := by
      simp only [b]
      rw [← ha]
      field_simp
      rw [e4]
      ring
    rw [ha, hb]
