import OMAStatements.S_mo_429742
import Mathlib

theorem rep_iff_259 {X : Type} [CommGroup X] (f : X → X) (n : ℕ) :
    OMA.S_mo_429742.IsRep f n ↔ ∃ c : X, ∀ x, f x = c * x ^ n := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a 0 * ∏ i : Fin n, a i.succ, fun x => ?_⟩
    rw [ha x, List.prod_ofFn, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    rw [mul_assoc, mul_comm (x ^ n)]
  · rintro ⟨c, hc⟩
    refine ⟨Fin.cons c (fun _ => 1), fun x => ?_⟩
    rw [hc x, List.prod_ofFn]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_429742.main := by
  intro X _ _
  have he := Monoid.exponent_ne_zero_of_finite (G := X)
  set e := Monoid.exponent X with he_def
  constructor
  · rintro f ⟨n, hn, hrep⟩
    obtain ⟨c, hc⟩ := (rep_iff_259 f n).1 hrep
    have key : OMA.S_mo_429742.IsRep f ((n - 1) % e + 1) := by
      rw [rep_iff_259]
      refine ⟨c, fun x => ?_⟩
      rw [hc x]
      congr 1
      have h1 : n = e * ((n - 1) / e) + ((n - 1) % e + 1) := by
        have := Nat.div_add_mod (n - 1) e
        omega
      conv_lhs => rw [h1, pow_add, pow_mul, Monoid.pow_exponent_eq_one, one_pow, one_mul]
    have hle : OMA.S_mo_429742.deg f ≤ (n - 1) % e + 1 :=
      Nat.sInf_le ⟨by omega, key⟩
    have := Nat.mod_lt (n - 1) (Nat.pos_of_ne_zero he)
    omega
  · have hset : ∀ n, OMA.S_mo_429742.IsRep (fun _ : X => (1 : X)) n ↔ ∀ x : X, x ^ n = 1 := by
      intro n
      rw [rep_iff_259]
      constructor
      · rintro ⟨c, hc⟩ x
        have h1 := hc 1
        simp only [one_pow, mul_one] at h1
        have h2 := hc x
        rw [← h1, one_mul] at h2
        exact h2.symm
      · intro h
        exact ⟨1, fun x => by rw [h x, mul_one]⟩
    apply le_antisymm
    · exact Nat.sInf_le ⟨Nat.one_le_iff_ne_zero.2 he, (hset e).2 Monoid.pow_exponent_eq_one⟩
    · apply le_csInf
      · exact ⟨e, Nat.one_le_iff_ne_zero.2 he, (hset e).2 Monoid.pow_exponent_eq_one⟩
      · rintro n ⟨hn, hrep⟩
        exact Nat.le_of_dvd hn (Monoid.exponent_dvd_of_forall_pow_eq_one ((hset n).1 hrep))
