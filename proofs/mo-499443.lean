import OMAStatements.S_mo_499443
import Mathlib

open OMA.S_mo_499443

theorem OMA.solution : type_of% @OMA.S_mo_499443.main := by
  intro R _
  constructor
  · intro x y
    rw [de, iInf_lt_iff, Ideal.Quotient.eq, mem_nilradical]
    constructor
    · rintro ⟨⟨n, hn⟩, -⟩
      exact ⟨n+1, hn⟩
    · rintro ⟨n, hn⟩
      exact ⟨⟨n, by rw [pow_succ, hn, zero_mul]⟩, WithTop.coe_lt_top _⟩
  · intro _ I J
    rw [di, iInf_lt_iff]
    constructor
    · rintro ⟨⟨n, K, he, hk⟩, -⟩
      have hle : K ≤ nilradical R := (Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian K)).mp ⟨n+1, hk⟩
      have he' := congrArg (fun A : Ideal R => A ⊔ nilradical R) he
      simpa only [sup_assoc, sup_eq_right.mpr hle] using he'
    · intro h
      obtain ⟨n, hn⟩ := IsNoetherianRing.isNilpotent_nilradical R
      exact ⟨⟨n, nilradical R, h, by rw [pow_succ, hn, zero_mul]⟩, WithTop.coe_lt_top _⟩
