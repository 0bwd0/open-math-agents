import OMAStatements.S_mo_79355
import Mathlib

namespace OMA.P793

def rc (q : ℕ) : ℕ :=
  ((Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ ∃ x < q, x * x % q = m % q)).card

def nc (q : ℕ) : ℕ :=
  ((Finset.Icc 1 q).filter (fun m => 3 * m < q ∧ ¬ ∃ x < q, x * x % q = m % q)).card

theorem key (q m : ℕ) (hq : 0 < q) :
    IsSquare ((m : ℕ) : ZMod q) ↔ ∃ x < q, x * x % q = m % q := by
  have : NeZero q := ⟨hq.ne'⟩
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r.val, ZMod.val_lt r, ?_⟩
    have h1 := congrArg ZMod.val hr
    rw [ZMod.val_mul, ZMod.val_natCast] at h1
    exact h1.symm
  · rintro ⟨x, -, hx⟩
    refine ⟨(x : ZMod q), ?_⟩
    rw [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
    exact hx.symm

theorem c7 : nc 7 < rc 7 := by decide +kernel

theorem c11 : nc 11 < rc 11 := by decide +kernel

theorem c19 : nc 19 < rc 19 := by decide +kernel

theorem c23 : nc 23 < rc 23 := by decide +kernel

theorem c31 : nc 31 < rc 31 := by decide +kernel

theorem c43 : nc 43 < rc 43 := by decide +kernel

theorem c47 : nc 47 < rc 47 := by decide +kernel

theorem c59 : nc 59 < rc 59 := by decide +kernel

theorem c67 : nc 67 < rc 67 := by decide +kernel

theorem c71 : nc 71 < rc 71 := by decide +kernel

theorem c79 : nc 79 < rc 79 := by decide +kernel

theorem c83 : nc 83 < rc 83 := by decide +kernel

theorem c103 : nc 103 < rc 103 := by decide +kernel

theorem c107 : nc 107 < rc 107 := by decide +kernel

theorem c127 : nc 127 < rc 127 := by decide +kernel

theorem c131 : nc 131 < rc 131 := by decide +kernel

theorem c139 : nc 139 < rc 139 := by decide +kernel

theorem c151 : nc 151 < rc 151 := by decide +kernel

theorem c163 : nc 163 < rc 163 := by decide +kernel

theorem c167 : nc 167 < rc 167 := by decide +kernel

theorem c179 : nc 179 < rc 179 := by decide +kernel

theorem c191 : nc 191 < rc 191 := by decide +kernel

theorem c199 : nc 199 < rc 199 := by decide +kernel

theorem c211 : nc 211 < rc 211 := by decide +kernel

theorem c223 : nc 223 < rc 223 := by decide +kernel

theorem c227 : nc 227 < rc 227 := by decide +kernel

theorem c239 : nc 239 < rc 239 := by decide +kernel

theorem c251 : nc 251 < rc 251 := by decide +kernel

theorem c263 : nc 263 < rc 263 := by decide +kernel

theorem c271 : nc 271 < rc 271 := by decide +kernel

theorem c283 : nc 283 < rc 283 := by decide +kernel

theorem c307 : nc 307 < rc 307 := by decide +kernel

theorem c311 : nc 311 < rc 311 := by decide +kernel

theorem c331 : nc 331 < rc 331 := by decide +kernel

theorem c347 : nc 347 < rc 347 := by decide +kernel

theorem c359 : nc 359 < rc 359 := by decide +kernel

theorem c367 : nc 367 < rc 367 := by decide +kernel

theorem c379 : nc 379 < rc 379 := by decide +kernel

theorem c383 : nc 383 < rc 383 := by decide +kernel

theorem c419 : nc 419 < rc 419 := by decide +kernel

theorem c431 : nc 431 < rc 431 := by decide +kernel

theorem c439 : nc 439 < rc 439 := by decide +kernel

theorem c443 : nc 443 < rc 443 := by decide +kernel

theorem c463 : nc 463 < rc 463 := by decide +kernel

theorem c467 : nc 467 < rc 467 := by decide +kernel

theorem c479 : nc 479 < rc 479 := by decide +kernel

theorem c487 : nc 487 < rc 487 := by decide +kernel

theorem c491 : nc 491 < rc 491 := by decide +kernel

theorem c499 : nc 499 < rc 499 := by decide +kernel

theorem inl : ∀ q < 500, (q % 4 = 3 ∧ 3 < q ∧ (∀ d < q, 2 ≤ d → q % d ≠ 0)) →
    q ∈ [7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151, 163, 167, 179, 191, 199, 211, 223, 227, 239, 251, 263, 271, 283, 307, 311, 331, 347, 359, 367, 379, 383, 419, 431, 439, 443, 463, 467, 479, 487, 491, 499] := by
  decide +kernel

theorem big (q : ℕ) (h : q ∈ [7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151, 163, 167, 179, 191, 199, 211, 223, 227, 239, 251, 263, 271, 283, 307, 311, 331, 347, 359, 367, 379, 383, 419, 431, 439, 443, 463, 467, 479, 487, 491, 499]) : nc q < rc q := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact c7
  · exact c11
  · exact c19
  · exact c23
  · exact c31
  · exact c43
  · exact c47
  · exact c59
  · exact c67
  · exact c71
  · exact c79
  · exact c83
  · exact c103
  · exact c107
  · exact c127
  · exact c131
  · exact c139
  · exact c151
  · exact c163
  · exact c167
  · exact c179
  · exact c191
  · exact c199
  · exact c211
  · exact c223
  · exact c227
  · exact c239
  · exact c251
  · exact c263
  · exact c271
  · exact c283
  · exact c307
  · exact c311
  · exact c331
  · exact c347
  · exact c359
  · exact c367
  · exact c379
  · exact c383
  · exact c419
  · exact c431
  · exact c439
  · exact c443
  · exact c463
  · exact c467
  · exact c479
  · exact c487
  · exact c491
  · exact c499

end OMA.P793

theorem OMA.solution : type_of% @OMA.S_mo_79355.main := by
  intro q hq h4 h3 h500
  have hpos : 0 < q := by omega
  have e1 : OMA.S_mo_79355.resCount q = OMA.P793.rc q := by
    unfold OMA.S_mo_79355.resCount OMA.P793.rc
    congr 1
    ext m
    simp only [Finset.mem_filter, OMA.P793.key q m hpos]
  have e2 : OMA.S_mo_79355.nonresCount q = OMA.P793.nc q := by
    unfold OMA.S_mo_79355.nonresCount OMA.P793.nc
    congr 1
    ext m
    simp only [Finset.mem_filter, OMA.P793.key q m hpos]
  rw [e1, e2]
  refine OMA.P793.big q (OMA.P793.inl q h500 ⟨h4, h3, ?_⟩)
  intro d hd h2 hmod
  have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hmod
  rcases hq.eq_one_or_self_of_dvd d hdvd with h | h <;> omega
