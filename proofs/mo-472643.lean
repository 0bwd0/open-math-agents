import OMAStatements.S_mo_472643
import Mathlib
open OMA.S_mo_472643
private theorem invs (a b : ℤ) (p : ℕ) : (frey a b p).c₄ = 16*((a^p)^2+a^p*b^p+(b^p)^2) ∧ (frey a b p).Δ = 16*(a^p*b^p*(a^p+b^p))^2 := by
  constructor <;> simp [frey, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_472643.main := by
  intro a b c p l hp h5 hl h2 ha hb hc hab hbc hca he
  dsimp only
  have : Fact l.Prime := ⟨hl⟩
  have two : (2 : ZMod l) ≠ 0 := by
    intro h
    have hd : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp (by simpa using h)
    exact h2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp hd)
  have sixteen : (16 : ZMod l) ≠ 0 := by convert pow_ne_zero 4 two using 1 <;> norm_num
  have eqn : (a : ZMod l)^p + (b : ZMod l)^p = -(c : ZMod l)^p := by simpa using congrArg (Int.cast : ℤ → ZMod l) (show a^p+b^p = -c^p by linarith)
  have pp : p ≠ 0 := by omega
  have D := (invs a b p).2
  have C := (invs a b p).1
  have crit : (l : ℤ) ∣ (frey a b p).Δ ↔ (l : ℤ) ∣ a*b*c := by
    rw [D, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [eqn]
    simp [mul_eq_zero, sixteen, pp, pow_eq_zero_iff]
  have unitC : (l : ℤ) ∣ (frey a b p).Δ → ¬ (l : ℤ) ∣ (frey a b p).c₄ := by
    intro hd hC
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (crit.mp hd)
    rw [C] at hC
    have v := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hC
    push_cast at z v
    have v' := (mul_eq_zero.mp v).resolve_left sixteen
    obtain ⟨x,y,hxy⟩ := hab
    have hh : (x : ZMod l)*a + (y : ZMod l)*b = 1 := by simpa using congrArg (Int.cast : ℤ → ZMod l) hxy
    rcases mul_eq_zero.mp z with zab|zc
    · rcases mul_eq_zero.mp zab with za|zb
      · simp [za, zero_pow pp, pow_eq_zero_iff, pp] at v'
        simp [za,v'] at hh
      · simp [zb, zero_pow pp, pow_eq_zero_iff, pp] at v'
        simp [zb,v'] at hh
    · rw [zc,zero_pow pp,neg_zero] at eqn
      have zz : (a : ZMod l)^p = -(b : ZMod l)^p := by linear_combination eqn
      rw [zz] at v'
      have bz : ((b : ZMod l)^p)^2 = 0 := by linear_combination v'
      have bz' : (b : ZMod l) = 0 := by simpa [pow_eq_zero_iff, pp] using bz
      simp [bz', zero_pow pp, pow_eq_zero_iff, pp] at zz
      simp [bz',zz] at hh
  refine ⟨?_,crit,unitC⟩
  intro m n r s d e hn hd he' h4 h12 hm
  have prime : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  have aux (k : ℕ) (hk : k ≠ 0) (t w f : ℤ) (hf : ¬ (l : ℤ) ∣ f) (h : f*n^k*w=m^k*t) : (l : ℤ) ∣ w := by
    have H : (l : ℤ) ∣ f*n^k*w := h ▸ dvd_mul_of_dvd_left (dvd_pow hm hk) t
    exact (prime.dvd_mul.mp H).resolve_left (fun hh => ((prime.dvd_mul.mp hh).resolve_left hf |> prime.dvd_of_dvd_pow) |> hn)
  exact unitC (aux 12 (by decide) s _ e he' h12) (aux 4 (by decide) r _ d hd h4)
