import OMAStatements.S_arxiv_2212_10116
import Mathlib

namespace OMA.W289c

variable {R : Type} [CommRing R] {d : ℕ}

abbrev G (d : ℕ) := Fin d → ℤ

theorem natpow_eq (j : ℕ) (q : ℕ) : ((q : AddMonoidAlgebra R (G d)) ^ j) = AddMonoidAlgebra.single 0 ((q : R) ^ j) := by
  have : ((q : AddMonoidAlgebra R (G d))) = AddMonoidAlgebra.single 0 (q : R) := by
    simp [AddMonoidAlgebra.natCast_def]
  rw [this, AddMonoidAlgebra.single_pow]
  simp

theorem coeff_dvd (q j : ℕ) (A : AddMonoidAlgebra R (G d)) (h : ((q : AddMonoidAlgebra R (G d)) ^ j) ∣ A) (x : G d) :
    ((q : R) ^ j) ∣ A.coeff x := by
  obtain ⟨B, rfl⟩ := h
  rw [natpow_eq, AddMonoidAlgebra.coeff_single_mul_apply]
  exact dvd_mul_right _ _

noncomputable def E (q : ℕ) : AddMonoidAlgebra R (G d) →+* AddMonoidAlgebra R (G d) :=
  AddMonoidAlgebra.mapDomainRingHom R (nsmulAddMonoidHom (α := G d) q)

theorem E_single (q : ℕ) (a : G d) (c : R) : E q (AddMonoidAlgebra.single a c) = AddMonoidAlgebra.single (q • a) c := by
  simp [E]


theorem frob (q : ℕ) (hq : q.Prime) (hfrob : ∀ c : R, (q : R) ∣ c ^ q - c) (P : AddMonoidAlgebra R (G d)) :
    (q : AddMonoidAlgebra R (G d)) ∣ P ^ q - E q P := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => rw [zero_pow hq.ne_zero, map_zero, sub_zero]; exact dvd_zero _
  | add A B hA hB =>
    obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hq A B
    refine ⟨a + b + A * B * r, ?_⟩
    rw [hr, map_add]
    linear_combination ha + hb
  | single a c =>
    obtain ⟨e, he⟩ := hfrob c
    refine ⟨AddMonoidAlgebra.single (q • a) e, ?_⟩
    rw [AddMonoidAlgebra.single_pow, E_single]
    have h1 : ((q : AddMonoidAlgebra R (G d))) = AddMonoidAlgebra.single 0 (q : R) := by
      simp [AddMonoidAlgebra.natCast_def]
    rw [h1, AddMonoidAlgebra.single_mul_single, zero_add, ← he, ← AddMonoidAlgebra.single_sub]

theorem ct (q : ℕ) (Rr : AddMonoidAlgebra R (G d))
    (hR : ∀ b ∈ Rr.coeff.support, ∀ i : Fin d, Int.natAbs (b i) < q) (S : AddMonoidAlgebra R (G d)) :
    (E q S * Rr).coeff 0 = S.coeff 0 * Rr.coeff 0 := by
  classical
  induction S using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add A B hA hB => rw [map_add, add_mul, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, hA, hB, add_mul]
  | single a c =>
    rw [E_single, AddMonoidAlgebra.coeff_single_mul_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases ha : a = 0
    · subst ha; simp
    · rw [if_neg ha]
      have : Rr.coeff (-(q • a) + 0) = 0 := by
        by_contra hne
        have hm : (-(q • a) + 0) ∈ Rr.coeff.support := Finsupp.mem_support_iff.mpr hne
        obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
          by_contra hh
          push Not at hh
          exact ha (funext hh)
        have := hR _ hm i
        simp only [add_zero, Pi.neg_apply, nsmul_eq_mul, Int.natAbs_neg] at this
        have h3 : ((↑q * a) i).natAbs = q * (a i).natAbs := by simp [Int.natAbs_mul]
        rw [h3] at this
        have h2 : 1 ≤ (a i).natAbs := by
          have := Int.natAbs_pos.mpr hi; omega
        nlinarith
      rw [this, mul_zero, zero_mul]

end OMA.W289c

theorem OMA.solution : type_of% @OMA.S_arxiv_2212_10116.main := by
  intro p d inst P Q n k r s hr hrs hsupp
  have hp : p.Prime := inst.out
  have hfrob : ∀ c : PadicInt p, (p : PadicInt p) ∣ c ^ p - c := by
    intro c
    have h1 : c ^ p - c ∈ RingHom.ker (PadicInt.toZMod (p := p)) := by
      rw [RingHom.mem_ker, map_sub, map_pow, ZMod.pow_card, sub_self]
    rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at h1
    exact h1
  set Rr := P ^ k * Q with hRr
  have key1 : ∀ j : ℕ, ((p : AddMonoidAlgebra (PadicInt p) (Fin d → ℤ)) ^ (j + 1)) ∣
      P ^ (p ^ (j + 1) * n) - OMA.W289c.E p (P ^ (p ^ j * n)) := by
    intro j
    have h1 := dvd_sub_pow_of_dvd_sub (OMA.W289c.frob p hp hfrob P) j
    have h2 := h1.trans (sub_dvd_pow_sub_pow ((P ^ p) ^ p ^ j) ((OMA.W289c.E p P) ^ p ^ j) n)
    rw [← pow_mul, ← pow_mul, ← map_pow, ← map_pow] at h2
    have e1 : p ^ (j + 1) * n = p * (p ^ j * n) := by ring
    rw [e1, pow_mul P (p ^ j) n]
    exact h2
  have hone : ∀ b ∈ (1 : AddMonoidAlgebra (PadicInt p) (Fin d → ℤ)).coeff.support,
      ∀ i : Fin d, Int.natAbs (b i) < p := by
    intro b hb i
    have : b = 0 := by
      by_contra hne
      rw [Finsupp.mem_support_iff, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply, if_neg (Ne.symm hne)] at hb
      exact hb rfl
    subst this; simp [hp.pos]
  set u : ℕ → PadicInt p := fun j => (P ^ (p ^ j * n)).coeff 0 with hu
  set T : ℕ → PadicInt p := fun j => (P ^ (p ^ j * n) * Rr).coeff 0 with hT
  have hTU : ∀ j, ((p : PadicInt p) ^ (j + 1)) ∣ T (j + 1) - u j * Rr.coeff 0 := by
    intro j
    have := OMA.W289c.coeff_dvd p (j+1) _ (dvd_mul_of_dvd_left (key1 j) Rr) 0
    rw [sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, OMA.W289c.ct p Rr hsupp] at this
    exact this
  have hUU : ∀ j, ((p : PadicInt p) ^ (j + 1)) ∣ u (j + 1) - u j := by
    intro j
    have := OMA.W289c.coeff_dvd p (j+1) _ (dvd_mul_of_dvd_left (key1 j) 1) 0
    rw [sub_mul, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, OMA.W289c.ct p 1 hone] at this
    simpa [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] using this
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, s = r' + 1 + m := ⟨s - (r' + 1), by omega⟩
  have chain : ∀ m, ((p : PadicInt p) ^ (r' + 1)) ∣ u (r' + m) - u r' := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := (pow_dvd_pow (p : PadicInt p) (show r' + 1 ≤ r' + m + 1 by omega)).trans
        (hUU (r' + m))
      have : u (r' + (m + 1)) - u r' = (u (r' + m + 1) - u (r' + m)) + (u (r' + m) - u r') := by
        rw [← add_assoc]; ring
      rw [this]
      exact dvd_add h ih
  have hA := (pow_dvd_pow (p : PadicInt p) (show r' + 1 ≤ r' + m + 1 by omega)).trans
    (hTU (r' + m))
  have hB := hTU r'
  have hfin : ((p : PadicInt p) ^ (r' + 1)) ∣ T (r' + 1 + m) - T (r' + 1) := by
    have e : T (r' + 1 + m) - T (r' + 1) = (T (r' + m + 1) - u (r' + m) * Rr.coeff 0)
        - (T (r' + 1) - u r' * Rr.coeff 0) + (u (r' + m) - u r') * Rr.coeff 0 := by
      rw [show r' + 1 + m = r' + m + 1 by omega]; ring
    rw [e]
    exact dvd_add (dvd_sub hA hB) (dvd_mul_of_dvd_left (chain m) _)
  have e1 : ∀ j, P ^ (p ^ j * n + k) * Q = P ^ (p ^ j * n) * Rr := by
    intro j; rw [hRr, pow_add, mul_assoc]
  rw [e1, e1]
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact hfin

