import OMAStatements.S_mo_323581
import Mathlib
open OMA.S_mo_323581
namespace Example323581
abbrev A := (i : ℕ × ℕ) → ZMod (2^(i.2+1))
abbrev q := Ideal.Quotient.mk (nilradical A)
abbrev R := (Subring.map (Int.castRingHom _) ⊤).comap q
lemma approx (x : R) : ∃ z : ℤ, IsNilpotent (x - z) := by
  obtain ⟨z, _, hz⟩ := x.property
  refine ⟨z, ?_⟩
  have h : q (x.val - (z : A)) = 0 := by simpa using sub_eq_zero.mpr hz.symm
  have hn := (Ideal.Quotient.eq_zero_iff_mem.mp h)
  obtain ⟨k,hk⟩ := (show IsNilpotent (x.val - (z : A)) from hn)
  exact ⟨k, Subtype.ext (by simpa using hk)⟩
lemma accR : ACC R := by
  intro I hr
  let J : ℕ →o Ideal ℤ := ⟨fun n => (I n).comap (Int.castRingHom R), fun _ _ h => Ideal.comap_mono (I.monotone h)⟩
  obtain ⟨n,hn⟩ := wellFoundedGT_iff_monotone_chain_condition.mp (wellFoundedGT : WellFoundedGT (Ideal ℤ)) J
  refine ⟨n, fun m hm => le_antisymm (I.monotone hm) ?_⟩
  intro x hx
  obtain ⟨z,k,hk⟩ := approx x
  have hd (i : ℕ) : x - z ∈ I i := (hr i) ⟨k,hk ▸ (I i).zero_mem⟩
  have hz : z ∈ J m := by
    change (z : R) ∈ I m
    convert (I m).sub_mem hx (hd m) using 1; ring
  rw [← hn m hm] at hz
  simpa using (I n).add_mem (hd n) (show (z:R) ∈ I n from hz)
noncomputable def atom (j k : ℕ) : R := by
  classical
  let a : A := fun i => if i = (j,k) then 2 else 0
  have h : a ^ (k+1) = 0 := by
    funext i
    change (if i = (j,k) then (2 : ZMod (2^(i.2+1))) else 0) ^ (k+1) = 0
    split_ifs with hi
    · subst i
      exact_mod_cast (ZMod.natCast_self (2^(k+1)))
    · simp
  have ha : a ∈ nilradical A := ⟨k+1, h⟩
  have hq : q a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  exact ⟨a, by rw [Subring.mem_comap]; rw [hq]; exact (Subring.map (Int.castRingHom _) ⊤).zero_mem⟩
abbrev ev (i : ℕ × ℕ) := PowerSeries.map ((Pi.evalRingHom _ i).comp R.subtype)
noncomputable def f (j : ℕ) := PowerSeries.mk (atom j)
lemma evalf (i : ℕ × ℕ) (j : ℕ) : ev i (f j) = if i.1 = j then PowerSeries.monomial i.2 2 else 0 := by
  classical
  ext k
  simp only [ev, PowerSeries.coeff_map, f, PowerSeries.coeff_mk, RingHom.comp_apply, Pi.evalRingHom_apply, Subring.subtype_apply, atom]
  split_ifs <;> simp_all [PowerSeries.coeff_monomial, Prod.ext_iff, eq_comm]
noncomputable def chain : ℕ →o Ideal (PowerSeries R) := ⟨fun n => (⨅ i : {i : ℕ × ℕ // n ≤ i.1}, RingHom.ker (ev i.val)).radical, by
  intro n m h
  apply Ideal.radical_mono
  apply le_iInf
  intro i
  exact iInf_le (fun t : {t : ℕ × ℕ // n ≤ t.1} => RingHom.ker (ev t.val)) ⟨i.val, h.trans i.property⟩⟩
lemma step (n : ℕ) : f n ∈ chain (n+1) ∧ f n ∉ chain n := by
  constructor
  · apply Ideal.le_radical
    rw [Ideal.mem_iInf]
    intro i
    change ev i.val (f n) = 0
    rw [evalf, if_neg (by have := i.property; omega)]
  · intro hmem
    change f n ∈ (⨅ i : {i : ℕ × ℕ // n ≤ i.1}, RingHom.ker (ev i.val)).radical at hmem
    rw [Ideal.mem_radical_iff] at hmem
    obtain ⟨k,hk⟩ := hmem
    rw [Ideal.mem_iInf] at hk
    have hh := hk ⟨(n,k),le_rfl⟩
    change ev (n,k) (f n ^ k) = 0 at hh
    rw [map_pow, evalf, if_pos rfl, PowerSeries.monomial_pow] at hh
    have h := congrArg (PowerSeries.coeff (k*k)) hh
    simp at h
    have hd : 2^(k+1) ∣ 2^k := (ZMod.natCast_eq_zero_iff ..).mp (by exact_mod_cast h)
    have := Nat.le_of_dvd (by positivity) hd
    simp [pow_succ] at this
end Example323581
open Example323581
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323581.main) := by
  intro H
  obtain ⟨n, hn⟩ := H R accR chain (fun _ => Ideal.radical_isRadical _)
  exact (step n).2 (hn (n+1) (by omega) ▸ (step n).1)
/-- A Noetherian coefficient ring is a sufficient additional hypothesis. -/
theorem OMA.sufficient (R : Type) [CommRing R] [IsNoetherianRing R] : ACC (PowerSeries R) := by
  intro I _
  exact wellFoundedGT_iff_monotone_chain_condition.mp (inferInstance : WellFoundedGT (Ideal (PowerSeries R))) I
