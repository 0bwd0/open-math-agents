import OMAStatements.S_mo_76030
import Mathlib

namespace W220B

lemma sum_units (p : ℕ) [hp : Fact p.Prime] :
    ∑ a ∈ Finset.Icc 1 (p - 1), (1 : ℚ) / (orderOf ((a : ℕ) : ZMod p) : ℚ)
      = ∑ u : (ZMod p)ˣ, (1 : ℚ) / (orderOf u : ℚ) := by
  have hp1 := hp.out.one_lt
  have hne : ∀ a ∈ Finset.Icc 1 (p - 1), ((a : ℕ) : ZMod p) ≠ 0 := by
    intro a ha h
    rw [Finset.mem_Icc] at ha
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by omega) h
    omega
  refine Finset.sum_bij (fun a ha => Units.mk0 ((a : ℕ) : ZMod p) (hne a ha))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    rw [Finset.mem_Icc] at ha hb
    have h2 : ((a : ℕ) : ZMod p) = ((b : ℕ) : ZMod p) := by
      have := congrArg Units.val hab
      simpa using this
    rw [ZMod.natCast_eq_natCast_iff'] at h2
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
  · intro u _
    refine ⟨(u : ZMod p).val, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      have h1 : (u : ZMod p).val < p := ZMod.val_lt _
      have h2 : (u : ZMod p).val ≠ 0 := by
        rw [ne_eq, ZMod.val_eq_zero]
        exact u.ne_zero
      omega
    · ext
      simp
  · intro a ha
    congr 2
    rw [← orderOf_units]
    simp

lemma key (p : ℕ) [hp : Fact p.Prime] :
    ∑ u : (ZMod p)ˣ, (1 : ℚ) / (orderOf u : ℚ)
      = ∑ d ∈ (p - 1).divisors, (Nat.totient d : ℚ) / (d : ℚ) := by
  have hp1 := hp.out.one_lt
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := (p - 1).divisors)
    (g := fun u : (ZMod p)ˣ => orderOf u)]
  · apply Finset.sum_congr rfl
    intro d hd
    rw [Nat.mem_divisors] at hd
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℚ) / (d : ℚ))]
    · rw [Finset.sum_const, nsmul_eq_mul]
      have hc := IsCyclic.card_orderOf_eq_totient (α := (ZMod p)ˣ) (d := d)
        (by rw [ZMod.card_units]; exact hd.1)
      rw [hc]
      ring
    · intro u hu
      rw [Finset.mem_filter] at hu
      rw [hu.2]
  · intro u _
    rw [Nat.mem_divisors]
    exact ⟨ZMod.orderOf_units_dvd_card_sub_one u, by omega⟩

end W220B

theorem OMA.solution : type_of% @OMA.S_mo_76030.main := by
  intro p hp
  have := Fact.mk hp
  have h := (W220B.sum_units p).trans (W220B.key p)
  rw [← h, sq, mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_one_div]
