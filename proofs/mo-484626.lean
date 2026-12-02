import OMAStatements.S_mo_484626
import Mathlib

namespace OMA.S_mo_484626

lemma sSup_lt_den (x : ℝ) (q : ℚ) (hq : q ∈ Set.Ioo (0:ℚ) 1) :
    sSup {n | common x q n} < q.den := by
  have hmem : ∀ n, common x q n → n < q.den := by
    intro n hn
    by_contra h
    rw [not_lt] at h
    obtain ⟨_, a, _, b, _, hab, _, hqab⟩ := hn
    exact hab q ⟨le_of_lt hq.1, le_of_lt hq.2, h⟩ hqab
  by_cases hne : {n | common x q n}.Nonempty
  · have hbdd : BddAbove {n | common x q n} := ⟨q.den, fun n hn => le_of_lt (hmem n hn)⟩
    exact hmem _ (Nat.sSup_mem hne hbdd)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [hne, csSup_empty]
    exact q.den_pos

lemma dist_ge (x : ℝ) (q : ℚ) (hq : q ∈ Set.Ioo (0:ℚ) 1) :
    1 / (q.den : ℝ) ≤ fareyDist x q := by
  unfold fareyDist
  have h := sSup_lt_den x q hq
  have h1 : ((sSup {n | common x q n} : ℕ) : ℝ) + 1 ≤ (q.den : ℝ) := by
    exact_mod_cast h
  have h2 : (0:ℝ) < ((sSup {n | common x q n} : ℕ) : ℝ) + 1 := by positivity
  exact one_div_le_one_div_of_le h2 h1

lemma finite_small (N : ℕ) : {q : ℚ | q ∈ Set.Ioo (0:ℚ) 1 ∧ q.den ≤ N}.Finite := by
  apply Set.Finite.subset ((Finset.range (N+1) ×ˢ Finset.range (N+1)).image
    (fun p : ℕ × ℕ => (p.1 : ℚ) / p.2)).finite_toSet
  intro q hq
  obtain ⟨⟨h0, h1⟩, hd⟩ := hq
  simp only [Finset.coe_image, Finset.coe_product, Set.mem_image, Set.mem_prod,
    Finset.coe_range, Set.mem_Iio, Prod.exists]
  have hnum : 0 < q.num := Rat.num_pos.mpr h0
  have hlt : q.num < q.den := by
    exact Rat.num_lt_denom_iff.mpr h1
  refine ⟨q.num.toNat, q.den, ⟨?_, ?_⟩, ?_⟩
  · have : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hnum.le
    omega
  · omega
  · have : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
      have h' : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg hnum.le
      exact_mod_cast h'
    rw [this]
    exact Rat.num_div_den q

end OMA.S_mo_484626

theorem OMA.solution : type_of% @OMA.S_mo_484626.main := by
  intro x _ _ α hα
  rintro ⟨C, hC, hinf⟩
  apply hinf
  apply (OMA.S_mo_484626.finite_small (Nat.ceil C)).subset
  rintro q ⟨hq, hle⟩
  refine ⟨hq, ?_⟩
  have hge := OMA.S_mo_484626.dist_ge x q hq
  have hd1 : (1:ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hdpos : (0:ℝ) < (q.den : ℝ) := by linarith
  have h1 : 1 / (q.den : ℝ) ≤ C / (q.den : ℝ) ^ α := le_trans hge hle
  have hpow : (0:ℝ) < (q.den : ℝ) ^ α := Real.rpow_pos_of_pos hdpos α
  have h2 : (q.den : ℝ) ^ α ≤ C * (q.den : ℝ) := by
    rw [div_le_div_iff₀ hdpos hpow] at h1
    linarith
  have h3 : (q.den : ℝ) ^ (2:ℝ) ≤ (q.den : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_le hd1 hα.le
  have h4 : (q.den : ℝ) ^ (2:ℝ) = (q.den : ℝ) * (q.den : ℝ) := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]; ring
  have h5 : (q.den : ℝ) ≤ C := by
    rw [h4] at h3
    have : (q.den : ℝ) * (q.den : ℝ) ≤ C * (q.den : ℝ) := le_trans h3 h2
    exact le_of_mul_le_mul_right this hdpos
  have h6 : (q.den : ℝ) ≤ (Nat.ceil C : ℝ) := le_trans h5 (Nat.le_ceil C)
  exact_mod_cast h6
