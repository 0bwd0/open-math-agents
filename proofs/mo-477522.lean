import OMAStatements.S_mo_477522
import Mathlib

namespace OMA.W255D
open OMA.S_mo_477522 Polynomial

def Q (q : ℝ[X]) : Prop :=
  ∃ z d : ℕ, ∀ j : ℕ, (z ≤ j ∧ j ≤ z + d → 0 < q.coeff j) ∧ (¬ (z ≤ j ∧ j ≤ z + d) → q.coeff j = 0)

lemma Q_one : Q (1 : ℝ[X]) := by
  refine ⟨0, 0, fun j => ?_⟩
  rcases Nat.eq_zero_or_pos j with h | h
  · subst h; simp
  · constructor
    · intro h'; omega
    · intro _; rw [coeff_one]; simp; omega

lemma Q_X {q : ℝ[X]} (h : Q q) : Q (X * q) := by
  obtain ⟨z, d, hq⟩ := h
  refine ⟨z + 1, d, fun j => ?_⟩
  rcases j with _ | j
  · rw [coeff_X_mul_zero]; constructor
    · intro h'; omega
    · intro _; rfl
  · rw [coeff_X_mul]
    constructor
    · intro h'; exact (hq j).1 (by omega)
    · intro h'; exact (hq j).2 (by omega)

lemma Q_lin {q : ℝ[X]} {c : ℝ} (hc : 0 < c) (h : Q q) : Q ((X + C c) * q) := by
  obtain ⟨z, d, hq⟩ := h
  have nn : ∀ j, 0 ≤ q.coeff j := by
    intro j
    by_cases hj : z ≤ j ∧ j ≤ z + d
    · exact ((hq j).1 hj).le
    · exact ((hq j).2 hj).ge
  refine ⟨z, d + 1, fun j => ?_⟩
  rw [add_mul, coeff_add, coeff_C_mul]
  rcases j with _ | j
  · rw [coeff_X_mul_zero, zero_add]
    constructor
    · intro h'; exact mul_pos hc ((hq 0).1 (by omega))
    · intro h'; rw [(hq 0).2 (by omega), mul_zero]
  · rw [coeff_X_mul]
    constructor
    · intro h'
      by_cases hj : z ≤ j ∧ j ≤ z + d
      · exact add_pos_of_pos_of_nonneg ((hq j).1 hj) (mul_nonneg hc.le (nn _))
      · exact add_pos_of_nonneg_of_pos (nn _) (mul_pos hc ((hq (j + 1)).1 (by omega)))
    · intro h'
      rw [(hq j).2 (by omega), (hq (j + 1)).2 (by omega)]; simp

lemma Q_prod (m : Multiset ℝ) (hm : ∀ r ∈ m, r ≤ 0) :
    Q ((m.map (fun r => X - C r)).prod) := by
  induction m using Multiset.induction_on with
  | empty => simpa using Q_one
  | cons r m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have ih' := ih (fun x hx => hm x (Multiset.mem_cons_of_mem hx))
    have hr := hm r (Multiset.mem_cons_self r m)
    rcases hr.lt_or_eq with hr | hr
    · have e : (X - C r : ℝ[X]) = X + C (-r) := by rw [C_neg, sub_eq_add_neg]
      rw [e]; exact Q_lin (by linarith) ih'
    · rw [hr, C_0, sub_zero]; exact Q_X ih'

lemma coeff_chosen (a : ℕ → ℝ) (s : Finset ℕ) (j : ℕ) :
    (chosen a s).coeff j = if j ∈ s then a j else 0 := by
  simp only [chosen, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

lemma is_interval (a : ℕ → ℝ) (s : Finset ℕ) (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 < a i)
    (hsp : (chosen a s).Splits) : ∃ z d : ℕ, s = Finset.Icc z (z + d) := by
  set p := chosen a s with hp
  obtain ⟨i0, hi0⟩ := hs
  have hp0 : p ≠ 0 := by
    intro h
    have := coeff_chosen a s i0
    rw [← hp, h, coeff_zero, if_pos hi0] at this
    exact (ha i0 hi0).ne' this.symm
  have hev : ∀ x : ℝ, 0 < x → 0 < p.eval x := by
    intro x hx
    rw [hp, chosen, eval_finsetSum]
    apply Finset.sum_pos _ ⟨i0, hi0⟩
    intro i hi
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    exact mul_pos (ha i hi) (pow_pos hx i)
  have hroots : ∀ r ∈ p.roots, r ≤ 0 := by
    intro r hr
    rw [mem_roots hp0] at hr
    by_contra h
    exact (hev r (lt_of_not_ge h)).ne' hr
  obtain ⟨z, d, hq⟩ := Q_prod p.roots hroots
  have he := hsp.eq_prod_roots
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp0
  refine ⟨z, d, ?_⟩
  ext j
  have hc := coeff_chosen a s j
  rw [← hp, he, coeff_C_mul] at hc
  rw [Finset.mem_Icc]
  constructor
  · intro hj
    by_contra hn
    rw [if_pos hj, (hq j).2 hn, mul_zero] at hc
    exact (ha j hj).ne' hc.symm
  · intro hj
    by_contra hn
    rw [if_neg hn] at hc
    exact (mul_ne_zero hlc ((hq j).1 hj).ne') hc

end OMA.W255D

theorem OMA.solution : type_of% @OMA.S_mo_477522.main := by
  intro n a ha _
  symm
  apply Finset.card_bij (fun ij _ => Finset.Icc ij.1 ij.2)
  · rintro ⟨i, j⟩ hij
    simp only [OMA.S_mo_477522.intervals, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hij
    simp only [OMA.S_mo_477522.options, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, Finset.nonempty_Icc.2 hij.2.1, hij.2.2⟩
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_range]; omega
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' heq
    simp only [OMA.S_mo_477522.intervals, Finset.mem_filter] at hij hij'
    simp only at heq
    have h1 : i ∈ Finset.Icc i' j' := heq ▸ Finset.mem_Icc.2 ⟨le_rfl, hij.2.1⟩
    have h2 : j ∈ Finset.Icc i' j' := heq ▸ Finset.mem_Icc.2 ⟨hij.2.1, le_rfl⟩
    have h3 : i' ∈ Finset.Icc i j := heq.symm ▸ Finset.mem_Icc.2 ⟨le_rfl, hij'.2.1⟩
    have h4 : j' ∈ Finset.Icc i j := heq.symm ▸ Finset.mem_Icc.2 ⟨hij'.2.1, le_rfl⟩
    rw [Finset.mem_Icc] at h1 h2 h3 h4
    rw [Prod.mk.injEq]; omega
  · intro s hs
    simp only [OMA.S_mo_477522.options, Finset.mem_filter, Finset.mem_powerset] at hs
    obtain ⟨hsub, hne, hsp⟩ := hs
    have hpos : ∀ i ∈ s, 0 < a i := by
      intro i hi
      have := Finset.mem_range.1 (hsub hi)
      exact ha i (by omega)
    obtain ⟨z, d, rfl⟩ := OMA.W255D.is_interval a s hne hpos hsp
    refine ⟨(z, z + d), ?_, rfl⟩
    simp only [OMA.S_mo_477522.intervals, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    have := Finset.mem_range.1 (hsub (Finset.mem_Icc.2 ⟨by omega, le_refl _⟩))
    exact ⟨⟨by omega, by omega⟩, by omega, hsp⟩
