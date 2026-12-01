import OMAStatements.S_mo_26166
import Mathlib
open OMA.S_mo_26166

private lemma halfsum {n} (i j : Fin n) (h : i ≠ j) (x : ℝ) :
    (∑ s : Rank n, if s i < s j then x else 0) = Fintype.card (Rank n) * x / 2 := by
  let f := fun s : Rank n => if s i < s j then x else 0
  let t := Equiv.mulRight (Equiv.swap i j)
  have pt (s : Rank n) : f s + f (t s) = x := by
    change (if s i < s j then x else 0) + (if (s * Equiv.swap i j) i < (s * Equiv.swap i j) j then x else 0) = x
    rcases lt_or_gt_of_ne (s.injective.ne h) with hh|hh <;> simp [Equiv.Perm.mul_apply, hh, not_lt_of_gt hh]
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun s _ => pt s)
  rw [Finset.sum_add_distrib, Equiv.sum_comp t f] at hh
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  change (∑ s, f s) = _
  linarith

private lemma isolated {n} (f : Fin n → Fin n → ℝ) (a b : Fin n) (m : ℕ) :
    (∏ i, ∏ j, f i j ^ (if i = a ∧ j = b then m else 0)) = f a b ^ m := by
  have h (i j : Fin n) : f i j ^ (if i = a ∧ j = b then m else 0) =
      (if i = a then (if j = b then f i j ^ m else 1) else 1) := by split_ifs <;> simp_all
  simp [h, Finset.prod_ite_irrel]

private lemma favor (L H : ℝ) (hl : 0 < L) (hh : L < H) (u m : ℕ) (hm : u < m) :
    L^m * H^u < H^m * L^u := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hm
  subst m
  have h := pow_lt_pow_left₀ hh hl.le (Nat.succ_ne_zero d)
  have hp : 0 < L^u * H^u := mul_pos (pow_pos hl _) (pow_pos (hl.trans hh) _)
  have h' := mul_lt_mul_of_pos_left h hp
  simp only [pow_succ, pow_add] at *
  linarith only [h']

theorem OMA.solution : type_of% @OMA.S_mo_26166.main := by
  intro n e he he'
  constructor
  · intro r i j hij
    let x : ℝ := (1-e)/Fintype.card (Rank n)
    have splitlaw (s : Rank n) : (if s i < s j then law e r s else 0) =
        (if s i < s j then x else 0) + (if s = r then (if r i < r j then e else 0) else 0) := by
      by_cases h : s = r
      · subst s; by_cases h' : r i < r j <;> simp [h', law, x]
      · by_cases h' : s i < s j <;> simp [h', law, x, h]
    simp_rw [splitlaw]
    rw [Finset.sum_add_distrib, halfsum i j hij]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hcard : (Fintype.card (Rank n) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    dsimp [x, win]
    split <;> field_simp <;> ring
  · intro a b c hab hbc m u k v hm hk
    have hac := hab.trans hbc
    let H := (1+e)/2
    let L := (1-e)/2
    have hl : 0 < L := by dsimp [L]; linarith
    have hhl : L < H := by dsimp [L,H]; linarith
    have hH := hl.trans hhl
    let t := Equiv.mulRight (Equiv.swap a c)
    let w := fun r : Rank n => (win e r a b)^m * (win e r b a)^u * (win e r b c)^k * (win e r c b)^v
    have hwlik (r : Rank n) : likelihood e r (observations a b c m u k v) = w r := by
      simp only [likelihood, observations, pow_add, Finset.prod_mul_distrib, isolated, w]
    let g := fun r : Rank n => w r * (win e r a c - 1/2)
    have wp (r : Rank n) (i j : Fin n) : 0 < win e r i j := by unfold win; split <;> linarith
    have hw (r : Rank n) : 0 < w r := by
      exact mul_pos (mul_pos (mul_pos (pow_pos (wp r a b) m) (pow_pos (wp r b a) u)) (pow_pos (wp r b c) k)) (pow_pos (wp r c b) v)
    let D := ((H^m * L^u) * (H^k * L^v) - (L^m * H^u) * (L^k * H^v)) * (e/2)
    have form (r : Rank n) : g r + g (t r) =
        (if r a < r b ∧ r b < r c ∨ r c < r b ∧ r b < r a then D else 0) := by
      have ht (i : Fin n) : t r i = r (Equiv.swap a c i) := rfl
      dsimp only [g,w,win,D,H,L]
      simp only [ht, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hab.ne' hbc.ne]
      have h1 := r.injective.ne hab.ne
      have h2 := r.injective.ne hbc.ne
      have h3 := r.injective.ne hac.ne
      split_ifs <;> first | omega | ring
    have d : 0 < D := by
      apply mul_pos _ (by linarith)
      apply sub_pos.mpr
      calc
        _ < (H^m * L^u) * (L^k * H^v) := mul_lt_mul_of_pos_right (favor L H hl hhl u m hm) (by positivity)
        _ < _ := mul_lt_mul_of_pos_left (favor L H hl hhl v k hk) (by positivity)
    have hsum : 0 < ∑ r : Rank n, (g r + g (t r)) := by
      apply Finset.sum_pos'
      · intro r _; rw [form]; split <;> linarith
      · refine ⟨1, Finset.mem_univ _, ?_⟩
        rw [form]; simpa [hab,hbc] using d
    rw [Finset.sum_add_distrib, Equiv.sum_comp t g] at hsum
    have hden : 0 < ∑ r : Rank n, w r := Finset.sum_pos (fun r _ => hw r) Finset.univ_nonempty
    simp only [predict, if_neg hac.ne, hwlik]
    apply (lt_div_iff₀ hden).2
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
    linarith [mul_comm (1/2 : ℝ) (∑ r, w r)]
