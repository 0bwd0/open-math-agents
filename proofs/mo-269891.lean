import OMAStatements.S_mo_269891
import Mathlib
open Polynomial OMA.S_mo_269891
private lemma reduceRes (p q r : ℚ[X]) (hq : q ≠ 0) (hpq : q.natDegree ≤ p.natDegree) (hr : r.natDegree ≤ p.natDegree) (hd : q ∣ p-r) :
  q.resultant p = q.leadingCoeff^(p.natDegree-r.natDegree) * q.resultant r := by
  obtain ⟨d, hd⟩ := hd
  have hb : d.natDegree + q.natDegree ≤ p.natDegree := by
    by_cases he : d = 0
    · simpa [he] using hpq
    · rw [add_comm, ← natDegree_mul hq he, ← hd]
      exact (natDegree_sub_le _ _).trans (max_le le_rfl hr)
  have he : p = r + q*d := by rw [← hd]; ring
  calc
    q.resultant p = q.resultant (r+q*d) q.natDegree p.natDegree := by congr 1
    _ = q.resultant r q.natDegree p.natDegree := resultant_add_mul_right _ _ _ _ _ hb le_rfl
    _ = _ := by
      have a := resultant_add_right_deg q r q.natDegree r.natDegree (p.natDegree-r.natDegree) le_rfl
      rwa [Nat.add_sub_of_le hr] at a
private lemma evalValue (p q : ℚ[X]) (hle : q.natDegree ≤ p.natDegree) : value p q = p.resultant q := by
  rw [value]
  split
  next h => subst q; simp
  next h =>
    split
    next hz =>
      have he := eq_C_of_natDegree_eq_zero hz
      calc
        q.leadingCoeff ^ p.natDegree = q.coeff 0 ^ p.natDegree := by simp [leadingCoeff, hz]
        _ = p.resultant (C (q.coeff 0)) p.natDegree 0 := by simp
        _ = _ := by rw [← he,hz]
    next hz =>
      have hr := natDegree_mod_lt p hz
      have hd : q ∣ p - p%q := ⟨p/q, by linear_combination -(EuclideanDomain.mod_add_div p q)⟩
      dsimp only
      rw [evalValue q (p%q) hr.le, resultant_comm p q, reduceRes p q (p%q) h hle (hr.le.trans hle) hd]
      ring
termination_by q.natDegree
private lemma redSpec (i j : ℕ) (h : j < i) (k : ℕ) : (red i j h k).natDegree < i ∧ tri i j ∣ X^k-red i j h k := by
  rw [red]
  split
  next hk => simp [hk]
  next hk =>
    have ha := redSpec i j h (k-i+j)
    have hb := redSpec i j h (k-i)
    refine ⟨(natDegree_add_le _ _).trans_lt (max_lt ha.1 hb.1), ?_⟩
    obtain ⟨a,ea⟩ := ha.2
    obtain ⟨b,eb⟩ := hb.2
    refine ⟨X^(k-i)+a+b, ?_⟩
    have et : (X^k : ℚ[X]) = X^(k-i)*X^i := by rw [← pow_add]; congr 1; omega
    rw [et, pow_add] at *
    unfold tri at *
    linear_combination ea + eb
termination_by k
decreasing_by all_goals omega
private lemma degTri (a b : ℕ) (h : b < a) : (tri a b).natDegree = a ∧ (tri a b).Monic := by
  have h1 : (X^b : ℚ[X]).natDegree < (X^a : ℚ[X]).natDegree := by simpa
  have h2 : (1 : ℚ[X]).natDegree < (X^a-X^b : ℚ[X]).natDegree := by rw [natDegree_sub_eq_left_of_natDegree_lt h1]; simp; omega
  exact ⟨by simp [tri, natDegree_sub_eq_left_of_natDegree_lt h2, natDegree_sub_eq_left_of_natDegree_lt h1], ((monic_X_pow a).sub_of_left (degree_lt_degree h1)).sub_of_left (degree_lt_degree h2)⟩
private lemma evalTri (n s i j : ℕ) (hs : s < n) (h : j < i) (hi : i ≤ n) : (tri i j).resultant (tri n s) = value (tri i j) (red i j h n - red i j h s - 1) := by
  obtain ⟨dn,mn⟩ := degTri n s hs
  obtain ⟨di,mi⟩ := degTri i j h
  let r := red i j h n - red i j h s - 1
  have A := redSpec i j h n
  have B := redSpec i j h s
  have hr : r.natDegree < i := (natDegree_sub_le _ _).trans_lt (max_lt ((natDegree_sub_le _ _).trans_lt (max_lt A.1 B.1)) (by simp; omega))
  have hd : tri i j ∣ tri n s - r := by
    convert dvd_sub A.2 B.2 using 1 <;> dsimp [tri,r] <;> ring
  change _ = value (tri i j) r
  rw [evalValue _ _ (by omega), reduceRes _ _ r mi.ne_zero (by omega) (by omega) hd, mi.leadingCoeff,one_pow,one_mul]
theorem OMA.solution : type_of% @OMA.S_mo_269891.main := by
  intro n s i j hs h
  split
  next hi => rw [resultant_comm, evalTri n s i j hs h hi, (degTri n s hs).1,(degTri i j h).1]
  next hi => exact evalTri i j n s h hs (by omega)
