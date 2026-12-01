import OMAStatements.S_mo_472855
import Mathlib

open OMA.S_mo_472855

private lemma signMul {x y : ℝ} (hx : SignEntry x) (hy : SignEntry y) : SignEntry (x*y) := by
  rcases hx with h|h <;> rcases hy with g|g <;> simp [h,g,SignEntry]

private lemma factorSum {I : Type} [Fintype I] (f g : I → ℝ) :
    (∑ p : I × I, f p.2 * g p.1) = (∑ t, f t) * ∑ t, g t := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  simp only [Finset.sum_mul]

theorem OMA.solution : type_of% @OMA.S_mo_472855.main := by
  intro n hn hd A hA
  rcases hA with ⟨hs,hr,hc⟩
  dsimp only
  have hsize : Fintype.card (Fin n × Fin n) = n*n := by simp
  have hroot : Real.sqrt (Fintype.card (Fin n × Fin n) : ℝ) = n := by
    rw [hsize, Nat.cast_mul, ← sq, Real.sqrt_sq (Nat.cast_nonneg n)]
  have hev : (liftMatrix A).mulVec (flat A) = (n : ℝ) • flat A := by
    funext p
    change (∑ k : Fin n × Fin n, A p.1 k.2 * A k.1 p.2 * A k.1 k.2) = n * A p.1 p.2
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ k, (∑ l, A p.1 l * A k l) * A k p.2 := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro l hl
        ring
      _ = _ := by simp [hr, ite_mul]
  refine ⟨?_, ⟨?_,?_,?_⟩, fun i => hs _ _, hroot.symm ▸ hev, ?_⟩
  · intro r he
    rw [hsize] at he
    have h : 3 ∣ 2^r := he ▸ dvd_mul_of_dvd_left hd n
    have := Nat.prime_three.dvd_of_dvd_pow h
    omega
  · intro i j
    exact signMul (hs _ _) (hs _ _)
  · intro i j
    change (∑ k : Fin n × Fin n, (A i.1 k.2 * A k.1 i.2) * (A j.1 k.2 * A k.1 j.2)) = _
    calc
      _ = ∑ k : Fin n × Fin n, (A i.1 k.2 * A j.1 k.2) * (A k.1 i.2 * A k.1 j.2) := by
        apply Finset.sum_congr rfl; intros; ring
      _ = _ := by
        rw [factorSum (fun k => A i.1 k * A j.1 k) (fun k => A k i.2 * A k j.2),hr,hc]
        by_cases h : i.1 = j.1 <;> by_cases g : i.2 = j.2 <;> simp [h,g,Prod.ext_iff]
  · intro i j
    change (∑ k : Fin n × Fin n, (A k.1 i.2 * A i.1 k.2) * (A k.1 j.2 * A j.1 k.2)) = _
    calc
      _ = ∑ k : Fin n × Fin n, (A i.1 k.2 * A j.1 k.2) * (A k.1 i.2 * A k.1 j.2) := by
        apply Finset.sum_congr rfl; intros; ring
      _ = _ := by
        rw [factorSum (fun k => A i.1 k * A j.1 k) (fun k => A k i.2 * A k j.2),hr,hc]
        by_cases h : i.1 = j.1 <;> by_cases g : i.2 = j.2 <;> simp [h,g,Prod.ext_iff]
  · intro i
    rw [hroot, hev, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
    exact hs _ _
