import OMAStatements.S_mo_509579
import Mathlib
open OMA.S_mo_509579 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_509579.main := by
  classical
  intro Ω _ P _ X hX H
  obtain ⟨η,hη,h⟩ := H 100 (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (|Real.log η| + 1)
  have hm' : (1:ℝ) ≤ m := by linarith [abs_nonneg (Real.log η)]
  let e := Real.exp (-(m:ℝ)-1)
  have he : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have heη : e < η := by
    rw [← Real.exp_log hη]; apply Real.exp_lt_exp.mpr
    linarith [neg_abs_le (Real.log η)]
  obtain ⟨N,hN⟩ := h e he heη
  let k := N+1
  have hk : 0 < k := Nat.succ_pos _
  have hm0 : 1 ≤ m := by exact_mod_cast hm'
  have hkm : k ≤ m*k := by simpa using Nat.mul_le_mul_right k hm0
  have hn : N ≤ m*k := (Nat.le_succ N).trans hkm
  have hkr : (0:ℝ) < k := by exact_mod_cast hk
  let w := e/4
  have hw : 0 < w := by dsimp [w]; positivity
  have hw1 : w ≤ 1/4 := by dsimp [w]; linarith
  let a (i : Fin k × Bool) : ℝ := (i.1.val : ℝ) + if i.2 then 2*w else 0
  let R (i : Fin k × Bool) : Box := ⟨a i, a i+w, 0,w, by dsimp [a]; split <;> positivity, by linarith, le_rfl, hw⟩
  have bounds (i : Fin k × Bool) : (i.1.val:ℝ) ≤ a i ∧ a i+w < i.1.val+1 := by dsimp [a]; split <;> constructor <;> linarith
  have dis : Pairwise (fun i j => Disjoint (R i).region (R j).region) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hp hq
    have u : a i ≤ p.1 ∧ p.1 < a i+w := hp.1
    have v : a j ≤ p.1 ∧ p.1 < a j+w := hq.1
    have eqv : i.1.val = j.1.val := by
      rcases lt_trichotomy i.1.val j.1.val with lt|eq|gt
      · have : (i.1.val:ℝ)+1 ≤ j.1.val := by exact_mod_cast lt
        linarith [(bounds i).2,(bounds j).1]
      · exact eq
      · have : (j.1.val:ℝ)+1 ≤ i.1.val := by exact_mod_cast gt
        linarith [(bounds j).2,(bounds i).1]
    have neq : i.2 ≠ j.2 := fun hb => hij (Prod.ext (Fin.ext eqv) hb)
    dsimp [a] at u v
    rw [eqv] at u
    cases hi : i.2 <;> cases hj : j.2 <;> simp_all <;> linarith
  let E := {ω | ∀ i, ((X ω) ∩ (R i).region).ncard = 1}
  have sub : E ⊆ {ω | ((m*k:ℕ):ℝ)/Real.log (1/e) < M (X ω) (m*k) e} := by
    intro ω hω
    have ex (i : Fin k × Bool) : ((X ω) ∩ (R i).region).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [show ((X ω) ∩ (R i).region).ncard = 1 from hω i]; decide)
    choose f hf using ex
    let S := {p ∈ X ω | p.1 ∈ Icc 0 ((m*k:ℕ):ℝ) ∧ ∃ q ∈ X ω, p.1-e < q.1 + q.2 ∧ q.1 + q.2 ≤ p.1}
    have inj : Function.Injective (fun i : Fin k => f (i,true)) := by
      intro i j eq
      change f (i,true) = f (j,true) at eq
      by_contra ne
      apply Set.disjoint_left.mp (dis (show (i,true) ≠ (j,true) by aesop)) (hf (i,true)).2
      rw [eq]; exact (hf (j,true)).2
    have mem (i : Fin k) : f (i,true) ∈ S := by
      have A := (hf (i,false)).2
      have B := (hf (i,true)).2
      change (_ ∈ Ico ((i.val:ℝ)+0) (((i.val:ℝ)+0)+w) ∧ _ ∈ Ioc (0:ℝ) w) at A
      change (_ ∈ Ico ((i.val:ℝ)+2*w) (((i.val:ℝ)+2*w)+w) ∧ _ ∈ Ioc (0:ℝ) w) at B
      have hi : (i.val:ℝ)+1 ≤ ((m*k:ℕ):ℝ) := by exact_mod_cast (i.isLt.trans_le hkm)
      refine ⟨(hf _).1, ⟨by linarith [B.1.1,Nat.cast_nonneg (α := ℝ) i.val], by linarith [B.1.2]⟩, f (i,false), (hf _).1, ?_, ?_⟩
      · have : e = 4*w := by dsimp [w]; ring
        linarith [A.1.1,A.2.1,B.1.2]
      · linarith [A.1.2,A.2.2,B.1.1]
    have fs : S.Finite := (hX.2.1 ω (m*k)).subset (fun _ hp => ⟨hp.1,hp.2.1.2⟩)
    have hcard : k ≤ S.ncard := by
      have hh := Set.ncard_le_ncard (Set.range_subset_iff.mpr mem) fs
      simpa [Set.ncard_range_of_injective inj] using hh
    have hl : Real.log (1/e) = m+1 := by simp [e,add_comm]
    change _ < (S.ncard:ℝ)
    rw [hl,div_lt_iff₀ (by linarith : 0 < (m:ℝ)+1),Nat.cast_mul]
    have hc : (k:ℝ) ≤ S.ncard := by exact_mod_cast hcard
    nlinarith [mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ (m:ℝ)+1)]
  let v := w*(1-Real.exp (-w))
  have mass (i) : (R i).mass = v := by simp [R,Box.mass,v]
  have prob := hX.2.2 (Fin k × Bool) R dis (fun _ => 1)
  change P.real E = _ at prob
  simp [mass] at prob
  have vw : w*w/2 ≤ v := by
    have hmul := mul_le_mul_of_nonneg_right (Real.add_one_le_exp w) (Real.exp_pos (-w)).le
    rw [← Real.exp_add] at hmul
    simp at hmul
    have H' : 0 ≤ 1-Real.exp (-w) := by linarith [Real.exp_le_one_iff.mpr (by linarith : -w ≤ 0)]
    have L : w/2 ≤ 1-Real.exp (-w) := by nlinarith [mul_nonneg (show 0 ≤ 1-w by linarith) H']
    dsimp [v]; nlinarith [mul_le_mul_of_nonneg_left L hw.le]
  have vle : v ≤ 1 := by dsimp [v]; nlinarith [mul_pos hw (Real.exp_pos (-w))]
  have t4 : 4 ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
  have t2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have low : Real.exp (-(m:ℝ)-4) ≤ w := by
    dsimp [w,e]; apply (le_div_iff₀ (by norm_num)).mpr
    calc
      _ ≤ Real.exp (-(m:ℝ)-4)*Real.exp 3 := mul_le_mul_of_nonneg_left t4 (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have lv : Real.exp (-2*(m:ℝ)-9) ≤ v := by
    apply le_trans _ vw; apply (le_div_iff₀ (by norm_num)).mpr
    calc
      _ ≤ Real.exp (-2*(m:ℝ)-9)*Real.exp 1 := mul_le_mul_of_nonneg_left t2 (Real.exp_pos _).le
      _ = Real.exp (-(m:ℝ)-4)*Real.exp (-(m:ℝ)-4) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul low low (Real.exp_pos _).le hw.le
  have single : Real.exp (-2*(m:ℝ)-10) ≤ Real.exp (-v)*v := by
    calc
      _ = Real.exp (-1)*Real.exp (-2*(m:ℝ)-9) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul (Real.exp_le_exp.mpr (by linarith)) lv (Real.exp_pos _).le (Real.exp_pos _).le
  have hp := pow_le_pow_left₀ (Real.exp_pos _).le single (k*2)
  rw [← Real.exp_nat_mul] at hp
  have hu := (measureReal_mono sub).trans (hN (m*k) hn)
  rw [prob] at hu
  have contra := Real.exp_le_exp.mp (hp.trans hu)
  push_cast at contra
  nlinarith [mul_le_mul_of_nonneg_right hm' hkr.le]
