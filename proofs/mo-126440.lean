import OMAStatements.S_mo_126440
import Mathlib

open Finset OMA.S_mo_126440

private lemma center {n : ℕ} (x : Fin n → ℝ) (a : ℝ) :
    (∑ i, (x i - a)^2) = (∑ i, (x i)^2) - 2*a*(∑ i, x i) + n*a^2 := by
  calc
    _ = ∑ i, ((x i)^2 - 2*a*x i + a^2) := by apply sum_congr rfl; intros; ring
    _ = _ := by simp [sum_add_distrib, sum_sub_distrib, ← mul_sum]

theorem OMA.solution : type_of% @OMA.S_mo_126440.main := by
  classical
  intro d hd t ht hlt
  have hd' : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hgap : 0 < (2*(d:ℝ)-1-t)*d := by positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (((d:ℝ)^4) / ((2*d-1-t)*d))
  refine ⟨K+d+1, ?_⟩
  intro n hn S hr hc
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hdn : (d:ℝ) < n := by exact_mod_cast (by omega : d < n)
  have hK' : ((d:ℝ)^4) / ((2*d-1-t)*d) < n := hK.trans_le (by exact_mod_cast (by omega : K ≤ n))
  have hsmall := (div_lt_iff₀ hgap).mp hK'
  let v : Fin n := ⟨0, by omega⟩
  let b : Fin n → ℝ := fun j => if j ∈ S v then 1 else 0
  have hb : ∑ j, b j = d := by simp [b, sum_boole, hr]
  have hb2 : ∑ j, (b j)^2 = d := by simpa [b, apply_ite, sum_boole, hr] using hb
  let c : Fin n → ℝ := act S b
  have hcn (i) : c i = ((S i ∩ S v).card : ℝ) := by simp [c,act,b,sum_boole,filter_mem_eq_inter]
  have hcv : c v = d := by simp [hcn,hr]
  have hcs : ∑ i, c i = (d:ℝ)^2 := by
    calc
      _ = ∑ i, ∑ j, (if j ∈ S i then b j else 0) := by simp [c,act,sum_ite_mem]
      _ = ∑ j, ∑ i, (if j ∈ S i then b j else 0) := sum_comm
      _ = ∑ j, (d:ℝ)*b j := by apply sum_congr rfl; intro j _; simp [← sum_filter,hc]
      _ = _ := by rw [← mul_sum,hb]; ring
  have hci (i) : c i ≤ (c i)^2 := by rw [hcn]; exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (S i ∩ S v).card
  have hextra := single_le_sum (s := univ) (f := fun i => (c i)^2-c i) (fun i _ => sub_nonneg.mpr (hci i)) (mem_univ v)
  rw [sum_sub_distrib,hcv,hcs] at hextra
  let a : ℝ := d / n
  have ha : (n:ℝ)*a = d := by dsimp [a]; field_simp
  let x : Fin n → ℝ := fun j => b j - a
  have hx : ∑ j, (x j)^2 = d - d*a := by rw [show (∑ j, (x j)^2) = _ from center b a,hb2,hb]; nlinarith [congrArg (fun z : ℝ => z*a) ha]
  have ha1 : a < 1 := (div_lt_one hn').mpr hdn
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  refine ⟨x, ?_, ?_, ?_⟩
  · simp [x,sum_sub_distrib,hb,ha]
  · rw [hx]; nlinarith [mul_pos hd' (sub_pos.mpr ha1)]
  · have hact (i) : act S x i = c i - d*a := by simp [act,c,x,sum_sub_distrib,hr]
    simp_rw [hact]
    rw [hx,center c ((d:ℝ)*a),hcs]
    have herr : (d:ℝ)^3*a < (2*d-1-t)*d := by
      apply (mul_lt_mul_iff_of_pos_left hn').mp
      nlinarith only [hsmall,show (n:ℝ)*((d:ℝ)^3*a) = (d:ℝ)^4 by linear_combination (d:ℝ)^3 * ha]
    have heq : (n:ℝ)*((d:ℝ)*a)^2 = (d:ℝ)^3*a := by linear_combination (d:ℝ)^2*a * ha
    nlinarith only [heq,herr,hextra,mul_nonneg ht (mul_nonneg hd'.le ha0)]
