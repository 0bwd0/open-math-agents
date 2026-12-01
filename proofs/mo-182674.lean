import OMAStatements.S_mo_182674
import Mathlib
open OMA.S_mo_182674
open Finset
private lemma splitSum (f : ℕ → ℂ) (m : ℕ) :
    ∑ j ∈ range (2*m), f j = (∑ i ∈ range m, f (2*i)) + ∑ i ∈ range m, f (2*i+1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, sum_range_succ]; ring
private lemma shiftSum (f : ℕ → ℂ) (m : ℕ) (h : ∀ i, f (i+m) = f i) (s : ℕ) :
    ∑ i ∈ range m, f (s+i) = ∑ i ∈ range m, f i := by
  induction s with
  | zero => simp
  | succ s ih =>
    have he := sum_range_succ' (fun i => f (s+i)) m
    have he' := sum_range_succ (fun i => f (s+i)) m
    simp only [Nat.add_zero, h] at he he'
    simp only [Nat.succ_add, Nat.add_succ] at *
    linear_combination ih + he' - he
private lemma charMul (ζ : ℂ) (h : IsPrimitiveRoot ζ 257) (a b : F) :
    ζ ^ a.val * ζ ^ b.val = ζ ^ (a+b).val := by
  rw [← pow_add, ZMod.val_add]; conv_lhs => rw [← Nat.mod_add_div (a.val+b.val) 257, pow_add, pow_mul, h.pow_eq_one, one_pow, mul_one]
set_option maxRecDepth 10000 in
theorem OMA.solution : type_of% @OMA.S_mo_182674.main := by
  intro ζ h k x
  dsimp only
  let m := 2^(7-k.val)
  let t : F := 3^(2^k.val)
  have ht : t^(2*m) = 1 := by
    dsimp [t,m]; rw [← pow_mul]; have he : 2^k.val*(2*2^(7-k.val)) = 256 := by fin_cases k <;> decide
    rw [he]; exact (show (3:ZMod 257)^256 = 1 by decide)
  let f (i : ℕ) := ζ ^ (x*t^i).val
  have hper (i : ℕ) : f (i+2*m) = f i := by simp [f, pow_add, ht]
  have evenS : period ζ x (t^2) m = ∑ i ∈ range m, f (2*i) := by simp [period, f, pow_mul]
  have oddS : period ζ (x*t) (t^2) m = ∑ i ∈ range m, f (2*i+1) := by simp only [period, f, pow_succ, pow_mul]; apply sum_congr rfl; intro i _; congr 2; ring
  have hsum : period ζ x (t^2) m + period ζ (x*t) (t^2) m = period ζ x t (2*m) := by rw [evenS, oddS]; exact (splitSum f m).symm
  have row (j : ℕ) : (∑ i ∈ range m, f (j+2*i+1)) = if Even j then period ζ (x*t) (t^2) m else period ζ x (t^2) m := by
    rcases Nat.even_or_odd j with ⟨s,hs⟩ | ⟨s,hs⟩
    · rw [if_pos ⟨s,hs⟩, oddS]
      convert shiftSum (fun i => f (2*i+1)) m (fun i => by convert hper (2*i+1) using 1 <;> congr 1 <;> omega) s using 2 <;> congr 1 <;> omega
    · rw [if_neg (Nat.not_even_iff_odd.mpr ⟨s,hs⟩), evenS]
      convert shiftSum (fun i => f (2*i)) m (fun i => by convert hper (2*i) using 1 <;> congr 1 <;> omega) (s+1) using 2 <;> congr 1 <;> omega
  have entry (i j : ℕ) : ζ ^ (x*(1+t^(2*i+1))*t^j).val = f j * f (j+2*i+1) := by
    rw [charMul ζ h]; congr 2; rw [show j+2*i+1 = j+(2*i+1) by omega, pow_add t j]; ring
  have hc : (∑ i ∈ range m, period ζ (x*(1+t^(2*i+1))) t (2*m)) = 2*(period ζ x (t^2) m * period ζ (x*t) (t^2) m) := by
    conv_lhs => simp only [period, entry]
    rw [sum_comm]; simp_rw [← mul_sum, row]; rw [splitSum]; simp only [even_two_mul, if_true, Nat.not_even_two_mul_add_one, if_false, ← sum_mul, ← evenS, ← oddS]; ring
  refine ⟨hsum, ?_, ?_⟩
  · linear_combination -hc/2
  · intro z; rw [← hsum, hc]; ring
