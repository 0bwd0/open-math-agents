import OMAStatements.S_mo_394169
import Mathlib
open OMA.S_mo_394169
namespace Counter
abbrev S := ℤ × ℤ × ℤ × ℤ × ℤ
def step (b : Bool) : S → S
  | (u,v,w,x,c) => (u + (if b then 1 else -1),v+u,w+v,x+w,c+|x|)
def scan (a : ℕ → Bool) (s : S) : ℕ → S
  | 0 => s
  | n+1 => step (a n) (scan a s n)
def start (c : ℤ) : S := (0,0,0,0,c)
def addC (d : ℤ) : S → S | (u,v,w,x,c) => (u,v,w,x,c+d)
private theorem offset (a : ℕ → Bool) (s : S) (c : ℤ) (n : ℕ) : scan a (addC c s) n = addC c (scan a s n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scan,scan,ih]; rcases scan a s n with ⟨u,v,w,x,e⟩; simp [addC,step,add_right_comm]
private theorem state (a : ℕ → Bool) (n : ℕ) : scan a (start 0) n = (V a 1 n,V a 2 n,V a 3 n,V a 4 n,∑ i ∈ Finset.range n, |V a 4 i|) := by
  induction n with
  | zero => simp [scan,start,V]
  | succ n ih => rw [scan,ih]; simp only [step,V,Finset.sum_range_succ]
private theorem splitScan (a : ℕ → Bool) (s : S) (n m : ℕ) : scan a s (n+m) = scan (fun i => a (n+i)) (scan a s n) m := by
  induction m with
  | zero => rfl
  | succ m ih => change step _ (scan a s (n+m)) = step _ _; rw [ih]; rfl
private theorem congrScan {a b : ℕ → Bool} (s : S) (n : ℕ) (h : ∀ i < n, a i = b i) : scan a s n = scan b s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scan,scan,h n (by omega),ih (fun i hi => h i (by omega))]
private theorem block (q i : ℕ) (hi : i < 16) : tm (16*q+i) = (if tm q then digit i else !(digit i)) := by
  by_cases h : q = 0
  · subst q; have hz : tm 0 = true := by rw [tm]; decide
    simp [hz]; rw [tm]; simp [hi]
  · have hn : ¬16*q+i < 16 := by omega
    rw [tm]; simp [hn, Nat.mul_add_div (by decide : 0 < 16), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
private theorem tmMass (m : ℕ) : scan tm (start 0) (16*m) = start (64*m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ,splitScan,ih,congrScan _ 16 (block m)]
    have h (b : Bool) : scan (fun i => if b then digit i else !(digit i)) (start 0) 16 = start 64 := by cases b <;> decide
    have he (c : ℤ) : start c = addC c (start 0) := by simp [start,addC]
    rw [he (64*(m:ℤ)),offset,h]; simp [addC,start]; ring

def pre (i : ℕ) : Bool := if i < 8 then digit i else if i < 20 then decide ((i-8) ∈ ([1,3,4,5,9,11] : List ℕ)) else digit ((i-20)%8)
def other (i : ℕ) : Bool := if i < 44 then pre i else digit ((i-44)%16)
def shifted (c : ℤ) : S := (0,0,0,-1,c)
private theorem otherMass (m : ℕ) : scan other (start 0) (44+16*m) = shifted (502+56*m) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,splitScan,ih]
    have h : ∀ i < 16, other (44+16*m+i) = digit i := by
      intro i hi; unfold other; rw [if_neg (by omega)]; congr 1; omega
    have he (c : ℤ) : shifted c = addC c (shifted 0) := by simp [shifted,addC]
    have hb : scan digit (shifted 0) 16 = shifted 56 := by decide
    rw [congrScan _ 16 h,he (502+56*(m:ℤ)),offset,hb]; simp [shifted,addC]; ring
end Counter
open Counter
set_option maxRecDepth 100000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394169.main) := by
  intro H
  have hd : other ≠ tm := by
    intro he; have h := congrFun he 10; rw [tm] at h; revert h; decide
  obtain ⟨N,_,hn⟩ := (H other (by decide) hd).1 4 (by decide)
  let m := N + 100
  have hc := hn (44+16*m-1) (by dsimp [m]; omega)
  unfold cost at hc
  rw [show 44+16*m-1+1=44+16*m by omega] at hc
  have h₁ := congrArg (fun s : S => s.2.2.2.2) (tmMass m)
  have h₂ := congrArg (fun s : S => s.2.2.2.2) (otherMass m)
  rw [state] at h₁ h₂
  change (∑ i ∈ Finset.range (16*m), |V tm 4 i|) = 64*(m:ℤ) at h₁
  change (∑ i ∈ Finset.range (44+16*m), |V other 4 i|) = 502+56*(m:ℤ) at h₂
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.range (16*m)) (t := Finset.range (44+16*m)) (f := fun i => |V tm 4 i|) (Finset.range_mono (by omega)) (by intros; apply abs_nonneg)
  rw [h₁] at hle; rw [h₂] at hc
  dsimp [m] at *; push_cast at *; omega
