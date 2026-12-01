import OMAStatements.S_mo_496063
import Mathlib
open OMA.S_mo_496063
open scoped BigOperators
namespace WalkEstimate
variable {G : Type*} [Group G] (C : Cayley G)
private lemma cardpos : 0 < (C.S.card : ℝ) := by exact_mod_cast C.nonempty.card_pos
private lemma mono {f g : G → ℝ} {x : G} (h : ∀ s ∈ C.S, f (x*s) ≤ g (x*s)) : avg C f x ≤ avg C g x := by
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum h) (cardpos C).le
private lemma constAdd (f : G → ℝ) (a : ℝ) (x : G) : avg C (fun y => f y + a) x = avg C f x + a := by
  simp only [avg, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp [(cardpos C).ne']
private lemma compare (n : ℕ) (a b : G) : displacement C n (a*b) ≤ displacement C n b + C.len a := by
  induction n generalizing b with
  | zero => simp only [displacement]; exact_mod_cast (C.subadd a b).trans_eq (Nat.add_comm ..)
  | succ n ih =>
    simp only [displacement, avg]
    have H := Finset.sum_le_sum (s := C.S) (f := fun s => displacement C n ((a*b)*s)) (g := fun s => displacement C n (b*s) + C.len a) (fun s _ => by simpa only [mul_assoc] using ih (b*s))
    exact (div_le_div_of_nonneg_right H (cardpos C).le).trans_eq (constAdd C (displacement C n) _ b)
private noncomputable def pot (n : ℕ) (x : G) : ℝ := ∑ i ∈ Finset.range n, displacement C i x
private lemma potBound (n : ℕ) (x : G) : pot C n x ≤ pot C n 1 + (n : ℝ)*C.len x := by
  have H := Finset.sum_le_sum (s := Finset.range n) (f := fun i => displacement C i x) (g := fun i => displacement C i 1 + C.len x) (fun i _ => by simpa using compare C i x 1)
  simpa [pot, Finset.sum_add_distrib] using H
private lemma lap (n : ℕ) (x : G) : avg C (pot C n) x + C.len x = pot C n x + displacement C n x := by
  unfold avg pot
  rw [Finset.sum_comm, Finset.sum_div]
  change (∑ i ∈ Finset.range n, displacement C (i+1) x) + displacement C 0 x = _
  rw [← Finset.sum_range_succ' (fun i => displacement C i x) n, Finset.sum_range_succ]
private lemma oneLen : C.len 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact (C.words 1 0).2 ⟨[], by simp⟩
private lemma stepLen (s : G) (hs : s ∈ C.S) : C.len s ≤ 1 := (C.words s 1).2 ⟨[s], by simpa⟩
private lemma bound (n k : ℕ) (d : ℝ) (hd : d = displacement C n 1 - 2*k) (t : ℕ) (x : G) (hx : C.len x ≤ k) :
    d * truncated C k t x + pot C n x ≤ pot C n 1 + (n : ℝ)*k := by
  have base : ∀ y : G, C.len y ≤ k → pot C n y ≤ pot C n 1 + (n : ℝ)*k := by
    intro y hy
    apply (potBound C n y).trans
    gcongr
  induction t generalizing x with
  | zero => simpa [truncated] using base x hx
  | succ t ih =>
    by_cases inside : C.len x < k
    · have hav : avg C (fun y => d * truncated C k t y + pot C n y) x ≤ avg C (fun _ => pot C n 1 + (n:ℝ)*k) x := by
        apply mono
        intro s hs
        have hh := C.subadd x s
        have hh' := stepLen C s hs
        apply ih
        omega
      have eqc : avg C (fun _ => pot C n 1 + (n:ℝ)*k) x = pot C n 1 + (n:ℝ)*k := by
        simp only [avg, Finset.sum_const, nsmul_eq_mul]; field_simp [(cardpos C).ne']
      rw [eqc] at hav
      have eqa : avg C (fun y => d * truncated C k t y + pot C n y) x = d * avg C (truncated C k t) x + avg C (pot C n) x := by
        simp only [avg, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      rw [eqa] at hav
      have co := compare C n x⁻¹ x
      simp only [inv_mul_cancel, C.inv_len] at co
      have hxr : (C.len x : ℝ) ≤ k := by exact_mod_cast hx
      rw [truncated, if_pos inside]
      linarith [lap C n x]
    · simpa [truncated, inside] using base x hx
end WalkEstimate
open WalkEstimate
theorem OMA.solution : type_of% @OMA.S_mo_496063.main := by
  intro G _ _ C k n hk h
  apply iSup_le
  intro t
  apply ENNReal.ofReal_le_ofReal
  apply (le_div_iff₀ (sub_pos.mpr h)).2
  have B := bound C n k _ rfl t 1 (by rw [oneLen]; omega)
  linarith
