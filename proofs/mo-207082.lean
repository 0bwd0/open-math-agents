import OMAStatements.S_mo_207082
import Mathlib
open OMA.S_mo_207082
private noncomputable def q {d} (x : Site d) : ℝ := ∑ j, (x j : ℝ)^2
private lemma shift {d} (x : Site d) (i : Fin d) (s : ℤ) : q (move x i s) = q x + (2*(x i:ℝ)*s+s^2) := by
  unfold q
  calc
    _ = ∑ j, ((x j : ℝ)^2 + if j = i then 2*(x i:ℝ)*s+s^2 else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j; simp [move]; ring
      · simp [move,h]
    _ = _ := by simp [Finset.sum_add_distrib]
private lemma affine {d} (hd : 2 ≤ d) (x : Site d) (a b : ℝ) : avg (fun y => a*(b-q y)) x = a*(b-q x-1) := by
  unfold avg
  simp only [shift, Int.cast_one, Int.cast_neg]
  have h (i : Fin d) : a*(b-(q x+(2*(x i:ℝ)*1+1^2)))+a*(b-(q x+(2*(x i:ℝ)*(-1)+(-1)^2))) = 2*(a*(b-q x-1)) := by ring
  simp_rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp : (0:ℝ)<d := by exact_mod_cast (by omega : 0<d)
  field_simp
private lemma monoAvg {d} (x : Site d) (f g : Site d → ℝ) (h : ∀ i s, |s| ≤ (1:ℤ) → f (move x i s) ≤ g (move x i s)) : avg f x ≤ avg g x := by
  unfold avg
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  exact add_le_add (h i 1 (by decide)) (h i (-1) (by decide))
private lemma qbound {d N : ℕ} (x : Site d) (hx : ∀ i, |x i| ≤ (N:ℤ)+1) : q x ≤ d*((N:ℝ)+1)^2 := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin d => ((N:ℝ)+1)^2) (f:=fun i => (x i :ℝ)^2) (by
    intro i _
    have hh : |(x i : ℝ)| ≤ (N:ℝ)+1 := by exact_mod_cast hx i
    rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hh)
  simpa [q] using h
private lemma upper {d N : ℕ} (hd : 2 ≤ d) (n) (x : Site d) (hx : ∀ i, |x i| ≤ (N:ℤ)+1) : truncated N n x ≤ d*((N:ℝ)+1)^2-q x := by
  induction n generalizing x with
  | zero => simp only [truncated]; exact sub_nonneg.mpr (qbound x hx)
  | succ n ih =>
    rw [truncated]; split_ifs with hi
    · have hm := monoAvg x (truncated N n) (fun y => 1*(d*((N:ℝ)+1)^2-q y)) (by
        intro i s hs
        simp only [one_mul]
        apply ih
        intro j
        unfold move
        by_cases hj : j=i
        · simp [hj]; exact (abs_add_le _ _).trans (add_le_add (hi i) hs)
        · simp [hj]; linarith [hi j])
      rw [affine hd] at hm
      linarith
    · exact sub_nonneg.mpr (qbound x hx)
private lemma lower {d N : ℕ} (hd : 2 ≤ d) (n) (hn : n ≤ (N+1)^2) (x : Site d) : (n:ℝ)/(2*((N:ℝ)+1)^2)*(((N:ℝ)+1)^2-q x) ≤ truncated N n x := by
  induction n generalizing x with
  | zero => simp [truncated]
  | succ n ih =>
    rw [truncated]; split_ifs with hi
    · have hm := monoAvg x (fun y => (n:ℝ)/(2*((N:ℝ)+1)^2)*(((N:ℝ)+1)^2-q y)) (truncated N n) (fun i s _ => ih (by omega) _)
      rw [affine hd] at hm
      have hp : 0 < 2*((N:ℝ)+1)^2 := by positivity
      have hq : 0 ≤ q x := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hn' : (n:ℝ) ≤ ((N:ℝ)+1)^2 := by exact_mod_cast (by omega : n ≤ (N+1)^2)
      push_cast
      apply le_trans _ (add_le_add (le_refl 1) hm)
      field_simp
      nlinarith
    · push Not at hi
      obtain ⟨i,hi⟩ := hi
      have h : (N:ℝ)+1 ≤ |(x i:ℝ)| := by exact_mod_cast (by omega : (N:ℤ)+1 ≤ |x i|)
      have h' : ((N:ℝ)+1)^2 ≤ |(x i:ℝ)|^2 := (sq_le_sq₀ (by positivity) (abs_nonneg _)).2 h
      rw [sq_abs] at h'
      have hs : (x i:ℝ)^2 ≤ q x := Finset.single_le_sum (f:=fun j => (x j:ℝ)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
theorem OMA.solution : type_of% @OMA.S_mo_207082.main := by
  intro d N hd
  have hu (n : ℕ) : truncated N n (0 : Site d) ≤ d*((N:ℝ)+1)^2 := by
    simpa [q] using upper (N:=N) hd n (0 : Site d) (by intro i; simp; omega)
  have hl := lower (N:=N) hd ((N+1)^2) le_rfl (0 : Site d)
  have eqn : ((((N+1)^2 : ℕ):ℝ)/(2*((N:ℝ)+1)^2))*(((N:ℝ)+1)^2-q (0 : Site d)) = ((N:ℝ)+1)^2/2 := by
    simp only [q, Pi.zero_apply, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, sub_zero, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [eqn] at hl
  constructor
  · exact hl.trans (le_csSup (s:=Set.range (fun n => truncated N n (0 : Site d))) ⟨_, by rintro _ ⟨n,rfl⟩; exact hu n⟩ ⟨(N+1)^2,rfl⟩)
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    exact hu n
