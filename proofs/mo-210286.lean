import OMAStatements.S_mo_210286
import Mathlib
theorem mu_eval_259 (n : ℕ) (hn : n ≠ 0) : ArithmeticFunction.moebius n =
    if n.primeFactorsList.Nodup then (-1) ^ (n.primeFactorsList.length) else 0 := by
  by_cases h : Squarefree n
  · have h' := (Nat.squarefree_iff_nodup_primeFactorsList hn).1 h
    simp [h, h', ArithmeticFunction.cardFactors_apply]
  · have h' : ¬ n.primeFactorsList.Nodup := fun h' => h ((Nat.squarefree_iff_nodup_primeFactorsList hn).2 h')
    simp [h, h']

theorem OMA.solution : type_of% @OMA.S_mo_210286.main := by
  intro n hn
  simp only [Finset.mem_Icc] at hn
  obtain ⟨h1, h2⟩ := hn
  interval_cases n
  · have hS : ((Nat.divisors 1).filter fun d => OMA.S_mo_210286.HasRank d 1) = ({1} : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 1 = 1 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
  · have hS : ((Nat.divisors 1).filter fun d => OMA.S_mo_210286.HasRank d 2) = (∅ : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 2 = 1 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
  · have hS : ((Nat.divisors 2).filter fun d => OMA.S_mo_210286.HasRank d 3) = ({2} : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 3 = 2 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
  · have hS : ((Nat.divisors 3).filter fun d => OMA.S_mo_210286.HasRank d 4) = ({3} : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 4 = 3 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
  · have hS : ((Nat.divisors 5).filter fun d => OMA.S_mo_210286.HasRank d 5) = ({5} : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 5 = 5 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
  · have hS : ((Nat.divisors 8).filter fun d => OMA.S_mo_210286.HasRank d 6) = ({4, 8} : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 6 = 8 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
  · have hS : ((Nat.divisors 13).filter fun d => OMA.S_mo_210286.HasRank d 7) = ({13} : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 7 = 13 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
  · have hS : ((Nat.divisors 21).filter fun d => OMA.S_mo_210286.HasRank d 8) = ({7, 21} : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 8 = 21 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
  · have hS : ((Nat.divisors 34).filter fun d => OMA.S_mo_210286.HasRank d 9) = ({17, 34} : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 9 = 34 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
  · have hS : ((Nat.divisors 55).filter fun d => OMA.S_mo_210286.HasRank d 10) = ({11, 55} : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 10 = 55 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
  · have hS : ((Nat.divisors 89).filter fun d => OMA.S_mo_210286.HasRank d 11) = ({89} : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 11 = 89 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
  · have hS : ((Nat.divisors 144).filter fun d => OMA.S_mo_210286.HasRank d 12) = ({6, 9, 12, 16, 18, 24, 36, 48, 72, 144} : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 12 = 144 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
  · have hS : ((Nat.divisors 233).filter fun d => OMA.S_mo_210286.HasRank d 13) = ({233} : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 13 = 233 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
  · have hS : ((Nat.divisors 377).filter fun d => OMA.S_mo_210286.HasRank d 14) = ({29, 377} : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 14 = 377 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
  · have hS : ((Nat.divisors 610).filter fun d => OMA.S_mo_210286.HasRank d 15) = ({10, 61, 122, 305, 610} : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 15 = 610 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
  · have hS : ((Nat.divisors 987).filter fun d => OMA.S_mo_210286.HasRank d 16) = ({47, 141, 329, 987} : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 16 = 987 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
  · have hS : ((Nat.divisors 1597).filter fun d => OMA.S_mo_210286.HasRank d 17) = ({1597} : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 17 = 1597 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
  · have hS : ((Nat.divisors 2584).filter fun d => OMA.S_mo_210286.HasRank d 18) = ({19, 38, 68, 76, 136, 152, 323, 646, 1292, 2584} : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 18 = 2584 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
  · have hS : ((Nat.divisors 4181).filter fun d => OMA.S_mo_210286.HasRank d 19) = ({37, 113, 4181} : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 19 = 4181 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
  · have hS : ((Nat.divisors 6765).filter fun d => OMA.S_mo_210286.HasRank d 20) = ({15, 33, 41, 123, 165, 205, 451, 615, 1353, 2255, 6765} : Finset ℕ) := by
      simp only [Nat.divisors_ofNat]; decide
    rw [show Nat.fib 20 = 6765 by norm_num [Nat.fib], hS]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, Finset.sum_empty, OMA.S_mo_210286.f] <;> norm_num <;> simp (disch := norm_num) only [mu_eval_259, Nat.primeFactorsList_ofNat] <;> decide
