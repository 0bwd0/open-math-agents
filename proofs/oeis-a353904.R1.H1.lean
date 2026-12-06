import OMAReductions.R_oeis_a353904_R1

namespace OMA.S_oeis_a353904

private def otherDigit (d : ℕ) : ℕ := if d = 1 then 3 else 1

private theorem otherDigit_ne (d : ℕ) : d ≠ otherDigit d := by
  by_cases h : d = 1 <;> simp [otherDigit, h]

private theorem digits_with_suffix (l : List ℕ) (hl : ∀ d ∈ l, d < 10)
    (t : ℕ) (ht : 0 < t) :
    Nat.digits 10 (Nat.ofDigits 10 l + 10 ^ l.length * t) =
      l ++ Nat.digits 10 t := by
  induction l with
  | nil => simp
  | cons d rest ih =>
    have hd := hl d (by simp)
    have hr : ∀ u ∈ rest, u < 10 := fun u hu => hl u (List.mem_cons_of_mem d hu)
    simp only [Nat.ofDigits_cons, List.length_cons, List.cons_append]
    rw [show d + 10 * Nat.ofDigits 10 rest + 10 ^ (rest.length + 1) * t =
        d + 10 * (Nat.ofDigits 10 rest + 10 ^ rest.length * t) by rw [pow_succ]; ring]
    rw [Nat.digits_add 10 (by decide) _ _ hd (Or.inr (by positivity)), ih hr]

private theorem different_zip (l rest : List ℕ) :
    ∀ pair ∈ l.zip (l.map otherDigit ++ rest), pair.1 ≠ pair.2 := by
  induction l with
  | nil => simp
  | cons d l ih =>
    intro pair hp
    simp only [List.map_cons, List.cons_append, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact otherDigit_ne d
    · exact ih pair hp

private theorem large_compatible (x bound : ℕ) (hx : 0 < x) :
    ∃ p > bound, 0 < p ∧ x.Coprime p ∧ p ≠ x + 1 ∧ DigitsDiffer x p := by
  let l := (Nat.digits 10 x).map otherDigit
  let modulus := 10 ^ l.length
  let residue := Nat.ofDigits 10 l
  have hl : ∀ d ∈ l, d < 10 := by
    intro d hd
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hd
    by_cases hb : b = 1 <;> simp [otherDigit, hb]
  have hr : residue < modulus := Nat.ofDigits_lt_base_pow_length (by decide) hl
  have hm : 0 < modulus := by dsimp [modulus]; positivity
  have hunit : residue.Coprime 10 := by
    change Nat.gcd residue 10 = 1
    rw [Nat.gcd_comm residue 10, Nat.gcd_rec]
    change (Nat.ofDigits 10 l % 10).Coprime 10
    rw [Nat.ofDigits_mod_eq_head!]
    simp only [l, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx.ne',
      List.map_cons, List.head!_cons]
    by_cases hu : x % 10 = 1 <;> simp [otherDigit, hu] <;> decide
  obtain ⟨p, hlarge, hprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max (max bound (x + 1)) modulus)
      hm.ne' (hunit.pow_right l.length)
  have hres : p % modulus = residue := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hr] using hmod
  have hdiv : 0 < p / modulus := Nat.div_pos (by omega) hm
  have hpform : p = residue + modulus * (p / modulus) := by
    rw [← hres, Nat.mod_add_div]
  refine ⟨p, by omega, hprime.pos, ?_, by omega, ?_⟩
  · rw [Nat.coprime_comm, hprime.coprime_iff_not_dvd]
    exact fun h => (Nat.not_lt_of_ge (Nat.le_of_dvd hx h)) (by omega)
  · have hdigits : Nat.digits 10 p = l ++ Nat.digits 10 (p / modulus) := by
      conv_lhs => rw [hpform]
      exact digits_with_suffix l hl _ hdiv
    rw [DigitsDiffer, hdigits]
    exact different_zip _ _

private def Eligible (x : ℕ+) (seen : Finset ℕ) (k : ℕ) : Prop :=
  0 < k ∧ k ∉ seen ∧ (x : ℕ).Coprime k ∧ k ≠ (x : ℕ) + 1 ∧ DigitsDiffer x k

private theorem eligible_exists (x : ℕ+) (seen : Finset ℕ) : ∃ k, Eligible x seen k := by
  obtain ⟨k, hk, hp, hc, hn, hd⟩ := large_compatible x (seen.sup id) x.pos
  exact ⟨k, hp, fun h => (not_lt_of_ge (Finset.le_sup (f := id) h)) hk, hc, hn, hd⟩

private noncomputable def leastNext (x : ℕ+) (seen : Finset ℕ) : ℕ+ := by
  classical
  exact ⟨Nat.find (eligible_exists x seen), (Nat.find_spec (eligible_exists x seen)).1⟩

private theorem least_next_spec (x : ℕ+) (seen : Finset ℕ) :
    IsLeast {k : ℕ | Eligible x seen k} (leastNext x seen : ℕ) := by
  classical
  exact ⟨Nat.find_spec (eligible_exists x seen), fun _ h => Nat.find_min' _ h⟩

private noncomputable def states : ℕ → ℕ+ × Finset ℕ
  | 0 => (1, {1})
  | n + 1 =>
    let s := states n
    let k := leastNext s.1 s.2
    (k, insert k.val s.2)

private theorem seen_iff (n k : ℕ) :
    k ∈ (states n).2 ↔ ∃ i ≤ n, (states i).1.val = k := by
  induction n with
  | zero => simp [states, eq_comm]
  | succ n ih =>
    change k ∈ insert (states (n + 1)).1.val (states n).2 ↔
      ∃ i ≤ n + 1, (states i).1.val = k
    rw [Finset.mem_insert, ih]
    constructor
    · rintro (h | ⟨i, hi, hv⟩)
      · exact ⟨n + 1, le_rfl, h.symm⟩
      · exact ⟨i, by omega, hv⟩
    · rintro ⟨i, hi, hv⟩
      by_cases h : i = n + 1
      · exact Or.inl (h ▸ hv.symm)
      · exact Or.inr ⟨i, by omega, hv⟩

end OMA.S_oeis_a353904

open OMA.S_oeis_a353904

theorem OMA.solution : OMA.R_oeis_a353904_R1.H1 := by
  let a : ℕ → ℕ := fun n => (states n).1.val
  refine ⟨a, rfl, fun n => ?_⟩
  have hset : {k | IsCandidate a n k} = {k | Eligible (states n).1 (states n).2 k} := by
    ext k
    have hseen : (∀ i ≤ n, a i ≠ k) ↔ k ∉ (states n).2 := by
      rw [seen_iff]
      push Not
      rfl
    simp only [Set.mem_ofPred_eq, IsCandidate, Eligible, hseen, a]
  rw [hset]
  exact least_next_spec _ _
