import OMAReductions.R_oeis_a269513_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
There are infinitely many record gaps between consecutive primes congruent to 5
modulo 8. Dirichlet's theorem supplies infinitely many such primes. For every
N, the block (N + 8)! + 2 through (N + 8)! + N + 2 is composite, so some
consecutive pair in the class has gap greater than N. An unbounded family of
gaps has infinitely many strict left-to-right maxima, and those maxima are the
record endings.
-/

-- Credit: @josephabickel

open OMA.S_oeis_a269513

lemma inClass_modEq {p : ℕ} : InClass p ↔ p.Prime ∧ p ≡ 5 [MOD 8] := by
  simp [InClass, Nat.ModEq]

lemma five_inClass : InClass 5 := by
  unfold InClass
  decide

lemma not_inClass_lt_five {n : ℕ} (hn : n < 5) : ¬ InClass n := by
  unfold InClass
  interval_cases n <;> decide

lemma exists_inClass_gt (n : ℕ) : ∃ p, n < p ∧ InClass p := by
  obtain ⟨p, hpgt, hprime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq n (q := 8) (a := 5) (by decide) (by decide)
  exact ⟨p, hpgt, inClass_modEq.2 ⟨hprime, hmod⟩⟩

lemma exists_adjacent (p : ℕ) (hp : InClass p) : ∃ q, Adjacent p q := by
  classical
  let S := {q : ℕ | InClass q ∧ p < q}
  have hne : S.Nonempty := by
    obtain ⟨q, hlt, hq⟩ := exists_inClass_gt p
    exact ⟨q, hq, hlt⟩
  let q := sInf S
  have hqS : q ∈ S := Nat.sInf_mem hne
  refine ⟨q, hp, hqS.1, hqS.2, ?_⟩
  intro r hpr hrq hrCl
  have : q ≤ r := Nat.sInf_le ⟨hrCl, hpr⟩
  omega

lemma adjacent_pred_unique {p p' q : ℕ}
    (h : Adjacent p q) (h' : Adjacent p' q) : p = p' := by
  rcases lt_trichotomy p p' with hlt | rfl | hlt
  · exact (h.2.2.2 p' hlt h'.2.2.1 h'.1).elim
  · rfl
  · exact (h'.2.2.2 p hlt h.2.2.1 h.1).elim

lemma first_record : ∃ q, RecordEnding q := by
  obtain ⟨q, hadj⟩ := exists_adjacent 5 five_inClass
  refine ⟨q, 5, hadj, ?_⟩
  intro u v hv huv
  have hvCl : InClass v := huv.2.1
  have hvu : u < v := huv.2.2.1
  have huCl : InClass u := huv.1
  have hv5 : 5 ≤ v := Nat.le_of_not_gt fun h => not_inClass_lt_five h hvCl
  rcases lt_or_eq_of_le hv5 with hlt | hve
  · exact (hadj.2.2.2 v hlt hv hvCl).elim
  · subst hve
    exact (not_inClass_lt_five hvu huCl).elim

lemma composite_block (N k : ℕ) (hk : 2 ≤ k) (hkN : k ≤ N + 2) :
    ¬ Nat.Prime ((N + 8).factorial + k) := by
  intro hp
  have hdiv : k ∣ (N + 8).factorial :=
    Nat.dvd_factorial (by omega) (by omega)
  have hdiv2 : k ∣ (N + 8).factorial + k := Nat.dvd_add hdiv (dvd_refl k)
  rcases (Nat.dvd_prime hp).1 hdiv2 with h1 | heq
  · omega
  · have : 0 < (N + 8).factorial := Nat.factorial_pos _
    omega

lemma exists_gap_gt (N : ℕ) : ∃ p q, Adjacent p q ∧ N < q - p := by
  classical
  let M := (N + 8).factorial
  have hnone : ∀ r, M + 2 ≤ r → r ≤ M + N + 2 → ¬ InClass r := by
    intro r hlo hhi hr
    have hrw : r = M + (r - M) := by omega
    have hcomp := composite_block N (r - M) (by omega) (by omega)
    rw [← hrw] at hcomp
    exact hcomp hr.1
  have h5le : 5 ≤ M + 1 := by
    have h8 : 8 ≤ N + 8 := by omega
    have : 8 ≤ (N + 8).factorial :=
      h8.trans (Nat.self_le_factorial (N + 8))
    omega
  let F := (Finset.range (M + 2)).filter fun t => InClass t
  have h5mem : 5 ∈ F := by
    simp [F, five_inClass]
    omega
  let p := F.max' ⟨5, h5mem⟩
  have hpCl : InClass p := (Finset.mem_filter.mp (F.max'_mem ⟨5, h5mem⟩)).2
  have hpbound : p ≤ M + 1 := by
    have := (Finset.mem_filter.mp (F.max'_mem ⟨5, h5mem⟩)).1
    simp [Finset.mem_range] at this
    omega
  obtain ⟨q, hadj⟩ := exists_adjacent p hpCl
  have hqbig : M + N + 2 < q := by
    have : ¬ q ≤ M + N + 2 := by
      intro hle
      have hpq : p < q := hadj.2.2.1
      rcases le_or_gt q (M + 1) with h | h
      · have hqF : q ∈ F := by
          simp [F, Finset.mem_filter, Finset.mem_range, hadj.2.1]
          omega
        have : q ≤ p := (Finset.max'_le_iff (H := ⟨5, h5mem⟩)).1 le_rfl q hqF
        omega
      · exact hnone q (by omega) hle hadj.2.1
    omega
  refine ⟨p, q, hadj, ?_⟩
  have : p ≤ M + 1 := hpbound
  omega

theorem OMA.solution : OMA.R_oeis_a269513_R1.H1 := by
  classical
  by_contra hfin
  have hfinite : {q : ℕ | RecordEnding q}.Finite := Set.not_infinite.mp hfin
  have hne : {q : ℕ | RecordEnding q}.Nonempty := first_record
  let F := hfinite.toFinset
  have hFne : F.Nonempty := by
    obtain ⟨q, hq⟩ := hne
    exact ⟨q, by simpa [F, Set.Finite.mem_toFinset] using hq⟩
  let q0 := F.max' hFne
  have hq0 : RecordEnding q0 := by
    have : q0 ∈ F := F.max'_mem hFne
    simpa [F, Set.Finite.mem_toFinset] using this
  have hq0max : ∀ q, RecordEnding q → q ≤ q0 := by
    intro q hq
    have : q ∈ F := by simpa [F, Set.Finite.mem_toFinset] using hq
    exact (Finset.max'_le_iff (H := hFne)).1 le_rfl q this
  obtain ⟨p0, hadj0, hrec0⟩ := hq0
  have bound : ∀ v p, Adjacent p v → v - p ≤ q0 - p0 := by
    intro v
    induction v using Nat.strongRecOn with
    | ind v ih =>
      intro p hadj
      by_cases hle : v ≤ q0
      · rcases lt_or_eq_of_le hle with hlt | hve
        · exact Nat.le_of_lt (hrec0 p v hlt hadj)
        · subst hve
          have : p = p0 := adjacent_pred_unique hadj hadj0
          subst this
          exact le_rfl
      · have hnrec : ¬ RecordEnding v := fun h => (hq0max v h).not_gt (by omega)
        have hall : ¬ ∀ u w, w < v → Adjacent u w → w - u < v - p := by
          intro hforall
          exact hnrec ⟨p, hadj, hforall⟩
        push Not at hall
        obtain ⟨u, hall⟩ := hall
        obtain ⟨w, hall⟩ := hall
        obtain ⟨hwv, hall⟩ := hall
        obtain ⟨huw, hnge⟩ := hall
        have : w - u ≤ q0 - p0 := ih w hwv u huw
        omega
  obtain ⟨p, q, hadj, hgt⟩ := exists_gap_gt (q0 - p0)
  have : q - p ≤ q0 - p0 := bound q p hadj
  omega

