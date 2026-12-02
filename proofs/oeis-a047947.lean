import OMAStatements.S_oeis_a047947
import Mathlib

open OMA.S_oeis_a047947

private lemma isAdmissible_multiples_factorial (m : ℕ) :
    IsAdmissible ((Finset.range (m + 1)).image (fun i => i * (m + 1).factorial)) := by
  intro p hp
  by_cases hle : p ≤ m + 1
  · refine ⟨1, hp.one_lt, ?_⟩
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    have hdvd : p ∣ (m + 1).factorial := Nat.dvd_factorial hp.pos hle
    have hmod : (i * (m + 1).factorial) % p = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd i)
    omega
  · have hlt : m + 1 < p := by omega
    let S := (Finset.range (m + 1)).image (fun i => i * (m + 1).factorial)
    have hcard_le : (S.image (· % p)).card ≤ m + 1 := by
      calc
        (S.image (· % p)).card ≤ S.card := Finset.card_image_le
        _ ≤ (Finset.range (m + 1)).card := Finset.card_image_le
        _ = m + 1 := Finset.card_range (m + 1)
    have hcard_lt : (S.image (· % p)).card < (Finset.range p).card := by
      rw [Finset.card_range]
      omega
    have hne : (Finset.range p \ S.image (· % p)).Nonempty := by
      apply Finset.sdiff_nonempty.mpr
      intro hsub
      have := Finset.card_le_card hsub
      omega
    obtain ⟨r, hr⟩ := hne
    rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_image] at hr
    refine ⟨r, hr.1, ?_⟩
    intro a ha hmod
    exact hr.2 ⟨a, ha, hmod⟩

private lemma widthMaximum_gt (m k : ℕ) (hk : m * (m + 1).factorial < k) :
    m < widthMaximum k := by
  classical
  let P := (m + 1).factorial
  let S : Finset ℕ := (Finset.range (m + 1)).image (fun i => i * P)
  have hP_pos : 0 < P := Nat.factorial_pos (m + 1)
  have hmem_range : S ⊆ Finset.range k := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi ⊢
    have hi_le : i ≤ m := by omega
    have hmul : i * P ≤ m * P := Nat.mul_le_mul_right P hi_le
    exact lt_of_le_of_lt hmul hk
  have h0 : 0 ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos m), by simp⟩
  have hadm : IsAdmissible S := isAdmissible_multiples_factorial m
  have hS_in : S ∈ (Finset.range k).powerset.filter
      (fun offsets => 0 ∈ offsets ∧ IsAdmissible offsets) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hmem_range, h0, hadm⟩
  have hcard : S.card = m + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_right hP_pos hab),
      Finset.card_range]
  have hle : S.card ≤ widthMaximum k := by
    unfold widthMaximum
    exact Finset.le_sup (f := Finset.card) hS_in
  omega

private lemma widthsWithMaximum_finite (n : ℕ) : (widthsWithMaximum n).Finite := by
  apply (Set.finite_Iic (n * (n + 1).factorial)).subset
  intro k hk
  rcases hk with ⟨_, hmax⟩
  simp only [Set.mem_Iic]
  by_contra hgt
  have hlt : n * (n + 1).factorial < k := by omega
  have := widthMaximum_gt n k hlt
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a047947.main := by
  refine ⟨fun n => (widthsWithMaximum_finite n.1).toFinset.card, ?_, ?_⟩
  · intro n
    exact ⟨widthsWithMaximum_finite n.1, rfl⟩
  · intro b hb
    funext n
    obtain ⟨h, hbn⟩ := hb n
    exact hbn
