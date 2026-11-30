import OMAReductions.R_oeis_a335360_R1

-- Step oeis-a335360.R1.H1: hypothesis H1 of reduction oeis-a335360.R1
-- Credit: @shenxicao
-- G 1412 = 18 < 19 = G 706. Only p up to n / 2 can count, and the count is split into
-- chunks of the range, each evaluated by the kernel separately to keep memory small.

open OMA.S_oeis_a335360

def OMA.C335360 (n a b : ℕ) : ℕ := ((Finset.Ico a b).filter
    (fun p => p.Prime ∧ p ≠ 2 ∧ (n - p).Prime ∧ n - p ≠ 2 ∧ p ≤ n - p)).card

lemma OMA.G_eq_C335360 (n : ℕ) : G n = OMA.C335360 n 0 (n / 2 + 1) := by
  unfold G OMA.C335360
  rw [← Finset.range_eq_Ico]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by omega, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨by omega, h2, h3, h4, h5, h6⟩

lemma OMA.C335360_split (n a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    OMA.C335360 n a c = OMA.C335360 n a b + OMA.C335360 n b c := by
  unfold OMA.C335360
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c))]

set_option maxRecDepth 100000 in
lemma OMA.a1 : OMA.C335360 1412 0 120 = 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma OMA.a2 : OMA.C335360 1412 120 240 = 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma OMA.a3 : OMA.C335360 1412 240 360 = 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma OMA.a4 : OMA.C335360 1412 360 480 = 3 := by decide +kernel
set_option maxRecDepth 100000 in
lemma OMA.a5 : OMA.C335360 1412 480 600 = 0 := by decide +kernel
set_option maxRecDepth 100000 in
lemma OMA.a6 : OMA.C335360 1412 600 707 = 4 := by decide +kernel
set_option maxRecDepth 100000 in
lemma OMA.b1 : OMA.C335360 706 0 120 = 9 := by decide +kernel
set_option maxRecDepth 100000 in
lemma OMA.b2 : OMA.C335360 706 120 240 = 5 := by decide +kernel
set_option maxRecDepth 100000 in
lemma OMA.b3 : OMA.C335360 706 240 354 = 5 := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a335360_R1.H1 := by
  have h1 : G (4 * 353) = 18 := by
    rw [OMA.G_eq_C335360, OMA.C335360_split 1412 0 600 707 (by norm_num) (by norm_num),
      OMA.C335360_split 1412 0 480 600 (by norm_num) (by norm_num),
      OMA.C335360_split 1412 0 360 480 (by norm_num) (by norm_num),
      OMA.C335360_split 1412 0 240 360 (by norm_num) (by norm_num),
      OMA.C335360_split 1412 0 120 240 (by norm_num) (by norm_num),
      OMA.a1, OMA.a2, OMA.a3, OMA.a4, OMA.a5, OMA.a6]
  have h2 : G (2 * 353) = 19 := by
    rw [OMA.G_eq_C335360, OMA.C335360_split 706 0 240 354 (by norm_num) (by norm_num),
      OMA.C335360_split 706 0 120 240 (by norm_num) (by norm_num), OMA.b1, OMA.b2, OMA.b3]
  show 1 ≤ 353 ∧ G (4 * 353) < G (2 * 353)
  rw [h1, h2]
  norm_num
