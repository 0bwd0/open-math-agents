import OMAStatements.S_arxiv_1803_06728
import Mathlib

namespace OMA.S_arxiv_1803_06728

private lemma hdir_add_vdir (x y : ℤ) : hdir (y + vdir x) = -hdir y := by
  unfold hdir vdir
  split_ifs <;> omega

private lemma vdir_add_hdir (x y : ℤ) : vdir (x + hdir y) = -vdir x := by
  unfold hdir vdir
  split_ifs <;> omega

private lemma hstep_ne_vstep (p : ℤ × ℤ) : hstep p ≠ vstep p := by
  intro h
  have h1 := congrArg Prod.fst h
  simp only [hstep, vstep, hdir] at h1
  split_ifs at h1 <;> omega

private lemma hstep_inj {p q : ℤ × ℤ} (h : hstep p = hstep q) : p = q := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [hstep] at h1 h2
  ext
  · rw [h2] at h1; omega
  · exact h2

private lemma vstep_inj {p q : ℤ × ℤ} (h : vstep p = vstep q) : p = q := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [vstep] at h1 h2
  ext
  · exact h1
  · rw [h1] at h2; omega

private lemma eq_of_vstep_eq_hstep {p q : ℤ × ℤ} (h : vstep q = hstep p) :
    q = (p.1 + hdir p.2, p.2 + vdir p.1) := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [vstep, hstep] at h1 h2
  ext
  · exact h1
  · rw [h1, vdir_add_hdir] at h2
    omega

private lemma eq_of_hstep_eq_vstep {p q : ℤ × ℤ} (h : hstep q = vstep p) :
    q = (p.1 + hdir p.2, p.2 + vdir p.1) := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [vstep, hstep] at h1 h2
  ext
  · rw [h2, hdir_add_vdir] at h1
    omega
  · exact h2

private theorem w_main : ∀ (n : ℕ) (ω : ℕ → ℤ × ℤ),
    (∀ k < n, ω (k + 1) = hstep (ω k) ∨ ω (k + 1) = vstep (ω k)) →
    (∀ i ≤ n, ∀ j ≤ n, ω i = ω j → i = j) →
    (∃ i < n, ω i = hstep (ω n)) →
    (∃ i < n, ω i = vstep (ω n)) →
    (hstep (ω n) = ω 0 ∨ vstep (ω n) = ω 0) ∧
      |(ω n).1 - (ω 0).1| + |(ω n).2 - (ω 0).2| = 1 := by
  intro n ω hstep_walk hinj ⟨i1, hi1n, hi1eq⟩ ⟨i2, hi2n, hi2eq⟩
  have h0 : hstep (ω n) = ω 0 ∨ vstep (ω n) = ω 0 := by
    by_cases hz1 : i1 = 0
    · exact Or.inl (by rw [← hz1]; exact hi1eq.symm)
    · by_cases hz2 : i2 = 0
      · exact Or.inr (by rw [← hz2]; exact hi2eq.symm)
      · exfalso
        let k1 := i1 - 1
        let k2 := i2 - 1
        have hk1_lt : k1 < n := by omega
        have hk2_lt : k2 < n := by omega
        have hk1_succ : k1 + 1 = i1 := by omega
        have hk2_succ : k2 + 1 = i2 := by omega
        have hw1 : ω k1 = ((ω n).1 + hdir (ω n).2, (ω n).2 + vdir (ω n).1) := by
          rcases hstep_walk k1 hk1_lt with h | h
          · rw [hk1_succ, hi1eq] at h
            have heq := hstep_inj h.symm
            have := hinj k1 hk1_lt.le n le_rfl heq
            omega
          · rw [hk1_succ, hi1eq] at h
            exact eq_of_vstep_eq_hstep h.symm
        have hw2 : ω k2 = ((ω n).1 + hdir (ω n).2, (ω n).2 + vdir (ω n).1) := by
          rcases hstep_walk k2 hk2_lt with h | h
          · rw [hk2_succ, hi2eq] at h
            exact eq_of_hstep_eq_vstep h.symm
          · rw [hk2_succ, hi2eq] at h
            have heq := vstep_inj h.symm
            have := hinj k2 hk2_lt.le n le_rfl heq
            omega
        have hk_eq : k1 = k2 := hinj k1 hk1_lt.le k2 hk2_lt.le (hw1.trans hw2.symm)
        have hi_eq : i1 = i2 := by omega
        rw [hi_eq] at hi1eq
        exact hstep_ne_vstep (ω n) (hi1eq.symm.trans hi2eq)
  refine ⟨h0, ?_⟩
  rcases h0 with h | h
  · rw [← h]
    simp only [hstep, hdir]
    split_ifs <;> omega
  · rw [← h]
    simp only [vstep, vdir]
    split_ifs <;> omega

end OMA.S_arxiv_1803_06728

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_06728.main := OMA.S_arxiv_1803_06728.w_main
