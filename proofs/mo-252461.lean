import OMAStatements.S_mo_252461
import Mathlib

namespace OMA.Aux_mo252461
open OMA.S_mo_252461 Set

lemma cont : ContinuousOn squarePower (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := by
  set S : Set (ℝ × ℝ) := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 with hS
  have hSc : IsClosed S := isClosed_Icc.prod isClosed_Icc
  have hA : ContinuousOn squarePower (S ∩ {p : ℝ × ℝ | p.2 ≤ p.1 ∧ 2 * p.2 ≤ p.1}) := by
    have : Continuous (fun p : ℝ × ℝ => (p.1, 4 * p.2 - p.1)) := by fun_prop
    refine this.continuousOn.congr ?_
    intro p hp
    obtain ⟨_, h1, h2⟩ := hp
    simp only [squarePower, if_pos h1, if_pos h2]
  have hB : ContinuousOn squarePower (S ∩ {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.1 ≤ 2 * p.2}) := by
    have : Continuous (fun p : ℝ × ℝ => (3 * p.1 - 4 * p.2, p.1)) := by fun_prop
    refine this.continuousOn.congr ?_
    intro p hp
    obtain ⟨_, h1, h2⟩ := hp
    simp only [squarePower]
    split_ifs <;> first | (exfalso; linarith) | (ext <;> simp <;> linarith)
  have hC : ContinuousOn squarePower (S ∩ {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ 2 * p.1}) := by
    have : Continuous (fun p : ℝ × ℝ => (-p.2, 4 * p.1 - 3 * p.2)) := by fun_prop
    refine this.continuousOn.congr ?_
    intro p hp
    obtain ⟨_, h1, h2⟩ := hp
    simp only [squarePower]
    split_ifs <;> first | (exfalso; linarith) | (ext <;> simp <;> linarith)
  have hD : ContinuousOn squarePower (S ∩ {p : ℝ × ℝ | p.1 ≤ p.2 ∧ 2 * p.1 ≤ p.2}) := by
    have : Continuous (fun p : ℝ × ℝ => (p.2 - 4 * p.1, -p.2)) := by fun_prop
    refine this.continuousOn.congr ?_
    intro p hp
    obtain ⟨⟨⟨hx0, hx1⟩, hy0, hy1⟩, h1, h2⟩ := hp
    simp only [squarePower]
    split_ifs <;> first | (exfalso; linarith) | (ext <;> simp <;> linarith)
  have hsub : S ⊆ (S ∩ {p : ℝ × ℝ | p.2 ≤ p.1 ∧ 2 * p.2 ≤ p.1}) ∪
      (S ∩ {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.1 ≤ 2 * p.2}) ∪
      (S ∩ {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ 2 * p.1}) ∪
      (S ∩ {p : ℝ × ℝ | p.1 ≤ p.2 ∧ 2 * p.1 ≤ p.2}) := by
    intro p hp
    rcases le_total p.2 p.1 with h | h
    · rcases le_total (2 * p.2) p.1 with h' | h'
      · exact Or.inl (Or.inl (Or.inl ⟨hp, h, h'⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨hp, h, h'⟩))
    · rcases le_total p.2 (2 * p.1) with h' | h'
      · exact Or.inl (Or.inr ⟨hp, h, h'⟩)
      · exact Or.inr ⟨hp, h, h'⟩
  have hcl : ∀ q : Set (ℝ × ℝ), IsClosed q → IsClosed (S ∩ q) := fun q hq => hSc.inter hq
  have cA : IsClosed (S ∩ {p : ℝ × ℝ | p.2 ≤ p.1 ∧ 2 * p.2 ≤ p.1}) :=
    hcl _ ((isClosed_le continuous_snd continuous_fst).inter
      (isClosed_le (by fun_prop) continuous_fst))
  have cB : IsClosed (S ∩ {p : ℝ × ℝ | p.2 ≤ p.1 ∧ p.1 ≤ 2 * p.2}) :=
    hcl _ ((isClosed_le continuous_snd continuous_fst).inter
      (isClosed_le continuous_fst (by fun_prop)))
  have cC : IsClosed (S ∩ {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ 2 * p.1}) :=
    hcl _ ((isClosed_le continuous_fst continuous_snd).inter
      (isClosed_le continuous_snd (by fun_prop)))
  have cD : IsClosed (S ∩ {p : ℝ × ℝ | p.1 ≤ p.2 ∧ 2 * p.1 ≤ p.2}) :=
    hcl _ ((isClosed_le continuous_fst continuous_snd).inter
      (isClosed_le (by fun_prop) continuous_snd))
  have := ((hA.union_of_isClosed hB cA cB).union_of_isClosed hC (cA.union cB) cC).union_of_isClosed
    hD ((cA.union cB).union cC) cD
  exact this.mono hsub

lemma img : squarePower '' (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) = Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1 := by
  apply Set.Subset.antisymm
  · rintro _ ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, hy0, hy1⟩, rfl⟩
    simp only [squarePower]
    split_ifs with h1 h2 h3 <;> simp only [mem_prod, mem_Icc] <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rintro ⟨u, v⟩ ⟨⟨hu0, hu1⟩, hv0, hv1⟩
    by_cases c1 : |v| ≤ u
    · rw [abs_le] at c1
      refine ⟨(u, (u + v) / 4), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
      have h1 : (u + v) / 4 ≤ u := by linarith
      have h2 : 2 * ((u + v) / 4) ≤ u := by linarith
      simp only [squarePower, if_pos h1, if_pos h2]
      ext <;> simp <;> linarith
    by_cases c2 : |u| ≤ v
    · rw [abs_le] at c2
      have hlt : u < v := by
        rw [abs_le] at c1
        by_contra hh
        apply c1
        constructor <;> linarith
      refine ⟨(v, (3 * v - u) / 4), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
      have h1 : (3 * v - u) / 4 ≤ v := by linarith
      have h2 : ¬ 2 * ((3 * v - u) / 4) ≤ v := by linarith
      simp only [squarePower, if_pos h1, if_neg h2]
      ext <;> simp <;> linarith
    by_cases c3 : |v| ≤ -u
    · rw [abs_le] at c3
      have hlt : v < -u := by
        rw [abs_le] at c2
        by_contra hh
        apply c2
        constructor <;> linarith
      have hlt2 : u < 0 := by
        rw [abs_le] at c1
        by_contra hh
        apply c1
        constructor <;> linarith
      refine ⟨((v - 3 * u) / 4, -u), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
      have h1 : ¬ -u ≤ (v - 3 * u) / 4 := by linarith
      have h2 : -u ≤ 2 * ((v - 3 * u) / 4) := by linarith
      simp only [squarePower, if_neg h1, if_pos h2]
      ext <;> simp <;> linarith
    · rw [abs_le] at c3 c2 c1
      have hv : v < 0 := by
        by_contra hh
        push Not at hh
        rcases le_or_gt u v with h | h
        · rcases le_or_gt (-v) u with h' | h'
          · exact c2 ⟨h', h⟩
          · exact c3 ⟨by linarith, by linarith⟩
        · exact c1 ⟨by linarith, by linarith⟩
      have hu : v < u := by
        by_contra hh
        push Not at hh
        exact c3 ⟨by linarith, by linarith⟩
      have hu2 : v < -u := by
        by_contra hh
        push Not at hh
        exact c1 ⟨by linarith, by linarith⟩
      refine ⟨((-v - u) / 4, -v), ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, ?_⟩
      have h1 : ¬ -v ≤ (-v - u) / 4 := by linarith
      have h2 : ¬ -v ≤ 2 * ((-v - u) / 4) := by linarith
      simp only [squarePower, if_neg h1, if_neg h2]
      ext <;> simp <;> linarith

lemma fin :
    let S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
    let T : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1
    ContinuousOn squarePower S ∧ squarePower '' S = T ∧
      squarePower (0, 0) = (0, 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, squarePower (t, 0) = squarePower (0, t) := by
  intro S T
  refine ⟨cont, img, ?_, ?_⟩
  · simp [squarePower]
  · intro t ht
    obtain ⟨h0, h1⟩ := ht
    rcases eq_or_lt_of_le h0 with h | h
    · subst h; simp [squarePower]
    · have a1 : ¬ (0:ℝ) < 0 := lt_irrefl _
      simp only [squarePower]
      split_ifs <;> first | (exfalso; linarith) | (ext <;> simp <;> linarith)
end OMA.Aux_mo252461

theorem OMA.solution : type_of% @OMA.S_mo_252461.main :=
  OMA.Aux_mo252461.fin
