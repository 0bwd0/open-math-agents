import OMAStatements.S_mo_335264
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_335264.main := by
  intro h t x y lo hi _ _ _ hx hy _ _ hlo hhi hmin _ h3 piece hp _
  have Llo : 3 ≤ lo.length := by
    rcases lo with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp [OMA.S_mo_335264.cut, OMA.S_mo_335264.minima] at hmin
    · simp [OMA.S_mo_335264.cut, OMA.S_mo_335264.minima] at hmin
      split_ifs at hmin <;> omega
    · simp only [OMA.S_mo_335264.cut, OMA.S_mo_335264.minima, List.cons_append,
        List.nil_append] at hmin
      split_ifs at hmin with h1 h2 <;> first | omega | linarith [h1.2, h2.1]
    · simp
  have Lhi : 3 ≤ hi.length := by
    rw [hmin] at h3
    rcases hi with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    · simp [OMA.S_mo_335264.cut, OMA.S_mo_335264.minima] at h3
    · simp only [OMA.S_mo_335264.cut, OMA.S_mo_335264.minima, List.cons_append,
        List.nil_append] at h3
      have ha := hhi a (by simp)
      split_ifs at h3 with h1 <;> first | omega | linarith [h1.1]
    · simp only [OMA.S_mo_335264.cut, OMA.S_mo_335264.minima, List.cons_append,
        List.nil_append] at h3
      have ha := hhi a (by simp)
      have hb := hhi b (by simp)
      have n1 : ¬ (h a < h y ∧ h a < h b) := fun hh => by linarith [hh.1]
      have n2 : ¬ (h b < h a ∧ h b < h x) := fun hh => by linarith [hh.2]
      simp [n1, n2] at h3
    · simp
  rcases hp with rfl | rfl <;> simp [OMA.S_mo_335264.cut] <;> omega
