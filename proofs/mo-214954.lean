import OMAStatements.S_mo_214954
import Mathlib

namespace OMA.P214954

open Classical in
theorem fiber_card {G : Type} [Group G] [Fintype G] (g0 : G) :
    (Finset.univ.filter (fun g : G => orderOf g = orderOf g0 ∧
      Subgroup.zpowers g = Subgroup.zpowers g0)).card = Nat.totient (orderOf g0) := by
  classical
  set C := Subgroup.zpowers g0
  have hC : Nat.card C = orderOf g0 := Nat.card_zpowers g0
  have key : (Finset.univ.filter (fun h : C => orderOf h = orderOf g0)).card
      = Nat.totient (orderOf g0) := by
    have := IsCyclic.card_orderOf_eq_totient (α := C) (d := orderOf g0)
      (by rw [← Nat.card_eq_fintype_card, hC])
    simpa using this
  rw [← key]
  symm
  refine Finset.card_bij (fun h _ => (h : G)) ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    have ho : orderOf (h : G) = orderOf g0 := by rw [Subgroup.orderOf_coe]; exact hh
    refine ⟨ho, ?_⟩
    apply Subgroup.eq_of_le_of_card_ge
    · rw [Subgroup.zpowers_le]; exact h.2
    · rw [Nat.card_zpowers, Nat.card_zpowers, ho]
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    refine ⟨⟨g, by rw [← hg.2]; exact Subgroup.mem_zpowers g⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← Subgroup.orderOf_coe]; exact hg.1

theorem totient_dvd {G : Type} [Group G] [Fintype G] (d : ℕ) :
    Nat.totient d ∣ (Finset.univ.filter (fun g : G => orderOf g = d)).card := by
  classical
  set s := Finset.univ.filter (fun g : G => orderOf g = d)
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g => Subgroup.zpowers g)
    (t := s.image (fun g => Subgroup.zpowers g)) (fun g hg => Finset.mem_image_of_mem _ hg)]
  apply Finset.dvd_sum
  intro C hC
  obtain ⟨g0, hg0, rfl⟩ := Finset.mem_image.mp hC
  simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hg0
  have : ({x ∈ s | Subgroup.zpowers x = Subgroup.zpowers g0}) =
      Finset.univ.filter (fun g : G => orderOf g = orderOf g0 ∧
        Subgroup.zpowers g = Subgroup.zpowers g0) := by
    ext g; simp [s, hg0]
  rw [this, fiber_card, hg0]

end OMA.P214954

theorem OMA.solution : type_of% @OMA.S_mo_214954.main := by
  intro G _ _
  classical
  have : Fintype G := Fintype.ofFinite G
  have hcount : ∀ d, Nat.card {g : G // orderOf g = d} =
      (Finset.univ.filter (fun g : G => orderOf g = d)).card := by
    intro d
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨fun d => Nat.card {g : G // orderOf g = d} / Nat.totient d, ?_, ?_⟩
  · intro d _
    exact Nat.div_mul_cancel (by rw [hcount]; exact OMA.P214954.totient_dvd d)
  · have h1 : ∀ d ∈ (Nat.card G).divisors,
        Nat.card {g : G // orderOf g = d} / Nat.totient d * Nat.totient d
          = (Finset.univ.filter (fun g : G => orderOf g = d)).card := by
      intro d _
      rw [Nat.div_mul_cancel (by rw [hcount]; exact OMA.P214954.totient_dvd d), hcount]
    rw [Finset.sum_congr rfl h1]
    rw [← Finset.card_eq_sum_card_fiberwise (f := orderOf) (s := Finset.univ)]
    · rw [Finset.card_univ, Nat.card_eq_fintype_card]
    · intro g _
      rw [Finset.mem_coe, Nat.mem_divisors]
      exact ⟨orderOf_dvd_natCard g, Nat.card_pos.ne'⟩

