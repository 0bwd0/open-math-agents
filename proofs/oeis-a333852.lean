import OMAStatements.S_oeis_a333852
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a333852.main := by
  intro m D hm hD
  dsimp only
  have : Fact (1 < m*m + m + 1) := ⟨by omega⟩
  have hone : (1 : ZMod (m*m + m + 1)) ≠ 0 := one_ne_zero
  obtain ⟨p, hp, hpu⟩ := hD 1 hone
  have hrep : ∃! t : ZMod (m*m + m + 1),
      0 ∈ D.image (fun x => x + t) ∧ 1 ∈ D.image (fun x => x + t) := by
    refine ⟨-p.1, ⟨Finset.mem_image.2 ⟨p.1, hp.1, by simp⟩,
      Finset.mem_image.2 ⟨p.2, hp.2.1, by simpa [sub_eq_add_neg] using hp.2.2⟩⟩, ?_⟩
    intro t ht
    obtain ⟨a, ha, haz⟩ := Finset.mem_image.1 ht.1
    obtain ⟨b, hb, hbo⟩ := Finset.mem_image.1 ht.2
    have hab : b - a = 1 := by
      calc
        b - a = (b + t) - (a + t) := by abel
        _ = 1 := by rw [haz, hbo, sub_zero]
    have he : (a, b) = p := hpu (a,b) ⟨ha, hb, hab⟩
    have hea : a = p.1 := congrArg Prod.fst he
    rw [hea] at haz
    calc
      t = (p.1 + t) - p.1 := by abel
      _ = -p.1 := by rw [haz, zero_sub]
  have hdev : Function.Injective (fun t : ZMod (m*m + m + 1) =>
      D.image (fun x => x + t)) := by
    intro s t hst
    have lift (x : ZMod (m*m + m + 1)) (hx : x ∈ D) :
        ∃ y ∈ D, y + t = x + s := by
      have hm : x + s ∈ D.image (fun y => y + t) := by
        rw [← hst]
        exact Finset.mem_image.2 ⟨x, hx, rfl⟩
      exact Finset.mem_image.1 hm
    obtain ⟨a, ha, ea⟩ := lift _ hp.1
    obtain ⟨b, hb, eb⟩ := lift _ hp.2.1
    have ed : b - a = 1 := calc
      b - a = (b + t) - (a + t) := by abel
      _ = p.2 - p.1 := by rw [ea, eb]; abel
      _ = 1 := hp.2.2
    have e : a = p.1 := congrArg Prod.fst (hpu (a, b) ⟨ha, hb, ed⟩)
    rw [e] at ea
    exact (add_left_cancel ea).symm
  refine ⟨hrep, hdev, ?_⟩
  rw [Finset.card_image_of_injective _ hdev, Finset.card_univ, ZMod.card]
