import OMAStatements.S_mo_287565
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_287565.main := by
  classical
  intro n hn G _ _ hG _ M _ hex
  obtain ⟨a, ha⟩ := hex
  let s := (Finset.univ : Finset (Fin n)).offDiag
  let t := (Finset.univ : Finset G).erase 0
  let d := fun p : Fin n × Fin n => a p.1 - a p.2
  let P := fun g : G => s.filter (fun p => d p = g)
  have ht : t.card = Fintype.card G - 1 := by simp [t]
  have hs : s.card = n * n - n := by simp [s, Finset.offDiag_card]
  have hmap : Set.MapsTo d (↑s) (↑t) := by
    intro p hp
    have hne := (Finset.mem_offDiag.mp hp).2.2
    exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (fun h => hne (a.injective h)), Finset.mem_univ _⟩
  have ht' : t.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨g, hg, hmax⟩ := t.exists_max_image (fun b => (P b).card) ht'
  refine ⟨P g, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      n*n-n = s.card := hs.symm
      _ = ∑ b ∈ t, (P b).card := Finset.card_eq_sum_card_fiberwise hmap
      _ ≤ ∑ _b ∈ t, (P g).card := Finset.sum_le_sum hmax
      _ = _ := by simp [ht]
  · intro p hp
    exact (Finset.mem_offDiag.mp (Finset.mem_filter.mp hp).1).2.2
  · intro p hp q hq he
    have e := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
    change a p.1 - a p.2 = a q.1 - a q.2 at e
    exact Prod.ext he (a.injective (by rw [he] at e; exact sub_right_inj.mp e))
  · intro p hp q hq he
    have e := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
    change a p.1 - a p.2 = a q.1 - a q.2 at e
    exact Prod.ext (a.injective (by rw [he] at e; exact sub_left_inj.mp e)) he
  · intro p hp q hq
    have e := (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
    change a p.1 - a p.2 = a q.1 - a q.2 at e
    apply ha
    rw [sub_eq_iff_eq_add.mp e]
    abel
