import OMAStatements.S_arxiv_1801_10607
import Mathlib

namespace W284A

open Classical in
theorem cov_card_le {n k : ℕ} (x : Fin k → Fin n) (D : Finset (Fin k)) :
    (Finset.univ.filter (fun y => y = x ∨ ∃ i ∈ D, ∃ a, y = Function.update x i a)).card
      ≤ D.card * (n - 1) + 1 := by
  have hsub : Finset.univ.filter (fun y => y = x ∨ ∃ i ∈ D, ∃ a, y = Function.update x i a)
      ⊆ insert x (D.biUnion (fun i => (Finset.univ.image (fun a => Function.update x i a)).erase x)) := by
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rcases hy with h | ⟨i, hi, a, h⟩
    · simp [h]
    · by_cases hyx : y = x
      · simp [hyx]
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_biUnion]
        refine ⟨i, hi, ?_⟩
        rw [Finset.mem_erase]
        exact ⟨hyx, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, h.symm⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_insert_le _ _).trans ?_
  refine Nat.add_le_add_right ?_ 1
  refine (Finset.card_biUnion_le).trans ?_
  have : ∀ i ∈ D, ((Finset.univ.image (fun a => Function.update x i a)).erase x).card ≤ n - 1 := by
    intro i _
    have hx : x ∈ Finset.univ.image (fun a => Function.update x i a) :=
      Finset.mem_image.mpr ⟨x i, Finset.mem_univ _, by simp⟩
    rw [Finset.card_erase_of_mem hx]
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin n)))
      (f := fun a => Function.update x i a)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  refine (Finset.sum_le_sum this).trans ?_
  simp

end W284A

open W284A in
theorem OMA.solution : type_of% @OMA.S_arxiv_1801_10607.main := by
  classical
  intro n k l hn hl hlk
  set P : ℕ → Prop := fun m => ∃ S directions,
    OMA.S_arxiv_1801_10607.Covers (n := n) (k := k + 1) l S directions ∧ S.card = m with hP
  let z : Fin n := ⟨0, hn⟩
  let S0 : Finset (Fin (k + 1) → Fin n) :=
    Finset.univ.image (fun v : Fin k → Fin n => (Fin.cons z v : Fin (k + 1) → Fin n))
  let D0 : Finset (Fin (k + 1)) := Finset.univ.map (Fin.castLEEmb hlk)
  have hD0 : D0.card = l := by simp [D0]
  have h0D : (0 : Fin (k + 1)) ∈ D0 := by
    simp only [D0, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨⟨0, hl⟩, rfl⟩
  have hS0 : S0.card = n ^ k := by
    have hinj : Function.Injective (fun v : Fin k → Fin n => (Fin.cons z v : Fin (k + 1) → Fin n)) :=
      fun a b h => by simpa using congrArg Fin.tail h
    simp only [S0]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hP0 : P (n ^ k) := by
    refine ⟨S0, fun _ => D0, ⟨fun _ _ => hD0, ?_⟩, hS0⟩
    intro y
    refine ⟨Fin.cons z (Fin.tail y), Finset.mem_image.mpr ⟨Fin.tail y, Finset.mem_univ _, rfl⟩,
      Or.inr ⟨0, h0D, y 0, ?_⟩⟩
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp [Fin.tail]
  have hex : ∃ m, P m := ⟨_, hP0⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun m hm => Nat.find_min' hex hm⟩, ?_,
    Nat.find_min' hex hP0⟩
  obtain ⟨S, dirs, ⟨hcard, hcov⟩, hS⟩ := Nat.find_spec hex
  rw [← hS]
  let cov : (Fin (k + 1) → Fin n) → Finset (Fin (k + 1) → Fin n) := fun x =>
    Finset.univ.filter (fun y => y = x ∨ ∃ i ∈ dirs x, ∃ a, y = Function.update x i a)
  have hU : (Finset.univ : Finset (Fin (k + 1) → Fin n)) ⊆ S.biUnion cov := by
    intro y _
    obtain ⟨x, hx, h⟩ := hcov y
    exact Finset.mem_biUnion.mpr ⟨x, hx, by simp [cov, h]⟩
  have h1 := Finset.card_le_card hU
  simp only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const] at h1
  refine h1.trans ((Finset.card_biUnion_le).trans ?_)
  have : ∀ x ∈ S, (cov x).card ≤ l * (n - 1) + 1 := by
    intro x hx
    have := cov_card_le x (dirs x)
    rw [hcard x hx] at this
    exact this
  refine (Finset.sum_le_sum this).trans ?_
  simp
