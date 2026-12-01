import OMAStatements.S_mo_116110
import Mathlib

open OMA.S_mo_116110

private def foldHub : Option (Fin 5) → Fin 5
  | none => 3
  | some a => a

private theorem separated (d : ℕ) (hd : d ≤ 2) (x y : Option (Fin 5))
    (hne : x ≠ y) (h : ¬ (wheel d).Adj x y) :
    foldHub x ≠ foldHub y ∧ ¬ cycle.Adj (foldHub x) (foldHub y) := by
  have small : ∀ b : Fin 5, b.val < 2 → (3 : Fin 5) ≠ b ∧ ¬ Rim 3 b := by
    unfold Rim
    decide
  cases x with
  | none =>
    cases y with
    | none => exact (hne rfl).elim
    | some b =>
      change ¬ d ≤ b.val at h
      exact small b (by omega)
  | some a =>
    cases y with
    | none =>
      change ¬ d ≤ a.val at h
      obtain ⟨hn, hr⟩ := small a (by omega)
      exact ⟨Ne.symm hn, fun hh => hr (Or.symm hh)⟩
    | some b => exact ⟨fun e => hne (congrArg some e), h⟩

private theorem codes (d k m : ℕ) (hd : d ≤ 2) :
    Feasible (wheel d) k m ↔ Feasible cycle k m := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun i t => foldHub (w i t), ?_⟩
    intro i j hij
    obtain ⟨t, hn, ha⟩ := hw i j hij
    exact ⟨t, separated d hd _ _ hn ha⟩
  · rintro ⟨w, hw⟩
    refine ⟨fun i t => some (w i t), ?_⟩
    intro i j hij
    obtain ⟨t, hn, ha⟩ := hw i j hij
    exact ⟨t, fun e => hn (Option.some.inj e), ha⟩

theorem OMA.solution : type_of% @OMA.S_mo_116110.main := by
  intro h d hd
  unfold capacity at *
  have hs : {r : ℝ | ∃ k m : ℕ, 0 < k ∧ Feasible (wheel d) k m ∧
      r = (m : ℝ) ^ (1 / (k : ℝ))} =
      {r : ℝ | ∃ k m : ℕ, 0 < k ∧ Feasible cycle k m ∧
      r = (m : ℝ) ^ (1 / (k : ℝ))} := by
    ext r
    constructor <;> rintro ⟨k, m, hk, hc, hr⟩
    · exact ⟨k, m, hk, (codes d k m hd).mp hc, hr⟩
    · exact ⟨k, m, hk, (codes d k m hd).mpr hc, hr⟩
  rw [hs, ← h]
