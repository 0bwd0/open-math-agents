import OMAStatements.S_arxiv_2412_01974
import Mathlib

open Filter

namespace OMA.S_arxiv_2412_01974

private lemma substWord_nil {α : Type*} (φ : α → List α) : substWord φ [] = [] := rfl

private lemma substPow_eq_nil_of_eq_nil {α : Type*} (φ : α → List α) (a : α) (h : φ a = []) :
    ∀ n : ℕ, 1 ≤ n → substPow φ n a = [] := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp [substPow, substWord, h]
    | succ m =>
      rw [substPow, Function.iterate_succ_apply']
      have hm : substPow φ (m + 1) a = [] := ih (by omega)
      unfold substPow at hm
      rw [hm, substWord_nil]

private lemma phi_ne_nil {α : Type*} (φ : α → List α) (hg : IsGrowing φ) (a : α) : φ a ≠ [] := by
  intro h
  have h1 := hg a
  rw [tendsto_atTop_atTop] at h1
  obtain ⟨N, hN⟩ := h1 1
  have hge := hN (max N 1) (le_max_left N 1)
  have hnil := substPow_eq_nil_of_eq_nil φ a h (max N 1) (le_max_right N 1)
  rw [hnil] at hge
  simp at hge

private lemma iterate_factorial_idempotent {α : Type} [Fintype α] (f : α → α) (a : α) :
    f^[(Fintype.card α).factorial] (f^[(Fintype.card α).factorial] a) =
      f^[(Fintype.card α).factorial] a := by
  set N := Fintype.card α
  set r := N.factorial
  have hNpos : 1 ≤ N := Fintype.card_pos_iff.mpr ⟨a⟩
  have hcard : Fintype.card α < Fintype.card (Fin (N + 1)) := by
    simp [N]
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (N + 1) => f^[k.val] a) hcard
  have hex : ∃ t c : ℕ, 0 < c ∧ t + c ≤ N ∧ f^[t + c] a = f^[t] a := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · refine ⟨i.val, j.val - i.val, by omega, by omega, ?_⟩
      have hadd : i.val + (j.val - i.val) = j.val := by omega
      rw [hadd, ← heq]
    · refine ⟨j.val, i.val - j.val, by omega, by omega, ?_⟩
      have hadd : j.val + (i.val - j.val) = i.val := by omega
      rw [hadd, heq]
  obtain ⟨t, c, hcpos, htc, hper⟩ := hex
  have hper_mul : ∀ k : ℕ, f^[t + k * c] a = f^[t] a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hadd : t + (k + 1) * c = c + (t + k * c) := by ring
      rw [hadd, Function.iterate_add_apply, ih, ← Function.iterate_add_apply, add_comm c t, hper]
  have hle : t ≤ r := by
    have h1 : N ≤ r := Nat.self_le_factorial N
    omega
  have hdvd : c ∣ r := Nat.dvd_factorial hcpos (by omega)
  obtain ⟨k, hk⟩ := hdvd
  rw [← Function.iterate_add_apply]
  have hdecomp : r + r = (r - t) + (t + k * c) := by
    have : r = c * k := hk
    have : k * c = r := by rw [mul_comm, ← hk]
    omega
  rw [hdecomp, Function.iterate_add_apply, hper_mul k, ← Function.iterate_add_apply]
  have hback : (r - t) + t = r := by omega
  rw [hback]

private lemma head?_substWord {α : Type*} (φ : α → List α) (hne : ∀ a, φ a ≠ [])
    (w : List α) (x : α) (hx : w.head? = some x) :
    (substWord φ w).head? = (φ x).head? := by
  cases w with
  | nil => simp at hx
  | cons y ys =>
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    simp only [substWord, List.flatMap_cons]
    rw [List.head?_append_of_ne_nil _ (hne y)]

private lemma getLast?_substWord {α : Type*} (φ : α → List α) (hne : ∀ a, φ a ≠ [])
    (w : List α) (x : α) (hx : w.getLast? = some x) :
    (substWord φ w).getLast? = (φ x).getLast? := by
  induction w using List.reverseRecOn with
  | nil => simp at hx
  | append_singleton ys y _ =>
    simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil y []),
      List.getLast?_singleton, Option.some.injEq] at hx
    subst hx
    simp only [substWord, List.flatMap_append, List.flatMap_singleton]
    rw [List.getLast?_append_of_ne_nil _ (hne y)]

private lemma main_proof :
    ∀ (α : Type) [Fintype α] (φ : α → List α), IsGrowing φ →
      IsAmbiIdempotent (substPow φ (Fintype.card α).factorial) := by
  intro α _ φ hg
  have hne : ∀ a, φ a ≠ [] := phi_ne_nil φ hg
  let F : α → α := fun a => (φ a).head (hne a)
  let G : α → α := fun a => (φ a).getLast (hne a)
  have hF_eq : ∀ a, (φ a).head? = some (F a) := fun a => List.head?_eq_some_head (hne a)
  have hG_eq : ∀ a, (φ a).getLast? = some (G a) := fun a => List.getLast?_eq_some_getLast (hne a)
  have hhead : ∀ n a, (substPow φ n a).head? = some (F^[n] a) := by
    intro n a
    induction n with
    | zero => simp [substPow]
    | succ n ih =>
      rw [substPow, Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (head?_substWord φ hne _ _ ih).trans (hF_eq _)
  have hlast : ∀ n a, (substPow φ n a).getLast? = some (G^[n] a) := by
    intro n a
    induction n with
    | zero => simp [substPow]
    | succ n ih =>
      rw [substPow, Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (getLast?_substWord φ hne _ _ ih).trans (hG_eq _)
  intro a
  set r := (Fintype.card α).factorial
  constructor
  · intro b hb
    rw [hhead r a, Option.some.injEq] at hb
    rw [hhead r b, ← hb, iterate_factorial_idempotent F a]
  · intro c hc
    rw [hlast r a, Option.some.injEq] at hc
    rw [hlast r c, ← hc, iterate_factorial_idempotent G a]

end OMA.S_arxiv_2412_01974

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_01974.main := OMA.S_arxiv_2412_01974.main_proof
