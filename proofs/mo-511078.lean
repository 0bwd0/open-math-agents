import OMAStatements.S_mo_511078

namespace OMA.X_mo_511078

open OMA.S_mo_511078
open scoped BigOperators

theorem extendChoice {E : ℕ → Type} (hE : ∀ i, Nonempty (E i)) {s : ℕ → ℕ}
    (hs : Function.Injective s) (z : ∀ n, E (s n)) :
    ∃ x : ∀ i, E i, ∀ n, x (s n) = z n := by
  classical
  have hex (i : ℕ) : ∃ y : E i, ∀ n (h : s n = i), h ▸ z n = y := by
    by_cases hi : i ∈ Set.range s
    · obtain ⟨n, rfl⟩ := hi
      refine ⟨z n, fun m h => ?_⟩
      obtain rfl := hs h
      rfl
    · exact ⟨Classical.choice (hE i), fun n h => (hi ⟨n, h⟩).elim⟩
  choose x hx using hex
  exact ⟨x, fun n => (hx (s n) n rfl).symm⟩

theorem tail_of_individual {E : ℕ → Type} {f : (i : ℕ) → E i → ℂ}
    (hE : ∀ i, Nonempty (E i)) (hf : individuallyBounded f) : boundedOnTail f := by
  classical
  by_contra! htail
  have hbad (m n : ℕ) : ∃ i, m ≤ i ∧ ∃ z : E i, (n : ℝ) < ‖f i z‖ := by
    by_contra! h
    exact htail ⟨n, m, h⟩
  let next (m n : ℕ) := (hbad m n).choose
  let s : ℕ → ℕ := Nat.rec (next 0 0) fun n i => next (i + 1) (n + 1)
  have hnext (m n : ℕ) : m ≤ next m n ∧ ∃ z : E (next m n), (n : ℝ) < ‖f (next m n) z‖ :=
    (hbad m n).choose_spec
  have hs : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact (hnext (s n + 1) (n + 1)).1
  have hz (n : ℕ) : ∃ z : E (s n), (n : ℝ) < ‖f (s n) z‖ := by
    cases n with
    | zero => exact (hnext 0 0).2
    | succ n => exact (hnext (s n + 1) (n + 1)).2
  choose z hz using hz
  obtain ⟨x, hx⟩ := extendChoice hE hs.injective z
  obtain ⟨C, hC⟩ := hf x
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hle := hC (s n)
  rw [hx n] at hle
  exact (not_lt_of_ge hle) (hn.trans (hz n))

theorem individual_of_tail {E : ℕ → Type} {f : (i : ℕ) → E i → ℂ} (hf : boundedOnTail f) :
    individuallyBounded f := by
  intro x
  obtain ⟨C, N, h⟩ := hf
  refine ⟨max C (∑ i ∈ Finset.range N, ‖f i (x i)‖), fun i => ?_⟩
  by_cases hi : N ≤ i
  · exact (h i hi (x i)).trans (le_max_left _ _)
  · apply le_trans _ (le_max_right _ _)
    exact Finset.single_le_sum (fun j _ => norm_nonneg (f j (x j)))
      (Finset.mem_range.2 (lt_of_not_ge hi))

end OMA.X_mo_511078

open OMA.S_mo_511078 OMA.X_mo_511078

theorem OMA.solution : type_of% @OMA.S_mo_511078.main := by
  constructor
  · intro E f hE
    exact ⟨tail_of_individual hE, individual_of_tail⟩
  · let f (i : ℕ) (z : ℂ) : ℂ := if i = 0 then z else 0
    refine ⟨f, ?_, ?_⟩
    · intro x
      refine ⟨‖x 0‖, fun i => ?_⟩
      by_cases h : i = 0
      · subst i
        simp [f]
      · simp [f, h, norm_nonneg]
    · rintro ⟨C, hC⟩
      let r : ℝ := |C| + 1
      have hr : 0 ≤ r := by dsimp [r]; positivity
      have h := hC 0 (r : ℂ)
      simp only [f, if_pos rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at h
      dsimp [r] at h
      linarith [le_abs_self C]
