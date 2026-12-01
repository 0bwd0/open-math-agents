import OMAStatements.S_mo_511078

open Filter OMA.S_mo_511078

private theorem extendSection {E : ℕ → Type*} (hne : ∀ i, Nonempty (E i))
    {s : ℕ → ℕ} (hs : StrictMono s) (y : ∀ n, E (s n)) :
    ∃ x : (∀ i, E i), ∀ n, x (s n) = y n := by
  classical
  have hasValue (i : ℕ) : ∃ z : E i, ∀ (n : ℕ) (h : s n = i), (h ▸ y n) = z := by
    by_cases hi : ∃ n, s n = i
    · obtain ⟨k, rfl⟩ := hi
      refine ⟨y k, ?_⟩
      intro n hn
      have hnk : n = k := hs.injective hn
      subst n
      rfl
    · exact ⟨Classical.choice (hne i), fun n hn => (hi ⟨n, hn⟩).elim⟩
  choose x hx using hasValue
  exact ⟨x, fun n => (hx (s n) n rfl).symm⟩

private theorem uniformBoundOfSections {E : ℕ → Type*} {f : ∀ i, E i → ℂ}
    (hne : ∀ i, Nonempty (E i)) (hf : BoundedOnSections f) :
    ∃ N, UniformBoundFrom f N := by
  classical
  by_contra htail
  have hlarge (n : ℕ) : ∃ᶠ i in atTop, ∃ y : E i, (n : ℝ) < ‖f i y‖ := by
    rw [frequently_atTop]
    intro N
    by_contra! hsmall
    exact htail ⟨N, (n : ℝ), hsmall⟩
  obtain ⟨s, hs, hy⟩ := extraction_forall_of_frequently hlarge
  choose y hy using hy
  obtain ⟨x, hx⟩ := extendSection hne hs y
  obtain ⟨C, hC⟩ := hf x
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hbound := hC (s n)
  rw [hx n] at hbound
  exact (not_lt_of_ge hbound) (hn.trans (hy n))

private theorem boundOfEventuallyBounded (a : ℕ → ℝ) {N : ℕ} {C : ℝ}
    (h : ∀ i, N ≤ i → a i ≤ C) : ∃ D : ℝ, ∀ i, a i ≤ D := by
  have he : ∀ᶠ i in atTop, a i ≤ C := eventually_atTop.2 ⟨N, h⟩
  obtain ⟨D, hD⟩ := (isBoundedUnder_of_eventually_le he).bddAbove_range
  exact ⟨D, fun i => hD (Set.mem_range_self i)⟩

private theorem boundOnOriginalOfBoundedFibers {E : ℕ → Type*} {f : ∀ i, E i → ℂ}
    {N : ℕ} (htail : UniformBoundFrom f N)
    (hfibers : ∀ i, ∃ C : ℝ, ∀ x : E i, ‖f i x‖ ≤ C) : UniformBoundFrom f 0 := by
  obtain ⟨C, hC⟩ := htail
  choose D hD using hfibers
  let b (i : ℕ) := if N ≤ i then C else D i
  have hb (i : ℕ) (hi : N ≤ i) : b i ≤ C := by simp [b, hi]
  obtain ⟨M, hM⟩ := boundOfEventuallyBounded b hb
  refine ⟨M, fun i _ x => le_trans ?_ (hM i)⟩
  by_cases hi : N ≤ i
  · simpa [b, hi] using hC i hi x
  · simpa [b, hi] using hD i x

theorem OMA.solution : type_of% @OMA.S_mo_511078.main := by
  constructor
  · intro E f hne
    refine ⟨?_, ⟨uniformBoundOfSections hne, ?_⟩, ?_⟩
    · intro s hs y
      obtain ⟨x, hx⟩ := extendSection hne hs y
      refine ⟨x, hx, ?_⟩
      intro hy C
      obtain ⟨n, hn⟩ := hy C
      exact ⟨s n, by simpa only [hx n] using hn⟩
    · rintro ⟨N, C, hC⟩ x
      exact boundOfEventuallyBounded (fun i => ‖f i (x i)‖) (fun i hi => hC i hi (x i))
    · intro hf
      constructor
      · rintro ⟨C, hC⟩ i
        exact ⟨C, hC i (Nat.zero_le i)⟩
      · intro hfibers
        obtain ⟨N, hN⟩ := uniformBoundOfSections hne hf
        exact boundOnOriginalOfBoundedFibers hN hfibers
  · let f : ℕ → ℝ → ℂ := fun i x => if i = 0 then (x : ℂ) else 0
    refine ⟨f, ?_, ?_⟩
    · intro x
      refine ⟨‖(x 0 : ℂ)‖, fun i => ?_⟩
      by_cases hi : i = 0
      · subst i
        simp [f]
      · simp [f, hi]
    · rintro ⟨C, hC⟩
      have hnonneg : 0 ≤ max C 0 + 1 := by linarith [le_max_right C 0]
      have hsmall := hC 0 (Nat.zero_le 0) (max C 0 + 1)
      simp only [f, if_pos rfl, Complex.norm_of_nonneg hnonneg] at hsmall
      linarith [le_max_left C 0]
