import OMAStatements.S_mo_311969
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_311969.main := by
  set s : Set (AddCircle (1 : ℝ)) :=
    {x : AddCircle (1 : ℝ) | ∃ q : ℚ, x = (QuotientAddGroup.mk (Rat.cast q : ℝ) : AddCircle (1 : ℝ))} with hs
  have hrange : s = Set.range (fun q : ℚ => (QuotientAddGroup.mk (Rat.cast q : ℝ) : AddCircle (1 : ℝ))) := by
    ext x; simp only [hs, Set.mem_range]
    constructor
    · rintro ⟨q, rfl⟩; exact ⟨q, rfl⟩
    · rintro ⟨q, rfl⟩; exact ⟨q, rfl⟩
  have hcont : Continuous (fun x : ℝ => (QuotientAddGroup.mk x : AddCircle (1 : ℝ))) :=
    AddCircle.continuous_mk' 1
  refine ⟨?_, ?_, ?_⟩
  · apply totallyDisconnectedSpace_subtype_iff.2
    apply Set.Countable.isTotallyDisconnected
    rw [hrange]; exact Set.countable_range _
  · intro hd
    let f : ℕ → s := fun n => ⟨QuotientAddGroup.mk ((1 / ((n : ℚ) + 2) : ℚ) : ℝ), ⟨_, rfl⟩⟩
    let z : s := ⟨QuotientAddGroup.mk ((0 : ℚ) : ℝ), ⟨_, rfl⟩⟩
    have ht : Filter.Tendsto f Filter.atTop (nhds z) := by
      apply tendsto_subtype_rng.2
      show Filter.Tendsto (fun n : ℕ => (QuotientAddGroup.mk ((1 / ((n : ℚ) + 2) : ℚ) : ℝ) : AddCircle (1:ℝ))) Filter.atTop (nhds (QuotientAddGroup.mk ((0 : ℚ) : ℝ)))
      apply (hcont.tendsto _).comp
      push_cast
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      refine h.congr (fun n => ?_)
      simp only [Function.comp_apply]; push_cast; ring
    have hev := ht (isOpen_discrete ({z} : Set s) |>.mem_nhds rfl)
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 hev
    have h1 := hn n le_rfl
    simp only [Set.mem_singleton_iff, f, z, Subtype.mk.injEq] at h1
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h1
    obtain ⟨k, hk⟩ := h1
    simp at hk
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hlt : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have hk' : (k : ℝ) = -(1 / ((n : ℝ) + 2)) := by rw [hk]; push_cast; ring
    have h0 : (-1 : ℝ) < k := by rw [hk']; linarith
    have h0' : (k : ℝ) < 0 := by rw [hk']; linarith
    have a : (-1 : ℤ) < k := by exact_mod_cast h0
    have b : k < 0 := by exact_mod_cast h0'
    omega
  · intro hc
    have hcomp : IsCompact s := isCompact_iff_compactSpace.2 hc
    have hcl : IsClosed s := hcomp.isClosed
    have hdense : Dense s := by
      rw [hrange]
      exact DenseRange.comp (Function.Surjective.denseRange (QuotientAddGroup.mk_surjective)) Rat.denseRange_cast hcont
    have huniv : s = Set.univ := by
      rw [← hcl.closure_eq]; exact hdense.closure_eq
    have hm : (QuotientAddGroup.mk (Real.sqrt 2) : AddCircle (1 : ℝ)) ∈ s := by rw [huniv]; trivial
    obtain ⟨q, hq⟩ := hm
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hq
    obtain ⟨k, hk⟩ := hq
    apply irrational_sqrt_two
    refine ⟨q - k, ?_⟩
    simp at hk
    push_cast
    linarith

