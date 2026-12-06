import OMAStatements.S_mo_416360
import Mathlib

/-!
A polynomial polyhedron `{w | ∀ (q, ρ) ∈ S, ‖q(w)‖ < ρ}` (finite `S`) is open and Runge: on a compact
`L` inside it each `‖q‖` attains a maximum `< ρ`, which bounds `‖q‖` on the hull of `L`.
If `K` is polynomially convex and `K ⊆ V`, cover the compact set `closedBall 0 R' \ V` by finitely many
sets `{ρ_z < ‖p_z‖}` separating its points from `K`, and add the coordinate polynomials to stay in the ball.
Conversely, a point `z` of the hull outside `K` is excluded by the Runge set inside `{z}ᶜ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_416360.main := by
  intro n K hK
  have hc : ∀ p : MvPolynomial (Fin n) ℂ, Continuous fun w : Fin n → ℂ => ‖MvPolynomial.eval w p‖ :=
    fun p => (MvPolynomial.continuous_eval p).norm
  have hR : ∀ S : Finset (MvPolynomial (Fin n) ℂ × ℝ),
      OMA.S_mo_416360.RungeStein {w : Fin n → ℂ | ∀ q ∈ S, ‖MvPolynomial.eval w q.1‖ < q.2} := by
    intro S
    refine ⟨?_, ?_⟩
    · have e : {w : Fin n → ℂ | ∀ q ∈ S, ‖MvPolynomial.eval w q.1‖ < q.2} =
          ⋂ q ∈ S, {w : Fin n → ℂ | ‖MvPolynomial.eval w q.1‖ < q.2} := by
        ext w
        simp
      rw [e]
      exact isOpen_biInter_finset fun q _ => isOpen_lt (hc q.1) continuous_const
    · intro L hLU hL z hz q hq
      have hz' : ∀ (p : MvPolynomial (Fin n) ℂ) (r : ℝ),
          (∀ x ∈ L, ‖MvPolynomial.eval x p‖ ≤ r) → ‖MvPolynomial.eval z p‖ ≤ r := hz
      obtain ⟨m, hm, hmL⟩ : ∃ m, m < q.2 ∧ ∀ x ∈ L, ‖MvPolynomial.eval x q.1‖ ≤ m := by
        rcases L.eq_empty_or_nonempty with h | h
        · exact ⟨q.2 - 1, by linarith, by simp [h]⟩
        · obtain ⟨x0, hx0, hmax⟩ := hL.exists_isMaxOn h (hc q.1).continuousOn
          exact ⟨_, hLU hx0 q hq, fun x hx => hmax hx⟩
      exact lt_of_le_of_lt (hz' q.1 m hmL) hm
  constructor
  · intro hKh V hV hKV
    obtain ⟨R, hRK⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℂ)).1 hK.isBounded
    obtain ⟨R', hR'0, hKR⟩ : ∃ R' : ℝ, 0 < R' ∧ ∀ x ∈ K, ∀ i, ‖x i‖ < R' := by
      have h3 := le_max_left R 0
      have h4 := le_max_right R 0
      refine ⟨max R 0 + 1, by linarith, fun x hx i => ?_⟩
      have h1 := hRK hx
      rw [Metric.mem_closedBall, dist_zero_right] at h1
      have h2 := norm_le_pi_norm x i
      linarith
    have hC : IsCompact (Metric.closedBall (0 : Fin n → ℂ) R' \ V) :=
      (isCompact_closedBall 0 R').diff hV
    have key : ∀ z, ∃ P : MvPolynomial (Fin n) ℂ × ℝ, z ∈ Metric.closedBall (0 : Fin n → ℂ) R' \ V →
        (∀ x ∈ K, ‖MvPolynomial.eval x P.1‖ < P.2) ∧ P.2 < ‖MvPolynomial.eval z P.1‖ := by
      intro z
      by_cases hz : z ∈ Metric.closedBall (0 : Fin n → ℂ) R' \ V
      · have hzK : z ∉ OMA.S_mo_416360.hull K := by
          rw [hKh]
          exact fun h => hz.2 (hKV h)
        have hzK' : ¬ ∀ (p : MvPolynomial (Fin n) ℂ) (r : ℝ),
            (∀ x ∈ K, ‖MvPolynomial.eval x p‖ ≤ r) → ‖MvPolynomial.eval z p‖ ≤ r := hzK
        simp only [not_forall, not_le] at hzK'
        obtain ⟨p, r, hpK, hpz⟩ := hzK'
        refine ⟨(p, (r + ‖MvPolynomial.eval z p‖) / 2), fun _ => ⟨fun x hx => ?_, ?_⟩⟩
        · have := hpK x hx
          show ‖MvPolynomial.eval x p‖ < (r + ‖MvPolynomial.eval z p‖) / 2
          linarith
        · show (r + ‖MvPolynomial.eval z p‖) / 2 < ‖MvPolynomial.eval z p‖
          linarith
      · exact ⟨(0, 0), fun h => absurd h hz⟩
    choose P hP using key
    obtain ⟨t, ht, hcov⟩ := hC.elim_nhds_subcover
      (fun z => {w | (P z).2 < ‖MvPolynomial.eval w (P z).1‖})
      (fun z hz => (isOpen_lt continuous_const (hc _)).mem_nhds (hP z hz).2)
    refine ⟨_, hR (t.image P ∪ Finset.univ.image (fun i => (MvPolynomial.X i, R'))), ?_, ?_⟩
    · intro x hx q hq
      rcases Finset.mem_union.1 hq with h | h
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
        exact (hP z (ht z hz)).1 x hx
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h
        show ‖MvPolynomial.eval x (MvPolynomial.X i)‖ < R'
        rw [MvPolynomial.eval_X]
        exact hKR x hx i
    · intro w hw
      by_contra hwV
      have hw' : ∀ q ∈ t.image P ∪ Finset.univ.image (fun i => (MvPolynomial.X i, R')),
          ‖MvPolynomial.eval w q.1‖ < q.2 := hw
      have hball : w ∈ Metric.closedBall (0 : Fin n → ℂ) R' := by
        rw [Metric.mem_closedBall, dist_zero_right]
        refine (pi_norm_le_iff_of_nonneg hR'0.le).2 fun i => ?_
        have := hw' (MvPolynomial.X i, R')
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
        rw [MvPolynomial.eval_X] at this
        exact this.le
      obtain ⟨z, hz, hwz⟩ : ∃ z ∈ t, (P z).2 < ‖MvPolynomial.eval w (P z).1‖ := by
        simpa using hcov ⟨hball, hwV⟩
      have := hw' (P z) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
      exact absurd hwz (not_lt.2 this.le)
  · intro h
    refine Set.Subset.antisymm (fun z hz => ?_) (fun x hx p r hp => hp x hx)
    by_contra hzK
    obtain ⟨U, hU, hKU, hUV⟩ := h {z}ᶜ isOpen_compl_singleton
      (fun x hx hxz => hzK (Set.mem_singleton_iff.1 hxz ▸ hx))
    exact hUV (hU.2 K hKU hK hz) (Set.mem_singleton z)
