import OMAStatements.S_mo_180229
import Mathlib

open Filter Topology

namespace MO180229Aux

variable {𝕜 : Type*} [RCLike 𝕜] {Γ : Type*}

lemma exists_lim (U : Ultrafilter Γ) (f : Γ → 𝕜) (C : ℝ) (h : ∀ i, ‖f i‖ ≤ C) :
    ∃ a, Tendsto f (U : Filter Γ) (𝓝 a) ∧ ‖a‖ ≤ C := by
  obtain ⟨a, ha, hle⟩ := (isCompact_closedBall (0 : 𝕜) C).ultrafilter_le_nhds' (U.map f) (by
    rw [Ultrafilter.mem_map]
    exact Filter.Eventually.of_forall fun i => mem_closedBall_zero_iff.2 (h i))
  refine ⟨a, ?_, mem_closedBall_zero_iff.1 ha⟩
  rw [Ultrafilter.coe_map] at hle
  exact hle

/-- Limit of a function along an ultrafilter. -/
noncomputable def ulim (U : Ultrafilter Γ) (f : Γ → 𝕜) : 𝕜 := limUnder (U : Filter Γ) f

lemma ulim_eq {U : Ultrafilter Γ} {f : Γ → 𝕜} {a : 𝕜} (h : Tendsto f (U : Filter Γ) (𝓝 a)) :
    ulim U f = a :=
  tendsto_nhds_unique (tendsto_nhds_limUnder ⟨a, h⟩) h

/-- The ultrafilter limit of a bounded family. -/
noncomputable def phi (U : Ultrafilter Γ) (x : lp (fun _ : Γ => 𝕜) ⊤) : 𝕜 := ulim U (⇑x)

lemma tendsto_phi (U : Ultrafilter Γ) (x : lp (fun _ : Γ => 𝕜) ⊤) :
    Tendsto (⇑x) (U : Filter Γ) (𝓝 (phi U x)) ∧ ‖phi U x‖ ≤ ‖x‖ := by
  obtain ⟨a, ha, hle⟩ := exists_lim U (⇑x) ‖x‖
    (fun i => lp.norm_apply_le_norm ENNReal.top_ne_zero x i)
  unfold phi
  rw [ulim_eq ha]
  exact ⟨ha, hle⟩

lemma phi_add (U : Ultrafilter Γ) (x y : lp (fun _ : Γ => 𝕜) ⊤) :
    phi U (x + y) = phi U x + phi U y := by
  apply ulim_eq
  have := (tendsto_phi U x).1.add (tendsto_phi U y).1
  rw [lp.coeFn_add]
  exact this

lemma phi_smul (U : Ultrafilter Γ) (c : 𝕜) (x : lp (fun _ : Γ => 𝕜) ⊤) :
    phi U (c • x) = c • phi U x := by
  apply ulim_eq
  have := (tendsto_phi U x).1.const_smul c
  rw [lp.coeFn_smul]
  exact this

/-- The coordinatewise ultrafilter-limit operator. -/
noncomputable def Lmap (V : Γ → Ultrafilter Γ) :
    lp (fun _ : Γ => 𝕜) ⊤ →ₗ[𝕜] lp (fun _ : Γ => 𝕜) ⊤ where
  toFun x := ⟨fun j => phi (V j) x, memℓp_infty ⟨‖x‖, by
      rintro _ ⟨j, rfl⟩
      exact (tendsto_phi (V j) x).2⟩⟩
  map_add' x y := by
    ext j
    show phi (V j) (x + y) = _
    rw [lp.coeFn_add]
    exact phi_add _ _ _
  map_smul' c x := by
    ext j
    show phi (V j) (c • x) = _
    rw [lp.coeFn_smul]
    exact phi_smul _ _ _

end MO180229Aux

open MO180229Aux in
theorem OMA.solution : type_of% @OMA.S_mo_180229.main := by
  intro 𝕜 _
  have hunc : Uncountable (ℕ → ℕ) := by
    refine ⟨fun h => ?_⟩
    obtain ⟨f, hf⟩ := exists_surjective_nat (ℕ → ℕ)
    obtain ⟨n, hn⟩ := hf (fun k => f k k + 1)
    have := congrFun hn n
    omega
  have hinfΓ : Infinite (ℕ → ℕ) :=
    Infinite.of_injective (fun n : ℕ => fun _ : ℕ => n) (fun a b h => congrFun h 0)
  let e : (ℕ → ℕ) ≃ (ℕ → (ℕ → ℕ)) :=
    (Equiv.arrowCongr Nat.pairEquiv.symm (Equiv.refl ℕ)).trans (Equiv.curry ℕ ℕ ℕ)
  have hU : ∀ j : ℕ → ℕ, ∃ W : Ultrafilter (ℕ → ℕ), (W : Filter (ℕ → ℕ)) ≤ cofinite ∧
      ((Set.range (e j)).Infinite → Set.range (e j) ∈ W) := by
    intro j
    by_cases h : (Set.range (e j)).Infinite
    · have := Filter.cofinite_inf_principal_neBot_iff.2 h
      refine ⟨Ultrafilter.of (cofinite ⊓ 𝓟 (Set.range (e j))),
        (Ultrafilter.of_le _).trans inf_le_left, fun _ => ?_⟩
      exact Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))
    · exact ⟨Ultrafilter.of cofinite, Ultrafilter.of_le _, fun h' => absurd h' h⟩
  choose V hVc hVm using hU
  have hb : ∀ x : lp (fun _ : ℕ → ℕ => 𝕜) ⊤, ‖(Lmap V : _ →ₗ[𝕜] _) x‖ ≤ 1 * ‖x‖ := by
    intro x
    rw [one_mul]
    exact lp.norm_le_of_forall_le (norm_nonneg _) fun j => (tendsto_phi (V j) x).2
  refine ⟨ℕ → ℕ, hunc, (Lmap V).mkContinuous 1 hb, ?_, ?_⟩
  · intro x hx
    ext j
    have h0 : phi (V j) x = 0 := ulim_eq (hx.mono_left (hVc j))
    change phi (V j) x = _
    rw [lp.coeFn_zero]
    exact h0
  · rintro ⟨M, hM, hMx⟩
    have hMi : M.Infinite := fun hf => hM hf.countable
    let s : ℕ → (ℕ → ℕ) := fun n => (Set.Infinite.natEmbedding M hMi n : ℕ → ℕ)
    have hs_inj : Function.Injective s := fun a b h =>
      (Set.Infinite.natEmbedding M hMi).injective (Subtype.ext h)
    have hr : Set.range (e (e.symm s)) = Set.range s := by rw [Equiv.apply_symm_apply]
    have hinf : (Set.range (e (e.symm s))).Infinite := by
      rw [hr]
      exact Set.infinite_range_of_injective hs_inj
    have hsub : Set.range (e (e.symm s)) ⊆ M := by
      rw [hr]
      rintro _ ⟨n, rfl⟩
      exact (Set.Infinite.natEmbedding M hMi n).2
    have hMV : M ∈ (V (e.symm s) : Filter (ℕ → ℕ)) :=
      Filter.mem_of_superset (hVm _ hinf) hsub
    let x : lp (fun _ : ℕ → ℕ => 𝕜) ⊤ := ⟨M.indicator 1, memℓp_infty ⟨1, by
      rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ M <;> simp [hi]⟩⟩
    have hx0 : ∀ i ∉ M, x i = 0 := fun i hi => by
      show M.indicator 1 i = 0
      simp [hi]
    have h0 := hMx x hx0
    have h1 : phi (V (e.symm s)) x = 1 := by
      apply ulim_eq
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hMV] with i hi
      show (1 : 𝕜) = M.indicator 1 i
      simp [hi]
    have h2 := congrArg (fun y : lp (fun _ : ℕ → ℕ => 𝕜) ⊤ => (y : (ℕ → ℕ) → 𝕜) (e.symm s)) h0
    change phi (V (e.symm s)) x = _ at h2
    rw [lp.coeFn_zero, h1] at h2
    exact one_ne_zero h2
