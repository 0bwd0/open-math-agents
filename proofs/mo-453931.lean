import OMAStatements.S_mo_453931
import Mathlib

namespace OMA.S_mo_453931

open Polynomial

private lemma antitone_roots_unique {n : ℕ} {r1 r2 : Fin n → ℝ}
    (h1 : Antitone r1) (h2 : Antitone r2)
    (heq : (∏ i : Fin n, (X - C (r1 i : ℂ))) = ∏ i : Fin n, (X - C (r2 i : ℂ))) :
    r1 = r2 := by
  have hroots : ∀ r : Fin n → ℝ,
      (∏ i : Fin n, (X - C (r i : ℂ))).roots = Finset.univ.val.map (fun i => (r i : ℂ)) := by
    intro r
    have hne : (∏ i : Fin n, (X - C (r i : ℂ))) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
    rw [Polynomial.roots_prod _ _ hne]
    simp [Polynomial.roots_X_sub_C]
  have hmC : Finset.univ.val.map (fun i => (r1 i : ℂ)) =
      Finset.univ.val.map (fun i => (r2 i : ℂ)) := by
    rw [← hroots r1, ← hroots r2, heq]
  have hm : Finset.univ.val.map r1 = Finset.univ.val.map r2 := by
    have h1' : (Finset.univ.val.map r1).map Complex.ofReal =
        (Finset.univ.val.map r2).map Complex.ofReal := by
      simpa [Multiset.map_map] using hmC
    exact Multiset.map_injective Complex.ofReal_injective h1'
  have hcount : ∀ x : ℝ, (Finset.univ.filter (fun j : Fin n => x ≤ r1 j)).card =
      (Finset.univ.filter (fun j : Fin n => x ≤ r2 j)).card := by
    intro x
    have hc : ∀ r : Fin n → ℝ, (Finset.univ.filter (fun j : Fin n => x ≤ r j)).card =
        Multiset.countP (fun y : ℝ => x ≤ y) (Finset.univ.val.map r) := by
      intro r
      rw [Multiset.countP_map]
      rfl
    rw [hc r1, hc r2, hm]
  funext i
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc1 : (Finset.univ.filter (fun j : Fin n => r2 i ≤ r1 j)).card ≤ i.val := by
      have hsub : Finset.univ.filter (fun j : Fin n => r2 i ≤ r1 j) ⊆
          Finset.univ.filter (fun j : Fin n => j < i) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hge
        have hij : i ≤ j := not_lt.mp hge
        have : r1 j ≤ r1 i := h1 hij
        linarith
      calc (Finset.univ.filter (fun j : Fin n => r2 i ≤ r1 j)).card
          ≤ (Finset.univ.filter (fun j : Fin n => j < i)).card := Finset.card_le_card hsub
        _ = i.val := by
            have hbi : Finset.univ.filter (fun j : Fin n => j < i) = Finset.Iio i := by
              ext j; simp
            rw [hbi, Fin.card_Iio]
    have hc2 : i.val + 1 ≤ (Finset.univ.filter (fun j : Fin n => r2 i ≤ r2 j)).card := by
      have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j : Fin n => r2 i ≤ r2 j) := by
        intro j hj
        simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact h2 hj
      calc i.val + 1 = (Finset.Iic i).card := by rw [Fin.card_Iic]
        _ ≤ (Finset.univ.filter (fun j : Fin n => r2 i ≤ r2 j)).card := Finset.card_le_card hsub
    have := hcount (r2 i)
    omega
  · have hc2 : (Finset.univ.filter (fun j : Fin n => r1 i ≤ r2 j)).card ≤ i.val := by
      have hsub : Finset.univ.filter (fun j : Fin n => r1 i ≤ r2 j) ⊆
          Finset.univ.filter (fun j : Fin n => j < i) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hge
        have hij : i ≤ j := not_lt.mp hge
        have : r2 j ≤ r2 i := h2 hij
        linarith
      calc (Finset.univ.filter (fun j : Fin n => r1 i ≤ r2 j)).card
          ≤ (Finset.univ.filter (fun j : Fin n => j < i)).card := Finset.card_le_card hsub
        _ = i.val := by
            have hbi : Finset.univ.filter (fun j : Fin n => j < i) = Finset.Iio i := by
              ext j; simp
            rw [hbi, Fin.card_Iio]
    have hc1 : i.val + 1 ≤ (Finset.univ.filter (fun j : Fin n => r1 i ≤ r1 j)).card := by
      have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j : Fin n => r1 i ≤ r1 j) := by
        intro j hj
        simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact h1 hj
      calc i.val + 1 = (Finset.Iic i).card := by rw [Fin.card_Iic]
        _ ≤ (Finset.univ.filter (fun j : Fin n => r1 i ≤ r1 j)).card := Finset.card_le_card hsub
    have := hcount (r1 i)
    omega

private lemma root_bound_I {n : ℕ} (r : Fin n → ℝ) (j : Fin n) :
    |r j| ≤ ‖(∏ i : Fin n, (X - C (r i : ℂ))).eval Complex.I‖ := by
  rw [Polynomial.eval_prod, norm_prod]
  have hge1 : ∀ i : Fin n, 1 ≤ ‖(X - C (r i : ℂ)).eval Complex.I‖ := fun i => by
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have h1 : |(Complex.I - (r i : ℂ)).im| ≤ ‖Complex.I - (r i : ℂ)‖ :=
      Complex.abs_im_le_norm _
    simpa using h1
  have hgej : |r j| ≤ ‖(X - C (r j : ℂ)).eval Complex.I‖ := by
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have h1 : |(Complex.I - (r j : ℂ)).re| ≤ ‖Complex.I - (r j : ℂ)‖ :=
      Complex.abs_re_le_norm _
    simpa using h1
  calc |r j| ≤ ‖(X - C (r j : ℂ)).eval Complex.I‖ := hgej
    _ ≤ ∏ i : Fin n, ‖(X - C (r i : ℂ)).eval Complex.I‖ := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hprod : 1 ≤ ∏ i ∈ Finset.univ.erase j, ‖(X - C (r i : ℂ)).eval Complex.I‖ :=
        Finset.one_le_prod' fun i _ => hge1 i
      exact le_mul_of_one_le_right (norm_nonneg _) hprod

private lemma part1 (T : Type) [TopologicalSpace T] (n : ℕ) (p : T → ℂ[X])
    (hcont : ∀ w : ℂ, Continuous (fun t => (p t).eval w))
    (hroots : ∀ t, ∃ r : Fin n → ℝ, p t = ∏ i, (X - C (r i : ℂ))) :
    ∃ r : T → Fin n → ℝ, Continuous r ∧
      (∀ t, Antitone (r t)) ∧ ∀ t, p t = ∏ i, (X - C (r t i : ℂ)) := by
  have hsorted : ∀ t, ∃ r : Fin n → ℝ, Antitone r ∧ p t = ∏ i, (X - C (r i : ℂ)) := by
    intro t
    obtain ⟨r0, hr0⟩ := hroots t
    let σ : Equiv.Perm (Fin n) := Tuple.sort (fun i => OrderDual.toDual (r0 i))
    refine ⟨r0 ∘ σ, ?_, ?_⟩
    · intro i j hij
      exact Tuple.monotone_sort (fun k => OrderDual.toDual (r0 k)) hij
    · rw [hr0]
      exact (Equiv.prod_comp σ (fun i => X - C (r0 i : ℂ))).symm
  choose r hr_anti hr_eq using hsorted
  refine ⟨r, ?_, hr_anti, hr_eq⟩
  rw [continuous_iff_continuousAt]
  intro t0
  set M : ℝ := ‖(p t0).eval Complex.I‖ + 1
  let K : Set (Fin n → ℝ) := Set.univ.pi fun _ => Set.Icc (-M) M
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hmemK : ∀ᶠ t in nhds t0, r t ∈ K := by
    have hcontI : Continuous (fun t => ‖(p t).eval Complex.I‖) := (hcont Complex.I).norm
    have hnhds : {t | ‖(p t).eval Complex.I‖ < M} ∈ nhds t0 :=
      (isOpen_Iio.preimage hcontI).mem_nhds (by simp [M])
    filter_upwards [hnhds] with t ht i _
    have hbd : |r t i| ≤ ‖(p t).eval Complex.I‖ := by
      have := root_bound_I (r t) i
      rwa [← hr_eq t] at this
    have hle : |r t i| ≤ M := le_of_lt (lt_of_le_of_lt hbd ht)
    exact abs_le.mp hle
  have huniq : ∀ u, ClusterPt u (Filter.map r (nhds t0)) → u = r t0 := by
    intro u hu
    have hu_anti : Antitone u := by
      intro i j hij
      have hclosed : IsClosed {v : Fin n → ℝ | v j ≤ v i} :=
        isClosed_le (continuous_apply j) (continuous_apply i)
      have hev : ∀ᶠ v in Filter.map r (nhds t0), v j ≤ v i := by
        rw [Filter.eventually_map]
        exact Filter.Eventually.of_forall fun t => hr_anti t hij
      exact hclosed.mem_of_tendsto (hu.mono_right (Filter.le_principal_iff.mpr hev))
        (by exact Filter.Eventually.of_forall fun _ h => h)
    have hu_eval : ∀ w : ℂ, (∏ i : Fin n, (X - C (u i : ℂ))).eval w = (p t0).eval w := by
      intro w
      let evW : (Fin n → ℝ) → ℂ := fun v => ∏ i : Fin n, (w - (v i : ℂ))
      have hevW_cont : Continuous evW :=
        continuous_finset_prod _ fun i _ =>
          continuous_const.sub (Complex.continuous_ofReal.comp (continuous_apply i))
      have hcl : ClusterPt (evW u) (Filter.map (evW ∘ r) (nhds t0)) := by
        rw [← Filter.map_map]
        exact hu.map hevW_cont.continuousAt Filter.tendsto_map
      have heq_fn : evW ∘ r = fun t => (p t).eval w := by
        funext t
        simp [evW, hr_eq t, Polynomial.eval_prod]
      rw [heq_fn] at hcl
      have htend : Filter.Tendsto (fun t => (p t).eval w) (nhds t0) (nhds ((p t0).eval w)) :=
        (hcont w).continuousAt
      have hcl2 : ClusterPt (evW u) (nhds ((p t0).eval w)) := hcl.mono htend
      have := eq_of_nhds_neBot hcl2
      simpa [evW, Polynomial.eval_prod] using this
    have hpoly : (∏ i : Fin n, (X - C (u i : ℂ))) = p t0 := Polynomial.funext hu_eval
    rw [hr_eq t0] at hpoly
    exact antitone_roots_unique hu_anti (hr_anti t0) hpoly
  rw [ContinuousAt]
  by_contra hnot
  rw [Filter.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨U, hUopen, hUmem, hnotmem⟩ := hnot
  have hFne : (nhds t0 ⊓ Filter.principal (r ⁻¹' Uᶜ)).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro S hS
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : S ⊆ r ⁻¹' U := by
      intro t ht
      by_contra htU
      have : t ∈ S ∩ r ⁻¹' Uᶜ := ⟨ht, htU⟩
      rw [hemp] at this
      exact this
    exact hnotmem (Filter.mem_of_superset hS hsub)
  let F : Filter (Fin n → ℝ) := Filter.map r (nhds t0 ⊓ Filter.principal (r ⁻¹' Uᶜ))
  have hF_le : F ≤ Filter.principal K := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    exact Filter.mem_inf_of_left hmemK
  obtain ⟨u, _, hu_cl⟩ := hK_compact hF_le
  have hu_cl0 : ClusterPt u (Filter.map r (nhds t0)) :=
    hu_cl.mono (Filter.map_mono inf_le_left)
  have hu_eq : u = r t0 := huniq u hu_cl0
  rw [hu_eq] at hu_cl
  have hUc : Uᶜ ∈ F := by
    rw [Filter.mem_map]
    exact Filter.mem_inf_of_right (Filter.mem_principal_self _)
  have hUn : U ∈ nhds (r t0) := hUopen.mem_nhds hUmem
  have hbot : (nhds (r t0) ⊓ F) = ⊥ :=
    Filter.empty_mem_iff_bot.mp (by
      have := Filter.inter_mem (Filter.mem_inf_of_left hUn) (Filter.mem_inf_of_right hUc)
      simpa using this)
  exact hu_cl.ne hbot

theorem solution_aux : type_of% @OMA.S_mo_453931.main := by
  intro T _ n
  refine ⟨part1 T n, ?_⟩
  intro a ha hHerm
  have hchar_eval : ∀ w : ℂ, Continuous (fun t => (a t).charpoly.eval w) := by
    intro w
    have heq : (fun t => (a t).charpoly.eval w) =
        fun t => (Matrix.scalar (Fin n) w - a t).det := by
      funext t
      rw [Matrix.eval_charpoly]
    rw [heq]
    exact (continuous_const.sub ha).matrix_det
  have hchar_roots : ∀ t, ∃ r : Fin n → ℝ, (a t).charpoly = ∏ i, (X - C (r i : ℂ)) := by
    intro t
    have hh := hHerm t
    refine ⟨hh.eigenvalues, ?_⟩
    exact hh.charpoly_eq
  exact part1 T n (fun t => (a t).charpoly) hchar_eval hchar_roots

end OMA.S_mo_453931

theorem OMA.solution : type_of% @OMA.S_mo_453931.main := OMA.S_mo_453931.solution_aux
