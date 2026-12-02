import OMAStatements.S_mo_235276
import Mathlib

namespace OMA.P249

open MeasureTheory

variable {d : ℕ}

def Dif (v : Fin d → ℝ) (g : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ := fun x => g (x + v) - g x

def DL : List (Fin d → ℝ) → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)
  | [] => fun g => g
  | v :: L => fun g => DL L (Dif v g)

lemma Dif_add (v : Fin d → ℝ) (g h : (Fin d → ℝ) → ℝ) : Dif v (g + h) = Dif v g + Dif v h := by
  funext x; simp only [Dif, Pi.add_apply]; ring

lemma Dif_smul (v : Fin d → ℝ) (c : ℝ) (g : (Fin d → ℝ) → ℝ) : Dif v (c • g) = c • Dif v g := by
  funext x; simp only [Dif, Pi.smul_apply, smul_eq_mul]; ring

lemma Dif_zero (v : Fin d → ℝ) : Dif v (0 : (Fin d → ℝ) → ℝ) = 0 := by
  funext x; simp [Dif]

lemma Dif_comm (u v : Fin d → ℝ) (g : (Fin d → ℝ) → ℝ) : Dif u (Dif v g) = Dif v (Dif u g) := by
  funext x; simp only [Dif, add_right_comm x u v]; ring

lemma DL_add (L : List (Fin d → ℝ)) : ∀ g h : (Fin d → ℝ) → ℝ, DL L (g + h) = DL L g + DL L h := by
  induction L with
  | nil => intro g h; rfl
  | cons v L ih => intro g h; simp only [DL, Dif_add, ih]

lemma DL_smul (L : List (Fin d → ℝ)) (c : ℝ) : ∀ g : (Fin d → ℝ) → ℝ, DL L (c • g) = c • DL L g := by
  induction L with
  | nil => intro g; rfl
  | cons v L ih => intro g; simp only [DL, Dif_smul, ih]

lemma DL_zero (L : List (Fin d → ℝ)) : DL L (0 : (Fin d → ℝ) → ℝ) = 0 := by
  induction L with
  | nil => rfl
  | cons v L ih => simp only [DL, Dif_zero, ih]

lemma DL_Dif (L : List (Fin d → ℝ)) (v : Fin d → ℝ) :
    ∀ g : (Fin d → ℝ) → ℝ, DL L (Dif v g) = Dif v (DL L g) := by
  induction L with
  | nil => intro g; rfl
  | cons w L ih => intro g; simp only [DL]; rw [Dif_comm, ih]

lemma DL_comm (L1 L2 : List (Fin d → ℝ)) :
    ∀ g : (Fin d → ℝ) → ℝ, DL L1 (DL L2 g) = DL L2 (DL L1 g) := by
  induction L2 with
  | nil => intro g; rfl
  | cons v L2 ih => intro g; simp only [DL]; rw [ih, DL_Dif]

lemma DL_append (L1 L2 : List (Fin d → ℝ)) :
    ∀ g : (Fin d → ℝ) → ℝ, DL (L1 ++ L2) g = DL L2 (DL L1 g) := by
  induction L1 with
  | nil => intro g; rfl
  | cons v L1 ih => intro g; simp only [List.cons_append, DL]; rw [ih]

lemma hcs_Dif (v : Fin d → ℝ) (g : (Fin d → ℝ) → ℝ) (hg : HasCompactSupport g) :
    HasCompactSupport (Dif v g) := by
  have h1 : HasCompactSupport (fun x => g (x + v)) :=
    hg.comp_homeomorph (Homeomorph.addRight v)
  exact h1.sub hg

lemma hcs_DL (L : List (Fin d → ℝ)) : ∀ g : (Fin d → ℝ) → ℝ, HasCompactSupport g →
    HasCompactSupport (DL L g) := by
  induction L with
  | nil => intro g hg; exact hg
  | cons v L ih => intro g hg; exact ih _ (hcs_Dif v g hg)

lemma periodic_cs (v : Fin d → ℝ) (hv : v ≠ 0) (g : (Fin d → ℝ) → ℝ) (hg : HasCompactSupport g)
    (h : Dif v g = 0) : g = 0 := by
  have hper : ∀ x, ∀ k : ℕ, g (x + (k : ℝ) • v) = g x := by
    intro x k
    induction k with
    | zero => simp
    | succ k ih =>
      have := congrFun h (x + (k : ℝ) • v)
      simp only [Dif, Pi.zero_apply, sub_eq_zero] at this
      rw [← ih, ← this]
      congr 1
      push_cast; rw [add_smul, one_smul, add_assoc]
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).mp
    hg.isCompact.isBounded
  funext x
  by_contra hx
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  obtain ⟨k, hk⟩ := exists_nat_gt ((R + ‖x‖) / ‖v‖)
  have hgx : g (x + (k : ℝ) • v) ≠ 0 := by rw [hper]; exact hx
  have hmem : x + (k : ℝ) • v ∈ tsupport g := subset_tsupport _ hgx
  have hb := hR hmem
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  have h1 : ‖(k : ℝ) • v‖ ≤ ‖x + (k : ℝ) • v‖ + ‖x‖ := by
    have := norm_sub_le (x + (k : ℝ) • v) x
    simpa using this
  rw [norm_smul, Real.norm_natCast] at h1
  rw [div_lt_iff₀ hvpos] at hk
  linarith

lemma DL_cs (L : List (Fin d → ℝ)) (hL : ∀ v ∈ L, v ≠ 0) : ∀ g : (Fin d → ℝ) → ℝ,
    HasCompactSupport g → DL L g = 0 → g = 0 := by
  induction L with
  | nil => intro g _ h; exact h
  | cons v L ih =>
    intro g hg h
    have h1 : Dif v g = 0 :=
      ih (fun w hw => hL w (List.mem_cons_of_mem _ hw)) _ (hcs_Dif v g hg) h
    exact periodic_cs v (hL v List.mem_cons_self) g hg h1

lemma span_DL (hd : 0 < d) (g : (Fin d → ℝ) → ℝ)
    (hg : g ∈ Submodule.span ℝ {f | OMA.S_mo_235276.PeriodicMeanZero f}) :
    ∃ L : List (Fin d → ℝ), (∀ v ∈ L, v ≠ 0) ∧ DL L g = 0 := by
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨b, hper, -, -⟩ := hf
    refine ⟨[b ⟨0, hd⟩], ?_, ?_⟩
    · intro v hv
      rw [List.mem_singleton] at hv
      rw [hv]; exact b.ne_zero _
    · funext x
      simp [DL, Dif, hper ⟨0, hd⟩ x]
  | zero => exact ⟨[], by simp, rfl⟩
  | add f h _ _ ihf ihh =>
    obtain ⟨L1, hL1, h1⟩ := ihf
    obtain ⟨L2, hL2, h2⟩ := ihh
    refine ⟨L1 ++ L2, ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact hL1 v hv
      · exact hL2 v hv
    · rw [DL_add, DL_append, DL_append, h1, DL_zero, DL_comm, h2, DL_zero, add_zero]
  | smul c f _ ihf =>
    obtain ⟨L, hL, h1⟩ := ihf
    exact ⟨L, hL, by rw [DL_smul, h1, smul_zero]⟩

noncomputable def Csub (d : ℕ) : Submodule ℝ ((Fin d → ℝ) → ℝ) where
  carrier := {f | HasCompactSupport f ∧ Integrable f volume}
  add_mem' := fun ha hb => ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨HasCompactSupport.zero, integrable_zero _ _ _⟩
  smul_mem' := fun c f hf => ⟨HasCompactSupport.smul_left (f := fun _ => c) hf.1, hf.2.smul c⟩

noncomputable def Fint (d : ℕ) : Csub d →ₗ[ℝ] ℝ where
  toFun f := ∫ x, (f : (Fin d → ℝ) → ℝ) x
  map_add' f g := by
    simp only [Submodule.coe_add, Pi.add_apply]
    exact integral_add f.2.2 g.2.2
  map_smul' c f := by
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    exact integral_const_mul c _

end OMA.P249

open OMA.P249 in
theorem OMA.solution : type_of% @OMA.S_mo_235276.main := by
  intro d hd
  let P := Submodule.span ℝ {f : (Fin d → ℝ) → ℝ | OMA.S_mo_235276.PeriodicMeanZero f}
  let F : ((Fin d → ℝ) → ℝ) →ₗ.[ℝ] ℝ := ⟨Csub d, Fint d⟩
  let G : ((Fin d → ℝ) → ℝ) →ₗ.[ℝ] ℝ := ⟨P, 0⟩
  have H : ∀ (x : F.domain) (y : G.domain), (x : (Fin d → ℝ) → ℝ) = y → F x = G y := by
    intro x y hxy
    obtain ⟨L, hL, hDL⟩ := span_DL hd (y : (Fin d → ℝ) → ℝ) y.2
    have hx0 : (x : (Fin d → ℝ) → ℝ) = 0 := by
      apply DL_cs L hL _ x.2.1
      rw [hxy]; exact hDL
    have hx : x = 0 := Subtype.ext hx0
    rw [hx, LinearPMap.map_zero]
    rfl
  refine ⟨(F.sup G H).domain, (F.sup G H).toFun, ?_, ?_⟩
  · intro f hfc hfi
    have hmem : f ∈ (F.sup G H).domain := by
      rw [LinearPMap.domain_sup]
      exact Submodule.mem_sup_left (show f ∈ Csub d from ⟨hfc, hfi⟩)
    refine ⟨hmem, ?_⟩
    rw [LinearPMap.toFun_eq_coe]
    refine (LinearPMap.sup_apply H ⟨f, ⟨hfc, hfi⟩⟩ 0 ⟨f, hmem⟩ (by simp)).trans ?_
    rw [LinearPMap.map_zero, add_zero]
    rfl
  · intro f hf
    have hfP : f ∈ P := Submodule.subset_span hf
    have hmem : f ∈ (F.sup G H).domain := by
      rw [LinearPMap.domain_sup]
      exact Submodule.mem_sup_right hfP
    refine ⟨hmem, ?_⟩
    rw [LinearPMap.toFun_eq_coe]
    refine (LinearPMap.sup_apply H 0 ⟨f, hfP⟩ ⟨f, hmem⟩ (by simp)).trans ?_
    rw [LinearPMap.map_zero, zero_add]
    rfl
