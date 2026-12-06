import OMAStatements.S_mo_390035

/-!
Proof of `OMA.S_mo_390035.main`: Haarness of the pushforward product measure on a matched
topological group factorization `e : H × K ≃ₜ G` (`e (h, k) = i h * j k`) holds if and only
if every `K`-conjugation action `φ k` preserves `ν`.
-/

open Topology MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_390035.main := by
  intro H K G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ν η _ _ _ _ i j e φ he hφ_meas hφ_conj
  let μ : Measure G := Measure.map e (ν.prod η)
  let L : H → K → H × K → H × K := fun h₀ k₀ p => (h₀ * φ k₀ p.1, k₀ * p.2)
  have hL_meas : ∀ h₀ k₀, Measurable (L h₀ k₀) := fun h₀ k₀ =>
    (((continuous_const_mul h₀).measurable.comp (hφ_meas k₀)).comp measurable_fst).prodMk
      ((continuous_const_mul k₀).measurable.comp measurable_snd)
  have hconj : ∀ h₀ k₀, (fun g => e (h₀, k₀) * g) ∘ e = e ∘ L h₀ k₀ := by
    intro h₀ k₀
    funext p
    simp only [Function.comp_apply, L, he]
    calc
      i h₀ * j k₀ * (i p.1 * j p.2)
          = i h₀ * (j k₀ * i p.1) * j p.2 := by simp only [mul_assoc]
      _ = i h₀ * (i (φ k₀ p.1) * j k₀) * j p.2 := by rw [hφ_conj k₀ p.1]
      _ = (i h₀ * i (φ k₀ p.1)) * (j k₀ * j p.2) := by simp only [mul_assoc]
      _ = i (h₀ * φ k₀ p.1) * j (k₀ * p.2) := by rw [i.map_mul, j.map_mul]
  have hmap_L : ∀ h₀ k₀,
      Measure.map (L h₀ k₀) (ν.prod η) =
        (Measure.map (fun h => h₀ * h) (Measure.map (φ k₀) ν)).prod η := by
    intro h₀ k₀
    have hL_prod : L h₀ k₀ = Prod.map ((fun x => h₀ * x) ∘ φ k₀) (fun k => k₀ * k) := rfl
    rw [hL_prod, ← Measure.map_prod_map ν η
      ((continuous_const_mul h₀).measurable.comp (hφ_meas k₀))
      (continuous_const_mul k₀).measurable]
    rw [map_mul_left_eq_self η k₀]
    congr 1
    exact (Measure.map_map (continuous_const_mul h₀).measurable (hφ_meas k₀)).symm
  have hmap_mul_left : ∀ h₀ k₀,
      Measure.map (fun g => e (h₀, k₀) * g) μ =
        Measure.map e ((Measure.map (fun h => h₀ * h) (Measure.map (φ k₀) ν)).prod η) := by
    intro h₀ k₀
    dsimp [μ]
    rw [Measure.map_map (continuous_const_mul _).measurable e.continuous.measurable]
    rw [hconj h₀ k₀, ← Measure.map_map e.continuous.measurable (hL_meas h₀ k₀), hmap_L h₀ k₀]
  constructor
  · intro hμ k
    refine ⟨hφ_meas k, ?_⟩
    have hinv := hμ.toIsMulLeftInvariant.map_mul_left_eq_self (e (1, k))
    rw [hmap_mul_left 1 k] at hinv
    have h1 : (fun h : H => (1 : H) * h) = id := by
      funext h
      exact one_mul h
    rw [h1, Measure.map_id] at hinv
    have hsymm := congrArg (Measure.map e.symm) hinv
    rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
      Measure.map_map e.symm.continuous.measurable e.continuous.measurable] at hsymm
    simp only [Homeomorph.symm_comp_self, Measure.map_id] at hsymm
    obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : K)
    obtain ⟨W, hWK₀, hW_open, h1W⟩ := mem_nhds_iff.mp hK₀_nhds
    have hηW_ne0 : η W ≠ 0 := (hW_open.measure_pos η ⟨1, h1W⟩).ne'
    have hηW_lt : η W < ⊤ := lt_of_le_of_lt (measure_mono hWK₀) hK₀_comp.measure_lt_top
    ext s hs
    have heval := congrArg (fun m : Measure (H × K) => m (s ×ˢ W)) hsymm
    have hprod_l := Measure.prod_prod (μ := Measure.map (φ k) ν) (ν := η) s W
    have hprod_r := Measure.prod_prod (μ := ν) (ν := η) s W
    rw [hprod_l, hprod_r] at heval
    exact (ENNReal.mul_left_inj hηW_ne0 hηW_lt.ne).mp heval
  · intro hφ
    have hfin : MeasureTheory.IsFiniteMeasureOnCompacts μ := by
      refine ⟨fun C hC => ?_⟩
      let K₁ : Set H := Prod.fst '' (e.symm '' C)
      let K₂ : Set K := Prod.snd '' (e.symm '' C)
      have hK₁ : IsCompact K₁ := (hC.image e.symm.continuous).image continuous_fst
      have hK₂ : IsCompact K₂ := (hC.image e.symm.continuous).image continuous_snd
      let A : Set H := toMeasurable ν K₁
      let B : Set K := toMeasurable η K₂
      have hsub : C ⊆ e.symm ⁻¹' (A ×ˢ B) := by
        intro g hg
        have hp : e.symm g ∈ e.symm '' C := ⟨g, hg, rfl⟩
        exact ⟨subset_toMeasurable ν K₁ ⟨e.symm g, hp, rfl⟩,
          subset_toMeasurable η K₂ ⟨e.symm g, hp, rfl⟩⟩
      have hmeas_AB : MeasurableSet (A ×ˢ B) :=
        (measurableSet_toMeasurable ν K₁).prod (measurableSet_toMeasurable η K₂)
      have hmeas_pre : MeasurableSet (e.symm ⁻¹' (A ×ˢ B)) :=
        e.symm.continuous.measurable hmeas_AB
      calc
        μ C ≤ μ (e.symm ⁻¹' (A ×ˢ B)) := measure_mono hsub
        _ = (ν.prod η) (e ⁻¹' (e.symm ⁻¹' (A ×ˢ B))) :=
          Measure.map_apply e.continuous.measurable hmeas_pre
        _ = (ν.prod η) (A ×ˢ B) := by
          congr 1
          ext p
          simp
        _ = ν A * η B := Measure.prod_prod A B
        _ = ν K₁ * η K₂ := by rw [measure_toMeasurable K₁, measure_toMeasurable K₂]
        _ < ⊤ := ENNReal.mul_lt_top hK₁.measure_lt_top hK₂.measure_lt_top
    have hop : MeasureTheory.Measure.IsOpenPosMeasure μ := by
      refine ⟨fun U hU hUne => ?_⟩
      obtain ⟨g₀, hg₀⟩ := hUne
      have hpre_open : IsOpen (e ⁻¹' U) := hU.preimage e.continuous
      obtain ⟨V, W, hV_open, hW_open, hV₀, hW₀, hVW⟩ :=
        isOpen_prod_iff.mp hpre_open (e.symm g₀).1 (e.symm g₀).2 (by simpa using hg₀)
      have hνV : ν V ≠ 0 := (hV_open.measure_pos ν ⟨_, hV₀⟩).ne'
      have hηW : η W ≠ 0 := (hW_open.measure_pos η ⟨_, hW₀⟩).ne'
      have hμ_eq : μ U = (ν.prod η) (e ⁻¹' U) :=
        Measure.map_apply e.continuous.measurable hU.measurableSet
      have hle : ν V * η W ≤ μ U := by
        rw [hμ_eq, ← Measure.prod_prod V W]
        exact measure_mono hVW
      intro h0
      rw [h0] at hle
      exact mul_ne_zero hνV hηW (le_antisymm hle zero_le)
    have hmul : MeasureTheory.Measure.IsMulLeftInvariant μ := by
      refine ⟨fun g => ?_⟩
      have hrep : g = e (e.symm g) := (e.apply_symm_apply g).symm
      rw [hrep, hmap_mul_left (e.symm g).1 (e.symm g).2]
      rw [(hφ (e.symm g).2).map_eq, map_mul_left_eq_self ν (e.symm g).1]
    exact @MeasureTheory.Measure.IsHaarMeasure.mk _ _ _ _ _ hfin hmul hop
