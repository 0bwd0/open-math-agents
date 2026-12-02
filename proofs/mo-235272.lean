import OMAStatements.S_mo_235272
import Mathlib

open Set Filter OMA.S_mo_235272
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_235272.main := by
  have hadd (f : Path) (hf : InJ f) (h : Path) (hh : Continuous h) : InJ (f+h) := by
    constructor
    · intro t
      exact (hf.1 t).add hh.continuousWithinAt
    · intro t ht
      obtain ⟨l, hl⟩ := hf.2 t ht
      exact ⟨l+h t, hl.add (hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)⟩
  have hnecessary (f g : Path) (hf : InJ f) (hg : InJ g)
      (hpres : AdditionPreservesAt f g) (t : NNReal) (hfg : ContinuousAt (f+g) t) :
      ContinuousAt f t := by
    by_contra hnf
    let b (n : ℕ) (x : NNReal) := max (0 : ℝ) (1 - ((n:ℝ)+1)*dist x t)
    have hb (n : ℕ) : Continuous (b n) :=
      continuous_const.max (continuous_const.sub
        (continuous_const.mul (continuous_id.dist continuous_const)))
    have hbt (n : ℕ) : b n t = 1 := by simp [b]
    let u (n : ℕ) := f + b n
    let v (_ : ℕ) := g
    have hu : Converges u f := by
      intro x hx
      have hxt : x ≠ t := fun e => hnf (e ▸ hx)
      have hd := dist_pos.mpr hxt
      have hn : ∀ᶠ n : ℕ in atTop, 1 / dist x t ≤ (n : ℝ) :=
        tendsto_natCast_atTop_atTop.eventually_ge_atTop _
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hn] with n hn
      change f x = f x + b n x
      have he : 1 ≤ ((n : ℝ)+1)*dist x t :=
        (div_le_iff₀ hd).mp (by linarith)
      simp [b, max_eq_left (sub_nonpos.mpr he)]
    have hv : Converges v g := fun _ _ => tendsto_const_nhds
    have ht := (hpres u v (fun n => hadd f hf (b n) (hb n)) (fun _ => hg) hu hv) t hfg
    change Tendsto (fun n => (f t + b n t) + g t) atTop (𝓝 (f t+g t)) at ht
    simp_rw [hbt] at ht
    have he := tendsto_nhds_unique ht (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => f t+1+g t) atTop (𝓝 (f t+1+g t)))
    linarith
  have hct (f g : Path) (hf : InJ f) (hg : InJ g) (hpres : AdditionPreservesAt f g) :
      ∀ t, ContinuousAt (f+g) t → ContinuousAt f t ∧ ContinuousAt g t := by
    intro t ht
    refine ⟨hnecessary f g hf hg hpres t ht, ?_⟩
    have hcomm : AdditionPreservesAt g f := by
      intro u v hu hv huf hvf
      simpa only [add_comm] using hpres v u hv hu hvf huf
    exact hnecessary g f hg hf hcomm t (by simpa only [add_comm] using ht)
  refine ⟨?_, ?_⟩
  · intro hall
    let s (x : NNReal) : ℝ := if 1 ≤ x then 1 else 0
    have hleft (t : NNReal) (ht : t ≤ 1) : Tendsto s (𝓝[<] t) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hx' : x < 1 := lt_of_lt_of_le hx ht
      simp [s, not_le.mpr hx']
    have hs : InJ s := by
      constructor
      · intro t
        show Tendsto s (𝓝[≥] t) (𝓝 (s t))
        refine tendsto_const_nhds.congr' ?_
        by_cases ht : 1 ≤ t
        · filter_upwards [self_mem_nhdsWithin] with x hx
          simp [s, ht, ht.trans hx]
        · have he : ∀ᶠ x in 𝓝[≥] t, x < 1 :=
            nhdsWithin_le_nhds (gt_mem_nhds (lt_of_not_ge ht))
          filter_upwards [he] with x hx
          simp [s, ht, not_le.mpr hx]
      · intro t _
        by_cases ht : t ≤ 1
        · exact ⟨0, hleft t ht⟩
        · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
          have he : ∀ᶠ x in 𝓝[<] t, 1 < x :=
            nhdsWithin_le_nhds (lt_mem_nhds (lt_of_not_ge ht))
          filter_upwards [he] with x hx
          simp [s, hx.le]
    have hsneg : InJ (-s) := by
      refine ⟨fun t => (hs.1 t).neg, ?_⟩
      intro t ht
      obtain ⟨l,hl⟩ := hs.2 t ht
      exact ⟨-l, hl.neg⟩
    have h0 : ContinuousAt (s + -s) 1 := by
      rw [add_neg_cancel]
      exact continuous_const.continuousAt
    have h1 := (hct s (-s) hs hsneg (hall s (-s) hs hsneg) 1 h0).1
    haveI : NeBot (𝓝[<] (1 : NNReal)) :=
      nhdsWithin_Iio_neBot' ⟨0, by exact (zero_lt_one : (0:NNReal)<1)⟩ le_rfl
    have he := tendsto_nhds_unique (h1.tendsto.mono_left nhdsWithin_le_nhds) (hleft 1 le_rfl)
    norm_num [s] at he
  · intro f g hf hg
    refine ⟨hct f g hf hg, ?_⟩
    intro hc u v _ _ hu hv t hfg
    exact (hu t (hc t hfg).1).add (hv t (hc t hfg).2)
