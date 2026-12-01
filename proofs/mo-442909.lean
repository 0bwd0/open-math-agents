import OMAStatements.S_mo_442909
import Mathlib
open OMA.S_mo_442909 Filter Topology
variable {p : ℕ} [fp : Fact p.Prime]
private lemma plt {G : Type*} [LinearOrderedCommGroupWithZero G] (v : Valuation ℤ_[p] G) (h : point p v) : v p < 1 := by
 have hp : (1:ℝ) < p := by exact_mod_cast fp.out.one_lt
 have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ hp)
 have he := ht.eventually ((h.2 1 one_ne_zero).mem_nhds (x := 0) (by simp))
 obtain ⟨n, hn⟩ := he.exists
 change v ((p : ℤ_[p]) ^ n) < 1 at hn
 rw [map_pow] at hn
 by_contra! hh
 exact hn.not_ge (one_le_pow₀ hh)
private lemma valform {G : Type*} [LinearOrderedCommGroupWithZero G] (v : Valuation ℤ_[p] G) (h : point p v) {x : ℤ_[p]} (hx : x ≠ 0) : v x = v p ^ x.valuation := by
 let u := PadicInt.unitCoeff hx
 have hu : v (u : ℤ_[p]) = 1 := by
  apply le_antisymm (h.1 _)
  calc 1 = v ((u : ℤ_[p]) * (↑u⁻¹ : ℤ_[p])) := by simp
       _ = v (u : ℤ_[p]) * v (↑u⁻¹ : ℤ_[p]) := by rw [map_mul]
       _ ≤ v (u : ℤ_[p]) * 1 := mul_le_mul_of_nonneg_left (h.1 _) zero_le
       _ = _ := mul_one _
 calc v x = v ((u : ℤ_[p]) * (p : ℤ_[p]) ^ x.valuation) := congrArg v (PadicInt.unitCoeff_spec hx)
      _ = _ := by rw [map_mul, map_pow, hu, one_mul]
private lemma classify {G H : Type*} [LinearOrderedCommGroupWithZero G] [LinearOrderedCommGroupWithZero H] (v : Valuation ℤ_[p] G) (w : Valuation ℤ_[p] H) (hv : point p v) (hw : point p w) (hz : v p = 0 ↔ w p = 0) : v.IsEquiv w := by
 intro x y
 have compare (a b : ℕ) : v p ^ a ≤ v p ^ b ↔ w p ^ a ≤ w p ^ b := by
  by_cases h : v p = 0
  · rw [h, hz.mp h]; cases a <;> cases b <;> simp
  · rw [pow_le_pow_iff_right_of_lt_one₀ (pos_iff_ne_zero.mpr h) (plt v hv), pow_le_pow_iff_right_of_lt_one₀ (pos_iff_ne_zero.mpr (mt hz.mpr h)) (plt w hw)]
 by_cases hx : x = 0
 · simp [hx]
 by_cases hy : y = 0
 · simp [hy, valform v hv hx, valform w hw hx, hz]
 rw [valform v hv hx, valform v hv hy, valform w hw hx, valform w hw hy]; exact compare _ _
open Classical in
private lemma trivval {R : Type*} [Ring R] [IsDomain R] (x : R) : OMA.S_mo_442909.trivial R x = (if x = 0 then 0 else 1) := rfl
private lemma specval (x : ℤ_[p]) : special p x = (if ‖x‖ < 1 then 0 else 1) := by
 classical
 have h : PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]
 rw [special, Valuation.comap_apply, trivval]; simp only [h]
theorem OMA.solution : type_of% @OMA.S_mo_442909.main := by
 classical
 intro p fp
 have hg : point p (generic p) := ⟨fun x => (PadicInt.norm_le_one x), fun g _ => isOpen_lt continuous_nnnorm continuous_const⟩
 have hs : point p (special p) := by
  constructor
  · intro x; rw [specval]; split <;> simp
  · intro g hg'; by_cases h : 1 < g
    · convert (isOpen_univ : IsOpen (Set.univ : Set ℤ_[p])) using 1; ext x; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; rw [specval]; split <;> simp [h, pos_iff_ne_zero.mpr hg']
    · convert (isOpen_lt continuous_norm (continuous_const : Continuous (fun _ : ℤ_[p] => (1:ℝ)))) using 1; ext x; simp only [Set.mem_ofPred_eq]; rw [specval]; split <;> simp_all [pos_iff_ne_zero.mpr hg']
 have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr fp.out.ne_zero
 have hgp : generic p p ≠ 0 := nnnorm_ne_zero_iff.mpr hp
 have hsp : special p p = 0 := by simp [special, Valuation.comap_apply]
 refine ⟨hg, hs, ?_, ?_, ?_⟩
 · intro h; exact hgp (le_zero_iff.mp (by simpa [hsp] using (h (p : ℤ_[p]) 0).mpr (by simp [hsp])))
 · intro h; have hh := plt _ h; simp [trivval,hp] at hh
 · intro G _ v hv; by_cases h : v p = 0
   · exact Or.inr (classify v _ hv hs (by simp [h,hsp]))
   · exact Or.inl (classify v _ hv hg (by simp [h,hgp]))
