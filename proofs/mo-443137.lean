import OMAStatements.S_mo_443137
import Mathlib
open OMA.S_mo_443137
private lemma dle {D N n : ℕ} {θ : Fin D → ℝ} {r : ℝ} (hr : 0 ≤ r) (hn : n ∈ Finset.Icc 1 N) (h : close θ n r) : delta θ N ≤ r :=
 csInf_le ⟨0, fun _ hb => hb.1⟩ ⟨hr,n,hn,h⟩
private lemma packed {D N k : ℕ} {θ : Fin D → ℝ} (hk : 1 ≤ k) (h : k^D < (hits θ N).card) : delta θ N ≤ 1/(2*k) := by
 classical
 let S := hits θ N
 have spec (a : S) : close θ a.val (1/4) := (Finset.mem_filter.mp a.property).2
 choose z hz using spec
 let x (a : S) (i : Fin D) := (a.val : ℝ)*θ i - z a i
 have hx (a : S) (i : Fin D) : - (1/4 : ℝ) < x a i ∧ x a i < 1/4 := abs_lt.mp (hz a i)
 have kp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
 let y (a : S) (i : Fin D) := (x a i + 1/4)*(2*k)
 have hy (a : S) (i : Fin D) : 0 ≤ y a i ∧ y a i < k := by
  dsimp [y]; constructor <;> nlinarith [mul_pos (show 0 < x a i + 1/4 by linarith [(hx a i).1]) kp, mul_pos (show 0 < 1/4 - x a i by linarith [(hx a i).2]) kp]
 let bin (a : S) (i : Fin D) : Fin k := ⟨⌊y a i⌋₊, Nat.floor_lt (hy a i).1 |>.2 (hy a i).2⟩
 have hn : ¬ Function.Injective bin := by
  intro hi
  have := Fintype.card_le_of_injective bin hi
  simp [S] at this
  omega
 obtain ⟨a,b,he,hab⟩ := Function.not_injective_iff.mp hn
 have diff (a b : S) (he : bin a = bin b) (hlt : b.val < a.val) : delta θ N ≤ 1/(2*k) := by
  have ha := Finset.mem_Icc.mp (Finset.mem_filter.mp a.property).1
  apply dle (n := a.val-b.val) (by positivity) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  refine ⟨fun i => z a i - z b i, fun i => ?_⟩
  have eqf : ⌊y a i⌋₊ = ⌊y b i⌋₊ := congrArg Fin.val (congrFun he i)
  have A := Nat.floor_le (hy a i).1
  have B := Nat.floor_le (hy b i).1
  have C := Nat.lt_floor_add_one (y a i)
  have E := Nat.lt_floor_add_one (y b i)
  rw [eqf] at A C
  have t : |x a i - x b i| < 1/(2*k) := by
   rw [abs_lt]; constructor
   · rw [← neg_div, div_lt_iff₀ (by positivity : (0:ℝ)<2*k)]
     dsimp [y] at A B C E; nlinarith
   · rw [lt_div_iff₀ (by positivity : (0:ℝ)<2*k)]
     dsimp [y] at A B C E; nlinarith
  rw [Nat.cast_sub hlt.le, Int.cast_sub]; convert t using 2 <;> dsimp [x] <;> ring
 rcases lt_trichotomy a.val b.val with hl|eq|hl
 · exact diff b a he.symm hl
 · exact (hab (Subtype.ext eq)).elim
 · exact diff a b he hl
private lemma bounds (D N k : ℕ) (hk : 1 ≤ k) : sigmaD D N ≤ max ((k^D : ℕ)/2 : ℝ) (N * Real.sqrt (1/(2*k))) ∧ sigmaD D N ≤ N/2 := by
 classical
 have point (θ : Fin D → ℝ) : Real.sqrt (delta θ N) * (hits θ N).card ≤ (hits θ N).card / 2 := by
  by_cases h : (hits θ N).Nonempty
  · obtain ⟨n,hn⟩ := h
    obtain ⟨hn,hc⟩ := Finset.mem_filter.mp hn
    have hh := Real.sqrt_le_sqrt (dle (by norm_num : (0:ℝ) ≤ 1/4) hn hc)
    norm_num [Real.sqrt_div] at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (Nat.cast_nonneg (α := ℝ) (hits θ N).card)]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]
 have card (θ : Fin D → ℝ) : ((hits θ N).card : ℝ) ≤ N := by
  exact_mod_cast (by simpa [hits, Nat.card_Icc] using (Finset.card_le_card (Finset.filter_subset (fun n => close θ n (1/4)) (Finset.Icc 1 N))) : (hits θ N).card ≤ N)
 constructor <;> apply csSup_le (Set.range_nonempty _) <;> rintro _ ⟨θ,rfl⟩
 · by_cases h : (hits θ N).card ≤ k^D
   · apply le_max_of_le_left; have hh : ((hits θ N).card : ℝ) ≤ (k^D : ℕ) := by exact_mod_cast h
     linarith [point θ]
   · apply le_max_of_le_right; rw [mul_comm (N : ℝ)]
     exact mul_le_mul (Real.sqrt_le_sqrt (packed hk (by omega))) (card θ) (by positivity) (by positivity)
 · linarith [point θ, card θ]
theorem OMA.solution : type_of% @OMA.S_mo_443137.main := by
 intro N k _ hk
 refine ⟨fun D _ => (bounds D N k hk).1, fun d => ?_⟩
 apply csSup_le (Set.range_nonempty _); rintro _ ⟨j,rfl⟩
 simp only [Nat.cast_add, Nat.cast_one]
 by_cases h : j+1 ≤ d
 · apply le_max_of_le_left
   have H := (bounds (j+1) N k hk).1
   have M : (k^(j+1) : ℕ) ≤ k^d := Nat.pow_le_pow_right hk h
   have M' : ((k^(j+1) : ℕ) : ℝ)/2 ≤ ((k^d : ℕ) : ℝ)/2 := div_le_div_of_nonneg_right (by exact_mod_cast M) (by norm_num)
   apply (div_le_iff₀ (by positivity)).2
   apply (H.trans (max_le_max_right _ M')).trans
   apply le_mul_of_one_le_right _ (by linarith [Nat.cast_nonneg (α := ℝ) j])
   exact le_max_of_le_left (by positivity)
 · apply le_max_of_le_right
   have H := (bounds (j+1) N k hk).2
   rw [div_le_div_iff₀ (by positivity) (by positivity)]
   have hd : (d : ℝ)+1 ≤ (j : ℝ)+1 := by exact_mod_cast (by omega : d+1 ≤ j+1)
   nlinarith [mul_nonneg (sub_nonneg.mpr hd) (Nat.cast_nonneg (α := ℝ) N), mul_nonneg (sub_nonneg.mpr H) (show 0 ≤ 2*((d:ℝ)+1) by positivity)]
