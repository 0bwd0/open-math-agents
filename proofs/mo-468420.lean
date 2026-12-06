import OMAStatements.S_mo_468420

open OMA.S_mo_468420

theorem OMA.solution : type_of% @OMA.S_mo_468420.main := by
  classical
  intro n ω δ hδ
  let C : ℝ := 2 * Real.pi
  have hC : 0 < C := by dsimp [C]; positivity
  let K : ℕ := ⌈C / δ⌉₊
  have hK : C / δ ≤ (K : ℝ) := Nat.le_ceil _
  have hKr : 0 < (K : ℝ) := lt_of_lt_of_le (div_pos hC hδ) hK
  have hstep : C / (K : ℝ) ≤ δ := by
    apply (div_le_iff₀ hKr).2
    simpa only [mul_comm δ (K : ℝ)] using (div_le_iff₀ hδ).1 hK
  let x (a : Fin (K ^ n + 1)) (i : Fin n) : ℝ := (a.val : ℝ) * ω i / C
  let y (a : Fin (K ^ n + 1)) (i : Fin n) : ℝ := Int.fract (x a i) * (K : ℝ)
  have hy₀ (a) (i) : 0 ≤ y a i :=
    mul_nonneg (Int.fract_nonneg _) hKr.le
  have hy₁ (a) (i) : y a i < (K : ℝ) := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right (Int.fract_lt_one (x a i)) hKr
  have hf₀ (a) (i) : 0 ≤ ⌊y a i⌋ := Int.floor_nonneg.mpr (hy₀ a i)
  have hf_cast (a) (i) : (↑(⌊y a i⌋ : ℤ).toNat : ℤ) = ⌊y a i⌋ :=
    Int.toNat_of_nonneg (hf₀ a i)
  let box (a : Fin (K ^ n + 1)) (i : Fin n) : Fin K :=
    ⟨(⌊y a i⌋ : ℤ).toNat, by
      have hh : ⌊y a i⌋ < (K : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hy₁ a i)
      rw [← hf_cast a i] at hh
      exact_mod_cast hh⟩
  have hn : ¬ Function.Injective box := by
    intro hi
    have hc : K ^ n + 1 ≤ K ^ n := by
      simpa only [Fintype.card_fin, Fintype.card_fun] using Fintype.card_le_of_injective box hi
    omega
  simp only [Function.Injective, not_forall, _root_.not_imp] at hn
  obtain ⟨a, b, habox, hne⟩ := hn
  have hp : ∃ a b : Fin (K ^ n + 1), a < b ∧ box a = box b := by
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact ⟨a, b, hab, habox⟩
    · exact ⟨b, a, hba, habox.symm⟩
  obtain ⟨a, b, hab, habox⟩ := hp
  have htpos : 0 < b.val - a.val := Nat.sub_pos_of_lt hab
  have htbound : b.val - a.val ≤ K ^ n := by
    have hb := b.isLt
    omega
  refine ⟨b.val - a.val, htpos, htbound, ?_⟩
  intro i
  have heq : ⌊y a i⌋ = ⌊y b i⌋ := by
    have hv := congrArg (fun f : Fin n → Fin K => (f i).val) habox
    change (⌊y a i⌋ : ℤ).toNat = (⌊y b i⌋ : ℤ).toNat at hv
    exact (hf_cast a i).symm.trans ((congrArg Int.ofNat hv).trans (hf_cast b i))
  have ha₀ := Int.floor_le (y a i)
  have hb₀ := Int.floor_le (y b i)
  have ha₁ := Int.lt_floor_add_one (y a i)
  have hb₁ := Int.lt_floor_add_one (y b i)
  rw [heq] at ha₀ ha₁
  have hd : |Int.fract (x b i) - Int.fract (x a i)| < 1 / (K : ℝ) := by
    rw [abs_lt]
    constructor
    · rw [← neg_div, div_lt_iff₀ hKr, sub_mul]
      change -1 < y b i - y a i
      linarith only [hb₀, ha₁]
    · rw [lt_div_iff₀ hKr, sub_mul]
      change y b i - y a i < 1
      linarith only [ha₀, hb₁]
  have htcast : ((b.val - a.val : ℕ) : ℝ) = (b.val : ℝ) - (a.val : ℝ) :=
    Nat.cast_sub (Nat.le_of_lt hab)
  have hx (c : Fin (K ^ n + 1)) : C * x c i = (c.val : ℝ) * ω i := by
    dsimp [x]
    field_simp
  refine ⟨⌊x b i⌋ - ⌊x a i⌋, ?_⟩
  change |((b.val - a.val : ℕ) : ℝ) * ω i - C * (↑(⌊x b i⌋ - ⌊x a i⌋ : ℤ) : ℝ)| < δ
  have hdiff : ((b.val - a.val : ℕ) : ℝ) * ω i - C * (↑(⌊x b i⌋ - ⌊x a i⌋ : ℤ) : ℝ) =
      C * (Int.fract (x b i) - Int.fract (x a i)) := by
    rw [htcast]
    simp only [Int.cast_sub, Int.fract, mul_sub]
    rw [hx a, hx b]
    ring
  rw [hdiff, abs_mul, abs_of_pos hC]
  calc
    C * |Int.fract (x b i) - Int.fract (x a i)| < C * (1 / (K : ℝ)) :=
      mul_lt_mul_of_pos_left hd hC
    _ = C / (K : ℝ) := by ring
    _ ≤ δ := hstep
