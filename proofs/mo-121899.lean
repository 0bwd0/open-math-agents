import OMAStatements.S_mo_121899

open scoped BigOperators

namespace OMA_mo_121899

private def pA : Fin 3 → ℝ := ![3, -2, -2]
private def pB : Fin 3 → ℝ := ![-2, 3, -2]
private def pC : Fin 3 → ℝ := ![-2, -2, 3]
private def pA' : Fin 3 → ℝ := ![2, 1, -2]
private def pB' : Fin 3 → ℝ := ![-2, 2, 1]
private def pC' : Fin 3 → ℝ := ![1, -2, 2]

private def S0 : Fin 3 → ℝ := ![100, -30, -30]
private def S1 : Fin 3 → ℝ := ![-30, 100, -30]
private def S2 : Fin 3 → ℝ := ![-30, -30, 100]
private def S3 : Fin 3 → ℝ := ![-30, -30, -30]

private noncomputable def Sset : Finset (Fin 3 → ℝ) := {S0, S1, S2, S3}

private def v1Z : Fin 8 → Fin 3 → ℤ
  | 0 => ![3, -2, -2]
  | 1 => ![2, 1, -2]
  | 2 => ![3, -2, -2]
  | 3 => ![-2, 3, -2]
  | 4 => ![-2, -2, 3]
  | 5 => ![3, -2, -2]
  | 6 => ![-2, 3, -2]
  | 7 => ![-2, -2, 3]

private def v2Z : Fin 8 → Fin 3 → ℤ
  | 0 => ![-2, 3, -2]
  | 1 => ![-2, 2, 1]
  | 2 => ![-2, 3, -2]
  | 3 => ![-2, -2, 3]
  | 4 => ![3, -2, -2]
  | 5 => ![2, 1, -2]
  | 6 => ![-2, 2, 1]
  | 7 => ![1, -2, 2]

private def v3Z : Fin 8 → Fin 3 → ℤ
  | 0 => ![-2, -2, 3]
  | 1 => ![1, -2, 2]
  | 2 => ![-2, 2, 1]
  | 3 => ![1, -2, 2]
  | 4 => ![2, 1, -2]
  | 5 => ![-2, 2, 1]
  | 6 => ![1, -2, 2]
  | 7 => ![2, 1, -2]

private def denomZ : Fin 8 → ℤ
  | 0 => 5
  | 1 => 13
  | 2 => 5
  | 3 => 5
  | 4 => 5
  | 5 => 1
  | 6 => 1
  | 7 => 1

private def L1nZ : Fin 8 → Fin 3 → ℤ
  | 0 => ![-1, -2, -2]
  | 1 => ![6, 5, 2]
  | 2 => ![7, 6, 2]
  | 3 => ![2, 7, 6]
  | 4 => ![6, 2, 7]
  | 5 => ![-5, -2, -6]
  | 6 => ![-6, -5, -2]
  | 7 => ![-2, -6, -5]

private def L2nZ : Fin 8 → Fin 3 → ℤ
  | 0 => ![-2, -1, -2]
  | 1 => ![2, 6, 5]
  | 2 => ![-2, -1, -2]
  | 3 => ![-2, -2, -1]
  | 4 => ![-1, -2, -2]
  | 5 => ![2, 1, 2]
  | 6 => ![2, 2, 1]
  | 7 => ![1, 2, 2]

private def L3nZ : Fin 8 → Fin 3 → ℤ
  | 0 => ![-2, -2, -1]
  | 1 => ![5, 2, 6]
  | 2 => ![10, 10, 5]
  | 3 => ![5, 10, 10]
  | 4 => ![10, 5, 10]
  | 5 => ![-6, -2, -7]
  | 6 => ![-7, -6, -2]
  | 7 => ![-2, -7, -6]

private def dotZ (a b : Fin 3 → ℤ) : ℤ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

private def sepZ : Fin 8 → Fin 8 → Bool × (Fin 3 → ℤ)
  | 0, 1 => (false, ![-1, -1, -1])
  | 0, 2 => (false, ![-10, -10, -5])
  | 0, 3 => (false, ![-5, -10, -10])
  | 0, 4 => (false, ![-10, -5, -10])
  | 0, 5 => (true, ![10, 10, 5])
  | 0, 6 => (true, ![5, 10, 10])
  | 0, 7 => (true, ![10, 5, 10])
  | 1, 2 => (false, ![10, 5, 10])
  | 1, 3 => (false, ![10, 10, 5])
  | 1, 4 => (false, ![5, 10, 10])
  | 1, 5 => (false, ![5, 2, 6])
  | 1, 6 => (false, ![6, 5, 2])
  | 1, 7 => (false, ![2, 6, 5])
  | 2, 3 => (true, ![-7, -6, -2])
  | 2, 4 => (false, ![-6, -2, -7])
  | 2, 5 => (false, ![-10, -5, -10])
  | 2, 6 => (false, ![7, 6, 2])
  | 2, 7 => (false, ![-20, -8, -23])
  | 3, 4 => (true, ![-2, -7, -6])
  | 3, 5 => (false, ![-23, -20, -8])
  | 3, 6 => (false, ![-10, -10, -5])
  | 3, 7 => (false, ![2, 7, 6])
  | 4, 5 => (false, ![6, 2, 7])
  | 4, 6 => (false, ![-8, -23, -20])
  | 4, 7 => (false, ![-5, -10, -10])
  | 5, 6 => (false, ![7, 6, 2])
  | 5, 7 => (true, ![6, 2, 7])
  | 6, 7 => (false, ![2, 7, 6])
  | _, _ => (false, ![0, 0, 0])

private def inSetZ (u : Fin 3 → ℤ) (j : Fin 8) : Bool :=
  decide (u = v1Z j ∨ u = v2Z j ∨ u = v3Z j)

private theorem denomZ_pos : ∀ i : Fin 8, (0 : ℤ) < denomZ i := by decide

private theorem dual_basisZ :
    ∀ i : Fin 8,
      dotZ (L1nZ i) (v1Z i) = denomZ i ∧ dotZ (L1nZ i) (v2Z i) = 0 ∧ dotZ (L1nZ i) (v3Z i) = 0 ∧
      dotZ (L2nZ i) (v1Z i) = 0 ∧ dotZ (L2nZ i) (v2Z i) = denomZ i ∧ dotZ (L2nZ i) (v3Z i) = 0 ∧
      dotZ (L3nZ i) (v1Z i) = 0 ∧ dotZ (L3nZ i) (v2Z i) = 0 ∧ dotZ (L3nZ i) (v3Z i) = denomZ i := by
  decide

private theorem basisReconZ :
    ∀ i : Fin 8, ∀ m k : Fin 3,
      denomZ i * (if k = m then (1 : ℤ) else 0) =
        L1nZ i m * v1Z i k + L2nZ i m * v2Z i k + L3nZ i m * v3Z i k := by
  decide

private theorem sepZ_ok :
    ∀ i j : Fin 8, i < j →
      let p := sepZ i j
      let a := if p.1 then j else i
      let b := if p.1 then i else j
      let n := p.2
      (0 ≤ dotZ n (v1Z a) ∧ 0 ≤ dotZ n (v2Z a) ∧ 0 ≤ dotZ n (v3Z a)) ∧
      (dotZ n (v1Z b) ≤ 0 ∧ dotZ n (v2Z b) ≤ 0 ∧ dotZ n (v3Z b) ≤ 0) ∧
      ((inSetZ (v1Z a) b = false → 0 < dotZ n (v1Z a)) ∧
       (inSetZ (v2Z a) b = false → 0 < dotZ n (v2Z a)) ∧
       (inSetZ (v3Z a) b = false → 0 < dotZ n (v3Z a))) := by
  decide

private def castVec (z : Fin 3 → ℤ) : Fin 3 → ℝ := fun k => (z k : ℝ)
private def v1 (i : Fin 8) : Fin 3 → ℝ := castVec (v1Z i)
private def v2 (i : Fin 8) : Fin 3 → ℝ := castVec (v2Z i)
private def v3 (i : Fin 8) : Fin 3 → ℝ := castVec (v3Z i)
private noncomputable def Ts (i : Fin 8) : Finset (Fin 3 → ℝ) := {v1 i, v2 i, v3 i}

private theorem castVec_injective : Function.Injective castVec := by
  intro a b h
  ext k
  exact Int.cast_injective (congrFun h k)

private def dotLin (n : Fin 3 → ℤ) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun w := (n 0 : ℝ) * w 0 + (n 1 : ℝ) * w 1 + (n 2 : ℝ) * w 2
  map_add' x y := by simp [Pi.add_apply]; ring
  map_smul' c x := by simp [Pi.smul_apply, smul_eq_mul]; ring

private theorem dotLin_castVec (n u : Fin 3 → ℤ) :
    dotLin n (castVec u) = (dotZ n u : ℝ) := by
  simp [dotLin, castVec, dotZ]

private noncomputable def L1 (i : Fin 8) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := (1 / (denomZ i : ℝ)) • dotLin (L1nZ i)
private noncomputable def L2 (i : Fin 8) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := (1 / (denomZ i : ℝ)) • dotLin (L2nZ i)
private noncomputable def L3 (i : Fin 8) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := (1 / (denomZ i : ℝ)) • dotLin (L3nZ i)
private noncomputable def Lsum (i : Fin 8) : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := L1 i + L2 i + L3 i

private theorem denom_pos_real (i : Fin 8) : (0 : ℝ) < (denomZ i : ℝ) := by
  exact_mod_cast denomZ_pos i

private theorem denom_ne_zero (i : Fin 8) : (denomZ i : ℝ) ≠ 0 :=
  ne_of_gt (denom_pos_real i)

private theorem L1_v1 (i : Fin 8) : L1 i (v1 i) = 1 := by
  have h := (dual_basisZ i).1
  simp [L1, v1, dotLin_castVec, h, denom_ne_zero i]

private theorem L1_v2 (i : Fin 8) : L1 i (v2 i) = 0 := by
  have h := (dual_basisZ i).2.1
  simp [L1, v2, dotLin_castVec, h]

private theorem L1_v3 (i : Fin 8) : L1 i (v3 i) = 0 := by
  have h := (dual_basisZ i).2.2.1
  simp [L1, v3, dotLin_castVec, h]

private theorem L2_v1 (i : Fin 8) : L2 i (v1 i) = 0 := by
  have h := (dual_basisZ i).2.2.2.1
  simp [L2, v1, dotLin_castVec, h]

private theorem L2_v2 (i : Fin 8) : L2 i (v2 i) = 1 := by
  have h := (dual_basisZ i).2.2.2.2.1
  simp [L2, v2, dotLin_castVec, h, denom_ne_zero i]

private theorem L2_v3 (i : Fin 8) : L2 i (v3 i) = 0 := by
  have h := (dual_basisZ i).2.2.2.2.2.1
  simp [L2, v3, dotLin_castVec, h]

private theorem L3_v1 (i : Fin 8) : L3 i (v1 i) = 0 := by
  have h := (dual_basisZ i).2.2.2.2.2.2.1
  simp [L3, v1, dotLin_castVec, h]

private theorem L3_v2 (i : Fin 8) : L3 i (v2 i) = 0 := by
  have h := (dual_basisZ i).2.2.2.2.2.2.2.1
  simp [L3, v2, dotLin_castVec, h]

private theorem L3_v3 (i : Fin 8) : L3 i (v3 i) = 1 := by
  have h := (dual_basisZ i).2.2.2.2.2.2.2.2
  simp [L3, v3, dotLin_castVec, h, denom_ne_zero i]

private theorem Lsum_mem_Ts {i : Fin 8} {v : Fin 3 → ℝ} (hv : v ∈ Ts i) : Lsum i v = 1 := by
  simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl <;>
    simp [Lsum, L1_v1, L1_v2, L1_v3, L2_v1, L2_v2, L2_v3, L3_v1, L3_v2, L3_v3]

private theorem v1_ne_v2 (i : Fin 8) : v1 i ≠ v2 i := by
  intro h; have := congrArg (L1 i) h; rw [L1_v1, L1_v2] at this; norm_num at this

private theorem v1_ne_v3 (i : Fin 8) : v1 i ≠ v3 i := by
  intro h; have := congrArg (L1 i) h; rw [L1_v1, L1_v3] at this; norm_num at this

private theorem v2_ne_v3 (i : Fin 8) : v2 i ≠ v3 i := by
  intro h; have := congrArg (L2 i) h; rw [L2_v2, L2_v3] at this; norm_num at this

private theorem w_eq_combo (i : Fin 8) (w : Fin 3 → ℝ) :
    w = L1 i w • v1 i + L2 i w • v2 i + L3 i w • v3 i := by
  ext k
  have hd : (denomZ i : ℝ) ≠ 0 := denom_ne_zero i
  have h_all : ∀ m : Fin 3, (denomZ i : ℝ) * (if k = m then (1 : ℝ) else 0) =
      (L1nZ i m : ℝ) * v1 i k + (L2nZ i m : ℝ) * v2 i k + (L3nZ i m : ℝ) * v3 i k := fun m => by
    simpa [v1, v2, v3, castVec] using congrArg (Int.cast (R := ℝ)) (basisReconZ i m k)
  have hk : (denomZ i : ℝ) * w k =
      dotLin (L1nZ i) w * v1 i k + dotLin (L2nZ i) w * v2 i k + dotLin (L3nZ i) w * v3 i k := by
    fin_cases k <;>
    · have h0 := h_all 0; have h1 := h_all 1; have h2 := h_all 2
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte, mul_one, mul_zero,
        Fin.reduceEq, dotLin, LinearMap.coe_mk, AddHom.coe_mk] at h0 h1 h2 ⊢
      linear_combination w 0 * h0 + w 1 * h1 + w 2 * h2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, L1, L2, L3, LinearMap.smul_apply,
    one_div]
  field_simp [hd]
  linarith

private theorem Ts_indep (i : Fin 8) : AffineIndependent ℝ ((↑) : Ts i → Fin 3 → ℝ) := by
  rw [affineIndependent_iff]
  intro s w hw0 hws u hu
  have hsum : ∑ x ∈ s, w x • (x : Fin 3 → ℝ) = 0 := hws
  have apply_L : ∀ (L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (v : Fin 3 → ℝ),
      (∀ x ∈ Ts i, L x = if x = v then 1 else 0) → (u : Fin 3 → ℝ) = v → w u = 0 := by
    intro L v hL huv
    have h0 := congrArg L hsum
    rw [map_zero, map_sum] at h0
    have h1 : ∑ x ∈ s, w x * (if (x : Fin 3 → ℝ) = v then 1 else 0) = 0 := by
      calc ∑ x ∈ s, w x * (if (x : Fin 3 → ℝ) = v then 1 else 0)
          = ∑ x ∈ s, L (w x • (x : Fin 3 → ℝ)) := Finset.sum_congr rfl fun x _ => by
            rw [LinearMap.map_smul, smul_eq_mul, hL _ x.2]
        _ = 0 := h0
    have hsingle : ∑ x ∈ s, (if x = u then w u else 0) = 0 := by
      calc ∑ x ∈ s, (if x = u then w u else 0)
          = ∑ x ∈ s, w x * (if (x : Fin 3 → ℝ) = v then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hxu : x = u
            · subst hxu; simp [huv]
            · have hne : (x : Fin 3 → ℝ) ≠ v := fun hxv => hxu (Subtype.ext (hxv.trans huv.symm))
              simp [hxu, hne]
        _ = 0 := h1
    simpa [Finset.sum_ite_eq', hu] using hsingle
  have hu_mem : (u : Fin 3 → ℝ) ∈ Ts i := u.2
  simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hu_mem
  rcases hu_mem with h | h | h
  · refine apply_L (L1 i) (v1 i) (fun x hx => ?_) h
    simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp [L1_v1]
    · simp [L1_v2, (v1_ne_v2 i).symm]
    · simp [L1_v3, (v1_ne_v3 i).symm]
  · refine apply_L (L2 i) (v2 i) (fun x hx => ?_) h
    simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp [L2_v1, v1_ne_v2 i]
    · simp [L2_v2]
    · simp [L2_v3, (v2_ne_v3 i).symm]
  · refine apply_L (L3 i) (v3 i) (fun x hx => ?_) h
    simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp [L3_v1, v1_ne_v3 i]
    · simp [L3_v2, v2_ne_v3 i]
    · simp [L3_v3]

private def inCone (i : Fin 8) (w : Fin 3 → ℝ) : Prop :=
  0 ≤ L1 i w ∧ 0 ≤ L2 i w ∧ 0 ≤ L3 i w

private theorem mem_convexHull_Ts_iff (i : Fin 8) (x : Fin 3 → ℝ) :
    x ∈ convexHull ℝ (Ts i : Set (Fin 3 → ℝ)) ↔ inCone i x ∧ Lsum i x = 1 := by
  constructor
  · intro hx
    rw [← Subtype.range_coe (s := (Ts i : Set (Fin 3 → ℝ))),
      convexHull_range_eq_exists_affineCombination] at hx
    rcases hx with ⟨s, w, hw0, hw1, hwx⟩
    have hx_eq : x = ∑ u ∈ s, w u • (u : Fin 3 → ℝ) := by
      rw [← hwx, Finset.affineCombination_eq_linear_combination s _ w hw1]
    have apply_nonneg : ∀ (L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ),
        (∀ v ∈ Ts i, 0 ≤ L v) → 0 ≤ L x := by
      intro L hL
      rw [hx_eq, map_sum]
      exact Finset.sum_nonneg fun u hu => by
        rw [LinearMap.map_smul, smul_eq_mul]
        exact mul_nonneg (hw0 u hu) (hL u u.2)
    refine ⟨⟨apply_nonneg (L1 i) ?_, apply_nonneg (L2 i) ?_, apply_nonneg (L3 i) ?_⟩, ?_⟩
    · intro v hv; simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> [rw [L1_v1]; rw [L1_v2]; rw [L1_v3]] <;> norm_num
    · intro v hv; simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> [rw [L2_v1]; rw [L2_v2]; rw [L2_v3]] <;> norm_num
    · intro v hv; simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> [rw [L3_v1]; rw [L3_v2]; rw [L3_v3]] <;> norm_num
    · rw [hx_eq, map_sum]
      calc ∑ u ∈ s, Lsum i (w u • (u : Fin 3 → ℝ))
          = ∑ u ∈ s, w u * Lsum i (u : Fin 3 → ℝ) := by
            refine Finset.sum_congr rfl fun u _ => by rw [LinearMap.map_smul, smul_eq_mul]
        _ = ∑ u ∈ s, w u := by
            refine Finset.sum_congr rfl fun u _ => by rw [Lsum_mem_Ts u.2, mul_one]
        _ = 1 := hw1
  · rintro ⟨⟨h1, h2, h3⟩, hsum⟩
    let w : (Fin 3 → ℝ) → ℝ := fun v =>
      (if v = v1 i then L1 i x else 0) +
      (if v = v2 i then L2 i x else 0) +
      (if v = v3 i then L3 i x else 0)
    have hw_v1 : w (v1 i) = L1 i x := by simp [w, v1_ne_v2 i, v1_ne_v3 i]
    have hw_v2 : w (v2 i) = L2 i x := by simp [w, (v1_ne_v2 i).symm, v2_ne_v3 i]
    have hw_v3 : w (v3 i) = L3 i x := by simp [w, (v1_ne_v3 i).symm, (v2_ne_v3 i).symm]
    have hsum_w : ∑ v ∈ Ts i, w v = 1 := by
      simp only [Ts, Finset.sum_insert (by simp [v1_ne_v2 i, v1_ne_v3 i] : v1 i ∉ ({v2 i, v3 i} : Finset _)),
        Finset.sum_pair (v2_ne_v3 i), hw_v1, hw_v2, hw_v3]
      simpa [Lsum, add_assoc] using hsum
    have hcm : (Ts i).centerMass w id = x := by
      rw [(Ts i).centerMass_eq_of_sum_1 id hsum_w]
      simp only [Ts, id_eq, Finset.sum_insert (by simp [v1_ne_v2 i, v1_ne_v3 i] : v1 i ∉ ({v2 i, v3 i} : Finset _)),
        Finset.sum_pair (v2_ne_v3 i), hw_v1, hw_v2, hw_v3]
      rw [← add_assoc, ← w_eq_combo i x]
    rw [← hcm]
    apply Finset.centerMass_id_mem_convexHull (Ts i)
    · intro v hv; simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> [simpa [hw_v1]; simpa [hw_v2]; simpa [hw_v3]]
    · linarith

private theorem pair_sep_core (a b : Fin 8) (n : Fin 3 → ℤ)
    (ha : 0 ≤ dotZ n (v1Z a) ∧ 0 ≤ dotZ n (v2Z a) ∧ 0 ≤ dotZ n (v3Z a))
    (hb : dotZ n (v1Z b) ≤ 0 ∧ dotZ n (v2Z b) ≤ 0 ∧ dotZ n (v3Z b) ≤ 0)
    (hd : (inSetZ (v1Z a) b = false → 0 < dotZ n (v1Z a)) ∧
          (inSetZ (v2Z a) b = false → 0 < dotZ n (v2Z a)) ∧
          (inSetZ (v3Z a) b = false → 0 < dotZ n (v3Z a))) :
    (∀ w, inCone a w → inCone b w → Lsum a w = Lsum b w) ∧
    (convexHull ℝ (Ts a : Set (Fin 3 → ℝ)) ∩ convexHull ℝ (Ts b : Set (Fin 3 → ℝ)) ⊆
      convexHull ℝ ((Ts a ∩ Ts b : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ))) := by
  have hdot_le : ∀ w, inCone b w → dotLin n w ≤ 0 := by
    intro w ⟨hb1, hb2, hb3⟩
    have hwb := w_eq_combo b w
    conv_lhs => rw [hwb]
    simp only [map_add, LinearMap.map_smul, smul_eq_mul, v1, v2, v3, dotLin_castVec]
    have hb1' : (dotZ n (v1Z b) : ℝ) ≤ 0 := by exact_mod_cast hb.1
    have hb2' : (dotZ n (v2Z b) : ℝ) ≤ 0 := by exact_mod_cast hb.2.1
    have hb3' : (dotZ n (v3Z b) : ℝ) ≤ 0 := by exact_mod_cast hb.2.2
    linarith [mul_nonpos_of_nonneg_of_nonpos hb1 hb1',
      mul_nonpos_of_nonneg_of_nonpos hb2 hb2',
      mul_nonpos_of_nonneg_of_nonpos hb3 hb3']
  have hvanish : ∀ w, inCone a w → inCone b w →
      (L1 a w ≠ 0 → v1 a ∈ Ts b) ∧
      (L2 a w ≠ 0 → v2 a ∈ Ts b) ∧
      (L3 a w ≠ 0 → v3 a ∈ Ts b) := by
    intro w ⟨ha1, ha2, ha3⟩ hcb
    have hle := hdot_le w hcb
    have hwa := w_eq_combo a w
    have hdot_a : dotLin n w = L1 a w * (dotZ n (v1Z a) : ℝ) +
        L2 a w * (dotZ n (v2Z a) : ℝ) + L3 a w * (dotZ n (v3Z a) : ℝ) := by
      conv_lhs => rw [hwa]
      simp [map_add, LinearMap.map_smul, smul_eq_mul, v1, v2, v3, dotLin_castVec]
    have ha1' : (0 : ℝ) ≤ (dotZ n (v1Z a) : ℝ) := by exact_mod_cast ha.1
    have ha2' : (0 : ℝ) ≤ (dotZ n (v2Z a) : ℝ) := by exact_mod_cast ha.2.1
    have ha3' : (0 : ℝ) ≤ (dotZ n (v3Z a) : ℝ) := by exact_mod_cast ha.2.2
    have hm1 : 0 ≤ L1 a w * (dotZ n (v1Z a) : ℝ) := mul_nonneg ha1 ha1'
    have hm2 : 0 ≤ L2 a w * (dotZ n (v2Z a) : ℝ) := mul_nonneg ha2 ha2'
    have hm3 : 0 ≤ L3 a w * (dotZ n (v3Z a) : ℝ) := mul_nonneg ha3 ha3'
    have hz1 : L1 a w * (dotZ n (v1Z a) : ℝ) = 0 := by linarith
    have hz2 : L2 a w * (dotZ n (v2Z a) : ℝ) = 0 := by linarith
    have hz3 : L3 a w * (dotZ n (v3Z a) : ℝ) = 0 := by linarith
    have mem_of_inSetZ : ∀ (u : Fin 3 → ℤ), inSetZ u b = true → castVec u ∈ Ts b := by
      intro u hu
      simp only [inSetZ, decide_eq_true_eq] at hu
      rcases hu with rfl | rfl | rfl <;> simp [Ts, v1, v2, v3]
    refine ⟨?_, ?_, ?_⟩
    · intro hne
      rcases mul_eq_zero.mp hz1 with h0 | h0
      · exact absurd h0 hne
      · by_cases hin : inSetZ (v1Z a) b = true
        · exact mem_of_inSetZ (v1Z a) hin
        · have hpos : (0 : ℝ) < (dotZ n (v1Z a) : ℝ) := by
            exact_mod_cast hd.1 (Bool.eq_false_iff.mpr hin)
          linarith
    · intro hne
      rcases mul_eq_zero.mp hz2 with h0 | h0
      · exact absurd h0 hne
      · by_cases hin : inSetZ (v2Z a) b = true
        · exact mem_of_inSetZ (v2Z a) hin
        · have hpos : (0 : ℝ) < (dotZ n (v2Z a) : ℝ) := by
            exact_mod_cast hd.2.1 (Bool.eq_false_iff.mpr hin)
          linarith
    · intro hne
      rcases mul_eq_zero.mp hz3 with h0 | h0
      · exact absurd h0 hne
      · by_cases hin : inSetZ (v3Z a) b = true
        · exact mem_of_inSetZ (v3Z a) hin
        · have hpos : (0 : ℝ) < (dotZ n (v3Z a) : ℝ) := by
            exact_mod_cast hd.2.2 (Bool.eq_false_iff.mpr hin)
          linarith
  constructor
  · intro w hca hcb
    have hv := hvanish w hca hcb
    have hwa := w_eq_combo a w
    have hL : Lsum b w = L1 a w * Lsum b (v1 a) + L2 a w * Lsum b (v2 a) + L3 a w * Lsum b (v3 a) := by
      conv_lhs => rw [hwa]
      simp [map_add, LinearMap.map_smul, smul_eq_mul]
    have t1 : L1 a w * Lsum b (v1 a) = L1 a w := by
      by_cases h : L1 a w = 0 <;> [simp [h]; rw [Lsum_mem_Ts (hv.1 h), mul_one]]
    have t2 : L2 a w * Lsum b (v2 a) = L2 a w := by
      by_cases h : L2 a w = 0 <;> [simp [h]; rw [Lsum_mem_Ts (hv.2.1 h), mul_one]]
    have t3 : L3 a w * Lsum b (v3 a) = L3 a w := by
      by_cases h : L3 a w = 0 <;> [simp [h]; rw [Lsum_mem_Ts (hv.2.2 h), mul_one]]
    rw [hL, t1, t2, t3]
    rfl
  · rintro x ⟨hxa, hxb⟩
    obtain ⟨hca, hsum⟩ := (mem_convexHull_Ts_iff a x).mp hxa
    obtain ⟨hcb, _⟩ := (mem_convexHull_Ts_iff b x).mp hxb
    have hv := hvanish x hca hcb
    let w : (Fin 3 → ℝ) → ℝ := fun v =>
      (if v = v1 a then L1 a x else 0) +
      (if v = v2 a then L2 a x else 0) +
      (if v = v3 a then L3 a x else 0)
    have hw_v1 : w (v1 a) = L1 a x := by simp [w, v1_ne_v2 a, v1_ne_v3 a]
    have hw_v2 : w (v2 a) = L2 a x := by simp [w, (v1_ne_v2 a).symm, v2_ne_v3 a]
    have hw_v3 : w (v3 a) = L3 a x := by simp [w, (v1_ne_v3 a).symm, (v2_ne_v3 a).symm]
    have hsum_Ts : ∑ v ∈ Ts a, w v = ∑ v ∈ Ts a ∩ Ts b, w v := by
      refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
      intro v hva hvab
      have hnb : v ∉ Ts b := fun hvb => hvab (Finset.mem_inter.mpr ⟨hva, hvb⟩)
      simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hva
      rcases hva with rfl | rfl | rfl
      · rw [hw_v1]; by_contra hne; exact hnb (hv.1 hne)
      · rw [hw_v2]; by_contra hne; exact hnb (hv.2.1 hne)
      · rw [hw_v3]; by_contra hne; exact hnb (hv.2.2 hne)
    have hsum_w : ∑ v ∈ Ts a ∩ Ts b, w v = 1 := by
      rw [← hsum_Ts]
      simp only [Ts, Finset.sum_insert (by simp [v1_ne_v2 a, v1_ne_v3 a] : v1 a ∉ ({v2 a, v3 a} : Finset _)),
        Finset.sum_pair (v2_ne_v3 a), hw_v1, hw_v2, hw_v3]
      simpa [Lsum, add_assoc] using hsum
    have hvec_Ts : ∑ v ∈ Ts a, w v • v = ∑ v ∈ Ts a ∩ Ts b, w v • v := by
      refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
      intro v hva hvab
      have hnb : v ∉ Ts b := fun hvb => hvab (Finset.mem_inter.mpr ⟨hva, hvb⟩)
      simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hva
      rcases hva with rfl | rfl | rfl
      · have : L1 a x = 0 := by by_contra hne; exact hnb (hv.1 hne)
        simp [hw_v1, this]
      · have : L2 a x = 0 := by by_contra hne; exact hnb (hv.2.1 hne)
        simp [hw_v2, this]
      · have : L3 a x = 0 := by by_contra hne; exact hnb (hv.2.2 hne)
        simp [hw_v3, this]
    have hcm : (Ts a ∩ Ts b).centerMass w id = x := by
      rw [(Ts a ∩ Ts b).centerMass_eq_of_sum_1 id hsum_w]
      simp only [id_eq]
      rw [← hvec_Ts]
      simp only [Ts, Finset.sum_insert (by simp [v1_ne_v2 a, v1_ne_v3 a] : v1 a ∉ ({v2 a, v3 a} : Finset _)),
        Finset.sum_pair (v2_ne_v3 a), hw_v1, hw_v2, hw_v3]
      rw [← add_assoc, ← w_eq_combo a x]
    rw [← hcm]
    apply Finset.centerMass_id_mem_convexHull (Ts a ∩ Ts b)
    · intro v hv
      have hva := (Finset.mem_inter.mp hv).1
      simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hva
      rcases hva with rfl | rfl | rfl <;> [simpa [hw_v1] using hca.1;
        simpa [hw_v2] using hca.2.1; simpa [hw_v3] using hca.2.2]
    · linarith

private theorem pair_prop (i j : Fin 8) :
    (∀ w, inCone i w → inCone j w → Lsum i w = Lsum j w) ∧
    (convexHull ℝ (Ts i : Set (Fin 3 → ℝ)) ∩ convexHull ℝ (Ts j : Set (Fin 3 → ℝ)) ⊆
      convexHull ℝ ((Ts i ∩ Ts j : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ))) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hok := sepZ_ok i j hij
    cases hsw : (sepZ i j).1
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hok
      exact pair_sep_core i j (sepZ i j).2 hok.1 hok.2.1 hok.2.2
    · simp only [hsw, ↓reduceIte] at hok
      have hcore := pair_sep_core j i (sepZ i j).2 hok.1 hok.2.1 hok.2.2
      refine ⟨fun w hi hj => (hcore.1 w hj hi).symm, ?_⟩
      rw [Set.inter_comm, Finset.inter_comm]
      exact hcore.2
  · refine ⟨fun _ _ _ => rfl, ?_⟩
    intro x hx; simpa using hx.1
  · have hok := sepZ_ok j i hji
    cases hsw : (sepZ j i).1
    · simp only [hsw, Bool.false_eq_true, ↓reduceIte] at hok
      have hcore := pair_sep_core j i (sepZ j i).2 hok.1 hok.2.1 hok.2.2
      refine ⟨fun w hi hj => (hcore.1 w hj hi).symm, ?_⟩
      rw [Set.inter_comm, Finset.inter_comm]
      exact hcore.2
    · simp only [hsw, ↓reduceIte] at hok
      exact pair_sep_core i j (sepZ j i).2 hok.1 hok.2.1 hok.2.2

private theorem subface_zero_of_not_mem {i : Fin 8} {s : Finset (Fin 3 → ℝ)} (hs : s ⊆ Ts i)
    {x : Fin 3 → ℝ} (hx : x ∈ convexHull ℝ (s : Set (Fin 3 → ℝ))) :
    (v1 i ∉ s → L1 i x = 0) ∧ (v2 i ∉ s → L2 i x = 0) ∧ (v3 i ∉ s → L3 i x = 0) := by
  rw [← Subtype.range_coe (s := (s : Set (Fin 3 → ℝ))),
    convexHull_range_eq_exists_affineCombination] at hx
  rcases hx with ⟨t, w, _, hw1, hwx⟩
  have hxeq : x = ∑ u ∈ t, w u • (u : Fin 3 → ℝ) := by
    rw [← hwx, Finset.affineCombination_eq_linear_combination t _ w hw1]
  have aux : ∀ (L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (v : Fin 3 → ℝ),
      (∀ y ∈ Ts i, y ≠ v → L y = 0) → v ∉ s → L x = 0 := by
    intro L v hL hv
    rw [hxeq, map_sum]
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [LinearMap.map_smul, smul_eq_mul, hL u (hs u.2) (fun h => hv (h ▸ u.2)), mul_zero]
  refine ⟨aux (L1 i) (v1 i) (fun y hy hne => ?_),
    aux (L2 i) (v2 i) (fun y hy hne => ?_),
    aux (L3 i) (v3 i) (fun y hy hne => ?_)⟩
  · simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> [exact absurd rfl hne; exact L1_v2 i; exact L1_v3 i]
  · simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> [exact L2_v1 i; exact absurd rfl hne; exact L2_v3 i]
  · simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> [exact L3_v1 i; exact L3_v2 i; exact absurd rfl hne]

private def Y : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ) :=
  Geometry.SimplicialComplex.ofErase
    { s : Finset (Fin 3 → ℝ) | ∃ i : Fin 8, s ⊆ Ts i }
    (by
      rintro s ⟨i, hs⟩
      exact (Ts_indep i).comp_embedding
        ({ toFun := fun x => ⟨x.1, hs x.2⟩
           inj' := fun ⟨a, ha⟩ ⟨b, hb⟩ h => by cases h; rfl } : s ↪ Ts i))
    (by
      rintro s t hts ⟨i, hs⟩
      exact ⟨i, Finset.Subset.trans hts hs⟩)
    (by
      rintro s ⟨i, hs⟩ t ⟨j, ht⟩ x ⟨hxs, hxt⟩
      have hxTi : x ∈ convexHull ℝ (Ts i : Set (Fin 3 → ℝ)) :=
        convexHull_mono (Finset.coe_subset.mpr hs) hxs
      have hxTj : x ∈ convexHull ℝ (Ts j : Set (Fin 3 → ℝ)) :=
        convexHull_mono (Finset.coe_subset.mpr ht) hxt
      have hxij := (pair_prop i j).2 ⟨hxTi, hxTj⟩
      have hsi := subface_zero_of_not_mem hs hxs
      have htj := subface_zero_of_not_mem ht hxt
      rw [← Subtype.range_coe (s := ((Ts i ∩ Ts j : Finset _) : Set (Fin 3 → ℝ))),
        convexHull_range_eq_exists_affineCombination] at hxij
      rcases hxij with ⟨u, w, hw0, hw1, hwx⟩
      have hxeq : x = ∑ z ∈ u, w z • (z : Fin 3 → ℝ) := by
        rw [← hwx, Finset.affineCombination_eq_linear_combination u _ w hw1]
      -- Extract coefficients by extending w to all of Ts i ∩ Ts j:
      let w0 : (Fin 3 → ℝ) → ℝ := fun v =>
        ∑ z ∈ u, if (z : Fin 3 → ℝ) = v then w z else 0
      have hw0_nonneg : ∀ v, 0 ≤ w0 v := fun v => Finset.sum_nonneg fun z hz => by
        split_ifs <;> [exact hw0 z hz; exact le_rfl]
      have hw0_eq_sum : ∑ v ∈ Ts i ∩ Ts j, w0 v = 1 := by
        rw [Finset.sum_comm]
        calc ∑ z ∈ u, ∑ v ∈ Ts i ∩ Ts j, (if (z : Fin 3 → ℝ) = v then w z else 0)
            = ∑ z ∈ u, w z := Finset.sum_congr rfl fun z _ => by
              rw [Finset.sum_ite_eq]; simp
          _ = 1 := hw1
      have hw0_vec : ∑ v ∈ Ts i ∩ Ts j, w0 v • v = x := by
        rw [hxeq]
        have h1 : ∀ z ∈ u, w z • (z : Fin 3 → ℝ) =
            ∑ v ∈ Ts i ∩ Ts j, (if (z : Fin 3 → ℝ) = v then w z else 0) • v := by
          intro z _
          simp only [ite_smul, zero_smul, Finset.sum_ite_eq]
          simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_smul]
      have hL_coeff : ∀ (k : Fin 8) (L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) (vk : Fin 3 → ℝ),
          vk ∈ Ts i ∩ Ts j → (∀ v ∈ Ts k, L v = if v = vk then 1 else 0) →
          Ts i ∩ Ts j ⊆ Ts k → L x = w0 vk := by
        intro k L vk hvk hL hsub
        rw [← hw0_vec, map_sum]
        calc ∑ v ∈ Ts i ∩ Ts j, L (w0 v • v)
            = ∑ v ∈ Ts i ∩ Ts j, w0 v * (if v = vk then 1 else 0) := by
              refine Finset.sum_congr rfl fun v hv => by
                rw [LinearMap.map_smul, smul_eq_mul, hL v (hsub hv)]
          _ = w0 vk := by simp [hvk]
      have hvan : ∀ v ∈ Ts i ∩ Ts j, v ∉ s ∩ t → w0 v = 0 := by
        intro v hv hnst
        have hvi : v ∈ Ts i := (Finset.mem_inter.mp hv).1
        have hvj : v ∈ Ts j := (Finset.mem_inter.mp hv).2
        by_cases hvs : v ∈ s
        · have hvt : v ∉ t := fun h => hnst (Finset.mem_inter.mpr ⟨hvs, h⟩)
          have hvj' := hvj
          simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hvj'
          rcases hvj' with rfl | rfl | rfl
          · rw [← hL_coeff j (L1 j) (v1 j) hv (fun y hy => by
              simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl <;> simp [L1_v1, L1_v2, L1_v3, (v1_ne_v2 j).symm, (v1_ne_v3 j).symm])
              Finset.inter_subset_right]
            exact htj.1 hvt
          · rw [← hL_coeff j (L2 j) (v2 j) hv (fun y hy => by
              simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl <;> simp [L2_v1, L2_v2, L2_v3, v1_ne_v2 j, (v2_ne_v3 j).symm])
              Finset.inter_subset_right]
            exact htj.2.1 hvt
          · rw [← hL_coeff j (L3 j) (v3 j) hv (fun y hy => by
              simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl <;> simp [L3_v1, L3_v2, L3_v3, v1_ne_v3 j, v2_ne_v3 j])
              Finset.inter_subset_right]
            exact htj.2.2 hvt
        · have hvi' := hvi
          simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hvi'
          rcases hvi' with rfl | rfl | rfl
          · rw [← hL_coeff i (L1 i) (v1 i) hv (fun y hy => by
              simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl <;> simp [L1_v1, L1_v2, L1_v3, (v1_ne_v2 i).symm, (v1_ne_v3 i).symm])
              Finset.inter_subset_left]
            exact hsi.1 hvs
          · rw [← hL_coeff i (L2 i) (v2 i) hv (fun y hy => by
              simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl <;> simp [L2_v1, L2_v2, L2_v3, v1_ne_v2 i, (v2_ne_v3 i).symm])
              Finset.inter_subset_left]
            exact hsi.2.1 hvs
          · rw [← hL_coeff i (L3 i) (v3 i) hv (fun y hy => by
              simp only [Ts, Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl | rfl <;> simp [L3_v1, L3_v2, L3_v3, v1_ne_v3 i, v2_ne_v3 i])
              Finset.inter_subset_left]
            exact hsi.2.2 hvs
      have hsub_inter : s ∩ t ⊆ Ts i ∩ Ts j := Finset.inter_subset_inter hs ht
      have hsum_st : ∑ v ∈ s ∩ t, w0 v = 1 := by
        rw [← hw0_eq_sum]
        exact Finset.sum_subset hsub_inter hvan
      have hvec_st : ∑ v ∈ s ∩ t, w0 v • v = x := by
        rw [← hw0_vec]
        exact Finset.sum_subset hsub_inter fun v hv hnst => by simp [hvan v hv hnst]
      have hcm : (s ∩ t).centerMass w0 id = x := by
        rw [(s ∩ t).centerMass_eq_of_sum_1 id hsum_st]; exact hvec_st
      rw [← hcm, ← Finset.coe_inter]
      exact Finset.centerMass_id_mem_convexHull (s ∩ t) (fun v _ => hw0_nonneg v) (by linarith))

private theorem Ts_mem_Y_faces (i : Fin 8) : Ts i ∈ Y.faces := by
  change Ts i ∈ ({ s : Finset (Fin 3 → ℝ) | ∃ j : Fin 8, s ⊆ Ts j } \ {∅})
  refine ⟨⟨i, Finset.Subset.rfl⟩, ?_⟩
  simp [Ts]

private noncomputable def V6 : Finset (Fin 3 → ℝ) := {pA, pB, pC, pA', pB', pC'}
private noncomputable def V10 : Finset (Fin 3 → ℝ) := {pA, pB, pC, pA', pB', pC', S0, S1, S2, S3}

private theorem pA_eq : castVec ![3, -2, -2] = pA := by ext k; fin_cases k <;> simp [castVec, pA]
private theorem pB_eq : castVec ![-2, 3, -2] = pB := by ext k; fin_cases k <;> simp [castVec, pB]
private theorem pC_eq : castVec ![-2, -2, 3] = pC := by ext k; fin_cases k <;> simp [castVec, pC]
private theorem pA'_eq : castVec ![2, 1, -2] = pA' := by ext k; fin_cases k <;> simp [castVec, pA']
private theorem pB'_eq : castVec ![-2, 2, 1] = pB' := by ext k; fin_cases k <;> simp [castVec, pB']
private theorem pC'_eq : castVec ![1, -2, 2] = pC' := by ext k; fin_cases k <;> simp [castVec, pC']

private theorem Ts_subset_V6 (i : Fin 8) : Ts i ⊆ V6 := by
  fin_cases i <;>
    simp [Ts, V6, v1, v2, v3, v1Z, v2Z, v3Z, pA_eq, pB_eq, pC_eq, pA'_eq, pB'_eq, pC'_eq,
      Finset.insert_subset_iff, Finset.singleton_subset_iff]

private theorem Y_vertices_subset_V6 : Y.vertices ⊆ (V6 : Set (Fin 3 → ℝ)) := by
  intro v hv
  change {v} ∈ Y.faces at hv
  change {v} ∈ ({ s : Finset (Fin 3 → ℝ) | ∃ i : Fin 8, s ⊆ Ts i } \ {∅}) at hv
  rcases hv.1 with ⟨i, hi⟩
  exact Ts_subset_V6 i (hi (Finset.mem_singleton_self v))

private theorem Sset_indep : AffineIndependent ℝ ((↑) : Sset → Fin 3 → ℝ) := by
  rw [affineIndependent_iff]
  intro s w hw0 hws u hu
  have hsum : ∑ x ∈ s, w x • (x : Fin 3 → ℝ) = 0 := hws
  have hcoord : ∀ k : Fin 3, ∑ x ∈ s, w x * (x : Fin 3 → ℝ) k = 0 := fun k => by
    have hk := congrFun hsum k
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk
  have hc0 : ∑ x ∈ s, (if (x : Fin 3 → ℝ) = S0 then w x else 0) = 0 := by
    have := hcoord 0
    have hs0 : ∑ x ∈ s, w x * ((x : Fin 3 → ℝ) 0 + 30) = 0 := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw0, zero_mul, add_zero, this]
    have hmatch : ∀ x ∈ s, w x * ((x : Fin 3 → ℝ) 0 + 30) =
        130 * (if (x : Fin 3 → ℝ) = S0 then w x else 0) := by
      intro x _
      have hx := x.2
      simp only [Sset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h | h
      · rw [h, if_pos rfl, S0]; simp; ring
      · have hne : S1 ≠ S0 := by intro e; have := congrFun e 0; simp [S0, S1] at this; norm_num at this
        rw [h, if_neg hne, S1]; simp
      · have hne : S2 ≠ S0 := by intro e; have := congrFun e 0; simp [S0, S2] at this; norm_num at this
        rw [h, if_neg hne, S2]; simp
      · have hne : S3 ≠ S0 := by intro e; have := congrFun e 0; simp [S0, S3] at this; norm_num at this
        rw [h, if_neg hne, S3]; simp
    rw [Finset.sum_congr rfl hmatch, ← Finset.mul_sum] at hs0
    linarith
  have hc1 : ∑ x ∈ s, (if (x : Fin 3 → ℝ) = S1 then w x else 0) = 0 := by
    have := hcoord 1
    have hs1 : ∑ x ∈ s, w x * ((x : Fin 3 → ℝ) 1 + 30) = 0 := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw0, zero_mul, add_zero, this]
    have hmatch : ∀ x ∈ s, w x * ((x : Fin 3 → ℝ) 1 + 30) =
        130 * (if (x : Fin 3 → ℝ) = S1 then w x else 0) := by
      intro x _
      have hx := x.2
      simp only [Sset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h | h
      · have hne : S0 ≠ S1 := by intro e; have := congrFun e 0; simp [S0, S1] at this; norm_num at this
        rw [h, if_neg hne, S0]; simp
      · rw [h, if_pos rfl, S1]; simp; ring
      · have hne : S2 ≠ S1 := by intro e; have := congrFun e 1; simp [S1, S2] at this; norm_num at this
        rw [h, if_neg hne, S2]; simp
      · have hne : S3 ≠ S1 := by intro e; have := congrFun e 1; simp [S1, S3] at this; norm_num at this
        rw [h, if_neg hne, S3]; simp
    rw [Finset.sum_congr rfl hmatch, ← Finset.mul_sum] at hs1
    linarith
  have hc2 : ∑ x ∈ s, (if (x : Fin 3 → ℝ) = S2 then w x else 0) = 0 := by
    have := hcoord 2
    have hs2 : ∑ x ∈ s, w x * ((x : Fin 3 → ℝ) 2 + 30) = 0 := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw0, zero_mul, add_zero, this]
    have hmatch : ∀ x ∈ s, w x * ((x : Fin 3 → ℝ) 2 + 30) =
        130 * (if (x : Fin 3 → ℝ) = S2 then w x else 0) := by
      intro x _
      have hx := x.2
      simp only [Sset, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with h | h | h | h
      · have hne : S0 ≠ S2 := by intro e; have := congrFun e 0; simp [S0, S2] at this; norm_num at this
        rw [h, if_neg hne, S0]; simp
      · have hne : S1 ≠ S2 := by intro e; have := congrFun e 1; simp [S1, S2] at this; norm_num at this
        rw [h, if_neg hne, S1]; simp
      · rw [h, if_pos rfl, S2]; simp; ring
      · have hne : S3 ≠ S2 := by intro e; have := congrFun e 2; simp [S2, S3] at this; norm_num at this
        rw [h, if_neg hne, S3]; simp
    rw [Finset.sum_congr rfl hmatch, ← Finset.mul_sum] at hs2
    linarith
  have mem_zero : ∀ S : Fin 3 → ℝ,
      (∑ x ∈ s, (if (x : Fin 3 → ℝ) = S then w x else 0) = 0) →
      (u : Fin 3 → ℝ) = S → w u = 0 := by
    intro S hS huS
    have hsingle : ∑ x ∈ s, (if x = u then w u else 0) = 0 := by
      calc ∑ x ∈ s, (if x = u then w u else 0)
          = ∑ x ∈ s, (if (x : Fin 3 → ℝ) = S then w x else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            by_cases hxu : x = u
            · subst hxu; simp [huS]
            · have hne : (x : Fin 3 → ℝ) ≠ S := fun h => hxu (Subtype.ext (h.trans huS.symm))
              simp [hxu, hne]
        _ = 0 := hS
    simpa [Finset.sum_ite_eq', hu] using hsingle
  have hc3 : ∑ x ∈ s, (if (x : Fin 3 → ℝ) = S3 then w x else 0) = 0 := by
    have hsplit : ∀ x ∈ s, w x = (if (x : Fin 3 → ℝ) = S0 then w x else 0) +
        (if (x : Fin 3 → ℝ) = S1 then w x else 0) +
        (if (x : Fin 3 → ℝ) = S2 then w x else 0) +
        (if (x : Fin 3 → ℝ) = S3 then w x else 0) := by
      intro x _
      have hx := x.2
      simp only [Sset, Finset.mem_insert, Finset.mem_singleton] at hx
      have n01 : S0 ≠ S1 := by intro e; have := congrFun e 0; simp [S0, S1] at this; norm_num at this
      have n02 : S0 ≠ S2 := by intro e; have := congrFun e 0; simp [S0, S2] at this; norm_num at this
      have n03 : S0 ≠ S3 := by intro e; have := congrFun e 0; simp [S0, S3] at this; norm_num at this
      have n12 : S1 ≠ S2 := by intro e; have := congrFun e 1; simp [S1, S2] at this; norm_num at this
      have n13 : S1 ≠ S3 := by intro e; have := congrFun e 1; simp [S1, S3] at this; norm_num at this
      have n23 : S2 ≠ S3 := by intro e; have := congrFun e 2; simp [S2, S3] at this; norm_num at this
      rcases hx with h | h | h | h
      · rw [h, if_pos rfl, if_neg n01, if_neg n02, if_neg n03]; ring
      · rw [h, if_neg n01.symm, if_pos rfl, if_neg n12, if_neg n13]; ring
      · rw [h, if_neg n02.symm, if_neg n12.symm, if_pos rfl, if_neg n23]; ring
      · rw [h, if_neg n03.symm, if_neg n13.symm, if_neg n23.symm, if_pos rfl]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hc0, hc1, hc2] at hw0
    linarith
  have hu_mem := u.2
  simp only [Sset, Finset.mem_insert, Finset.mem_singleton] at hu_mem
  rcases hu_mem with h | h | h | h
  · exact mem_zero S0 hc0 h
  · exact mem_zero S1 hc1 h
  · exact mem_zero S2 hc2 h
  · exact mem_zero S3 hc3 h

private theorem mem_convexHull_Sset_of_bounds {v : Fin 3 → ℝ}
    (h0 : -30 ≤ v 0) (h1 : -30 ≤ v 1) (h2 : -30 ≤ v 2) (hs : v 0 + v 1 + v 2 ≤ 40) :
    v ∈ convexHull ℝ (Sset : Set (Fin 3 → ℝ)) := by
  let a0 := (v 0 + 30) / 130
  let a1 := (v 1 + 30) / 130
  let a2 := (v 2 + 30) / 130
  let a3 := 1 - a0 - a1 - a2
  have ha0 : 0 ≤ a0 := by dsimp [a0]; linarith
  have ha1 : 0 ≤ a1 := by dsimp [a1]; linarith
  have ha2 : 0 ≤ a2 := by dsimp [a2]; linarith
  have ha3 : 0 ≤ a3 := by dsimp [a3, a0, a1, a2]; linarith
  let w : (Fin 3 → ℝ) → ℝ := fun u =>
    if u = S0 then a0 else if u = S1 then a1 else if u = S2 then a2 else a3
  have n01 : S0 ≠ S1 := by intro e; have := congrFun e 0; simp [S0, S1] at this; norm_num at this
  have n02 : S0 ≠ S2 := by intro e; have := congrFun e 0; simp [S0, S2] at this; norm_num at this
  have n03 : S0 ≠ S3 := by intro e; have := congrFun e 0; simp [S0, S3] at this; norm_num at this
  have n12 : S1 ≠ S2 := by intro e; have := congrFun e 1; simp [S1, S2] at this; norm_num at this
  have n13 : S1 ≠ S3 := by intro e; have := congrFun e 1; simp [S1, S3] at this; norm_num at this
  have n23 : S2 ≠ S3 := by intro e; have := congrFun e 2; simp [S2, S3] at this; norm_num at this
  have hsum : ∑ u ∈ Sset, w u = 1 := by
    simp only [Sset, Finset.sum_insert (by simp [n01, n02, n03] : S0 ∉ ({S1, S2, S3} : Finset _)),
      Finset.sum_insert (by simp [n12, n13] : S1 ∉ ({S2, S3} : Finset _)),
      Finset.sum_pair n23]
    simp [w, n01.symm, n02.symm, n03.symm, n12.symm, n13.symm, n23.symm, a3]
  have hvec : ∑ u ∈ Sset, w u • u = v := by
    ext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Sset, Finset.sum_insert (by simp [n01, n02, n03] : S0 ∉ ({S1, S2, S3} : Finset _)),
      Finset.sum_insert (by simp [n12, n13] : S1 ∉ ({S2, S3} : Finset _)),
      Finset.sum_pair n23]
    simp only [w, ↓reduceIte, n01.symm, n02.symm, n03.symm, n12.symm, n13.symm, n23.symm]
    fin_cases k <;> simp [S0, S1, S2, S3, a0, a1, a2, a3] <;> ring
  have hcm : Sset.centerMass w id = v := by
    rw [Sset.centerMass_eq_of_sum_1 id hsum]; exact hvec
  rw [← hcm]
  apply Finset.centerMass_id_mem_convexHull Sset
  · intro u hu
    simp only [Sset, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> simp [w, n01.symm, n02.symm, n03.symm, n12.symm, n13.symm, n23.symm, ha0, ha1, ha2, ha3]
  · linarith

private theorem Y_space_subset_Sset : Y.space ⊆ convexHull ℝ (Sset : Set (Fin 3 → ℝ)) := by
  intro x hx
  simp only [Geometry.SimplicialComplex.mem_space_iff] at hx
  rcases hx with ⟨s, hs, hxs⟩
  change s ∈ ({ t : Finset (Fin 3 → ℝ) | ∃ i : Fin 8, t ⊆ Ts i } \ {∅}) at hs
  rcases hs.1 with ⟨i, hsi⟩
  have hV6 : (s : Set (Fin 3 → ℝ)) ⊆ convexHull ℝ (Sset : Set (Fin 3 → ℝ)) := by
    intro v hv
    have hv6 := Ts_subset_V6 i (hsi hv)
    simp only [V6, Finset.mem_insert, Finset.mem_singleton] at hv6
    rcases hv6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact mem_convexHull_Sset_of_bounds
        (by simp [pA, pB, pC, pA', pB', pC']; try norm_num)
        (by simp [pA, pB, pC, pA', pB', pC']; try norm_num)
        (by simp [pA, pB, pC, pA', pB', pC']; try norm_num)
        (by simp [pA, pB, pC, pA', pB', pC']; try norm_num)
  exact convexHull_min hV6 (convex_convexHull ℝ (Sset : Set (Fin 3 → ℝ))) hxs

private theorem cone_cover (w : Fin 3 → ℝ) : ∃ i : Fin 8, inCone i w := by
  have hcone : ∀ i : Fin 8, inCone i w ↔
      0 ≤ dotLin (L1nZ i) w ∧ 0 ≤ dotLin (L2nZ i) w ∧ 0 ≤ dotLin (L3nZ i) w := by
    intro i
    have hp : (0 : ℝ) < 1 / (denomZ i : ℝ) := one_div_pos.mpr (denom_pos_real i)
    simp only [inCone, L1, L2, L3, LinearMap.smul_apply, smul_eq_mul,
      mul_nonneg_iff_of_pos_left hp]
  by_cases h0 : (0 : ℝ) ≤ (1 : ℝ) * w 0 + (2 : ℝ) * w 1 + (2 : ℝ) * w 2
  · by_cases h1 : (0 : ℝ) ≤ (2 : ℝ) * w 0 + (1 : ℝ) * w 1 + (2 : ℝ) * w 2
    · by_cases h2 : (0 : ℝ) ≤ (2 : ℝ) * w 0 + (6 : ℝ) * w 1 + (5 : ℝ) * w 2
      · by_cases h3 : (0 : ℝ) ≤ (6 : ℝ) * w 0 + (5 : ℝ) * w 1 + (2 : ℝ) * w 2
        · by_cases h4 : (0 : ℝ) ≤ (5 : ℝ) * w 0 + (2 : ℝ) * w 1 + (6 : ℝ) * w 2
          · refine ⟨1, (hcone 1).mpr ⟨by simp [dotLin, L1nZ]; linarith, by simp [dotLin, L2nZ]; linarith, by simp [dotLin, L3nZ]; linarith⟩⟩
          · refine ⟨5, (hcone 5).mpr ⟨by simp [dotLin, L1nZ]; linarith, by simp [dotLin, L2nZ]; linarith, by simp [dotLin, L3nZ]; linarith⟩⟩
        · by_cases h5 : (0 : ℝ) ≤ (2 : ℝ) * w 0 + (2 : ℝ) * w 1 + (1 : ℝ) * w 2
          · refine ⟨6, (hcone 6).mpr ⟨by simp [dotLin, L1nZ]; linarith, by simp [dotLin, L2nZ]; linarith, by simp [dotLin, L3nZ]; linarith⟩⟩
          · refine ⟨3, (hcone 3).mpr ⟨by simp [dotLin, L1nZ]; linarith, by simp [dotLin, L2nZ]; linarith, by simp [dotLin, L3nZ]; linarith⟩⟩
      · by_cases h6 : (0 : ℝ) ≤ (2 : ℝ) * w 0 + (2 : ℝ) * w 1 + (1 : ℝ) * w 2
        · refine ⟨7, (hcone 7).mpr ⟨by simp [dotLin, L1nZ]; linarith, by simp [dotLin, L2nZ]; linarith, by simp [dotLin, L3nZ]; linarith⟩⟩
        · by_cases h7 : (0 : ℝ) ≤ (2 : ℝ) * w 0 + (7 : ℝ) * w 1 + (6 : ℝ) * w 2
          · refine ⟨3, (hcone 3).mpr ⟨by simp [dotLin, L1nZ]; linarith, by simp [dotLin, L2nZ]; linarith, by simp [dotLin, L3nZ]; linarith⟩⟩
          · refine ⟨7, (hcone 7).mpr ⟨by simp [dotLin, L1nZ]; linarith, by simp [dotLin, L2nZ]; linarith, by simp [dotLin, L3nZ]; linarith⟩⟩
    · by_cases h8 : (0 : ℝ) ≤ (2 : ℝ) * w 0 + (2 : ℝ) * w 1 + (1 : ℝ) * w 2
      · by_cases h9 : (0 : ℝ) ≤ (5 : ℝ) * w 0 + (2 : ℝ) * w 1 + (6 : ℝ) * w 2
        · refine ⟨6, (hcone 6).mpr ⟨by simp [dotLin, L1nZ]; linarith, by simp [dotLin, L2nZ]; linarith, by simp [dotLin, L3nZ]; linarith⟩⟩
        · by_cases h10 : (0 : ℝ) ≤ (7 : ℝ) * w 0 + (6 : ℝ) * w 1 + (2 : ℝ) * w 2
          · refine ⟨2, (hcone 2).mpr ⟨by simp [dotLin, L1nZ]; linarith, by simp [dotLin, L2nZ]; linarith, by simp [dotLin, L3nZ]; linarith⟩⟩
          · refine ⟨6, (hcone 6).mpr ⟨by simp [dotLin, L1nZ]; linarith, by simp [dotLin, L2nZ]; linarith, by simp [dotLin, L3nZ]; linarith⟩⟩
      · refine ⟨3, (hcone 3).mpr ⟨by simp [dotLin, L1nZ]; linarith, by simp [dotLin, L2nZ]; linarith, by simp [dotLin, L3nZ]; linarith⟩⟩
  · by_cases h11 : (0 : ℝ) ≤ (2 : ℝ) * w 0 + (1 : ℝ) * w 1 + (2 : ℝ) * w 2
    · by_cases h12 : (0 : ℝ) ≤ (2 : ℝ) * w 0 + (2 : ℝ) * w 1 + (1 : ℝ) * w 2
      · by_cases h13 : (0 : ℝ) ≤ (2 : ℝ) * w 0 + (6 : ℝ) * w 1 + (5 : ℝ) * w 2
        · refine ⟨5, (hcone 5).mpr ⟨by simp [dotLin, L1nZ]; linarith, by simp [dotLin, L2nZ]; linarith, by simp [dotLin, L3nZ]; linarith⟩⟩
        · by_cases h14 : (0 : ℝ) ≤ (6 : ℝ) * w 0 + (2 : ℝ) * w 1 + (7 : ℝ) * w 2
          · refine ⟨4, (hcone 4).mpr ⟨by simp [dotLin, L1nZ]; linarith, by simp [dotLin, L2nZ]; linarith, by simp [dotLin, L3nZ]; linarith⟩⟩
          · refine ⟨5, (hcone 5).mpr ⟨by simp [dotLin, L1nZ]; linarith, by simp [dotLin, L2nZ]; linarith, by simp [dotLin, L3nZ]; linarith⟩⟩
      · refine ⟨4, (hcone 4).mpr ⟨by simp [dotLin, L1nZ]; linarith, by simp [dotLin, L2nZ]; linarith, by simp [dotLin, L3nZ]; linarith⟩⟩
    · by_cases h15 : (0 : ℝ) ≤ (2 : ℝ) * w 0 + (2 : ℝ) * w 1 + (1 : ℝ) * w 2
      · refine ⟨2, (hcone 2).mpr ⟨by simp [dotLin, L1nZ]; linarith, by simp [dotLin, L2nZ]; linarith, by simp [dotLin, L3nZ]; linarith⟩⟩
      · refine ⟨0, (hcone 0).mpr ⟨by simp [dotLin, L1nZ]; linarith, by simp [dotLin, L2nZ]; linarith, by simp [dotLin, L3nZ]; linarith⟩⟩

private def U : Set (Fin 3 → ℝ) := { w | ∃ i : Fin 8, inCone i w ∧ Lsum i w ≤ 1 }
private def U_int : Set (Fin 3 → ℝ) := { w | ∀ i : Fin 8, inCone i w → Lsum i w < 1 }

private theorem continuous_lin (L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) : Continuous L := by
  have h : (L : (Fin 3 → ℝ) → ℝ) = fun w => w 0 * L (Pi.single 0 1) +
      w 1 * L (Pi.single 1 1) + w 2 * L (Pi.single 2 1) := by
    ext w
    have hw : w = w 0 • Pi.single 0 1 + w 1 • Pi.single 1 1 + w 2 • Pi.single 2 1 := by
      ext k; fin_cases k <;> simp
    conv_lhs => rw [hw]
    simp [map_add, smul_eq_mul]
  rw [h]
  exact (((continuous_apply 0).mul continuous_const).add
    ((continuous_apply 1).mul continuous_const)).add
    ((continuous_apply 2).mul continuous_const)

private theorem isClosed_U : IsClosed U := by
  have hU : U = ⋃ i : Fin 8, ({w | 0 ≤ L1 i w} ∩ {w | 0 ≤ L2 i w} ∩
      {w | 0 ≤ L3 i w} ∩ {w | Lsum i w ≤ 1}) := by
    ext w; simp [U, inCone, and_assoc]
  rw [hU]
  refine isClosed_iUnion_of_finite fun i => ?_
  refine ((isClosed_le continuous_const (continuous_lin (L1 i))).inter
    (isClosed_le continuous_const (continuous_lin (L2 i)))).inter
    (isClosed_le continuous_const (continuous_lin (L3 i))) |>.inter
    (isClosed_le (continuous_lin (Lsum i)) continuous_const)

private theorem isOpen_U_int : IsOpen U_int := by
  have hUi : U_int = ⋂ i : Fin 8, ({w | 0 ≤ L1 i w} ∩ {w | 0 ≤ L2 i w} ∩
      {w | 0 ≤ L3 i w} ∩ {w | 1 ≤ Lsum i w})ᶜ := by
    ext w
    simp [U_int, inCone, not_and, not_le, and_assoc]
  rw [hUi]
  refine isOpen_iInter_of_finite fun i => ?_
  exact (((isClosed_le continuous_const (continuous_lin (L1 i))).inter
    (isClosed_le continuous_const (continuous_lin (L2 i)))).inter
    (isClosed_le continuous_const (continuous_lin (L3 i))) |>.inter
    (isClosed_le continuous_const (continuous_lin (Lsum i)))).isOpen_compl

private theorem U_int_subset_U : U_int ⊆ U := by
  intro w hw
  obtain ⟨i, hi⟩ := cone_cover w
  exact ⟨i, hi, (hw i hi).le⟩

private theorem U_diff_Y_subset_U_int : ∀ {w : Fin 3 → ℝ}, w ∈ U → w ∉ Y.space → w ∈ U_int := by
  rintro w ⟨i, hci, hsumi⟩ hwY j hcj
  have heq : Lsum j w = Lsum i w := (pair_prop j i).1 w hcj hci
  have hle : Lsum j w ≤ 1 := heq ▸ hsumi
  refine lt_of_le_of_ne hle ?_
  intro heq1
  have hwTj : w ∈ convexHull ℝ (Ts j : Set (Fin 3 → ℝ)) :=
    (mem_convexHull_Ts_iff j w).mpr ⟨hcj, heq1⟩
  exact hwY (Geometry.SimplicialComplex.mem_space_iff.mpr ⟨Ts j, Ts_mem_Y_faces j, hwTj⟩)

private theorem small_mem_U_int {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 100) :
    (![t, t ^ 2, t ^ 3] : Fin 3 → ℝ) ∈ U_int := by
  intro i _
  have hw0 : |((![t, t ^ 2, t ^ 3] : Fin 3 → ℝ) 0)| < 1 / 100 := by
    simp [abs_of_pos ht0]; linarith
  have hw1 : |((![t, t ^ 2, t ^ 3] : Fin 3 → ℝ) 1)| < 1 / 100 := by
    have ht2 : t ^ 2 < t := by nlinarith
    simp [abs_of_nonneg (sq_nonneg t)]; linarith
  have hw2 : |((![t, t ^ 2, t ^ 3] : Fin 3 → ℝ) 2)| < 1 / 100 := by
    have ht3 : t ^ 3 < t := by nlinarith [sq_nonneg t]
    simp [abs_of_nonneg (pow_nonneg ht0.le 3)]; linarith
  have hbound : ∀ (w : Fin 3 → ℝ), |w 0| < 1 / 100 → |w 1| < 1 / 100 → |w 2| < 1 / 100 →
      Lsum i w < 1 := by
    intro w a0 a1 a2
    rcases abs_lt.mp a0 with ⟨_, _⟩
    rcases abs_lt.mp a1 with ⟨_, _⟩
    rcases abs_lt.mp a2 with ⟨_, _⟩
    fin_cases i <;>
      simp [Lsum, L1, L2, L3, dotLin, L1nZ, L2nZ, L3nZ, denomZ] <;> linarith
  exact hbound _ hw0 hw1 hw2

private def crossVec (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

private theorem exists_ortho_two (u v : Fin 3 → ℝ) :
    ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ (n 0 * u 0 + n 1 * u 1 + n 2 * u 2 = 0) ∧
      (n 0 * v 0 + n 1 * v 1 + n 2 * v 2 = 0) := by
  by_cases hcr : crossVec u v ≠ 0
  · refine ⟨crossVec u v, hcr, ?_, ?_⟩ <;> simp [crossVec] <;> ring
  · push Not at hcr
    have h0 := congrFun hcr 0
    have h1 := congrFun hcr 1
    have h2 := congrFun hcr 2
    simp [crossVec] at h0 h1 h2
    have one_vec : ∀ a b : Fin 3 → ℝ, a 1 * b 2 - a 2 * b 1 = 0 →
        a 2 * b 0 - a 0 * b 2 = 0 → a 0 * b 1 - a 1 * b 0 = 0 → a ≠ 0 →
        ∃ n : Fin 3 → ℝ, n ≠ 0 ∧ (n 0 * a 0 + n 1 * a 1 + n 2 * a 2 = 0) ∧
          (n 0 * b 0 + n 1 * b 1 + n 2 * b 2 = 0) := by
      intro a b c0 c1 c2 ha
      have ha' : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by
        by_contra h
        push Not at h
        exact ha (by ext k; fin_cases k <;> simp [h])
      rcases ha' with h | h | h
      · refine ⟨![-(a 1), a 0, 0], ?_, ?_, ?_⟩
        · intro hn; exact h (by simpa using congrFun hn 1)
        · simp; ring
        · simp; linarith
      · refine ⟨![0, -(a 2), a 1], ?_, ?_, ?_⟩
        · intro hn; exact h (by simpa using congrFun hn 2)
        · simp; ring
        · simp; linarith
      · refine ⟨![a 2, 0, -(a 0)], ?_, ?_, ?_⟩
        · intro hn; exact h (by simpa using congrFun hn 0)
        · simp; ring
        · simp; linarith
    by_cases hu : u ≠ 0
    · exact one_vec u v h0 h1 h2 hu
    · push Not at hu
      by_cases hv : v ≠ 0
      · obtain ⟨n, hn, hnv, hnu⟩ := one_vec v u (by linarith) (by linarith) (by linarith) hv
        exact ⟨n, hn, hnu, hnv⟩
      · push Not at hv
        refine ⟨![1, 0, 0], ?_, ?_, ?_⟩
        · intro hn; have := congrFun hn 0; norm_num at this
        · simp [hu]
        · simp [hv]

private theorem finite_curve_mem_affineSpan {τ : Finset (Fin 3 → ℝ)} (hcard : τ.card ≤ 3) :
    Set.Finite { t : ℝ | (![t, t ^ 2, t ^ 3] : Fin 3 → ℝ) ∈ affineSpan ℝ (τ : Set (Fin 3 → ℝ)) } := by
  by_cases hne : τ.Nonempty
  · rcases hne with ⟨p0, hp0⟩
    have hcard' : (τ.erase p0).card ≤ 2 := by
      have := Finset.card_erase_add_one hp0
      omega
    have exists_two : ∃ u v : Fin 3 → ℝ, ∀ x ∈ τ.erase p0, x - p0 = u ∨ x - p0 = v := by
      rcases Nat.le_iff_lt_or_eq.mp hcard' with hlt | heq
      · rcases Nat.lt_succ_iff.mp (by omega : (τ.erase p0).card < 2) with h1
        rcases Finset.card_le_one_iff_subset_singleton.mp h1 with ⟨a, ha⟩
        exact ⟨a - p0, a - p0, fun x hx => Or.inl (by rw [Finset.mem_singleton.mp (ha hx)])⟩
      · rcases Finset.card_eq_two.mp heq with ⟨a, b, _, heq2⟩
        exact ⟨a - p0, b - p0, fun x hx => by
          rw [heq2] at hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Or.inl rfl
          · exact Or.inr (by rw [Finset.mem_singleton.mp hx'])⟩
    rcases exists_two with ⟨u, v, huv⟩
    obtain ⟨n, hn, hnu, hnv⟩ := exists_ortho_two u v
    let φ : (Fin 3 → ℝ) → ℝ := fun w => n 0 * w 0 + n 1 * w 1 + n 2 * w 2
    let S : AffineSubspace ℝ (Fin 3 → ℝ) :=
      { carrier := { x | φ x = φ p0 }
        smul_vsub_vadd_mem' := fun c a b d ha hb hd => by
          change φ (c • (a -ᵥ b) +ᵥ d) = φ p0
          change φ a = φ p0 at ha
          change φ b = φ p0 at hb
          change φ d = φ p0 at hd
          simp only [vsub_eq_sub, vadd_eq_add, φ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
            smul_eq_mul] at ha hb hd ⊢
          linear_combination c * ha - c * hb + hd }
    have hsub : affineSpan ℝ (τ : Set (Fin 3 → ℝ)) ≤ S := by
      rw [affineSpan_le]
      intro x hx
      change φ x = φ p0
      by_cases hxp : x = p0
      · rw [hxp]
      · have hx' : x ∈ τ.erase p0 := Finset.mem_erase.mpr ⟨hxp, hx⟩
        rcases huv x hx' with h | h
        · have h1 : x = u + p0 := eq_add_of_sub_eq h
          rw [h1]; simp only [φ, Pi.add_apply]; linarith
        · have h1 : x = v + p0 := eq_add_of_sub_eq h
          rw [h1]; simp only [φ, Pi.add_apply]; linarith
    let P : Polynomial ℝ :=
      Polynomial.C (-(φ p0)) + Polynomial.C (n 0) * Polynomial.X +
      Polynomial.C (n 1) * Polynomial.X ^ 2 + Polynomial.C (n 2) * Polynomial.X ^ 3
    have hP_ne : P ≠ 0 := by
      intro hP
      have hn0 : n 0 = 0 := by simpa [P] using congrArg (fun q : Polynomial ℝ => q.coeff 1) hP
      have hn1 : n 1 = 0 := by simpa [P] using congrArg (fun q : Polynomial ℝ => q.coeff 2) hP
      have hn2 : n 2 = 0 := by simpa [P] using congrArg (fun q : Polynomial ℝ => q.coeff 3) hP
      exact hn (by ext k; fin_cases k <;> simp [hn0, hn1, hn2])
    have hroot : ∀ t : ℝ, (![t, t ^ 2, t ^ 3] : Fin 3 → ℝ) ∈ affineSpan ℝ (τ : Set (Fin 3 → ℝ)) →
        t ∈ P.roots.toFinset := by
      intro t ht
      have hS := hsub ht
      change φ ![t, t ^ 2, t ^ 3] = φ p0 at hS
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_pow]
      change n 0 * t + n 1 * t ^ 2 + n 2 * t ^ 3 = φ p0 at hS
      linarith
    exact (P.roots.toFinset.finite_toSet).subset hroot
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp [AffineSubspace.notMem_bot]

private theorem exists_good_t :
    ∃ t ∈ Set.Ioo (0 : ℝ) (1 / 100),
      ∀ τ ⊆ V10, τ.card ≤ 3 → (![t, t ^ 2, t ^ 3] : Fin 3 → ℝ) ∉ affineSpan ℝ (τ : Set (Fin 3 → ℝ)) := by
  let badFin := V10.powerset.filter (fun τ => τ.card ≤ 3)
  let badSet : Set ℝ := ⋃ τ ∈ badFin, { t : ℝ | (![t, t ^ 2, t ^ 3] : Fin 3 → ℝ) ∈ affineSpan ℝ (τ : Set (Fin 3 → ℝ)) }
  have hfin : badSet.Finite :=
    Set.Finite.biUnion badFin.finite_toSet fun τ hτ =>
      finite_curve_mem_affineSpan (Finset.mem_filter.mp hτ).2
  have hinf : (Set.Ioo (0 : ℝ) (1 / 100)).Infinite :=
    Set.Ioo_infinite (by norm_num)
  obtain ⟨t, htI, htBad⟩ := (hinf.sdiff hfin).nonempty
  refine ⟨t, htI, fun τ hsub hcard hmem => htBad ?_⟩
  refine Set.mem_iUnion₂.mpr ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hcard⟩, hmem⟩

private theorem midpoints_not_mem_U :
    (![0, 2, -2] : Fin 3 → ℝ) ∉ U ∧
    (![-2, 0, 2] : Fin 3 → ℝ) ∉ U ∧
    (![2, -2, 0] : Fin 3 → ℝ) ∉ U := by
  have check_not_U : ∀ (z : Fin 3 → ℤ),
      (∀ i : Fin 8, ¬ (0 ≤ dotZ (L1nZ i) z ∧ 0 ≤ dotZ (L2nZ i) z ∧ 0 ≤ dotZ (L3nZ i) z ∧
        dotZ (L1nZ i) z + dotZ (L2nZ i) z + dotZ (L3nZ i) z ≤ denomZ i)) →
      castVec z ∉ U := by
    intro z hz ⟨i, hci, hsum⟩
    have hd : (0 : ℝ) < (denomZ i : ℝ) := denom_pos_real i
    have h1 : (0 : ℤ) ≤ dotZ (L1nZ i) z := by
      have := hci.1
      simp only [L1, LinearMap.smul_apply, smul_eq_mul, one_div, dotLin_castVec] at this
      exact_mod_cast (mul_nonneg_iff_of_pos_left (inv_pos.mpr hd)).mp this
    have h2 : (0 : ℤ) ≤ dotZ (L2nZ i) z := by
      have := hci.2.1
      simp only [L2, LinearMap.smul_apply, smul_eq_mul, one_div, dotLin_castVec] at this
      exact_mod_cast (mul_nonneg_iff_of_pos_left (inv_pos.mpr hd)).mp this
    have h3 : (0 : ℤ) ≤ dotZ (L3nZ i) z := by
      have := hci.2.2
      simp only [L3, LinearMap.smul_apply, smul_eq_mul, one_div, dotLin_castVec] at this
      exact_mod_cast (mul_nonneg_iff_of_pos_left (inv_pos.mpr hd)).mp this
    have hs : dotZ (L1nZ i) z + dotZ (L2nZ i) z + dotZ (L3nZ i) z ≤ denomZ i := by
      simp only [Lsum, LinearMap.add_apply, L1, L2, L3, LinearMap.smul_apply, smul_eq_mul,
        one_div, dotLin_castVec] at hsum
      rw [← mul_add, ← mul_add, inv_mul_le_iff₀ hd, mul_one] at hsum
      exact_mod_cast hsum
    exact hz i ⟨h1, h2, h3, hs⟩
  refine ⟨?_, ?_, ?_⟩
  · convert check_not_U ![0, 2, -2] (by decide); ext k; fin_cases k <;> simp [castVec]
  · convert check_not_U ![-2, 0, 2] (by decide); ext k; fin_cases k <;> simp [castVec]
  · convert check_not_U ![2, -2, 0] (by decide); ext k; fin_cases k <;> simp [castVec]

private theorem S_not_mem_U :
    S0 ∉ U ∧ S1 ∉ U ∧ S2 ∉ U ∧ S3 ∉ U := by
  have check_not_U : ∀ (z : Fin 3 → ℤ),
      (∀ i : Fin 8, ¬ (0 ≤ dotZ (L1nZ i) z ∧ 0 ≤ dotZ (L2nZ i) z ∧ 0 ≤ dotZ (L3nZ i) z ∧
        dotZ (L1nZ i) z + dotZ (L2nZ i) z + dotZ (L3nZ i) z ≤ denomZ i)) →
      castVec z ∉ U := by
    intro z hz ⟨i, hci, hsum⟩
    have hd : (0 : ℝ) < (denomZ i : ℝ) := denom_pos_real i
    have h1 : (0 : ℤ) ≤ dotZ (L1nZ i) z := by
      have := hci.1
      simp only [L1, LinearMap.smul_apply, smul_eq_mul, one_div, dotLin_castVec] at this
      exact_mod_cast (mul_nonneg_iff_of_pos_left (inv_pos.mpr hd)).mp this
    have h2 : (0 : ℤ) ≤ dotZ (L2nZ i) z := by
      have := hci.2.1
      simp only [L2, LinearMap.smul_apply, smul_eq_mul, one_div, dotLin_castVec] at this
      exact_mod_cast (mul_nonneg_iff_of_pos_left (inv_pos.mpr hd)).mp this
    have h3 : (0 : ℤ) ≤ dotZ (L3nZ i) z := by
      have := hci.2.2
      simp only [L3, LinearMap.smul_apply, smul_eq_mul, one_div, dotLin_castVec] at this
      exact_mod_cast (mul_nonneg_iff_of_pos_left (inv_pos.mpr hd)).mp this
    have hs : dotZ (L1nZ i) z + dotZ (L2nZ i) z + dotZ (L3nZ i) z ≤ denomZ i := by
      simp only [Lsum, LinearMap.add_apply, L1, L2, L3, LinearMap.smul_apply, smul_eq_mul,
        one_div, dotLin_castVec] at hsum
      rw [← mul_add, ← mul_add, inv_mul_le_iff₀ hd, mul_one] at hsum
      exact_mod_cast hsum
    exact hz i ⟨h1, h2, h3, hs⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert check_not_U ![100, -30, -30] (by decide); ext k; fin_cases k <;> simp [S0, castVec]
  · convert check_not_U ![-30, 100, -30] (by decide); ext k; fin_cases k <;> simp [S1, castVec]
  · convert check_not_U ![-30, -30, 100] (by decide); ext k; fin_cases k <;> simp [S2, castVec]
  · convert check_not_U ![-30, -30, -30] (by decide); ext k; fin_cases k <;> simp [S3, castVec]

end OMA_mo_121899

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121899.main) := by
  intro hmain
  obtain ⟨X, hYX, hXspace, hXverts⟩ :=
    hmain 3 OMA_mo_121899.Y OMA_mo_121899.Sset OMA_mo_121899.Sset_indep OMA_mo_121899.Y_space_subset_Sset
  obtain ⟨t, ⟨ht0, ht1⟩, htAvoid⟩ := OMA_mo_121899.exists_good_t
  let p : Fin 3 → ℝ := ![t, t ^ 2, t ^ 3]
  have hp_Sset : p ∈ convexHull ℝ (OMA_mo_121899.Sset : Set (Fin 3 → ℝ)) := by
    apply OMA_mo_121899.mem_convexHull_Sset_of_bounds
    · simp [p]; linarith
    · simp [p]; nlinarith [sq_nonneg t]
    · simp [p]; nlinarith [sq_nonneg t]
    · simp [p]; nlinarith [sq_nonneg t]
  have hp_X : p ∈ X.space := hXspace.symm ▸ hp_Sset
  rw [Geometry.SimplicialComplex.mem_space_iff] at hp_X
  rcases hp_X with ⟨σ, hσ, hpσ⟩
  have hσ_ne : σ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he =>
    X.empty_notMem (he ▸ hσ)
  have hσ_sub_V10 : σ ⊆ OMA_mo_121899.V10 := by
    intro v hv
    have hv_vert : v ∈ X.vertices := X.down_closed hσ (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
    rcases hXverts hv_vert with hvY | hvS
    · have hv6 := OMA_mo_121899.Y_vertices_subset_V6 hvY
      simp only [OMA_mo_121899.V6, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv6
      rcases hv6 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [OMA_mo_121899.V10]
    · simp only [OMA_mo_121899.Sset, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hvS
      rcases hvS with rfl | rfl | rfl | rfl <;> simp [OMA_mo_121899.V10]
  have hσ_indep := X.indep hσ
  have hσ_card_le : σ.card ≤ 4 := by
    have : Nonempty σ := hσ_ne.to_subtype
    have hfr := hσ_indep.finrank_vectorSpan_add_one
    have hle : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : σ → Fin 3 → ℝ))) ≤
        Module.finrank ℝ (Fin 3 → ℝ) := Submodule.finrank_le _
    rw [Module.finrank_fin_fun] at hle
    have hcard : Fintype.card σ = σ.card := Fintype.card_coe σ
    omega
  have hσ_not_le3 : ¬ σ.card ≤ 3 := fun hle3 =>
    htAvoid σ hσ_sub_V10 hle3 (convexHull_subset_affineSpan _ hpσ)
  have hσ_card4 : σ.card = 4 := by omega
  -- Extract barycentric coordinates of p in σ and verify strictly positive
  have hpσ' := hpσ
  rw [← Subtype.range_coe (s := (σ : Set (Fin 3 → ℝ))),
    convexHull_range_eq_exists_affineCombination] at hpσ'
  rcases hpσ' with ⟨u_p, w_p, hwp0, hwp1, hwp_eq⟩
  let c : (Fin 3 → ℝ) → ℝ := fun v => ∑ x ∈ u_p, if (x : Fin 3 → ℝ) = v then w_p x else 0
  have hc_nonneg : ∀ v ∈ σ, 0 ≤ c v := fun v _ => Finset.sum_nonneg fun x hx => by
    split_ifs <;> [exact hwp0 x hx; exact le_rfl]
  have hc_sum : ∑ v ∈ σ, c v = 1 := by
    rw [Finset.sum_comm]
    calc ∑ x ∈ u_p, ∑ v ∈ σ, (if (x : Fin 3 → ℝ) = v then w_p x else 0)
        = ∑ x ∈ u_p, w_p x := Finset.sum_congr rfl fun x _ => by rw [Finset.sum_ite_eq]; simp
      _ = 1 := hwp1
  have hc_vec : ∑ v ∈ σ, c v • v = p := by
    rw [← hwp_eq, Finset.affineCombination_eq_linear_combination u_p _ w_p hwp1]
    have h1 : ∀ x ∈ u_p, w_p x • (x : Fin 3 → ℝ) =
        ∑ v ∈ σ, (if (x : Fin 3 → ℝ) = v then w_p x else 0) • v := fun x _ => by
      simp only [ite_smul, zero_smul, Finset.sum_ite_eq]; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => by rw [Finset.sum_smul]
  have hc_pos : ∀ v ∈ σ, 0 < c v := by
    intro v hv
    refine lt_of_le_of_ne (hc_nonneg v hv) ?_
    intro hcv0
    have hsum_er : ∑ u ∈ σ.erase v, c u = 1 := by
      rw [← Finset.add_sum_erase σ c hv, ← hcv0, zero_add] at hc_sum; exact hc_sum
    have hvec_er : ∑ u ∈ σ.erase v, c u • u = p := by
      rw [← Finset.add_sum_erase σ (fun u => c u • u) hv, ← hcv0, zero_smul, zero_add] at hc_vec
      exact hc_vec
    have hcm_er : (σ.erase v).centerMass c id = p := by
      rw [(σ.erase v).centerMass_eq_of_sum_1 id hsum_er]; exact hvec_er
    have hp_er : p ∈ convexHull ℝ ((σ.erase v : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
      rw [← hcm_er]
      exact Finset.centerMass_id_mem_convexHull _ (fun u hu => hc_nonneg u (Finset.erase_subset v σ hu))
        (by linarith)
    have hcard_er : (σ.erase v).card ≤ 3 := by
      have := Finset.card_erase_add_one hv; omega
    exact htAvoid (σ.erase v) (Finset.Subset.trans (Finset.erase_subset v σ) hσ_sub_V10) hcard_er
      (convexHull_subset_affineSpan _ hp_er)
  -- Now prove every q ∈ convexHull ℝ σ lies in U
  have hσ_sub_U : convexHull ℝ (σ : Set (Fin 3 → ℝ)) ⊆ OMA_mo_121899.U := by
    intro q hq
    by_contra hqU
    have hq' := hq
    rw [← Subtype.range_coe (s := (σ : Set (Fin 3 → ℝ))),
      convexHull_range_eq_exists_affineCombination] at hq'
    rcases hq' with ⟨u_q, w_q, hwq0, hwq1, hwq_eq⟩
    let d : (Fin 3 → ℝ) → ℝ := fun v => ∑ x ∈ u_q, if (x : Fin 3 → ℝ) = v then w_q x else 0
    have hd_nonneg : ∀ v ∈ σ, 0 ≤ d v := fun v _ => Finset.sum_nonneg fun x hx => by
      split_ifs <;> [exact hwq0 x hx; exact le_rfl]
    have hd_sum : ∑ v ∈ σ, d v = 1 := by
      rw [Finset.sum_comm]
      calc ∑ x ∈ u_q, ∑ v ∈ σ, (if (x : Fin 3 → ℝ) = v then w_q x else 0)
          = ∑ x ∈ u_q, w_q x := Finset.sum_congr rfl fun x _ => by rw [Finset.sum_ite_eq]; simp
        _ = 1 := hwq1
    have hd_vec : ∑ v ∈ σ, d v • v = q := by
      rw [← hwq_eq, Finset.affineCombination_eq_linear_combination u_q _ w_q hwq1]
      have h1 : ∀ x ∈ u_q, w_q x • (x : Fin 3 → ℝ) =
          ∑ v ∈ σ, (if (x : Fin 3 → ℝ) = v then w_q x else 0) • v := fun x _ => by
        simp only [ite_smul, zero_smul, Finset.sum_ite_eq]; simp
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => by rw [Finset.sum_smul]
    let γ : ℝ → Fin 3 → ℝ := fun s => (1 - s) • p + s • q
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hγ0 : γ 0 = p := by simp [γ]
    have hγ1 : γ 1 = q := by simp [γ]
    let A : Set ℝ := { s ∈ Set.Icc (0 : ℝ) 1 | γ s ∉ OMA_mo_121899.U }
    have h1A : (1 : ℝ) ∈ A := ⟨⟨zero_le_one, le_rfl⟩, show γ 1 ∉ OMA_mo_121899.U from hγ1 ▸ hqU⟩
    let s0 := sInf A
    have hs0_ge : 0 ≤ s0 := le_csInf ⟨1, h1A⟩ fun s hs => hs.1.1
    have hs0_le : s0 ≤ 1 := csInf_le ⟨0, fun s hs => hs.1.1⟩ h1A
    have hp_Uint : p ∈ OMA_mo_121899.U_int := OMA_mo_121899.small_mem_U_int ht0 ht1
    have hs0_gt0 : 0 < s0 := by
      have hnhds : γ ⁻¹' OMA_mo_121899.U_int ∈ nhds (0 : ℝ) :=
        (OMA_mo_121899.isOpen_U_int.preimage hγ_cont).mem_nhds
          (show γ 0 ∈ OMA_mo_121899.U_int from hγ0 ▸ hp_Uint)
      obtain ⟨ε, hε0, hε⟩ := Metric.mem_nhds_iff.mp hnhds
      have hle : min ε 1 ≤ s0 := by
        refine le_csInf ⟨1, h1A⟩ fun s hs => ?_
        by_contra hlt
        push Not at hlt
        have hmem : s ∈ Metric.ball (0 : ℝ) ε := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1.1]
          exact lt_of_lt_of_le hlt (min_le_left _ _)
        exact hs.2 (OMA_mo_121899.U_int_subset_U (hε hmem))
      exact lt_of_lt_of_le (lt_min hε0 zero_lt_one) hle
    have hs0_lt1 : s0 < 1 := by
      have hnhds : γ ⁻¹' OMA_mo_121899.Uᶜ ∈ nhds (1 : ℝ) :=
        ((OMA_mo_121899.isClosed_U.isOpen_compl).preimage hγ_cont).mem_nhds
          (show γ 1 ∈ OMA_mo_121899.Uᶜ from hγ1 ▸ hqU)
      obtain ⟨ε, hε0, hε⟩ := Metric.mem_nhds_iff.mp hnhds
      let s' := max (1 - ε / 2) 0
      have hs'A : s' ∈ A := by
        refine ⟨⟨le_max_right _ _, max_le (by linarith) zero_le_one⟩, hε ?_⟩
        rw [Metric.mem_ball, Real.dist_eq]
        have : s' ≥ 1 - ε / 2 := le_max_left _ _
        have : s' ≤ 1 := max_le (by linarith) zero_le_one
        rw [abs_lt]; constructor <;> linarith
      have hs0_le' : s0 ≤ s' := csInf_le ⟨0, fun s hs => hs.1.1⟩ hs'A
      have hs'_lt1 : s' < 1 := max_lt (by linarith) zero_lt_one
      exact lt_of_le_of_lt hs0_le' hs'_lt1
    have hs0_in_U : γ s0 ∈ OMA_mo_121899.U := by
      by_contra hnot
      have hnhds : γ ⁻¹' OMA_mo_121899.Uᶜ ∈ nhds s0 :=
        ((OMA_mo_121899.isClosed_U.isOpen_compl).preimage hγ_cont).mem_nhds hnot
      obtain ⟨ε, hε0, hε⟩ := Metric.mem_nhds_iff.mp hnhds
      let s' := max (s0 - ε / 2) 0
      have hs'A : s' ∈ A := by
        refine ⟨⟨le_max_right _ _, max_le (by linarith) zero_le_one⟩, hε ?_⟩
        rw [Metric.mem_ball, Real.dist_eq]
        have : s' ≥ s0 - ε / 2 := le_max_left _ _
        have : s' ≤ s0 := max_le (by linarith) hs0_ge
        rw [abs_lt]; constructor <;> linarith
      have hs'lt : s' < s0 := max_lt (by linarith) hs0_gt0
      have : s0 ≤ s' := csInf_le ⟨0, fun s hs => hs.1.1⟩ hs'A
      linarith
    have hs0_in_Y : γ s0 ∈ OMA_mo_121899.Y.space := by
      by_contra hnotY
      have hUint : γ s0 ∈ OMA_mo_121899.U_int := OMA_mo_121899.U_diff_Y_subset_U_int hs0_in_U hnotY
      have hnhds : γ ⁻¹' OMA_mo_121899.U_int ∈ nhds s0 :=
        (OMA_mo_121899.isOpen_U_int.preimage hγ_cont).mem_nhds hUint
      obtain ⟨ε, hε0, hε⟩ := Metric.mem_nhds_iff.mp hnhds
      have hle : s0 + min ε (1 - s0) ≤ s0 := by
        refine le_csInf ⟨1, h1A⟩ fun s hs => ?_
        by_contra hlt
        push Not at hlt
        by_cases hge : s0 ≤ s
        · have hmem : s ∈ Metric.ball s0 ε := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
            linarith [min_le_left ε (1 - s0)]
          exact hs.2 (OMA_mo_121899.U_int_subset_U (hε hmem))
        · push Not at hge
          have : s0 ≤ s := csInf_le ⟨0, fun _ h => h.1.1⟩ hs
          linarith
      have : 0 < min ε (1 - s0) := lt_min hε0 (by linarith)
      linarith
    rw [Geometry.SimplicialComplex.mem_space_iff] at hs0_in_Y
    rcases hs0_in_Y with ⟨f, hfY, hzf⟩
    let wz : (Fin 3 → ℝ) → ℝ := fun v => (1 - s0) * c v + s0 * d v
    have hwz_pos : ∀ v ∈ σ, 0 < wz v := fun v hv =>
      add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hc_pos v hv))
        (mul_nonneg hs0_ge (hd_nonneg v hv))
    have hwz_sum : ∑ v ∈ σ, wz v = 1 := by
      simp only [wz, Finset.sum_add_distrib, ← Finset.mul_sum, hc_sum, hd_sum]
      ring
    have hwz_vec : ∑ v ∈ σ, wz v • v = γ s0 := by
      simp only [wz, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum,
        hc_vec, hd_vec, γ]
    have hzσ : γ s0 ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)) := by
      have hcm : σ.centerMass wz id = γ s0 := by
        rw [σ.centerMass_eq_of_sum_1 id hwz_sum]; exact hwz_vec
      rw [← hcm]
      exact Finset.centerMass_id_mem_convexHull σ (fun v hv => (hwz_pos v hv).le) (by linarith)
    have hz_inter := X.inter_subset_convexHull hσ (hYX hfY) ⟨hzσ, hzf⟩
    rw [← Finset.coe_inter, ← Subtype.range_coe (s := ((σ ∩ f : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ))),
      convexHull_range_eq_exists_affineCombination] at hz_inter
    rcases hz_inter with ⟨u_z, w_z, _, hwz1, hwz_eq⟩
    let e : (Fin 3 → ℝ) → ℝ := fun v =>
      if v ∈ f then ∑ x ∈ u_z, (if (x : Fin 3 → ℝ) = v then w_z x else 0) else 0
    have he_sum : ∑ v ∈ σ, e v = 1 := by
      have hsub : ∑ v ∈ σ, e v = ∑ v ∈ σ ∩ f, e v := by
        refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
        intro v _ hv_not
        have hnf : v ∉ f := fun h => hv_not (Finset.mem_inter.mpr ⟨‹v ∈ σ›, h⟩)
        simp [e, hnf]
      rw [hsub]
      have he_eq : ∀ v ∈ σ ∩ f, e v = ∑ x ∈ u_z, (if (x : Fin 3 → ℝ) = v then w_z x else 0) :=
        fun v hv => if_pos (Finset.mem_inter.mp hv).2
      rw [Finset.sum_congr rfl he_eq, Finset.sum_comm]
      calc ∑ x ∈ u_z, ∑ v ∈ σ ∩ f, (if (x : Fin 3 → ℝ) = v then w_z x else 0)
          = ∑ x ∈ u_z, w_z x := Finset.sum_congr rfl fun x _ => by rw [Finset.sum_ite_eq]; simp
        _ = 1 := hwz1
    have he_vec : ∑ v ∈ σ, e v • v = γ s0 := by
      have hsub : ∑ v ∈ σ, e v • v = ∑ v ∈ σ ∩ f, e v • v := by
        refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
        intro v _ hv_not
        have hnf : v ∉ f := fun h => hv_not (Finset.mem_inter.mpr ⟨‹v ∈ σ›, h⟩)
        simp [e, hnf]
      rw [hsub, ← hwz_eq, Finset.affineCombination_eq_linear_combination u_z _ w_z hwz1]
      have he_eq : ∀ v ∈ σ ∩ f, e v • v =
          (∑ x ∈ u_z, (if (x : Fin 3 → ℝ) = v then w_z x else 0)) • v :=
        fun v hv => by dsimp only [e]; rw [if_pos (Finset.mem_inter.mp hv).2]
      rw [Finset.sum_congr rfl he_eq]
      have h1 : ∀ x ∈ u_z, w_z x • (x : Fin 3 → ℝ) =
          ∑ v ∈ σ ∩ f, (if (x : Fin 3 → ℝ) = v then w_z x else 0) • v := fun x _ => by
        simp only [ite_smul, zero_smul, Finset.sum_ite_eq]; simp
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => by rw [Finset.sum_smul]
    have hdiff_zero : ∀ v ∈ σ, wz v - e v = 0 := by
      intro v hv
      have hi := (affineIndependent_iff.mp hσ_indep) Finset.univ (fun x : σ => wz x - e x)
      have hsum0 : ∑ x : σ, (wz x - e x) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_coe_sort σ wz, Finset.sum_coe_sort σ e,
          hwz_sum, he_sum, sub_self]
      have hvec0 : ∑ x : σ, (wz x - e x) • (x : Fin 3 → ℝ) = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_coe_sort σ (fun v => wz v • v),
          Finset.sum_coe_sort σ (fun v => e v • v), hwz_vec, he_vec, sub_self]
      exact hi hsum0 hvec0 ⟨v, hv⟩ (Finset.mem_univ _)
    have hσ_sub_f : σ ⊆ f := by
      intro v hv
      have hev : e v = wz v := by linarith [hdiff_zero v hv]
      by_contra hnf
      have : e v = 0 := by simp [e, hnf]
      linarith [hwz_pos v hv]
    have hf_le3 : f.card ≤ 3 := by
      change f ∈ ({ t : Finset (Fin 3 → ℝ) | ∃ i : Fin 8, t ⊆ OMA_mo_121899.Ts i } \ {∅}) at hfY
      rcases hfY.1 with ⟨i, hi⟩
      have h3 : (OMA_mo_121899.Ts i).card ≤ 3 := by
        simp only [OMA_mo_121899.Ts]
        exact le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (Finset.card_le_two))
      exact le_trans (Finset.card_le_card hi) h3
    have := le_trans (Finset.card_le_card hσ_sub_f) hf_le3
    omega
  have hσ_sub_V6 : σ ⊆ OMA_mo_121899.V6 := by
    intro v hv
    have hvU : v ∈ OMA_mo_121899.U := hσ_sub_U (subset_convexHull ℝ (σ : Set (Fin 3 → ℝ)) hv)
    have hv10 := hσ_sub_V10 hv
    simp only [OMA_mo_121899.V10, Finset.mem_insert, Finset.mem_singleton] at hv10
    rcases hv10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [OMA_mo_121899.V6]
    · simp [OMA_mo_121899.V6]
    · simp [OMA_mo_121899.V6]
    · simp [OMA_mo_121899.V6]
    · simp [OMA_mo_121899.V6]
    · simp [OMA_mo_121899.V6]
    · exact absurd hvU OMA_mo_121899.S_not_mem_U.1
    · exact absurd hvU OMA_mo_121899.S_not_mem_U.2.1
    · exact absurd hvU OMA_mo_121899.S_not_mem_U.2.2.1
    · exact absurd hvU OMA_mo_121899.S_not_mem_U.2.2.2
  have mem_pair_U : ∀ {u v : Fin 3 → ℝ}, u ∈ σ → v ∈ σ →
      ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) ∈ OMA_mo_121899.U := by
    intro u v hu hv
    apply hσ_sub_U
    let w : (Fin 3 → ℝ) → ℝ := fun x => if x = u then 1 / 2 else if x = v then 1 / 2 else 0
    have hne : u ≠ v → ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)) := fun huv => by
      have hsum2 : ∑ x ∈ ({u, v} : Finset (Fin 3 → ℝ)), w x = 1 := by
        rw [Finset.sum_pair huv]; simp [w, huv.symm]; norm_num
      have h1 : (Finset.centerMass ({u, v} : Finset (Fin 3 → ℝ)) w id) =
          (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v := by
        rw [Finset.centerMass_eq_of_sum_1 _ id hsum2, Finset.sum_pair huv]
        simp [w, huv.symm]
      rw [← h1]
      exact convexHull_mono (by
        intro x hx; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption)
        (Finset.centerMass_id_mem_convexHull {u, v}
          (fun x _ => by dsimp [w]; split_ifs <;> norm_num) (by linarith))
    by_cases huv : u = v
    · subst huv
      have hadd : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u = u := by rw [← add_smul]; norm_num
      rw [hadd]
      exact subset_convexHull ℝ (σ : Set (Fin 3 → ℝ)) hu
    · exact hne huv
  by_cases h0 : OMA_mo_121899.pA' ∈ σ ∧ OMA_mo_121899.pB ∈ σ
  · have hmid : (![0, 2, -2] : Fin 3 → ℝ) = (1 / 2 : ℝ) • OMA_mo_121899.pA' + (1 / 2 : ℝ) • OMA_mo_121899.pB := by
      ext k; fin_cases k <;> norm_num [OMA_mo_121899.pA', OMA_mo_121899.pB]
    exact OMA_mo_121899.midpoints_not_mem_U.1 (hmid ▸ mem_pair_U h0.1 h0.2)
  by_cases h1 : OMA_mo_121899.pB' ∈ σ ∧ OMA_mo_121899.pC ∈ σ
  · have hmid : (![-2, 0, 2] : Fin 3 → ℝ) = (1 / 2 : ℝ) • OMA_mo_121899.pB' + (1 / 2 : ℝ) • OMA_mo_121899.pC := by
      ext k; fin_cases k <;> norm_num [OMA_mo_121899.pB', OMA_mo_121899.pC]
    exact OMA_mo_121899.midpoints_not_mem_U.2.1 (hmid ▸ mem_pair_U h1.1 h1.2)
  by_cases h2 : OMA_mo_121899.pC' ∈ σ ∧ OMA_mo_121899.pA ∈ σ
  · have hmid : (![2, -2, 0] : Fin 3 → ℝ) = (1 / 2 : ℝ) • OMA_mo_121899.pC' + (1 / 2 : ℝ) • OMA_mo_121899.pA := by
      ext k; fin_cases k <;> norm_num [OMA_mo_121899.pC', OMA_mo_121899.pA]
    exact OMA_mo_121899.midpoints_not_mem_U.2.2 (hmid ▸ mem_pair_U h2.1 h2.2)
  have pair_card : ∀ (u v : Fin 3 → ℝ), ¬ (u ∈ σ ∧ v ∈ σ) → (σ ∩ {u, v}).card ≤ 1 := by
    intro u v huv
    by_cases hu : u ∈ σ
    · have hv : v ∉ σ := fun hv => huv ⟨hu, hv⟩
      have heq : σ ∩ {u, v} = {u} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, rfl | rfl⟩; exact rfl; exact absurd hx hv
        · rintro rfl; exact ⟨hu, Or.inl rfl⟩
      rw [heq, Finset.card_singleton]
    · have hsub : σ ∩ {u, v} ⊆ {v} := by
        intro x hx; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with ⟨hx, rfl | rfl⟩
        · exact absurd hx hu
        · exact Finset.mem_singleton_self _
      exact le_trans (Finset.card_le_card hsub) (by simp)
  have hc0 := pair_card OMA_mo_121899.pA' OMA_mo_121899.pB h0
  have hc1 := pair_card OMA_mo_121899.pB' OMA_mo_121899.pC h1
  have hc2 := pair_card OMA_mo_121899.pC' OMA_mo_121899.pA h2
  have hcov : σ ⊆ (σ ∩ {OMA_mo_121899.pA', OMA_mo_121899.pB}) ∪
      ((σ ∩ {OMA_mo_121899.pB', OMA_mo_121899.pC}) ∪
       (σ ∩ {OMA_mo_121899.pC', OMA_mo_121899.pA})) := by
    intro x hx
    have hx6 := hσ_sub_V6 hx
    simp only [OMA_mo_121899.V6, Finset.mem_insert, Finset.mem_singleton] at hx6
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    rcases hx6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr ⟨hx, Or.inr rfl⟩)
    · exact Or.inl ⟨hx, Or.inr rfl⟩
    · exact Or.inr (Or.inl ⟨hx, Or.inr rfl⟩)
    · exact Or.inl ⟨hx, Or.inl rfl⟩
    · exact Or.inr (Or.inl ⟨hx, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨hx, Or.inl rfl⟩)
  have hcle := le_trans (Finset.card_le_card hcov) (le_trans (Finset.card_union_le _ _)
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  omega


