import OMAStatements.S_mo_206946
import Mathlib

open OMA.S_mo_206946

private def a0 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
private def v1 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
private def v2 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
private def v3 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2

private def V4 : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = v1 ∨ x = v2 ∨ x = v3}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    revert x y
    decide
  inv_mem' := by
    intro x hx
    revert x
    decide

private instance : DecidablePred (· ∈ V4) := by
  intro x
  change Decidable (x = 1 ∨ x = v1 ∨ x = v2 ∨ x = v3)
  infer_instance

private def χ : V4 →* (ZMod 3)ˣ where
  toFun x := if x.1 = 1 ∨ x.1 = v1 then 1 else -1
  map_one' := by decide
  map_mul' := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    change (if x * y = 1 ∨ x * y = v1 then (1 : (ZMod 3)ˣ) else -1) =
      (if x = 1 ∨ x = v1 then 1 else -1) * (if y = 1 ∨ y = v1 then 1 else -1)
    revert x y
    decide

private def π : F →* Equiv.Perm (Fin 4) :=
  FreeGroup.lift (fun n => if n = 0 then a0 else if n = 1 then v1 else 1)

private def L0 : Subgroup F := V4.comap π

private def σ0 : L0 →* Matrix.GeneralLinearGroup (Fin 1) (ZMod 3) :=
  (Units.map (Matrix.scalar (Fin 1) : ZMod 3 →+* Matrix (Fin 1) (Fin 1) (ZMod 3)).toMonoidHom).comp
    (χ.comp ((π.comp L0.subtype).codRestrict V4 (fun x => x.2)))

private lemma σ0_eq_one_iff (x : L0) : σ0 x = 1 ↔ π x.1 = 1 ∨ π x.1 = v1 := by
  have hscalar_inj : Function.Injective
      (Units.map (Matrix.scalar (Fin 1) : ZMod 3 →+* Matrix (Fin 1) (Fin 1) (ZMod 3)).toMonoidHom) := by
    intro u v h
    ext
    have h0 := congrArg (fun m : Matrix.GeneralLinearGroup (Fin 1) (ZMod 3) => m.val 0 0) h
    simpa [Matrix.scalar] using h0
  rw [← map_one (Units.map (Matrix.scalar (Fin 1) : ZMod 3 →+* Matrix (Fin 1) (Fin 1) (ZMod 3)).toMonoidHom)]
  change Units.map (Matrix.scalar (Fin 1) : ZMod 3 →+* Matrix (Fin 1) (Fin 1) (ZMod 3)).toMonoidHom (χ ⟨π x.1, x.2⟩) =
    Units.map (Matrix.scalar (Fin 1) : ZMod 3 →+* Matrix (Fin 1) (Fin 1) (ZMod 3)).toMonoidHom 1 ↔ _
  rw [hscalar_inj.eq_iff]
  change (if π x.1 = 1 ∨ π x.1 = v1 then (1 : (ZMod 3)ˣ) else -1) = 1 ↔ _
  split_ifs with h
  · simp [h]
  · simp only [h]
    decide

private lemma act_σ0_one {x : L0} (hx : π x.1 = 1 ∨ π x.1 = v1) (w : Fin 1 → ZMod 3) :
    act σ0 x w = w := by
  have h1 : σ0 x = 1 := (σ0_eq_one_iff x).2 hx
  simp [act, h1]

private lemma act_σ0_neg_one {x : L0} (hx : ¬ (π x.1 = 1 ∨ π x.1 = v1)) (w : Fin 1 → ZMod 3) :
    act σ0 x w = -w := by
  have hχ : χ ⟨π x.1, x.2⟩ = -1 := by
    change (if π x.1 = 1 ∨ π x.1 = v1 then (1 : (ZMod 3)ˣ) else -1) = -1
    rw [if_neg hx]
  have hσ : (σ0 x).val = -1 := by
    change ((Units.map (Matrix.scalar (Fin 1) : ZMod 3 →+* Matrix (Fin 1) (Fin 1) (ZMod 3)).toMonoidHom) (χ ⟨π x.1, x.2⟩)).val = -1
    rw [hχ]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.scalar]
  simp [act, hσ, Matrix.neg_mulVec, Matrix.one_mulVec]

private lemma π_mul_mem_kerχ {a b : Equiv.Perm (Fin 4)}
    (ha : a = 1 ∨ a = v1) (hb : b = 1 ∨ b = v1) : a * b = 1 ∨ a * b = v1 := by
  revert a b; decide

private lemma π_inv_mem_kerχ {a : Equiv.Perm (Fin 4)}
    (ha : a = 1 ∨ a = v1) : a⁻¹ = 1 ∨ a⁻¹ = v1 := by
  revert a; decide

private lemma π_conj_neg_mem_kerχ {a b : Equiv.Perm (Fin 4)}
    (haV : a ∈ V4) (ha : ¬ (a = 1 ∨ a = v1)) (hb : b = 1 ∨ b = v1) :
    a * b * a⁻¹ = 1 ∨ a * b * a⁻¹ = v1 := by
  revert a b; decide

private lemma π_mul_neg_mem_nkerχ {a b : Equiv.Perm (Fin 4)}
    (haV : a ∈ V4) (ha : ¬ (a = 1 ∨ a = v1)) (hb : b = 1 ∨ b = v1) :
    ¬ (a * b = 1 ∨ a * b = v1) := by
  revert a b; decide

private lemma mem_M_pow_three {x : L0} (hx : π x.1 = 1 ∨ π x.1 = v1) :
    x.1 ^ 3 ∈ M σ0 := by
  refine ⟨L0.pow_mem x.2 3, fun f hf => ?_⟩
  have h2 : f (x * x) = f x + f x := by
    rw [hf x x, act_σ0_one hx]
  have hx2 : π (x * x).1 = 1 ∨ π (x * x).1 = v1 := by
    change π (x.1 * x.1) = 1 ∨ π (x.1 * x.1) = v1
    rw [map_mul]
    exact π_mul_mem_kerχ hx hx
  have h3 : x ^ 3 = x * x * x := by simp [pow_succ]
  have h_eq : (⟨x.1 ^ 3, L0.pow_mem x.2 3⟩ : L0) = x ^ 3 := rfl
  rw [h_eq, h3, hf (x * x) x, act_σ0_one hx2, h2]
  ext i
  fin_cases i
  have h30 : (3 : ZMod 3) = 0 := rfl
  change f x 0 + f x 0 + f x 0 = 0
  have : f x 0 + f x 0 + f x 0 = 3 * f x 0 := by ring
  rw [this, h30, zero_mul]

private lemma mem_M_comm {y n : L0} (hy : π y.1 = 1 ∨ π y.1 = v1)
    (hn : π n.1 = 1 ∨ π n.1 = v1) :
    y.1 * n.1 * y.1⁻¹ * n.1⁻¹ ∈ M σ0 := by
  have hyi : π (y⁻¹).1 = 1 ∨ π (y⁻¹).1 = v1 := by
    change π y.1⁻¹ = 1 ∨ π y.1⁻¹ = v1
    rw [map_inv]
    exact π_inv_mem_kerχ hy
  have hyn : π (y * n).1 = 1 ∨ π (y * n).1 = v1 := by
    change π (y.1 * n.1) = 1 ∨ π (y.1 * n.1) = v1
    rw [map_mul]
    exact π_mul_mem_kerχ hy hn
  have hyni : π (y * n * y⁻¹).1 = 1 ∨ π (y * n * y⁻¹).1 = v1 := by
    change π (y.1 * n.1 * y.1⁻¹) = 1 ∨ π (y.1 * n.1 * y.1⁻¹) = v1
    rw [map_mul]
    exact π_mul_mem_kerχ hyn hyi
  refine ⟨L0.mul_mem (L0.mul_mem (L0.mul_mem y.2 n.2) (L0.inv_mem y.2)) (L0.inv_mem n.2),
    fun f hf => ?_⟩
  have h1 : f 1 = 0 := by
    have h := hf 1 1
    rw [mul_one, act_σ0_one (Or.inl (map_one π))] at h
    exact add_left_cancel (a := f 1) (by simpa [add_zero] using h.symm)
  have hfy : f y + f y⁻¹ = 0 := by
    rw [← act_σ0_one hy (f y⁻¹), ← hf y y⁻¹, mul_inv_cancel, h1]
  have hfn : f n + f n⁻¹ = 0 := by
    rw [← act_σ0_one hn (f n⁻¹), ← hf n n⁻¹, mul_inv_cancel, h1]
  have h_eq : (⟨y.1 * n.1 * y.1⁻¹ * n.1⁻¹,
    L0.mul_mem (L0.mul_mem (L0.mul_mem y.2 n.2) (L0.inv_mem y.2)) (L0.inv_mem n.2)⟩ : L0) =
    y * n * y⁻¹ * n⁻¹ := rfl
  rw [h_eq, hf (y * n * y⁻¹) n⁻¹, act_σ0_one hyni, hf (y * n) y⁻¹, act_σ0_one hyn,
    hf y n, act_σ0_one hy]
  have : f y + f n + f y⁻¹ + f n⁻¹ = (f y + f y⁻¹) + (f n + f n⁻¹) := by abel
  rw [this, hfy, hfn, add_zero]

private lemma mem_M_conj_mul {z n : L0} (hz : ¬ (π z.1 = 1 ∨ π z.1 = v1))
    (hn : π n.1 = 1 ∨ π n.1 = v1) :
    z.1 * n.1 * z.1⁻¹ * n.1 ∈ M σ0 := by
  have hznz : π (z * n * z⁻¹).1 = 1 ∨ π (z * n * z⁻¹).1 = v1 := by
    change π (z.1 * n.1 * z.1⁻¹) = 1 ∨ π (z.1 * n.1 * z.1⁻¹) = v1
    rw [map_mul, map_mul, map_inv]
    exact π_conj_neg_mem_kerχ z.2 hz hn
  have hzn : ¬ (π (z * n).1 = 1 ∨ π (z * n).1 = v1) := by
    change ¬ (π (z.1 * n.1) = 1 ∨ π (z.1 * n.1) = v1)
    rw [map_mul]
    exact π_mul_neg_mem_nkerχ z.2 hz hn
  refine ⟨L0.mul_mem (L0.mul_mem (L0.mul_mem z.2 n.2) (L0.inv_mem z.2)) n.2, fun f hf => ?_⟩
  have h1 : f 1 = 0 := by
    have h := hf 1 1
    rw [mul_one, act_σ0_one (Or.inl (map_one π))] at h
    exact add_left_cancel (a := f 1) (by simpa [add_zero] using h.symm)
  have hfz : f z + act σ0 z (f z⁻¹) = 0 := by
    rw [← hf z z⁻¹, mul_inv_cancel, h1]
  have h_eq : (⟨z.1 * n.1 * z.1⁻¹ * n.1,
    L0.mul_mem (L0.mul_mem (L0.mul_mem z.2 n.2) (L0.inv_mem z.2)) n.2⟩ : L0) =
    z * n * z⁻¹ * n := rfl
  rw [h_eq, hf (z * n * z⁻¹) n, act_σ0_one hznz, hf (z * n) z⁻¹, act_σ0_neg_one hzn,
    hf z n, act_σ0_neg_one hz]
  have hfz' : f z + -f z⁻¹ = 0 := by
    rwa [act_σ0_neg_one hz] at hfz
  have hfz_eq : f z⁻¹ = f z := by
    have := congrArg (· + f z⁻¹) hfz'
    simpa using this.symm
  rw [hfz_eq]
  abel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206946.main) := by
  intro hmain
  have hp : Nat.Prime 3 := by decide
  have hfin : L0.FiniteIndex := by
    have hfinQ : Finite (Equiv.Perm (Fin 4) ⧸ V4) := inferInstance
    let φ : F ⧸ L0 → Equiv.Perm (Fin 4) ⧸ V4 :=
      Quotient.lift (fun g => QuotientGroup.mk (π g)) (fun a b hab => by
        have hab' : a⁻¹ * b ∈ L0 := QuotientGroup.leftRel_apply.1 hab
        change π (a⁻¹ * b) ∈ V4 at hab'
        rw [map_mul, map_inv] at hab'
        exact QuotientGroup.eq.2 hab')
    have hinj : Function.Injective φ := by
      rintro ⟨a⟩ ⟨b⟩ h
      apply QuotientGroup.eq.2
      change π (a⁻¹ * b) ∈ V4
      rw [map_mul, map_inv]
      exact QuotientGroup.eq.1 h
    have : Finite (F ⧸ L0) := Finite.of_injective φ hinj
    exact Subgroup.finiteIndex_of_finite_quotient
  have hirr : IsIrred σ0 := by
    refine ⟨Nat.zero_lt_one, fun W _ => ?_⟩
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · right
      rw [eq_top_iff]
      intro u _
      obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      have hw0' : w 0 ≠ 0 := fun h0 => hw0 (funext fun i => by fin_cases i; exact h0)
      have hsmul : ((u 0 * (w 0)⁻¹) • w) = u := by
        ext i; fin_cases i
        simp [mul_assoc, inv_mul_cancel₀ hw0']
      rw [← hsmul]
      exact W.smul_mem _ hwW
  refine hmain 3 1 L0 σ0 hp hfin hirr ?_
  let a : F := FreeGroup.of 0
  refine ⟨a, ?_⟩
  let H : Subgroup F := Subgroup.closure (M σ0 ∪ {a})
  have haH : a ∈ H := Subgroup.subset_closure (Or.inr rfl)
  have hv1_mem : FreeGroup.of 1 ∈ L0 := by
    change π (FreeGroup.of 1) ∈ V4
    simp [π]
    right; left; rfl
  let y1_L : L0 := ⟨FreeGroup.of 1, hv1_mem⟩
  have hy1_π : π y1_L.1 = v1 := by simp [y1_L, π]
  let y1 : F := y1_L.1 ^ 3
  have hy1_mem_M : y1 ∈ M σ0 := mem_M_pow_three (Or.inr hy1_π)
  have hy1H : y1 ∈ H := Subgroup.subset_closure (Or.inl hy1_mem_M)
  have hy1_π3 : π y1 = v1 := by
    change π (y1_L.1 ^ 3) = v1
    rw [map_pow, hy1_π]
    decide
  have hy1_L3 : y1 ∈ L0 := by
    change π y1 ∈ V4
    rw [hy1_π3]
    right; left; rfl
  let y2 : F := a * y1 * a⁻¹
  have hy2H : y2 ∈ H := H.mul_mem (H.mul_mem haH hy1H) (H.inv_mem haH)
  have hy2_π : π y2 = v3 := by
    change π (a * y1 * a⁻¹) = v3
    rw [map_mul, map_mul, map_inv, hy1_π3]
    have ha_π : π a = a0 := by simp [a, π]
    rw [ha_π]
    decide
  have hy2_L : y2 ∈ L0 := by
    change π y2 ∈ V4
    rw [hy2_π]
    right; right; right; rfl
  have hy2_not : ¬ (π y2 = 1 ∨ π y2 = v1) := by
    rw [hy2_π]
    decide
  have hker_sub : ∀ n : F, π n = 1 → n ∈ H := by
    intro n hn_ker
    have hn_L : n ∈ L0 := by change π n ∈ V4; rw [hn_ker]; exact V4.one_mem
    let m := a⁻¹ * n * a
    have hm_ker : π m = 1 := by
      change π (a⁻¹ * n * a) = 1
      simp [map_mul, map_inv, hn_ker]
    have hm_L : m ∈ L0 := by change π m ∈ V4; rw [hm_ker]; exact V4.one_mem
    have hcomm_M : y1 * m * y1⁻¹ * m⁻¹ ∈ M σ0 :=
      mem_M_comm (y := ⟨y1, hy1_L3⟩) (n := ⟨m, hm_L⟩)
        (Or.inr hy1_π3) (Or.inl hm_ker)
    have hcomm_H : y1 * m * y1⁻¹ * m⁻¹ ∈ H := Subgroup.subset_closure (Or.inl hcomm_M)
    have hconj_H : a * (y1 * m * y1⁻¹ * m⁻¹) * a⁻¹ ∈ H :=
      H.mul_mem (H.mul_mem haH hcomm_H) (H.inv_mem haH)
    have hconj_eq : a * (y1 * m * y1⁻¹ * m⁻¹) * a⁻¹ = y2 * n * y2⁻¹ * n⁻¹ := by
      simp [y2, m, mul_assoc]
    rw [hconj_eq] at hconj_H
    have hcmul_M : y2 * n * y2⁻¹ * n ∈ M σ0 :=
      mem_M_conj_mul (z := ⟨y2, hy2_L⟩) (n := ⟨n, hn_L⟩) hy2_not (Or.inl hn_ker)
    have hcmul_H : y2 * n * y2⁻¹ * n ∈ H := Subgroup.subset_closure (Or.inl hcmul_M)
    have hinv2_H : (y2 * n * y2⁻¹ * n)⁻¹ * (y2 * n * y2⁻¹ * n⁻¹) ∈ H :=
      H.mul_mem (H.inv_mem hcmul_H) hconj_H
    have hinv2_eq : (y2 * n * y2⁻¹ * n)⁻¹ * (y2 * n * y2⁻¹ * n⁻¹) = (n ^ 2)⁻¹ := by
      group
    rw [hinv2_eq] at hinv2_H
    have hn2_H : n ^ 2 ∈ H := H.inv_mem_iff.1 hinv2_H
    have hn3_M : n ^ 3 ∈ M σ0 :=
      mem_M_pow_three (x := ⟨n, hn_L⟩) (Or.inl hn_ker)
    have hn3_H : n ^ 3 ∈ H := Subgroup.subset_closure (Or.inl hn3_M)
    have hn_eq : n = n ^ 3 * (n ^ 2)⁻¹ := by group
    rw [hn_eq]
    exact H.mul_mem hn3_H (H.inv_mem hn2_H)
  have hof_mem : ∀ k : ℕ, FreeGroup.of k ∈ H := by
    intro k
    rcases k with _ | _ | k
    · exact haH
    · have h1_2 : π ((FreeGroup.of 1) ^ 2) = 1 := by
        rw [map_pow]
        have : π (FreeGroup.of 1) = v1 := by simp [π]
        rw [this]
        decide
      have h1_2H : (FreeGroup.of 1) ^ 2 ∈ H := hker_sub _ h1_2
      have h1_eq : FreeGroup.of 1 = y1 * ((FreeGroup.of 1) ^ 2)⁻¹ := by
        change FreeGroup.of 1 = FreeGroup.of 1 ^ 3 * (FreeGroup.of 1 ^ 2)⁻¹
        group
      rw [h1_eq]
      exact H.mul_mem hy1H (H.inv_mem h1_2H)
    · apply hker_sub
      simp [π]
  have h_all : ∀ x : F, x ∈ H := by
    intro x
    induction x using FreeGroup.induction_on with
    | C1 => exact H.one_mem
    | of k => exact hof_mem k
    | inv_of k => exact H.inv_mem (hof_mem k)
    | mul x y hx hy => exact H.mul_mem hx hy
  rw [eq_top_iff]
  intro x _
  exact h_all x
