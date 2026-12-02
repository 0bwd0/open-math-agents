import OMAStatements.S_mo_143577
import Mathlib

noncomputable section

namespace OMA.Aux143577

def Gp : Type := ℝ × ℤ

def mk (a : ℝ) (k : ℤ) : Gp := (a, k)
def fa (p : Gp) : ℝ := Prod.fst (α := ℝ) (β := ℤ) p
def fk (p : Gp) : ℤ := Prod.snd (α := ℝ) (β := ℤ) p

@[simp] theorem fa_mk (a : ℝ) (k : ℤ) : fa (mk a k) = a := rfl
@[simp] theorem fk_mk (a : ℝ) (k : ℤ) : fk (mk a k) = k := rfl
theorem eta (p : Gp) : mk (fa p) (fk p) = p := rfl
theorem gext {p q : Gp} (h1 : fa p = fa q) (h2 : fk p = fk q) : p = q := by
  rw [← eta p, ← eta q, h1, h2]

instance : Mul Gp := ⟨fun p q => mk (fa p + (2 : ℝ) ^ (fk p) * fa q) (fk p + fk q)⟩
instance : One Gp := ⟨mk 0 0⟩
instance : Inv Gp := ⟨fun p => mk (-((2 : ℝ) ^ (-fk p) * fa p)) (-fk p)⟩

@[simp] theorem fa_mul (p q : Gp) : fa (p * q) = fa p + (2 : ℝ) ^ (fk p) * fa q := rfl
@[simp] theorem fk_mul (p q : Gp) : fk (p * q) = fk p + fk q := rfl
@[simp] theorem fa_one : fa 1 = 0 := rfl
@[simp] theorem fk_one : fk 1 = 0 := rfl
@[simp] theorem fa_inv (p : Gp) : fa p⁻¹ = -((2 : ℝ) ^ (-fk p) * fa p) := rfl
@[simp] theorem fk_inv (p : Gp) : fk p⁻¹ = -fk p := rfl

instance : Group Gp := Group.ofLeftAxioms
  (fun p q r => gext (by simp [zpow_add₀ (two_ne_zero (α := ℝ))]; ring) (by simp [add_assoc]))
  (fun p => gext (by simp) (by simp))
  (fun p => gext (by simp) (by simp))

instance : TopologicalSpace Gp := inferInstanceAs (TopologicalSpace (ℝ × ℤ))
instance : T2Space Gp := inferInstanceAs (T2Space (ℝ × ℤ))
instance : LocallyCompactSpace Gp := inferInstanceAs (LocallyCompactSpace (ℝ × ℤ))

theorem cont_fa : Continuous fa := continuous_fst
theorem cont_fk : Continuous fk := continuous_snd
theorem cont_mk {X : Type*} [TopologicalSpace X] {f : X → ℝ} {g : X → ℤ} (hf : Continuous f)
    (hg : Continuous g) : Continuous (fun x => mk (f x) (g x)) := hf.prodMk hg

theorem cont_pow2 : Continuous (fun k : ℤ => (2 : ℝ) ^ k) := continuous_of_discreteTopology

instance : IsTopologicalGroup Gp where
  continuous_mul := by
    have : (fun p : Gp × Gp => p.1 * p.2) =
        fun p => mk (fa p.1 + (2 : ℝ) ^ (fk p.1) * fa p.2) (fk p.1 + fk p.2) := rfl
    rw [this]
    refine cont_mk ?_ ?_
    · exact (cont_fa.comp continuous_fst).add
        ((cont_pow2.comp (cont_fk.comp continuous_fst)).mul (cont_fa.comp continuous_snd))
    · exact (cont_fk.comp continuous_fst).add (cont_fk.comp continuous_snd)
  continuous_inv := by
    have : (fun p : Gp => p⁻¹) = fun p => mk (-((2 : ℝ) ^ (-fk p) * fa p)) (-fk p) := rfl
    rw [this]
    exact cont_mk ((cont_pow2.comp cont_fk.neg).mul cont_fa).neg cont_fk.neg

theorem not_discrete : ¬ DiscreteTopology Gp := by
  intro hd
  have ho : IsOpen ((fun a : ℝ => mk a 0) ⁻¹' {mk 0 0}) :=
    (isOpen_discrete _).preimage (cont_mk continuous_id continuous_const)
  rw [Metric.isOpen_iff] at ho
  obtain ⟨ε, hε, hball⟩ := ho 0 rfl
  have : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  have h2 := hball this
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at h2
  have := congrArg fa h2
  simp at this
  linarith

def f : Multiplicative ℤ →* Gp where
  toFun n := mk (((Multiplicative.toAdd n : ℤ)) : ℝ) 0
  map_one' := gext (by simp) (by simp)
  map_mul' a b := gext (by simp) (by simp)

theorem f_inj : Function.Injective f := by
  intro a b h
  have := congrArg fa h
  simpa [f] using this

def H : Subgroup Gp := f.range

theorem mem_H (p : Gp) : p ∈ H ↔ fk p = 0 ∧ fa p ∈ Set.range ((↑) : ℤ → ℝ) := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨rfl, ⟨Multiplicative.toAdd n, rfl⟩⟩
  · rintro ⟨h1, ⟨n, hn⟩⟩
    exact ⟨Multiplicative.ofAdd n, gext (by simp [f, hn]) (by simp [f, h1])⟩

theorem H_closed : IsClosed (H : Set Gp) := by
  have : (H : Set Gp) = {p | fk p = 0} ∩ fa ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
    ext p; exact mem_H p
  rw [this]
  exact (isClosed_eq cont_fk continuous_const).inter (Real.isClosed_range_intCast.preimage cont_fa)

theorem H_discrete : DiscreteTopology H := by
  apply discreteTopology_of_isOpen_singleton_one
  have : ({1} : Set H) = Subtype.val ⁻¹' (fa ⁻¹' Set.Ioo (-1/2 : ℝ) (1/2)) := by
    ext ⟨p, hp⟩
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_Ioo]
    constructor
    · intro h
      have : p = 1 := congrArg Subtype.val h
      subst this
      norm_num
    · rintro ⟨h1, h2⟩
      apply Subtype.ext
      obtain ⟨hk, ⟨n, hn⟩⟩ := (mem_H p).1 hp
      rw [← hn] at h1 h2
      have h3 : n = 0 := by
        have a1 : (-1 : ℝ) < 2 * n := by linarith
        have a2 : (2 * n : ℝ) < 1 := by linarith
        have b1 : (-1 : ℤ) < 2 * n := by exact_mod_cast a1
        have b2 : 2 * n < (1 : ℤ) := by exact_mod_cast a2
        omega
      exact gext (by simp [← hn, h3]) (by simp [hk])
  rw [this]
  exact (isOpen_Ioo.preimage cont_fa).preimage continuous_subtype_val

theorem H_infinite : Infinite H :=
  Infinite.of_injective (fun n => (⟨f n, ⟨n, rfl⟩⟩ : H)) (fun a b h => f_inj (congrArg Subtype.val h))

theorem conj_f (x : Gp) (c : ℝ) : x * mk c 0 * x⁻¹ = mk ((2 : ℝ) ^ (fk x) * c) 0 := by
  apply gext
  · simp only [fa_mul, fk_mul, fa_mk, fk_mk, fa_inv, add_zero]
    rw [mul_neg, ← mul_assoc, ← zpow_add₀ (two_ne_zero (α := ℝ))]
    simp
  · simp

theorem commens (x : Gp) : (H.map (MulAut.conj x).toMonoidHom).relIndex H ≠ 0 := by
  rw [H, ← Subgroup.index_comap]
  let j : ℕ := (fk x).toNat
  have hle : AddSubgroup.toSubgroup (AddSubgroup.zmultiples ((2 : ℤ) ^ j)) ≤
      (f.range.map (MulAut.conj x).toMonoidHom).comap f := by
    intro n hn
    change Multiplicative.toAdd n ∈ AddSubgroup.zmultiples _ at hn
    rw [AddSubgroup.mem_zmultiples_iff] at hn
    obtain ⟨m, hm⟩ := hn
    rw [Subgroup.mem_comap, Subgroup.mem_map]
    refine ⟨f (Multiplicative.ofAdd ((2 : ℤ) ^ (j - fk x).toNat * m)), ⟨_, rfl⟩, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    show x * mk _ 0 * x⁻¹ = mk _ 0
    rw [conj_f]
    have key : (2 : ℝ) ^ (fk x) * (2 : ℝ) ^ ((j : ℤ) - fk x).toNat = (2 : ℝ) ^ j := by
      rw [← zpow_natCast (2 : ℝ) ((j : ℤ) - fk x).toNat, ← zpow_add₀ (two_ne_zero (α := ℝ)),
        ← zpow_natCast]
      congr 1
      omega
    congr 1
    rw [← hm, smul_eq_mul, toAdd_ofAdd]
    push_cast
    rw [← mul_assoc, key]
    ring
  intro h0
  have hd := Subgroup.index_dvd_of_le hle
  rw [h0, AddSubgroup.index_toSubgroup, Int.index_zmultiples] at hd
  simp at hd

theorem not_idf : ¬ OMA.S_mo_143577.InDiscreteFactor H := by
  rintro ⟨A, B, _, _, _, _, _, _, _, hBnd, _, e, _, _, hH⟩
  apply hBnd
  have hB : ∀ b : B, b = 1 := by
    intro b
    have h1 : (e (mk 1 0)).2 = 1 := hH (mk 1 0) ((mem_H _).2 ⟨rfl, ⟨1, by simp⟩⟩)
    have hcomm : ∀ β : B, fk (e.symm (1, β)) = 0 := by
      intro β
      have hc : e.symm (1, β) * mk 1 0 = mk 1 0 * e.symm (1, β) := by
        apply e.injective
        rw [map_mul, map_mul, e.apply_symm_apply]
        ext
        · simp
        · simp [h1]
      have := congrArg fa hc
      simp only [fa_mul, fa_mk, fk_mk, zpow_zero, one_mul, mul_one] at this
      have h2 : (2 : ℝ) ^ (fk (e.symm (1, β))) = 1 := by linarith
      rwa [zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)] at h2
    let m := e.symm (1, b)
    let t : Gp := mk 0 1
    let n := e.symm ((e t).1, 1)
    have hn : t = n * e.symm (1, (e t).2) := by
      apply e.injective
      rw [map_mul, e.apply_symm_apply, e.apply_symm_apply]
      ext <;> simp
    have hfn : fk n = 1 := by
      have := congrArg fk hn
      simp only [fk_mul, hcomm, add_zero] at this
      exact this.symm
    have hmn : n * m = m * n := by
      apply e.injective
      rw [map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply]
      ext <;> simp
    have hfm : fk m = 0 := hcomm b
    have hfa := congrArg fa hmn
    simp only [fa_mul, hfn, hfm, zpow_zero, one_mul, zpow_one] at hfa
    have hfa0 : fa m = 0 := by linarith
    have hm1 : m = 1 := gext (by simp [hfa0]) (by simp [hfm])
    have : e m = e 1 := by rw [hm1]
    rw [e.apply_symm_apply, map_one] at this
    exact congrArg Prod.snd this
  have : Subsingleton B := ⟨fun a c => (hB a).trans (hB c).symm⟩
  infer_instance

theorem not_comm (N : Subgroup Gp) (hN : N.Normal) : ¬ H.Commensurable N := by
  rintro ⟨h1, h2⟩
  have h2' : (N.comap f).index ≠ 0 := by rw [Subgroup.index_comap]; exact h2
  have : (N.comap f).Normal := Subgroup.normal_of_isMulCommutative _
  set d := (N.comap f).index with hd
  have hdpos : 1 ≤ d := Nat.one_le_iff_ne_zero.2 h2'
  have hmem : mk (d : ℝ) 0 ∈ N := by
    have := Subgroup.pow_index_mem (N.comap f) (Multiplicative.ofAdd (1 : ℤ))
    rw [Subgroup.mem_comap] at this
    have e1 : f (Multiplicative.ofAdd (1 : ℤ) ^ (N.comap f).index) = mk (d : ℝ) 0 :=
      gext (by simp [f, hd]) (by simp [f])
    rwa [e1] at this
  let y : ℕ → Gp := fun j => mk ((2 : ℝ) ^ (-(d + j : ℤ)) * d) 0
  have hy : ∀ j, y j ∈ N := by
    intro j
    have := hN.conj_mem _ hmem (mk 0 (-(d + j : ℤ)))
    rw [conj_f] at this
    exact this
  have hfin : Finite (N ⧸ H.subgroupOf N) := Subgroup.index_ne_zero_iff_finite.1 h1
  obtain ⟨i, j, hij, hg⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun j : ℕ => (QuotientGroup.mk (⟨y j, hy j⟩ : N) : N ⧸ H.subgroupOf N))
  have key : ∀ i j : ℕ, i < j → (y i)⁻¹ * y j ∈ H → False := by
    intro i j hlt hm
    obtain ⟨-, ⟨z, hz⟩⟩ := (mem_H _).1 hm
    simp only [y, fa_mul, fa_inv, fk_inv, fk_mk, fa_mk, neg_zero, zpow_zero, one_mul] at hz
    have hp : (0 : ℝ) < 2 ^ (-(d + j : ℤ)) := by positivity
    have hlt' : (2 : ℝ) ^ (-(d + j : ℤ)) < 2 ^ (-(d + i : ℤ)) := by
      apply zpow_lt_zpow_right₀ (by norm_num)
      omega
    have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
    have hz1 : (z : ℝ) < 0 := by rw [hz]; nlinarith
    have hbound : (2 : ℝ) ^ (-(d + i : ℤ)) * d < 1 := by
      have h3 : (2 : ℝ) ^ (-(d + i : ℤ)) ≤ 2 ^ (-(d : ℤ)) := by
        apply zpow_le_zpow_right₀ (by norm_num)
        omega
      have h4 : (d : ℝ) < 2 ^ (d : ℤ) := by
        rw [zpow_natCast]; exact_mod_cast Nat.lt_two_pow_self
      have h5 : (2 : ℝ) ^ (-(d : ℤ)) * 2 ^ (d : ℤ) = 1 := by
        rw [← zpow_add₀ (two_ne_zero (α := ℝ))]; simp
      have h6 : (0 : ℝ) < 2 ^ (-(d : ℤ)) := by positivity
      nlinarith
    have hz2 : (-1 : ℝ) < z := by rw [hz]; nlinarith
    have a1 : (z : ℤ) < 0 := by exact_mod_cast hz1
    have a2 : (-1 : ℤ) < z := by exact_mod_cast hz2
    omega
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at hg
  rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt hg
  · apply key j i hlt
    have := H.inv_mem hg
    simpa using this

end OMA.Aux143577

open OMA.Aux143577 in
theorem OMA.solution : type_of% @OMA.S_mo_143577.main :=
  ⟨Gp, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, not_discrete,
    H, H_closed, H_discrete, H_infinite, commens, not_comm, not_idf⟩

end
