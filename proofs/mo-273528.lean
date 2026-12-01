import OMAStatements.S_mo_273528

open Filter OMA.S_mo_273528
open scoped Topology

namespace OMA.X_mo_273528

abbrev GroupFor (A : Type) := A × (A → ℤˣ)

noncomputable def signCast : ℤˣ →* Kˣ := Units.map (Int.castRingHom K).toMonoidHom

variable {A : Type} [CommGroup A] [Fintype A]

noncomputable def term (p : A × Character A) : Character (GroupFor A) where
  toFun v := p.2 v.1 * signCast (v.2 p.1)
  map_one' := by simp
  map_mul' u v := by simp [mul_mul_mul_comm]

lemma term_inj : Function.Injective (term (A := A)) := by
  classical
  rintro ⟨i, χ⟩ ⟨j, ρ⟩ hab
  have hχ : χ = ρ := by
    ext1 x
    simpa [term] using DFunLike.congr_fun hab (x, 1)
  subst ρ
  have hij : i = j := by
    by_contra hn
    let v : A → ℤˣ := fun k => if k = i then -1 else 1
    have h := congrArg Units.val (DFunLike.congr_fun hab (1, v))
    norm_num [term, v, Ne.symm hn, signCast] at h
  subst j
  rfl

noncomputable def supportSet (A : Type) [CommGroup A] [Fintype A] :
    Finset (Character (GroupFor A)) := by
  classical
  let := Fintype.ofFinite (Character A)
  exact Finset.univ.map ⟨term, term_inj⟩

lemma term_mem (p : A × Character A) : term p ∈ supportSet A := by
  classical
  let := Fintype.ofFinite (Character A)
  exact Finset.mem_map.mpr ⟨p, Finset.mem_univ _, rfl⟩

lemma card_support : (supportSet A).card = (Fintype.card A)^2 := by
  classical
  let := Fintype.ofFinite (Character A)
  have hc : Fintype.card (Character A) = Fintype.card A := by
    simpa only [Nat.card_eq_fintype_card] using CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A K
  simp [supportSet, hc, pow_two]

lemma generates : Subgroup.closure (supportSet A : Set (Character (GroupFor A))) = ⊤ := by
  classical
  let H := Subgroup.closure (supportSet A : Set (Character (GroupFor A)))
  let e := CommGroup.subgroupOrderIsoSubgroupMonoidHom (GroupFor A) K
  have hH : e.symm (OrderDual.toDual H) = ⊥ := by
    apply le_antisymm _ bot_le
    intro g hg
    have h := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_symm_iff K H g).mp hg
    have hterm (p : A × Character A) : term p g = 1 := h _ (Subgroup.subset_closure (term_mem p))
    have hy (j : A) : g.2 j = 1 := by
      rcases Int.units_eq_one_or (g.2 j) with hgj | hgj
      · exact hgj
      · have hz := congrArg Units.val (hterm (j,1))
        norm_num [term, signCast, hgj] at hz
    have hx : g.1 = 1 := by
      apply (CommGroup.forall_apply_eq_apply_iff A (M := K)).mp
      intro χ
      simpa [term, hy] using hterm (1,χ)
    exact Prod.ext hx (funext hy)
  have hh := congrArg e hH
  change H = ⊤
  have htop : OrderDual.toDual H = ⊥ := by simpa only [e.apply_symm_apply, e.map_bot] using hh
  exact htop

lemma stable (σ : K ≃ₐ[ℚ] K) {f : Character (GroupFor A)} (hf : f ∈ supportSet A) :
    conjugate σ f ∈ supportSet A := by
  classical
  obtain ⟨⟨j,χ⟩, _, rfl⟩ := Finset.mem_map.mp hf
  have he : conjugate σ (term (j,χ)) = term (j,conjugate σ χ) := by
    ext1 v
    apply Units.ext
    simp [term, conjugate, signCast]
  change conjugate σ (term (j,χ)) ∈ supportSet A
  rw [he]
  exact term_mem _

lemma orthog [DecidableEq A] (x : A) [Fintype (Character A)] :
    (∑ χ : Character A, (χ x : K)) = if x = 1 then (Fintype.card A : K) else 0 := by
  classical
  by_cases hx : x = 1
  · subst x
    have hc := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A K
    simpa [Nat.card_eq_fintype_card] using congrArg (fun m : ℕ => (m : K)) hc
  · obtain ⟨ρ,hρ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A K hx
    have h' : ∑ χ : Character A, (((ρ*χ) x : Kˣ) : K) = ∑ χ : Character A, (χ x : K) :=
      Fintype.sum_bijective _ (Group.mulLeft_bijective ρ) _ _ (fun _ => rfl)
    simp only [MonoidHom.mul_apply, Units.val_mul, ← Finset.mul_sum] at h'
    simpa [hx] using eq_zero_of_mul_eq_self_left (fun h => hρ (Units.ext h)) h'

lemma realization [DecidableEq K] : ∃ a : Character (GroupFor A) → K,
    (∀ f ∈ supportSet A, a f ≠ 0) ∧ ∀ v : GroupFor A,
      (∑ f ∈ supportSet A, a f * (f v : K)) ∈ ({1,-1} : Finset K) := by
  classical
  let := Fintype.ofFinite (Character A)
  let coeff (p : A × Character A) : K := ((p.2 p.1 : K) * Fintype.card A)⁻¹
  let a (f : Character (GroupFor A)) := coeff (Function.invFun term f)
  have hcoeff (p : A × Character A) : a (term p) = coeff p :=
    congrArg coeff (Function.leftInverse_invFun term_inj p)
  refine ⟨a, ?_, ?_⟩
  · intro f hf
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hf
    change a (term p) ≠ 0
    rw [hcoeff]
    exact inv_ne_zero (mul_ne_zero (Units.ne_zero _) (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
  · rintro ⟨x,y⟩
    have hcard : (Fintype.card A : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hterm (j : A) (χ : Character A) :
        a (term (j,χ)) * (term (j,χ) (x,y) : K) =
        (signCast (y j) : K) / Fintype.card A * (χ (x/j) : K) := by
      rw [hcoeff]
      simp [coeff, term, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    have hs : (∑ f ∈ supportSet A, a f * (f (x,y) : K)) = (signCast (y x) : K) := by
      unfold supportSet
      rw [Finset.sum_map, Fintype.sum_prod_type]
      change (∑ j : A, ∑ χ : Character A, a (term (j,χ)) * (term (j,χ) (x,y) : K)) = _
      simp_rw [hterm, ← Finset.mul_sum, orthog]
      simp [div_eq_one, hcard]
    rw [hs]
    rcases Int.units_eq_one_or (y x) with h | h <;> simp [h, signCast]

abbrev Address (n : ℕ) := Multiplicative (ZMod (n+1))

lemma card_address (n : ℕ) : Fintype.card (Address n) = n+1 := by
  simp [Address, Fintype.card_multiplicative, ZMod.card]

lemma card_group (n : ℕ) : Fintype.card (GroupFor (Address n)) = (n+1) * 2^(n+1) := by
  simp [GroupFor, Fintype.card_units_int]

end OMA.X_mo_273528

open OMA.X_mo_273528

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_273528.main) := by
  classical
  intro all
  let G (n : ℕ) := GroupFor (Address n)
  let S (n : ℕ) := supportSet (Address n)
  have hgroup (n : ℕ) : Fintype.card (G n) = (n+1)*2^(n+1) := card_group n
  have hS (n : ℕ) : (S n).card = (n+1)^2 := by unfold S; rw [card_support, card_address]
  have hgrows : Tendsto (fun n => Fintype.card (G n)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    rw [hgroup]
    exact (by dsimp; nlinarith [Nat.one_le_pow (n+1) 2 (by decide)])
  have hgen (n : ℕ) : Nat.card (Subgroup.closure (S n : Set (Character (G n)))) =
      Fintype.card (G n) := by
    unfold S G
    rw [generates, Subgroup.card_top, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,
      Nat.card_eq_fintype_card]
  have hε (ε : ℝ) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c * (Fintype.card (G n) : ℝ)^(1-ε) ≤ Nat.card (Subgroup.closure (S n : Set (Character (G n)))) := by
    refine ⟨1, one_pos, .of_forall fun n => ?_⟩
    rw [one_mul, hgen]
    have hp : 1 ≤ (Fintype.card (G n) : ℝ) := by exact_mod_cast Fintype.card_pos
    simpa using Real.rpow_le_rpow_of_exponent_le hp (show 1-ε ≤ 1 by linarith)
  obtain ⟨δ,c,hδ,hc,hbound⟩ := all G S (1/2) (by norm_num) hgrows (hε _ (by norm_num))
    (fun n σ _ hf => stable σ hf) ⟨{1,-1}, fun _ => realization⟩
  have hr : 1 < (2:ℝ)^δ := Real.one_lt_rpow (by norm_num) hδ
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt 2 hr).comp
    (tendsto_add_atTop_nat 1)
  obtain ⟨n, hn, h⟩ := (hbound.and (hlim.eventually (gt_mem_nhds hc))).exists
  change ((n+1 : ℕ) : ℝ)^2 / ((2:ℝ)^δ)^(n+1) < c at h
  have hlt := (div_lt_iff₀ (pow_pos (by positivity) (n+1))).mp h
  rw [hS, hgroup] at hn
  push_cast at hn
  have hpow : ((2:ℝ)^δ)^(n+1) = ((2:ℝ)^(n+1))^δ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_natCast_mul (by norm_num)]
  rw [hpow] at hlt
  have hle : ((2:ℝ)^(n+1))^δ ≤ (((n:ℝ)+1)*2^(n+1))^δ := by
    apply Real.rpow_le_rpow (by positivity) _ hδ.le
    exact le_mul_of_one_le_left (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  push_cast at hlt
  nlinarith [mul_le_mul_of_nonneg_left hle hc.le]
