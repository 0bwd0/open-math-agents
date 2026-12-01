import OMAStatements.S_mo_84271
import Mathlib
open OMA.S_mo_84271 Filter Topology
private theorem many (n : ℕ) : n ≤ Nat.card (C (n+2)) := by
  classical
  have h (i : Fin n) : ∃ g : G (n+2), g.cycleType = {i.val+2} := by
    apply (Equiv.Perm.exists_with_cycleType_iff _).2
    simp [Fintype.card_fin]
  let f (i : Fin n) := ConjClasses.mk (h i).choose
  have hi : Function.Injective f := by
    intro i j hij
    have he := Equiv.Perm.isConj_iff_cycleType_eq.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hij)
    rw [(h i).choose_spec, (h j).choose_spec] at he
    apply Fin.ext
    simpa using he
  simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hi
private theorem grows : Tendsto (fun n => (Nat.card (C n) : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨k, hk⟩ := exists_nat_ge b
  filter_upwards [eventually_ge_atTop (k+2)] with n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  apply hk.trans
  exact_mod_cast (show k ≤ Nat.card (C (m+2)) by have := many m; omega)
private theorem big {n : ℕ} (g : G n) (hg : g ≠ 1) : n-1 ≤ size (ConjClasses.mk g) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, g a ≠ a := by
    by_contra! h
    exact hg (Equiv.ext h)
  let s := (Finset.univ : Finset (Fin n)).erase a
  let f (b : ↥s) : (ConjClasses.mk g).carrier := ⟨Equiv.swap (g a) b.val * g * (Equiv.swap (g a) b.val)⁻¹, ConjClasses.mem_carrier_iff_mk_eq.mpr (ConjClasses.mk_eq_mk_iff_isConj.mpr ((isConj_iff.mpr ⟨_, rfl⟩).symm))⟩
  have hf (b : ↥s) : (f b).val a = b.val := by
    have hb : b.val ≠ a := (Finset.mem_erase.mp b.property).1
    simp [f, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha.symm (Ne.symm hb)]
  have hinj : Function.Injective f := by
    intro i j h
    exact Subtype.ext ((hf i).symm.trans ((congrArg (fun u : (ConjClasses.mk g).carrier => u.val a) h).trans (hf j)))
  simpa [size, Nat.card_eq_fintype_card, s] using Fintype.card_le_of_injective f hinj
private theorem total (n : ℕ) : ∑ c : C n, size c = n.factorial := by
  classical
  let e : (Σ c : C n, c.carrier) ≃ G n := { toFun := fun x => x.2.val, invFun := fun g => ⟨ConjClasses.mk g,g, ConjClasses.mem_carrier_iff_mk_eq.mpr rfl⟩, left_inv := by rintro ⟨c,g,h⟩; obtain rfl := ConjClasses.mem_carrier_iff_mk_eq.mp h; rfl, right_inv := fun _ => rfl }
  simpa [size, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_perm] using Fintype.card_congr e
theorem OMA.solution : type_of% @OMA.S_mo_84271.main := by
  classical
  have hz : Tendsto (fun n => (Nat.card (C n) : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp grows
  constructor
  · intro K
    apply squeeze_zero' _ _ hz
    · exact Filter.Eventually.of_forall fun n => by unfold freq; positivity
    filter_upwards [eventually_ge_atTop (K+2)] with n hn
    have hu (c : C n) (h : size c ≤ K) : c = ConjClasses.mk 1 := by
      induction c using Quotient.inductionOn with | _ g =>
        change ConjClasses.mk g = _
        by_contra hh
        have hne : g ≠ 1 := fun he => hh (congrArg ConjClasses.mk he)
        have hb := big g hne
        change size (ConjClasses.mk g) ≤ K at h
        omega
    haveI : Subsingleton {c : C n // size c ≤ K} := ⟨fun a b => Subtype.ext ((hu _ a.property).trans (hu _ b.property).symm)⟩
    have hh : Nat.card {c : C n // size c ≤ K} ≤ 1 := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    unfold freq
    rw [div_eq_mul_inv]
    simpa using mul_le_mul_of_nonneg_right (show (Nat.card {c : C n // size c ≤ K} : ℝ) ≤ 1 by exact_mod_cast hh) (show 0 ≤ (Nat.card (C n) : ℝ)⁻¹ by positivity)
  · intro ε hε
    have hlim : Tendsto (fun n => ε⁻¹ * (Nat.card (C n) : ℝ)⁻¹) atTop (𝓝 0) := by simpa using hz.const_mul ε⁻¹
    apply squeeze_zero' _ _ hlim
    · exact Filter.Eventually.of_forall fun n => by unfold freq; positivity
    apply Filter.Eventually.of_forall
    intro n
    let s := Finset.univ.filter (fun c : C n => ε * n.factorial ≤ (size c : ℝ))
    have h : ∑ c ∈ s, ε * (n.factorial : ℝ) ≤ ∑ c : C n, (size c : ℝ) := (Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun _ _ _ => by positivity))
    rw [← Nat.cast_sum, total] at h
    simp only [Finset.sum_const, nsmul_eq_mul] at h
    have hp : (0 : ℝ) < n.factorial := by positivity
    have hh : (s.card : ℝ) ≤ ε⁻¹ := by
      rw [← one_div, le_div_iff₀ hε]
      apply (mul_le_mul_iff_left₀ hp).mp
      simpa [mul_assoc] using h
    unfold freq
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa [s, Nat.card_eq_fintype_card, Fintype.card_subtype] using hh
