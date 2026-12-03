import OMAStatements.S_mo_324534
import Mathlib

namespace OMA.S_mo_324534

theorem solution_aux : type_of% @OMA.S_mo_324534.main := by
  intro n w hw2 hwn hgcd
  set d : ℕ := Nat.gcd n w
  have hd2 : 2 ≤ d := hgcd
  have hdn : d ∣ n := Nat.gcd_dvd_left n w
  have hdw : d ∣ w := Nat.gcd_dvd_right n w
  have hn0 : 0 < n := by omega
  let v : Fin n → ℤ := fun j =>
    if j.val % d = 0 then 1 else if j.val % d = 1 then -1 else 0
  have hv_ne : v ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨0, hn0⟩
    simp [v] at hval
  have hmul : Matrix.mulVec (cyclicBand n w) v = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, cyclicBand, Matrix.of_apply]
    let f : Fin w → Fin n := fun t => ⟨(i.val + t.val) % n, Nat.mod_lt _ hn0⟩
    have hf_inj : Function.Injective f := by
      intro t1 t2 hft
      have hmod : (i.val + t1.val) % n = (i.val + t2.val) % n := congrArg Fin.val hft
      apply Fin.ext
      have ht1 : t1.val < n := lt_of_lt_of_le t1.isLt hwn
      have ht2 : t2.val < n := lt_of_lt_of_le t2.isLt hwn
      have : (i.val + t1.val) % n = (i.val + t2.val) % n := hmod
      omega
    have hsum_eq : (∑ j : Fin n,
        (if ∃ t < w, (i.val + t) % n = j.val then (1 : ℤ) else 0) * v j) =
        ∑ t : Fin w, v (f t) := by
      have h1 : (∑ j : Fin n,
          (if ∃ t < w, (i.val + t) % n = j.val then (1 : ℤ) else 0) * v j) =
          ∑ j ∈ Finset.univ.image f, v j := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun j hj => ?_
        · ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
          constructor
          · rintro ⟨t, htw, hteq⟩
            exact ⟨⟨t, htw⟩, Fin.ext hteq⟩
          · rintro ⟨t, hteq⟩
            exact ⟨t.val, t.isLt, congrArg Fin.val hteq⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp [hj]
      rw [h1, Finset.sum_image (fun a _ b _ hab => hf_inj hab)]
    rw [hsum_eq]
    have hmod_d : ∀ t : Fin w, (f t).val % d = (i.val + t.val) % d := fun t => by
      dsimp only [f]
      exact Nat.mod_mod_of_dvd (i.val + t.val) hdn
    obtain ⟨q, hq⟩ := hdw
    let g : Fin q × Fin d → Fin w := fun p => ⟨p.1.val * d + p.2.val, by
      have h1 : p.1.val + 1 ≤ q := p.1.isLt
      have h2 : p.2.val < d := p.2.isLt
      have : p.1.val * d + p.2.val < q * d := by nlinarith
      omega⟩
    have hg_bij : Function.Bijective g := by
      constructor
      · rintro ⟨a1, b1⟩ ⟨a2, b2⟩ heq
        have hval : a1.val * d + b1.val = a2.val * d + b2.val := congrArg Fin.val heq
        have hb1 : b1.val < d := b1.isLt
        have hb2 : b2.val < d := b2.isLt
        have hbmod : b1.val = b2.val := by
          have := congrArg (· % d) hval
          simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2] at this
          exact this
        have ha : a1.val = a2.val := by nlinarith
        exact Prod.ext (Fin.ext ha) (Fin.ext hbmod)
      · intro t
        have htd : t.val / d < q := by
          have : t.val < d * q := by omega
          exact Nat.div_lt_of_lt_mul (by linarith)
        refine ⟨(⟨t.val / d, htd⟩, ⟨t.val % d, Nat.mod_lt _ (by omega)⟩), ?_⟩
        apply Fin.ext
        dsimp only [g]
        have := Nat.div_add_mod t.val d
        linarith
    have hsum2 : (∑ t : Fin w, v (f t)) = ∑ p : Fin q × Fin d, v (f (g p)) := by
      exact (Fintype.sum_bijective g hg_bij _ _ (fun _ => rfl)).symm
    rw [hsum2, Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hinner : ∀ b : Fin d, v (f (g (k, b))) =
        (if (i.val + b.val) % d = 0 then (1 : ℤ) else 0) -
        (if (i.val + b.val) % d = 1 then (1 : ℤ) else 0) := fun b => by
      have hm : (f (g (k, b))).val % d = (i.val + b.val) % d := by
        rw [hmod_d]
        dsimp only [g]
        have : i.val + (k.val * d + b.val) = (i.val + b.val) + k.val * d := by ring
        rw [this, Nat.add_mul_mod_self_right]
      simp only [v, hm]
      by_cases h0 : (i.val + b.val) % d = 0
      · simp [h0]
      · by_cases h1 : (i.val + b.val) % d = 1
        · simp [h0, h1]
        · simp [h0, h1]
    simp_rw [hinner, Finset.sum_sub_distrib]
    have hcount : ∀ r : ℕ, r < d →
        (∑ b : Fin d, if (i.val + b.val) % d = r then (1 : ℤ) else 0) = 1 := fun r hr => by
      let b0 : Fin d := ⟨(r + d - i.val % d) % d, Nat.mod_lt _ (by omega)⟩
      rw [Finset.sum_eq_single b0]
      · have hmod0 : (i.val + b0.val) % d = r := by
          dsimp only [b0]
          have him : i.val % d < d := Nat.mod_lt _ (by omega)
          have h1 : (i.val + (r + d - i.val % d) % d) % d =
              (i.val % d + (r + d - i.val % d)) % d := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1]
          have h2 : i.val % d + (r + d - i.val % d) = r + d := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        simp [hmod0]
      · intro b _ hne
        rw [if_neg]
        intro hmb
        apply hne
        apply Fin.ext
        dsimp only [b0]
        have hb : b.val < d := b.isLt
        have him : i.val % d < d := Nat.mod_lt _ (by omega)
        have : (i.val % d + b.val) % d = r := by
          rw [← Nat.add_mod_left]
          simpa [Nat.add_mod] using hmb
        omega
      · intro hnot
        exact absurd (Finset.mem_univ b0) hnot
    rw [hcount 0 (by omega), hcount 1 (by omega), sub_self]
  have hadj : Matrix.adjugate (cyclicBand n w) *ᵥ (Matrix.mulVec (cyclicBand n w) v) = 0 := by
    rw [hmul, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  by_contra hdet
  apply hv_ne
  ext j
  have hj := congrFun hadj j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
  exact (mul_eq_zero.mp hj).resolve_left hdet

end OMA.S_mo_324534

theorem OMA.solution : type_of% @OMA.S_mo_324534.main := OMA.S_mo_324534.solution_aux
