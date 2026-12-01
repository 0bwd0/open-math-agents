import OMAStatements.S_mo_281713
import Mathlib
open OMA.S_mo_281713
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
private theorem bounds {n} [NeZero n] (A : M n) {r : ℝ} (ha : 0 ≤ A) (hr : ‖A‖ ≤ r) (h : r < 1) (t : ℕ) : 1 ≤ part A t ∧ part A t ≤ full A ∧ full A ≤ (1/(1-r)) • (1 : M n) ∧ full A ≤ part A t + (r^(t+1)/(1-r)) • (1 : M n) := by
  have r0 := (norm_nonneg A).trans hr
  have hp (i : ℕ) : 0 ≤ A^i := (Matrix.nonneg_iff_posSemidef).mpr ((Matrix.nonneg_iff_posSemidef.mp ha).pow i)
  have hs := summable_geometric_of_norm_lt_one (hr.trans_lt h)
  have ht := (hasSum_nat_add_iff' (t+1)).mpr hs.hasSum
  have hg := hasSum_geometric_of_lt_one r0 h
  have hn (i : ℕ) : ‖A^i‖ ≤ r^i := (norm_pow_le A i).trans (pow_le_pow_left₀ (norm_nonneg A) hr i)
  have topb (X : M n) (x : ℝ) (hx : 0 ≤ X) (hnx : ‖X‖ ≤ x) : X ≤ x • 1 := by
    simpa [Algebra.algebraMap_eq_smul_one] using (CStarAlgebra.norm_le_iff_le_algebraMap X ((norm_nonneg X).trans hnx) hx).mp hnx
  have p : 1 ≤ part A t := by
    unfold part
    rw [Finset.sum_range_succ']
    simpa using Finset.sum_nonneg (s := Finset.range t) (fun i _ => hp (i+1))
  have tail : 0 ≤ full A - part A t := ht.nonneg (fun i => hp _)
  refine ⟨p,sub_nonneg.mp tail, topb _ _ ((zero_le_one.trans p).trans (sub_nonneg.mp tail)) ?_, ?_⟩
  · exact (norm_tsum_le_tsum_norm hs.norm).trans ((hs.norm.tsum_le_tsum hn hg.summable).trans_eq (by simpa [one_div] using hg.tsum_eq))
  · apply sub_le_iff_le_add'.mp
    apply topb _ _ tail
    change ‖(∑' i : ℕ, A^i) - ∑ i ∈ Finset.range (t+1), A^i‖ ≤ _
    rw [← ht.tsum_eq]
    have hgt := hg.mul_left (r^(t+1))
    have hgt' : HasSum (fun i : ℕ => r^(i+(t+1))) (r^(t+1)/(1-r)) := by simpa [pow_add, mul_comm, div_eq_mul_inv] using hgt
    exact (norm_tsum_le_tsum_norm ht.summable.norm).trans ((ht.summable.norm.tsum_le_tsum (fun i => hn _) hgt'.summable).trans_eq hgt'.tsum_eq)
private theorem minimumG {n} (X Y : M n) {K : ℝ} (k : 1 ≤ K) (hk : X ≤ K • Y) : (1 ≤ gamma X Y ∧ X ≤ gamma X Y • Y) ∧ gamma X Y ≤ K := by
  let S := {c : ℝ | 1 ≤ c ∧ X ≤ c • Y}
  have hK : K ∈ S := ⟨k,hk⟩
  have hb : BddBelow S := ⟨1, fun _ h => h.1⟩
  have hc : IsClosed S := (isClosed_Ici : IsClosed (Set.Ici (1:ℝ))).inter (isClosed_le continuous_const (continuous_id.smul (continuous_const : Continuous (fun _ : ℝ => Y))))
  exact ⟨hc.csInf_mem ⟨_,hK⟩ hb, csInf_le hb hK⟩
theorem OMA.solution : type_of% @OMA.S_mo_281713.main := by
  intro n inst A B ε r ha hb _ _ _ _ hA hB hr t
  obtain ⟨a1,at',af,ad⟩ := bounds A ha hA hr t
  obtain ⟨b1,bt,bf,bd⟩ := bounds B hb hB hr t
  let K := 1/(1-r)
  let d := r^(t+1)/(1-r)
  have r0 := (norm_nonneg A).trans hA
  have hpos : 0 < 1-r := by linarith
  have k1 : 1 ≤ K := (le_div_iff₀ hpos).mpr (by linarith)
  have d0 : 0 ≤ d := by dsimp [d]; positivity
  have k0 := zero_le_one.trans k1
  let x := gamma (part A t) (part B t)
  let y := gamma (full A) (full B)
  obtain ⟨⟨x1,hx⟩,xK⟩ := minimumG _ _ k1 (at' |>.trans af |>.trans (smul_le_smul_of_nonneg_left b1 k0))
  obtain ⟨⟨y1,hy⟩,yK⟩ := minimumG _ _ k1 (af.trans (smul_le_smul_of_nonneg_left (b1.trans bt) k0))
  change x ≤ K at xK
  change y ≤ K at yK
  change 1 ≤ x at x1
  change 1 ≤ y at y1
  change part A t ≤ x • part B t at hx
  change full A ≤ y • full B at hy
  have E : K*d = r^(t+1)/(1-r)^2 := by dsimp [K,d]; field_simp
  rw [← E, abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add'.mpr
    have y0 := zero_le_one.trans y1
    apply (minimumG _ _ (y1.trans (le_add_of_nonneg_right (mul_nonneg k0 d0))) _).2
    calc
      part A t ≤ y • (part B t + d • 1) := at'.trans (hy.trans (smul_le_smul_of_nonneg_left bd y0))
      _ = y • part B t + (y*d) • (1:M n) := by rw [smul_add, smul_smul]
      _ ≤ y • part B t + (K*d) • part B t := add_le_add_right ((smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right yK d0) zero_le_one).trans (smul_le_smul_of_nonneg_left b1 (mul_nonneg k0 d0))) _
      _ = _ := (add_smul ..).symm
  · apply sub_le_iff_le_add'.mpr
    apply (minimumG _ _ (x1.trans (le_add_of_nonneg_right (mul_nonneg k0 d0))) _).2
    calc
      full A ≤ x • full B + d • 1 := ad.trans (add_le_add_left (hx.trans (smul_le_smul_of_nonneg_left bt (zero_le_one.trans x1))) _)
      _ ≤ x • full B + (K*d) • full B := add_le_add_right ((smul_le_smul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_right k1 d0 : d ≤ K*d) zero_le_one).trans (smul_le_smul_of_nonneg_left (b1.trans bt) (mul_nonneg k0 d0))) _
      _ = _ := (add_smul ..).symm
