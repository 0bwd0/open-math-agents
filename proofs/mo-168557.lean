import OMAStatements.S_mo_168557
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped BigOperators Matrix.Norms.L2Operator
open Complex Matrix

namespace OMA.S_mo_168557

private lemma chord_mono (x y : ℝ) (hxy : |x| ≤ |y|) (hy : |y| ≤ Real.pi) :
    ‖Complex.exp ((x : ℂ) * I) - 1‖ ≤ ‖Complex.exp ((y : ℂ) * I) - 1‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.norm_sub_one_sq_eq_of_norm_eq_one (Complex.norm_exp_ofReal_mul_I x),
    Complex.norm_sub_one_sq_eq_of_norm_eq_one (Complex.norm_exp_ofReal_mul_I y),
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
  have hc := Real.antitoneOn_cos ⟨abs_nonneg x, hxy.trans hy⟩ ⟨abs_nonneg y, hy⟩ hxy
  rw [Real.cos_abs, Real.cos_abs] at hc
  linarith

private lemma arc_root {d : ℕ} (hd : 0 < d) (ω : ℂ) (hω : ‖ω‖ = 1)
    (z : Fin d → ℂ) (hz : ∀ i, ‖z i‖ = 1) (hP : (∏ i, z i) = 1)
    (ε : ℝ) (hε : ∀ i, ‖z i - ω‖ ≤ ε) :
    ∃ w : ℂ, w ^ d = 1 ∧ ‖w - ω‖ ≤ ε := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hω₀ : ω ≠ 0 := by intro h; simp [h] at hω
  let a (i : Fin d) := Complex.arg (z i / ω)
  let m : ℝ := (∑ i, a i) / (d : ℝ)
  have hExp (i : Fin d) : Complex.exp ((a i : ℂ) * I) = z i / ω := by
    have hnorm : ‖z i / ω‖ = 1 := by simp [hω, hz i]
    simpa only [a, hnorm, Complex.ofReal_one, one_mul] using
      Complex.norm_mul_exp_arg_mul_I (z i / ω)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin d)) (fun i => |a i|) Finset.univ_nonempty
  have hmean : |m| ≤ |a j| := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    dsimp only [m]
    rw [abs_div, abs_of_pos hd', div_le_iff₀ hd', mul_comm |a j|]
    calc
      |∑ i, a i| ≤ ∑ i, |a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin d, |a j| := Finset.sum_le_sum hj
      _ = (d : ℝ) * |a j| := by simp [Finset.sum_const, nsmul_eq_mul]
  let w := ω * Complex.exp ((m : ℂ) * I)
  refine ⟨w, ?_, ?_⟩
  · have harg : (d : ℂ) * ((m : ℂ) * I) = ∑ i, ((a i : ℂ) * I) := by
      rw [← Finset.sum_mul, ← Complex.ofReal_sum]
      dsimp [m]
      push_cast
      have hcd : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp
    dsimp only [w]
    rw [mul_pow, ← Complex.exp_nat_mul, harg, Complex.exp_sum]
    have hconst : ω ^ d = ∏ _ : Fin d, ω := by simp
    rw [hconst, ← Finset.prod_mul_distrib, ← hP]
    exact Finset.prod_congr rfl fun i _ => by rw [hExp i]; field_simp
  · have hchord : ‖Complex.exp ((m : ℂ) * I) - 1‖ ≤
        ‖Complex.exp ((a j : ℂ) * I) - 1‖ :=
      chord_mono m (a j) hmean (Complex.abs_arg_le_pi _)
    have hleft : ‖w - ω‖ = ‖Complex.exp ((m : ℂ) * I) - 1‖ := by
      have he : w - ω = ω * (Complex.exp ((m : ℂ) * I) - 1) := by
        simp [w, mul_sub]
      rw [he, Complex.norm_mul, hω, one_mul]
    have hright : ‖Complex.exp ((a j : ℂ) * I) - 1‖ = ‖z j - ω‖ := by
      rw [hExp j, ← div_self hω₀, div_sub_div_same, Complex.norm_div, hω, div_one]
    rw [hleft]
    exact (hchord.trans_eq hright).trans (hε j)

private lemma commutator_det {d : Type*} [Fintype d] [DecidableEq d]
    (U V : Matrix.unitaryGroup d ℂ) :
    (((U * V) * (star U * star V) : Matrix.unitaryGroup d ℂ) :
      Matrix d d ℂ).det = 1 := by
  have hU := congrArg Matrix.det (Unitary.coe_mul_star_self U)
  have hV := congrArg Matrix.det (Unitary.coe_mul_star_self V)
  simp only [Matrix.det_mul, Matrix.det_one, Unitary.coe_star] at hU hV
  change ((((U : Matrix d d ℂ) * V) * ((star U : Matrix d d ℂ) * star V))).det = 1
  simp only [Matrix.det_mul, Unitary.coe_star]
  rw [mul_mul_mul_comm, hU, hV, one_mul]

private lemma commutator_dist {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (U V : Matrix.unitaryGroup d ℂ) (ω : ℂ) :
    ‖((((U * V) * (star U * star V) : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ)) -
      ω • (1 : Matrix d d ℂ)‖ =
      ‖((U : Matrix d d ℂ) * V) - ω • ((V : Matrix d d ℂ) * U)‖ := by
  let P : Matrix d d ℂ := (U : Matrix d d ℂ) * V
  let W := V * U
  let Q : Matrix d d ℂ := W
  let K := (U * V) * star W
  let R : Matrix d d ℂ := star W
  have hQR : Q * R = 1 := Unitary.coe_mul_star_self W
  have hEq : (P - ω • Q) * R = (K : Matrix d d ℂ) - ω • (1 : Matrix d d ℂ) := by
    rw [sub_mul, smul_mul_assoc, hQR]
    rfl
  have hK : (K : Matrix d d ℂ) = ((U * V) * (star U * star V) :
      Matrix.unitaryGroup d ℂ) := by simp [K, W, star_mul]
  rw [← hK, ← hEq]
  exact CStarRing.norm_mul_coe_unitary (P - ω • Q) (star W)

private lemma spectrum_shift_le {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (K : Matrix.unitaryGroup d ℂ) (ω z : ℂ) (hz : z ∈ spectrum ℂ (K : Matrix d d ℂ)) :
    ‖z - ω‖ ≤ ‖(K : Matrix d d ℂ) - ω • (1 : Matrix d d ℂ)‖ := by
  have hz' : (z - ω) + ω ∈ spectrum ℂ (K : Matrix d d ℂ) := by simpa using hz
  have hs := spectrum.add_mem_iff.mp hz'
  have hb := spectrum.norm_le_norm_of_mem hs
  simpa [Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, add_comm] using hb

private lemma unitary_spectral_norm {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (K : Matrix.unitaryGroup d ℂ) {z : ℂ} (hz : z ∈ spectrum ℂ (K : Matrix d d ℂ)) :
    ‖z‖ = 1 := by
  apply le_antisymm
  · simpa only [CStarRing.norm_coe_unitary K] using spectrum.norm_le_norm_of_mem hz
  · rw [← Unitary.val_toUnits_apply K] at hz
    have hn := spectrum.ne_zero_of_mem_of_unit hz
    rw [← inv_inv (Unitary.toUnits K), ← spectrum.map_inv, Set.mem_inv] at hz
    have ht : ‖z‖⁻¹ ≤ ‖(↑(Unitary.toUnits K)⁻¹ : Matrix d d ℂ)‖ := by
      simpa only [norm_inv] using spectrum.norm_le_norm_of_mem hz
    simpa using inv_le_of_inv_le₀ (norm_pos_iff.mpr hn) ht

private lemma lower_bound (n : ℕ) (ω : ℂ) (hω : ‖ω‖ = 1)
    (U V : Matrix.unitaryGroup (MagneticIndex n) ℂ) :
    ∃ z : ℂ, z ^ (n + 1) = 1 ∧ ‖z - ω‖ ≤ weylDefect ω U V := by
  let K := (U * V) * (star U * star V)
  let A : Matrix (MagneticIndex n) (MagneticIndex n) ℂ := K
  let L := A.charpoly.roots.toList
  have hlen : L.length = n + 1 := by
    dsimp only [L]
    rw [Multiset.length_toList, ← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots,
      Matrix.charpoly_natDegree_eq_dim, ZMod.card]
  let z (i : Fin L.length) : ℂ := L[i.val]
  have hspec (i : Fin L.length) : z i ∈ spectrum ℂ A := by
    apply Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
    have hmemL : z i ∈ L := List.getElem_mem i.isLt
    have hmem : z i ∈ A.charpoly.roots := Multiset.mem_toList.mp hmemL
    exact (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp hmem
  have hzprod : (∏ i, z i) = 1 := by
    change (∏ i : Fin L.length, L[i.val]) = (1 : ℂ)
    rw [Fin.prod_univ_getElem, Multiset.prod_toList, ← Matrix.det_eq_prod_roots_charpoly]
    exact commutator_det U V
  suffices h : ∃ w : ℂ, w ^ L.length = 1 ∧ ‖w - ω‖ ≤ weylDefect ω U V by
    simpa only [hlen] using h
  apply arc_root (hlen.symm ▸ Nat.succ_pos n) ω hω z
    (fun i => unitary_spectral_norm K (hspec i)) hzprod
  intro i
  exact (spectrum_shift_le K ω (z i) (hspec i)).trans (commutator_dist U V ω).le

private lemma shift_power (n : ℕ) (z : ℂ) (hz : z ^ (n + 1) = 1)
    (i : MagneticIndex n) : z ^ (i + 1).val = z * z ^ i.val := by
  have hcast : ((i.val + 1 : ℕ) : MagneticIndex n) = i + 1 := by
    simp
  rw [← hcast, ZMod.val_natCast, ← pow_succ']
  have hdecomp := Nat.mod_add_div (i.val + 1) (n + 1)
  conv_rhs => rw [← hdecomp, pow_add, pow_mul, hz, one_pow, mul_one]

private lemma attainable (n : ℕ) (ω z : ℂ) (hz : z ^ (n + 1) = 1) :
    ∃ U V : Matrix.unitaryGroup (MagneticIndex n) ℂ, weylDefect ω U V = ‖z - ω‖ := by
  let S := Equiv.addRight (-1 : MagneticIndex n)
  let C : Matrix (MagneticIndex n) (MagneticIndex n) ℂ :=
    diagonal (fun i => z ^ i.val)
  have hzn : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz (Nat.succ_ne_zero n)
  have hClock : C ∈ unitary _ := by
    rw [Unitary.mem_iff]
    constructor <;> change _ = (1 : Matrix (MagneticIndex n) (MagneticIndex n) ℂ)
    · dsimp only [C]
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      change (starRingEnd ℂ) (z ^ i.val) * z ^ i.val = 1
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, norm_pow, hzn,
        one_pow, one_pow, Complex.ofReal_one]
    · dsimp only [C]
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      change z ^ i.val * (starRingEnd ℂ) (z ^ i.val) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hzn,
        one_pow, one_pow, Complex.ofReal_one]
  have hShift : S.permMatrix ℂ ∈ unitary (Matrix (MagneticIndex n) (MagneticIndex n) ℂ) := by
    rw [Unitary.mem_iff]
    constructor <;> simp [Matrix.star_eq_conjTranspose, ← Matrix.permMatrix_mul]
  let U : Matrix.unitaryGroup (MagneticIndex n) ℂ := ⟨C, hClock⟩
  let V : Matrix.unitaryGroup (MagneticIndex n) ℂ := ⟨S.permMatrix ℂ, hShift⟩
  have hWeyl : C * S.permMatrix ℂ = z • (S.permMatrix ℂ * C) := by
    ext i j
    simp only [C, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases h : S i = j
    · have hi : j + 1 = i := by
        subst j
        change (i + -1) + 1 = i
        abel
      have he := shift_power n z hz j
      rw [hi] at he
      simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, h, he]
    · simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, h]
  refine ⟨U, V, ?_⟩
  change ‖C * S.permMatrix ℂ - ω • (S.permMatrix ℂ * C)‖ = ‖z - ω‖
  rw [hWeyl, ← sub_smul, norm_smul]
  change ‖z - ω‖ * ‖((V * U : Matrix.unitaryGroup (MagneticIndex n) ℂ) :
    Matrix (MagneticIndex n) (MagneticIndex n) ℂ)‖ = _
  rw [CStarRing.norm_coe_unitary, mul_one]

end OMA.S_mo_168557

theorem OMA.solution : type_of% @OMA.S_mo_168557.main :=
  ⟨OMA.S_mo_168557.lower_bound, OMA.S_mo_168557.attainable⟩
