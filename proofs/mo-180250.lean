import OMAStatements.S_mo_180250
import Mathlib

open OMA.S_mo_180250

namespace OMA.P_mo_180250

private abbrev T := AddCircle (1 : ℝ)

private def coeff (n : ℕ) : ℤ :=
  if Even n then 1 else 0

private def G0Sub : AddSubgroup (T × (ℕ → T)) where
  carrier := { p | ∀ n : ℕ, 2 • p.2 (n + 1) - p.2 n = coeff n • p.1 }
  zero_mem' := by
    intro n
    simp
  add_mem' := by
    intro a b ha hb n
    have h1 := ha n
    have h2 := hb n
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add]
    rw [← h1, ← h2]
    abel
  neg_mem' := by
    intro a ha n
    have h1 := ha n
    simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, smul_neg]
    rw [← h1]
    abel

private abbrev G0 := G0Sub

private lemma isClosed_G0Sub : IsClosed (G0Sub : Set (T × (ℕ → T))) := by
  have h : (G0Sub : Set (T × (ℕ → T))) =
      ⋂ n : ℕ, { p : T × (ℕ → T) | 2 • p.2 (n + 1) - p.2 n = coeff n • p.1 } := by
    ext p
    simp [G0Sub]
  rw [h]
  refine isClosed_iInter fun n => isClosed_eq ?_ ?_
  · fun_prop
  · fun_prop

private instance : CompactSpace G0 :=
  isCompact_iff_compactSpace.mp isClosed_G0Sub.isCompact

private noncomputable def ySeq (u v : ℝ) : ℕ → ℝ
  | 0 => v
  | n + 1 => (ySeq u v n + (coeff n : ℝ) * u) / 2

private lemma ySeq_rel (u v : ℝ) (n : ℕ) :
    2 * ySeq u v (n + 1) - ySeq u v n = (coeff n : ℝ) * u := by
  simp only [ySeq]
  ring

private lemma continuous_ySeq (n : ℕ) : Continuous (fun uv : ℝ × ℝ => ySeq uv.1 uv.2 n) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    simp only [ySeq]
    exact (ih.add (continuous_const.mul continuous_fst)).div_const 2

private lemma coe_int_mul_eq_zsmul (k : ℤ) (r : ℝ) :
    (((k : ℝ) * r : ℝ) : T) = k • (r : T) := by
  rw [← zsmul_eq_mul]
  exact map_zsmul (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) k r

private lemma coe_two_mul_eq_nsmul (r : ℝ) :
    (((2 : ℝ) * r : ℝ) : T) = 2 • (r : T) := by
  have h : (2 : ℝ) * r = (2 : ℕ) • r := by simp [two_smul, two_mul]
  rw [h]
  exact map_nsmul (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) 2 r

private noncomputable def phi (uv : ℝ × ℝ) : G0 :=
  ⟨((uv.1 : T), fun n => (ySeq uv.1 uv.2 n : T)), by
    intro n
    have h := ySeq_rel uv.1 uv.2 n
    have hcoe : (((2 * ySeq uv.1 uv.2 (n + 1) - ySeq uv.1 uv.2 n : ℝ) : T)) =
        ((((coeff n : ℝ) * uv.1 : ℝ) : T)) := congrArg (fun r : ℝ => (r : T)) h
    rw [QuotientAddGroup.mk_sub, coe_two_mul_eq_nsmul, coe_int_mul_eq_zsmul] at hcoe
    exact hcoe⟩

private lemma continuous_phi : Continuous phi := by
  refine Continuous.subtype_mk ?_ _
  refine Continuous.prodMk ?_ (continuous_pi fun n => ?_)
  · exact QuotientAddGroup.continuous_mk.comp continuous_fst
  · exact QuotientAddGroup.continuous_mk.comp (continuous_ySeq n)

private noncomputable def backSeq (r rN : ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => rN
  | j + 1 => 2 * backSeq r rN N j - (coeff (N - 1 - j) : ℝ) * r

private lemma backSeq_coe (x : G0) (r rN : ℝ) (N : ℕ)
    (hr : (r : T) = x.1.1) (hrN : (rN : T) = x.1.2 N) :
    ∀ j ≤ N, (backSeq r rN N j : T) = x.1.2 (N - j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa [backSeq] using hrN
  | succ j ih =>
    intro hj
    have hj' : j ≤ N := Nat.le_of_succ_le hj
    have hprev := ih hj'
    simp only [backSeq, QuotientAddGroup.mk_sub, coe_two_mul_eq_nsmul, coe_int_mul_eq_zsmul]
    rw [hprev, hr]
    have hstep := x.2 (N - 1 - j)
    have hidx : N - 1 - j + 1 = N - j := by omega
    rw [hidx] at hstep
    have hidx2 : N - (j + 1) = N - 1 - j := by omega
    rw [hidx2]
    rw [← hstep]
    abel

private lemma ySeq_backSeq (r rN : ℝ) (N : ℕ) :
    ∀ n ≤ N, ySeq r (backSeq r rN N N) n = backSeq r rN N (N - n) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [ySeq]
  | succ n ih =>
    intro hn
    have hn' : n ≤ N := Nat.le_of_succ_le hn
    have hprev := ih hn'
    simp only [ySeq, hprev]
    have hsub : N - n = (N - (n + 1)) + 1 := by omega
    rw [hsub]
    simp only [backSeq]
    have hidx : N - 1 - (N - (n + 1)) = n := by omega
    rw [hidx]
    ring

private lemma exists_lift_prefix (x : G0) (r : ℝ) (hr : (r : T) = x.1.1) (N : ℕ) :
    ∃ v : ℝ, ∀ n ≤ N, (ySeq r v n : T) = x.1.2 n := by
  obtain ⟨rN, hrN⟩ := QuotientAddGroup.mk_surjective (x.1.2 N)
  refine ⟨backSeq r rN N N, fun n hn => ?_⟩
  rw [ySeq_backSeq r rN N n hn]
  have h := backSeq_coe x r rN N hr hrN (N - n) (Nat.sub_le N n)
  have hsub : N - (N - n) = n := Nat.sub_sub_self hn
  rwa [hsub] at h

private lemma denseRange_phi : DenseRange phi := by
  rw [DenseRange, dense_iff_closure_eq]
  ext x
  simp only [Set.mem_univ, iff_true, mem_closure_iff]
  intro U hU hxU
  rw [isOpen_induced_iff] at hU
  obtain ⟨V, hV, rfl⟩ := hU
  rw [isOpen_prod_iff] at hV
  obtain ⟨V1, V2, hV1, hV2, hx1, hx2, hV12⟩ := hV x.1.1 x.1.2 hxU
  rw [isOpen_pi_iff] at hV2
  obtain ⟨I, u, hu, hI⟩ := hV2 x.1.2 hx2
  let N := I.sup id
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective x.1.1
  obtain ⟨v, hv⟩ := exists_lift_prefix x r hr N
  refine ⟨phi (r, v), ?_, ⟨(r, v), rfl⟩⟩
  apply hV12
  refine ⟨?_, ?_⟩
  · simpa [phi, hr] using hx1
  · apply hI
    intro a ha
    have haN : a ≤ N := Finset.le_sup (f := id) ha
    have heq : (phi (r, v)).1.2 a = x.1.2 a := hv a haN
    rw [heq]
    exact (hu a ha).2

private instance : ConnectedSpace G0 := by
  rw [connectedSpace_iff_univ]
  have hconn : IsConnected (Set.range phi) := isConnected_range continuous_phi
  have hcl : IsConnected (closure (Set.range phi)) := hconn.closure
  rwa [denseRange_phi.closure_eq] at hcl

private def H0Sub : AddSubgroup G0 where
  carrier := { g | g.1.1 = 0 }
  zero_mem' := rfl
  add_mem' := by
    intro a b ha hb
    show a.1.1 + b.1.1 = 0
    rw [ha, hb, add_zero]
  neg_mem' := by
    intro a ha
    show -a.1.1 = 0
    rw [ha, neg_zero]

private lemma isClosed_H0Sub : IsClosed (H0Sub : Set G0) :=
  isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const

private noncomputable def phi0 (v : ℝ) : H0Sub :=
  ⟨phi (0, v), by simp [H0Sub, phi]⟩

private lemma continuous_phi0 : Continuous phi0 :=
  Continuous.subtype_mk (continuous_phi.comp (continuous_const.prodMk continuous_id)) _

private lemma denseRange_phi0 : DenseRange phi0 := by
  rw [DenseRange, dense_iff_closure_eq]
  ext x
  simp only [Set.mem_univ, iff_true, mem_closure_iff]
  intro U hU hxU
  rw [isOpen_induced_iff] at hU
  obtain ⟨W, hW, rfl⟩ := hU
  rw [isOpen_induced_iff] at hW
  obtain ⟨V, hV, rfl⟩ := hW
  rw [isOpen_prod_iff] at hV
  obtain ⟨V1, V2, _, hV2, hx1, hx2, hV12⟩ := hV x.1.1.1 x.1.1.2 hxU
  rw [isOpen_pi_iff] at hV2
  obtain ⟨I, u, hu, hI⟩ := hV2 x.1.1.2 hx2
  let N := I.sup id
  have hr : ((0 : ℝ) : T) = x.1.1.1 := x.2.symm
  obtain ⟨v, hv⟩ := exists_lift_prefix x.1 0 hr N
  refine ⟨phi0 v, ?_, ⟨v, rfl⟩⟩
  apply hV12
  refine ⟨?_, ?_⟩
  · simpa [phi0, phi, hr] using hx1
  · apply hI
    intro a ha
    have haN : a ≤ N := Finset.le_sup (f := id) ha
    have heq : (phi0 v).1.1.2 a = x.1.1.2 a := hv a haN
    rw [heq]
    exact (hu a ha).2

private instance : ConnectedSpace H0Sub := by
  rw [connectedSpace_iff_univ]
  have hconn : IsConnected (Set.range phi0) := isConnected_range continuous_phi0
  have hcl : IsConnected (closure (Set.range phi0)) := hconn.closure
  rwa [denseRange_phi0.closure_eq] at hcl

private abbrev G := ℕ → G0

private def H : AddSubgroup G where
  carrier := { g | ∀ k : ℕ, g k ∈ H0Sub }
  zero_mem' := fun _ => H0Sub.zero_mem
  add_mem' := fun ha hb k => H0Sub.add_mem (ha k) (hb k)
  neg_mem' := fun ha k => H0Sub.neg_mem (ha k)

private lemma isClosed_H : IsClosed (H : Set G) := by
  have h : (H : Set G) = ⋂ k : ℕ, (fun g : G => g k) ⁻¹' (H0Sub : Set G0) := by
    ext g
    simp [H]
  rw [h]
  exact isClosed_iInter fun k => isClosed_H0Sub.preimage (continuous_apply k)

private lemma isConnected_H : IsConnected (H : Set G) := by
  let e : (ℕ → H0Sub) → G := fun f k => (f k).1
  have he_cont : Continuous e := continuous_pi fun k => continuous_subtype_val.comp (continuous_apply k)
  have he_range : Set.range e = (H : Set G) := by
    ext g
    simp only [Set.mem_range, SetLike.mem_coe, H]
    constructor
    · rintro ⟨f, rfl⟩ k
      exact (f k).2
    · intro hg
      exact ⟨fun k => ⟨g k, hg k⟩, rfl⟩
  rw [← he_range]
  exact isConnected_range he_cont

private def Phi : G →+ (ℕ → T) where
  toFun g k := (g k).1.1
  map_zero' := rfl
  map_add' _ _ := rfl

private lemma continuous_Phi : Continuous Phi :=
  continuous_pi fun k => continuous_fst.comp (continuous_subtype_val.comp (continuous_apply k))

private lemma surjective_Phi : Function.Surjective Phi := by
  intro t
  have h : ∀ k : ℕ, ∃ r : ℝ, (r : T) = t k := fun k => QuotientAddGroup.mk_surjective (t k)
  choose r hr using h
  refine ⟨fun k => phi (r k, 0), ?_⟩
  ext k
  exact hr k

private lemma ker_Phi : Phi.ker = H := by
  ext g
  simp [Phi, H, H0Sub, funext_iff]

private lemma isInfiniteDim_G : IsInfiniteDim G := by
  intro n
  refine ⟨{ toFun := fun g i => Phi g i.1, map_zero' := rfl, map_add' := fun _ _ => rfl }, ?_, ?_⟩
  · exact continuous_pi fun i => (continuous_apply i.1).comp continuous_Phi
  · intro y
    obtain ⟨g, hg⟩ := surjective_Phi (fun k => if h : k < n then y ⟨k, h⟩ else 0)
    refine ⟨g, ?_⟩
    ext i
    change Phi g i.1 = y i
    have h := congrFun hg i.1
    simpa [i.isLt] using h

private lemma isInfiniteDim_quot : IsInfiniteDim (G ⧸ H) := by
  intro n
  have hle : H ≤ Phi.ker := by rw [ker_Phi]
  let psi : (G ⧸ H) →+ (ℕ → T) := QuotientAddGroup.lift H Phi hle
  have hpsi_cont : Continuous psi :=
    (QuotientAddGroup.isQuotientMap_mk H).continuous_iff.mpr continuous_Phi
  have hpsi_surj : Function.Surjective psi :=
    QuotientAddGroup.lift_surjective_of_surjective H Phi surjective_Phi hle
  refine ⟨{ toFun := fun q i => psi q i.1, map_zero' := by ext i; simp, map_add' := fun a b => by ext i; simp }, ?_, ?_⟩
  · exact continuous_pi fun i => (continuous_apply i.1).comp hpsi_cont
  · intro y
    obtain ⟨q, hq⟩ := hpsi_surj (fun k => if h : k < n then y ⟨k, h⟩ else 0)
    refine ⟨q, ?_⟩
    ext i
    change psi q i.1 = y i
    have h := congrFun hq i.1
    simpa [i.isLt] using h

private lemma int_valued_continuous_unitInterval_eq (f : unitInterval → ℝ)
    (hf : Continuous f) (hint : ∀ τ : unitInterval, ∃ k : ℤ, (k : ℝ) = f τ) :
    f 1 = f 0 := by
  by_contra hne
  obtain ⟨k0, hk0⟩ := hint 0
  obtain ⟨k1, hk1⟩ := hint 1
  have hne' : k0 ≠ k1 := by
    intro h
    apply hne
    rw [← hk0, ← hk1, h]
  have h01 : (0 : unitInterval) ≤ 1 := by simp
  have hcontOn : ContinuousOn f (Set.Icc (0 : unitInterval) 1) := hf.continuousOn
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have hval : (k0 : ℝ) + 1 / 2 ∈ Set.Icc (f 0) (f 1) := by
      rw [← hk0, ← hk1]
      have hk : (k0 : ℝ) + 1 ≤ (k1 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      constructor <;> linarith
    obtain ⟨τ, _, hτ⟩ := intermediate_value_Icc h01 hcontOn hval
    obtain ⟨k, hk⟩ := hint τ
    rw [← hk] at hτ
    have h2 : (2 * k : ℤ) = 2 * k0 + 1 := by
      have : ((2 * k : ℤ) : ℝ) = ((2 * k0 + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · have hval : (k1 : ℝ) + 1 / 2 ∈ Set.Icc (f 1) (f 0) := by
      rw [← hk0, ← hk1]
      have hk : (k1 : ℝ) + 1 ≤ (k0 : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
      constructor <;> linarith
    obtain ⟨τ, _, hτ⟩ := intermediate_value_Icc' h01 hcontOn hval
    obtain ⟨k, hk⟩ := hint τ
    rw [← hk] at hτ
    have h2 : (2 * k : ℤ) = 2 * k1 + 1 := by
      have : ((2 * k : ℤ) : ℝ) = ((2 * k1 + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

private lemma coe_eq_zero_exists_int {x : ℝ} (hx : (x : T) = 0) : ∃ k : ℤ, (k : ℝ) = x := by
  have hmem : x ∈ AddSubgroup.zmultiples (1 : ℝ) := (QuotientAddGroup.eq_zero_iff x).mp hx
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  exact ⟨k, by simpa using hk⟩

private lemma no_global_section_G0 (s : T → G0) (hs : Continuous s)
    (hsec : ∀ t : T, (s t).1.1 = t) : False := by
  have hcov : IsCoveringMap ((↑) : ℝ → T) := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hlift : ∀ n : ℕ, ∃ Γ : C(unitInterval, ℝ),
      ∀ τ : unitInterval, ((Γ τ : ℝ) : T) = (s ((τ : ℝ) : T)).1.2 n := by
    intro n
    let γ : C(unitInterval, T) :=
      ⟨fun τ => (s ((τ : ℝ) : T)).1.2 n,
        (continuous_apply n).comp (continuous_snd.comp
          (continuous_subtype_val.comp (hs.comp (QuotientAddGroup.continuous_mk.comp continuous_subtype_val))))⟩
    obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (γ 0)
    obtain ⟨Γ, hΓ, _⟩ := hcov.exists_path_lifts γ e he.symm
    exact ⟨Γ, fun τ => congrFun hΓ τ⟩
  choose Γ hΓ using hlift
  have hd_ex : ∀ n : ℕ, ∃ d : ℤ, (d : ℝ) = Γ n 1 - Γ n 0 := by
    intro n
    have h10 : ((Γ n 1 - Γ n 0 : ℝ) : T) = 0 := by
      rw [QuotientAddGroup.mk_sub, hΓ n 1, hΓ n 0]
      have h1 : (((1 : unitInterval) : ℝ) : T) = (((0 : unitInterval) : ℝ) : T) := by
        simp only [Set.Icc.coe_one, Set.Icc.coe_zero]
        exact (QuotientAddGroup.eq_zero_iff (1 : ℝ)).mpr (AddSubgroup.mem_zmultiples (1 : ℝ))
      rw [h1, sub_self]
    exact coe_eq_zero_exists_int h10
  choose d hd using hd_ex
  have hrel : ∀ n : ℕ, 2 * d (n + 1) - d n = coeff n := by
    intro n
    let f : unitInterval → ℝ := fun τ => 2 * Γ (n + 1) τ - Γ n τ - (coeff n : ℝ) * (τ : ℝ)
    have hf_cont : Continuous f :=
      ((continuous_const.mul (Γ (n + 1)).continuous).sub (Γ n).continuous).sub
        (continuous_const.mul continuous_subtype_val)
    have hf_int : ∀ τ : unitInterval, ∃ k : ℤ, (k : ℝ) = f τ := by
      intro τ
      have hzero : ((f τ : ℝ) : T) = 0 := by
        simp only [f, QuotientAddGroup.mk_sub, coe_two_mul_eq_nsmul, coe_int_mul_eq_zsmul]
        rw [hΓ (n + 1) τ, hΓ n τ]
        have hg := (s ((τ : ℝ) : T)).2 n
        rw [hsec ((τ : ℝ) : T)] at hg
        rw [hg, sub_self]
      exact coe_eq_zero_exists_int hzero
    have heq := int_valued_continuous_unitInterval_eq f hf_cont hf_int
    have hreal : ((2 * d (n + 1) - d n : ℤ) : ℝ) = (coeff n : ℝ) := by
      simp only [f, Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero, sub_zero] at heq
      push_cast
      rw [hd (n + 1), hd n]
      linarith
    exact_mod_cast hreal
  have hstep : ∀ k : ℕ, 3 * d (2 * k) - 1 = 4 * (3 * d (2 * k + 2) - 1) := by
    intro k
    have h1 := hrel (2 * k)
    have h2 := hrel (2 * k + 1)
    have hidx : 2 * k + 1 + 1 = 2 * k + 2 := by omega
    rw [hidx] at h2
    have hc1 : coeff (2 * k) = 1 := by simp [coeff]
    have hc2 : coeff (2 * k + 1) = 0 := by
      simp only [coeff, ite_eq_right_iff]
      intro hev
      obtain ⟨m, hm⟩ := hev
      omega
    rw [hc1] at h1
    rw [hc2] at h2
    linarith
  have hpow : ∀ k : ℕ, (4 : ℤ) ^ k * (3 * d (2 * k) - 1) = 3 * d 0 - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hstep k
      have hmul : (4 : ℤ) ^ (k + 1) * (3 * d (2 * (k + 1)) - 1) =
          (4 : ℤ) ^ k * (4 * (3 * d (2 * k + 2) - 1)) := by
        have : 2 * (k + 1) = 2 * k + 2 := by omega
        rw [this, pow_succ]
        ring
      rw [hmul, ← hs, ih]
  let N := (3 * d 0 - 1).natAbs + 1
  have hdiv : (4 : ℤ) ^ N ∣ (3 * d 0 - 1) := ⟨3 * d (2 * N) - 1, (hpow N).symm⟩
  have hne0 : 3 * d 0 - 1 ≠ 0 := by omega
  have hpos : 0 < (3 * d 0 - 1).natAbs := Int.natAbs_pos.mpr hne0
  have hdiv_nat : 4 ^ N ∣ (3 * d 0 - 1).natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdiv
    simpa [Int.natAbs_pow] using this
  have hle : 4 ^ N ≤ (3 * d 0 - 1).natAbs := Nat.le_of_dvd hpos hdiv_nat
  have hlt : (3 * d 0 - 1).natAbs < 4 ^ N := by
    have h1 : N < 2 ^ N := Nat.lt_two_pow_self
    have h2 : 2 ^ N ≤ 4 ^ N := Nat.pow_le_pow_left (by omega) N
    omega
  omega

end OMA.P_mo_180250

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180250.main) := by
  intro hmain
  obtain ⟨U, s, hU_open, ⟨u0, hu0⟩, hs_cont, hs_sec⟩ :=
    hmain OMA.P_mo_180250.G OMA.P_mo_180250.H
      OMA.P_mo_180250.isClosed_H OMA.P_mo_180250.isConnected_H
      OMA.P_mo_180250.isInfiniteDim_G OMA.P_mo_180250.isInfiniteDim_quot
  let PhiEquiv : (OMA.P_mo_180250.G ⧸ OMA.P_mo_180250.H) ≃+ (ℕ → OMA.P_mo_180250.T) :=
    QuotientAddGroup.liftEquiv OMA.P_mo_180250.H OMA.P_mo_180250.surjective_Phi
      OMA.P_mo_180250.ker_Phi.symm
  have hPhiEquiv_cont : Continuous PhiEquiv :=
    (QuotientAddGroup.isQuotientMap_mk OMA.P_mo_180250.H).continuous_iff.mpr
      OMA.P_mo_180250.continuous_Phi
  let PhiHomeo : (OMA.P_mo_180250.G ⧸ OMA.P_mo_180250.H) ≃ₜ (ℕ → OMA.P_mo_180250.T) :=
    hPhiEquiv_cont.homeoOfEquivCompactToT2
  obtain ⟨g0, hg0⟩ := QuotientAddGroup.mk_surjective u0
  let V : Set (ℕ → OMA.P_mo_180250.T) := { t | PhiHomeo.symm t + u0 ∈ U }
  have hV_open : IsOpen V :=
    hU_open.preimage (PhiHomeo.symm.continuous.add continuous_const)
  have h0_mem_V : (0 : ℕ → OMA.P_mo_180250.T) ∈ V := by
    have hsymm0 : PhiHomeo.symm 0 = 0 := by
      show PhiEquiv.symm 0 = 0
      exact map_zero PhiEquiv.symm
    simpa [V, hsymm0] using hu0
  rw [isOpen_pi_iff] at hV_open
  obtain ⟨I, u, hu, hI⟩ := hV_open 0 h0_mem_V
  let m : ℕ := I.sup id + 1
  have hm_not_mem : m ∉ I := by
    intro hm
    have := Finset.le_sup (f := id) hm
    dsimp [m] at this
    omega
  let emb : OMA.P_mo_180250.T → (ℕ → OMA.P_mo_180250.T) :=
    fun t => Function.update 0 m t
  have hemb_cont : Continuous emb := by
    refine continuous_pi fun k => ?_
    by_cases hk : k = m
    · subst hk
      simp only [emb, Function.update_self]
      exact continuous_id
    · simp only [emb, Function.update_of_ne hk]
      exact continuous_const
  have hemb_mem : ∀ t : OMA.P_mo_180250.T, emb t ∈ V := by
    intro t
    apply hI
    intro a ha
    have hne : a ≠ m := fun h => hm_not_mem (h ▸ ha)
    simpa [emb, hne] using (hu a ha).2
  let sm : OMA.P_mo_180250.T → OMA.P_mo_180250.G0 :=
    fun t => s ⟨PhiHomeo.symm (emb t) + u0, hemb_mem t⟩ m - g0 m
  have hsm_cont : Continuous sm := by
    have h1 : Continuous (fun t : OMA.P_mo_180250.T =>
        (⟨PhiHomeo.symm (emb t) + u0, hemb_mem t⟩ : U)) :=
      Continuous.subtype_mk ((PhiHomeo.symm.continuous.comp hemb_cont).add continuous_const) _
    exact ((continuous_apply m).comp (hs_cont.comp h1)).sub continuous_const
  have hsm_sec : ∀ t : OMA.P_mo_180250.T, (sm t).1.1 = t := by
    intro t
    let x : OMA.P_mo_180250.G := s ⟨PhiHomeo.symm (emb t) + u0, hemb_mem t⟩
    have hPhi_x : OMA.P_mo_180250.Phi x = PhiEquiv (QuotientAddGroup.mk x) := rfl
    have hPhi_g0 : OMA.P_mo_180250.Phi g0 = PhiEquiv (QuotientAddGroup.mk g0) := rfl
    have hmk_x : QuotientAddGroup.mk x = PhiHomeo.symm (emb t) + u0 := hs_sec _
    have hsub : OMA.P_mo_180250.Phi (x - g0) = emb t := by
      rw [map_sub, hPhi_x, hPhi_g0, hmk_x, hg0, map_add, add_sub_cancel_right]
      exact PhiHomeo.apply_symm_apply (emb t)
    have hm_eq := congrFun hsub m
    simpa [sm, x, emb, OMA.P_mo_180250.Phi] using hm_eq
  exact OMA.P_mo_180250.no_global_section_G0 sm hsm_cont hsm_sec
