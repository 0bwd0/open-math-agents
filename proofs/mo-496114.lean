import OMAStatements.S_mo_496114
import Mathlib
open OMA.S_mo_496114 Set
private noncomputable def squeeze (a : ℝ) : P →L[ℝ] P :=
  (a⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (a • ContinuousLinearMap.snd ℝ ℝ ℝ)
private lemma sqapp (a : ℝ) (x : P) : squeeze a x = (a⁻¹*x.1,a*x.2) := rfl
private lemma small {a x y : ℝ} (h : x^2+y^2 < (a/4)^2) (ha : 0 < a) :
    -a/4 < x ∧ x < a/4 ∧ -a/4 < y ∧ y < a/4 := by
  constructor
  · nlinarith [sq_nonneg y, sq_nonneg (x+a/4)]
  constructor
  · nlinarith [sq_nonneg y, sq_nonneg (x-a/4)]
  constructor
  · nlinarith [sq_nonneg x, sq_nonneg (y+a/4)]
  · nlinarith [sq_nonneg x, sq_nonneg (y-a/4)]
private lemma coord {x y : ℝ} (hx : x ∈ Ico (-(1/2):ℝ) (-(1/2)+1)) (hy : y ∈ Ico (-(1/2):ℝ) (-(1/2)+1)) (h : (x : AddCircle (1:ℝ)) = ↑y) : x = y :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).mp h
private noncomputable def thin (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1) : Ball where
  r := a/4
  pos := by positivity
  liftMap := squeeze a
  smooth := (squeeze a).contDiff.contDiffOn
  sympl := by
    intro x hx u v
    rw [(squeeze a).fderiv, sqapp, sqapp]
    simp only [omega]
    field_simp
  inj := by
    have hb (x : P) (hx : x ∈ disk (a/4)) :
        (squeeze a x).1 ∈ Ico (-(1/2):ℝ) (-(1/2)+1) ∧ (squeeze a x).2 ∈ Ico (-(1/2):ℝ) (-(1/2)+1) := by
      rcases small hx ha with ⟨h1,h2,h3,h4⟩
      rw [sqapp]; simp only [mem_Ico]
      have e : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
      have h5 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr ha)
      have h6 := mul_lt_mul_of_pos_left h2 (inv_pos.mpr ha)
      have h7 := mul_lt_mul_of_pos_left h3 ha
      have h8 := mul_lt_mul_of_pos_left h4 ha
      have h9 := mul_le_mul_of_nonneg_left ha' ha.le
      constructor <;> constructor <;> nlinarith
    intro x hx y hy h
    have h1 := coord (hb x hx).1 (hb y hy).1 (congrArg Prod.fst h)
    have h2 := coord (hb x hx).2 (hb y hy).2 (congrArg Prod.snd h)
    rw [sqapp, sqapp] at h1 h2
    exact Prod.ext (mul_left_cancel₀ (inv_ne_zero ha.ne') h1) (mul_left_cancel₀ ha.ne' h2)
  opened := by
    have ho : IsOpenMap q := IsOpenMap.prodMap (QuotientAddGroup.isOpenMap_coe) (QuotientAddGroup.isOpenMap_coe)
    rw [Set.image_comp]
    apply ho
    let g : P → P := fun x => (a*x.1,a⁻¹*x.2)
    have he : (squeeze a) '' disk (a/4) = g ⁻¹' disk (a/4) := by
      ext x
      constructor
      · rintro ⟨y,hy,rfl⟩
        simpa [g,sqapp, mul_assoc, ← mul_assoc, ha.ne'] using hy
      · intro hx
        refine ⟨g x,hx,?_⟩
        simp [sqapp,g,ha.ne']
    rw [he]
    apply IsOpen.preimage (by dsimp [g]; fun_prop)
    apply isOpen_lt _ continuous_const
    fun_prop
private noncomputable def path (t : ℝ) : P := (t/8,0)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496114.main) := by
  intro h
  have nc : q (path 0) ≠ q (path 1) := by
    intro he
    have hh := coord (x:=0/8) (y:=1/8) (by norm_num) (by norm_num) (congrArg Prod.fst he)
    norm_num at hh
  have hp := h path (by unfold path; fun_prop) ⟨0,by norm_num,1,by norm_num,nc⟩
  let L := sInf (costs path)
  let a := min 1 (L / (Real.sqrt Real.pi + 1))
  have hL : 0 < L := hp
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha' : a ≤ 1 := min_le_left ..
  let b := thin a ha ha'
  have hm : Real.sqrt (Real.pi*(a/4)^2) ∈ costs path := by
    refine ⟨1,fun _ => b,?_,?_⟩
    · intro t ht
      refine ⟨0,(a*(t/8),0),?_,?_⟩
      · change (a*(t/8))^2 + 0^2 < (a/4)^2
        have ht0 := ht.1
        have ht1 := ht.2
        have h1 := mul_le_mul_of_nonneg_left ht1 ha.le
        nlinarith [mul_nonneg ha.le ht0, sq_nonneg (a*(t/8)), mul_self_lt_mul_self (show 0 ≤ a*(t/8) by positivity) (show a*(t/8) < a/4 by nlinarith)]
      · change q (squeeze a _) = q _
        simp [sqapp, path, ha.ne']
    · simp [b,thin]
  have hb : BddBelow (costs path) := by
    refine ⟨0,?_⟩
    rintro _ ⟨n,b,_,rfl⟩
    exact Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hu := csInf_le hb hm
  rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq (by positivity)] at hu
  have hl : a ≤ L / (Real.sqrt Real.pi + 1) := min_le_right ..
  have hh := (le_div_iff₀ (show 0 < Real.sqrt Real.pi + 1 by positivity)).mp hl
  change L ≤ _ at hu
  nlinarith [mul_nonneg ha.le (Real.sqrt_nonneg Real.pi)]
