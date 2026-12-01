import OMAStatements.S_mo_506146

/-! A counterexample to reconstructing an unknown inner matrix from sampled flags, including the ordered-data rigidity needed for an arbitrary exact interpolation routine. -/

section
open Complex Matrix OMA.S_mo_506146
open scoped ComplexConjugate ENNReal
namespace FelixFlags

lemma ordered_nonneg (A B : Mat) : 0 ≤ orderedSq A B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
lemma flag_nonneg (A B : Mat) : 0 ≤ flagSq A B := le_min (ordered_nonneg ..) (ordered_nonneg ..)

lemma ordered_zero (A B : Mat) : orderedSq A B = 0 ↔ ∀ j, projector A j = projector B j := by
  constructor
  · intro h j
    ext r s
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j (_ : j ∈ Finset.univ) =>
      Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ =>
        Complex.normSq_nonneg (projector A j r s - projector B j r s))).mp h j (Finset.mem_univ _)
    have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun r (_ : r ∈ Finset.univ) =>
      Finset.sum_nonneg fun s _ => Complex.normSq_nonneg (projector A j r s - projector B j r s))).mp hj r (Finset.mem_univ _)
    have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun s (_ : s ∈ Finset.univ) =>
      Complex.normSq_nonneg (projector A j r s - projector B j r s))).mp hr s (Finset.mem_univ _)
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hs)
  · intro h
    simp [orderedSq,h]

lemma flag_zero (A B : Mat) : flagSq A B = 0 ↔ flag A = flag B := by
  have hmin {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : min x y = 0 ↔ x=0 ∨ y=0 := by
    rw [min_eq_iff]
    constructor
    · rintro (h|h)
      · exact Or.inl h.1
      · exact Or.inr h.1
    · rintro (rfl|rfl)
      · exact Or.inl ⟨rfl, hy⟩
      · exact Or.inr ⟨rfl, hx⟩
  rw [flagSq,hmin (ordered_nonneg ..) (ordered_nonneg ..),ordered_zero,ordered_zero,
    flag,flag,Sym2.eq_iff]
  constructor
  · rintro (h|h)
    · exact Or.inl ⟨h 0,h 1⟩
    · exact Or.inr ⟨h 0,h 1⟩
  · rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
    · left; intro j; fin_cases j <;> assumption
    · right; intro j; fin_cases j <;> assumption

lemma uniform_zero_iff (A B : Frame) : uniformLoss A B = 0 ↔
    ∀ w : ℂ, Complex.normSq w = 1 → flag (A w) = flag (B w) := by
  constructor
  · intro h w hw
    have hi := le_iSup (fun z : {z : ℂ // normSq z = 1} => ENNReal.ofReal (flagSq (A z) (B z))) ⟨w,hw⟩
    change _ ≤ uniformLoss A B at hi
    rw [h, le_zero_iff, ENNReal.ofReal_eq_zero] at hi
    exact (flag_zero ..).mp (le_antisymm hi (flag_nonneg ..))
  · intro h
    apply le_zero_iff.mp
    apply iSup_le
    intro w
    simp [(flag_zero ..).mpr (h w w.property)]
lemma uniform_ordered_zero (A B : Frame) : uniformOrderedLoss A B = 0 ↔
    ∀ w : ℂ, Complex.normSq w = 1 → ∀ j, projector (A w) j = projector (B w) j := by
  constructor
  · intro h w hw
    have hi := le_iSup (fun z : {z : ℂ // normSq z = 1} => ENNReal.ofReal (orderedSq (A z) (B z))) ⟨w,hw⟩
    change _ ≤ uniformOrderedLoss A B at hi
    rw [h, le_zero_iff, ENNReal.ofReal_eq_zero] at hi
    exact (ordered_zero ..).mp (le_antisymm hi (ordered_nonneg ..))
  · intro h
    apply le_zero_iff.mp
    apply iSup_le
    intro w
    simp [(ordered_zero ..).mpr (h w w.property)]

end FelixFlags
end

section
open Complex Matrix OMA.S_mo_506146
open scoped ComplexConjugate

namespace FelixFlags
noncomputable section

def U (w : ℂ) : Mat := !![(1+w)/2,(w-1)/2;(w-1)/2,(1+w)/2]
def V (w : ℂ) : Mat := !![(1+w)/2,(1-w)/2;(1-w)/2,(1+w)/2]
def plus : Mat := !![1/2,1/2;1/2,1/2]
def minus : Mat := !![1/2,-1/2;-1/2,1/2]

lemma U_affine : U = affine minus plus := by
  funext w
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U,affine,plus,minus,smul_eq_mul] <;> ring
lemma V_affine : V = affine plus minus := by
  funext w
  ext i j
  fin_cases i <;> fin_cases j <;> simp [V,affine,plus,minus,smul_eq_mul] <;> ring

lemma unitary_U (w : ℂ) (hw : normSq w = 1) : (U w)ᴴ * U w = 1 := by
  have hy : w * conj w = 1 := by rw [Complex.mul_conj, hw]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [U,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
      Fin.sum_univ_two, Matrix.one_apply, map_ofNat] <;> linear_combination hy/2
lemma unitary_V (w : ℂ) (hw : normSq w = 1) : (V w)ᴴ * V w = 1 := by
  have hy : w * conj w = 1 := by rw [Complex.mul_conj, hw]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [V,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,
      Fin.sum_univ_two, Matrix.one_apply, map_ofNat] <;> first | linear_combination hy/2 | linear_combination -hy/2

lemma inner_U : affineInner U := ⟨⟨_,_,U_affine⟩,unitary_U⟩
lemma inner_V : affineInner V := ⟨⟨_,_,V_affine⟩,unitary_V⟩

end
end FelixFlags
end

section
open Complex Matrix OMA.S_mo_506146
open scoped ComplexConjugate ENNReal

namespace FelixFlags

lemma nodes_circle (k : Fin 3) : Complex.normSq (node k) = 1 := by
  fin_cases k <;> norm_num [node]

lemma affine_three (A B C : Mat)
    (h : ∀ k, A + node k • B + (node k)^2 • C = 0) :
    ∀ w : ℂ, A + w • B + w^2 • C = 0 := by
  intro w
  ext i j
  have h0 := congrArg (fun X : Mat => X i j) (h 0)
  have h1 := congrArg (fun X : Mat => X i j) (h 1)
  have h2 := congrArg (fun X : Mat => X i j) (h 2)
  have hnode : node 2 = Complex.I := rfl
  rw [hnode] at h2
  norm_num [node,smul_eq_mul,Complex.I_sq] at h0 h1 h2 ⊢
  linear_combination ((1+w^2+2*w-Complex.I*(1-w^2))/4)*h0 +
    ((1+w^2-2*w+Complex.I*(1-w^2))/4)*h1 + (1-w^2)/2*h2

lemma ordered_unique {F G : Frame} (hF : affineInner F) (hG : rationalOrderOne G)
    (he : ∀ k, G (node k) = F (node k)) :
    ∀ w : ℂ, Complex.normSq w = 1 → G w = F w := by
  obtain ⟨⟨A,B,rfl⟩,-⟩ := hF
  obtain ⟨N,M,D,E,h⟩ := hG
  have eqn (w : ℂ) : affine A B w * affine D E w - affine N M w =
      (A*D-N) + w • (A*E+B*D-M) + w^2 • (B*E) := by
    simp only [affine, add_mul, mul_add, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_sub, smul_smul, pow_two]
    abel
  have hzero (k : Fin 3) : (A*D-N) + node k • (A*E+B*D-M) + (node k)^2 • (B*E) = 0 := by
    rw [← eqn, ←he k, (h _ (nodes_circle k)).2, sub_self]
  intro w hw
  apply (h w hw).1.mul_right_cancel
  rw [(h w hw).2]
  exact (sub_eq_zero.mp ((eqn w).trans (affine_three _ _ _ hzero w))).symm

end FelixFlags
end

section
open Complex Matrix OMA.S_mo_506146
open scoped ComplexConjugate ENNReal
noncomputable section
namespace FelixFlags

lemma at_nodes : samples U = samples V := by
  funext k
  change s(projector (U (node k)) 0,projector (U (node k)) 1) =
    s(projector (V (node k)) 0,projector (V (node k)) 1)
  rw [Sym2.eq_iff]
  fin_cases k
  · left
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [node,U,V,projector]
  · left
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [node,U,V,projector]
  · right
    change projector (U I) 0 = projector (V I) 1 ∧ projector (U I) 1 = projector (V I) 0
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;> norm_num [U,V,projector,Complex.mul_re,Complex.mul_im, Complex.div_re,Complex.div_im,Complex.normSq_apply]

def t : ℂ := (3+4*Complex.I)/5
lemma t_circle : normSq t = 1 := by
  norm_num [t,Complex.normSq_apply,Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im]

lemma unequal : flag (U t) ≠ flag (V t) := by
  intro heq
  rcases Sym2.eq_iff.mp heq with h|h
  · have he := congrArg (fun M : Mat => (M 0 1).im) h.1
    norm_num [U,V,t,projector,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply] at he
  · have he := congrArg (fun M : Mat => (M 0 0).re) h.1
    norm_num [U,V,t,projector,Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply] at he

lemma ordered_example : flag (1 : Mat) = flag (swapCols 1) ∧
    orderedSq 1 1 = 0 ∧ orderedSq 1 (swapCols 1) = 4 := by
  refine ⟨?_,(ordered_zero ..).mpr (fun _ => rfl),?_⟩
  · rw [flag,flag,Sym2.eq_iff]
    exact Or.inr ⟨rfl,rfl⟩
  · norm_num [orderedSq,projector,swapCols,Fin.sum_univ_two,Matrix.one_apply,Complex.normSq_apply]

end FelixFlags
end

section
open Complex Matrix OMA.S_mo_506146
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FelixFlags

theorem impossible (M : Representatives → Frame)
    (hM : ∀ A : Representatives, (∃ W, affineInner W ∧ ∀ k, W (node k) = A k) →
        rationalOrderOne (M A) ∧ ∀ k, M A (node k) = A k)
    (loss : Frame → Frame → ℝ≥0∞)
    (he : ∀ G W, (∀ w, normSq w = 1 → G w = W w) → loss G W = 0)
    (hf : ∀ G W, loss G W = 0 → ∀ w, normSq w = 1 → flag (G w) = flag (W w)) :
    ¬ ∃ select : Samples → Representatives, ∀ W, affineInner W →
      (∀ k, flag (select (samples W) k) = samples W k) ∧
      ∀ A : Representatives, (∀ k, flag (A k) = samples W k) →
        loss (M (select (samples W))) W ≤ loss (M A) W := by
  rintro ⟨select,hs⟩
  have hz (W : Frame) (hW : affineInner W) : loss (M (select (samples W))) W = 0 := by
    let A : Representatives := fun k => W (node k)
    obtain ⟨hr,hn⟩ := hM A ⟨W,hW,fun _ => rfl⟩
    have hbound := (hs W hW).2 A (fun _ => rfl)
    rw [he _ _ (ordered_unique hW hr hn)] at hbound
    exact le_zero_iff.mp hbound
  have hu := hf _ _ (hz U inner_U) t t_circle
  have hv := hf _ _ (hz V inner_V) t t_circle
  rw [at_nodes] at hu
  exact unequal (hu.symm.trans hv)

theorem complete : type_of% @OMA.S_mo_506146.main := by
  refine ⟨ordered_example, ⟨U,V,inner_U,inner_V,at_nodes,t,t_circle,?_⟩, ?_⟩
  · exact (flag_nonneg ..).lt_of_ne (Ne.symm (fun h => unequal ((flag_zero ..).mp h)))
  · intro M hM loss hL
    apply impossible M hM loss
    · intro G W he
      rcases hL with rfl|rfl
      · exact (uniform_zero_iff ..).mpr (fun w hw => congrArg flag (he w hw))
      · exact (uniform_ordered_zero ..).mpr (fun w hw j => congrArg (fun X => projector X j) (he w hw))
    · intro G W hz w hw
      rcases hL with rfl|rfl
      · exact (uniform_zero_iff ..).mp hz w hw
      · have h := (uniform_ordered_zero ..).mp hz w hw
        exact Sym2.eq_iff.mpr (Or.inl ⟨h 0,h 1⟩)

end FelixFlags
end

theorem OMA.solution : type_of% @OMA.S_mo_506146.main := FelixFlags.complete
