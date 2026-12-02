import FormalConjectures.OpenQuantumProblems.«35»

/-! Six-party marginal bounds and complementary flattenings for AME(12,6). -/
namespace AME12Mass
open Finset
open scoped BigOperators Classical
private abbrev W := Fin 12 → Fin 6
private noncomputable def mass (p : W → ℝ) (s : Finset (Fin 12)) (w : W) : ℝ :=
  ∑ x : W, if ∀ i ∈ s, x i = w i then p x else 0

private lemma refine_mass (p : W → ℝ) (s : Finset (Fin 12)) (j : Fin 12) (hj : j ∉ s) (w : W) :
    mass p s w = ∑ a : Fin 6, mass p (insert j s) (Function.update w j a) := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  have test (a : Fin 6) : (∀ i ∈ insert j s, x i = Function.update w j a i) ↔
      a = x j ∧ ∀ i ∈ s, x i = w i := by
    rw [Finset.forall_mem_insert]
    simp only [Function.update_self]
    constructor
    · rintro ⟨e,h⟩
      exact ⟨e.symm, fun i hi => by simpa [Function.update_of_ne (show i ≠ j by rintro rfl; exact hj hi)] using h i hi⟩
    · rintro ⟨rfl,h⟩
      exact ⟨rfl, fun i hi => by simp [Function.update_of_ne (show i ≠ j by rintro rfl; exact hj hi),h i hi]⟩
  simp_rw [test]
  by_cases h : ∀ i ∈ s, x i = w i
  · rw [if_pos h,Finset.sum_eq_single (x j)]
    · exact (if_pos ⟨rfl,h⟩).symm
    · intro b _ ne; exact if_neg (fun e => ne e.1)
    · simp
  · simp only [h, and_false, if_false, Finset.sum_const_zero]

private lemma lower_marginal (p : W → ℝ) {k : ℕ} (hk : k < 12) (v : ℝ)
    (higher : ∀ s : Finset (Fin 12), s.card = k+1 → ∀ w, mass p s w = v) :
    ∀ s : Finset (Fin 12), s.card = k → ∀ w, mass p s w = 6*v := by
  intro s hs w
  have exists_j : ∃ j : Fin 12, j ∉ s := by
    by_contra! h
    have e : s = univ := Finset.eq_univ_of_forall h
    simp [e] at hs
    omega
  obtain ⟨j,hj⟩ := exists_j
  rw [refine_mass p s j hj w]
  have hi : (insert j s).card = k+1 := by rw [card_insert_of_notMem hj,hs]
  simp_rw [higher _ hi]
  simp

private def agreements (x w : W) := univ.filter fun i => x i = w i

private lemma moment (p : W → ℝ) (w : W) (k : ℕ) (v : ℝ)
    (marg : ∀ s : Finset (Fin 12), s.card = k → mass p s w = v) :
    ∑ x : W, p x * ((agreements x w).card.choose k : ℝ) = (Nat.choose 12 k : ℝ)*v := by
  classical
  let ps := (univ : Finset (Fin 12)).powersetCard k
  have choose_id (x : W) : (agreements x w).card.choose k =
      (ps.filter (fun s => ∀ i ∈ s, x i = w i)).card := by
    rw [← Finset.card_powersetCard]
    apply congrArg Finset.card
    ext s
    simp only [ps,mem_powersetCard,mem_filter,subset_univ,true_and]
    have eq : s ⊆ agreements x w ↔ ∀ i ∈ s, x i = w i := by simp [agreements,Finset.subset_iff]
    tauto
  calc
    _ = ∑ x : W, ∑ s ∈ ps, if ∀ i ∈ s, x i = w i then p x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [choose_id, ← Finset.sum_filter]
      simp [mul_comm]
    _ = ∑ s ∈ ps, mass p s w := by rw [Finset.sum_comm]; rfl
    _ = _ := by
      have h : ∀ s ∈ ps, mass p s w = v := fun s hs => marg s (mem_powersetCard.mp hs).2
      rw [Finset.sum_congr rfl h]
      simp [ps,Finset.card_powersetCard]

/-- Every six-wise uniform nonnegative weight table has maximum atom at most 1/61236. -/
theorem max_atom (p : W → ℝ) (pos : ∀ x, 0 ≤ p x)
    (six : ∀ s : Finset (Fin 12), s.card = 6 → ∀ w, mass p s w = 1/46656)
    (w : W) : p w ≤ 1/61236 := by
  have five := lower_marginal p (k:=5) (by decide) _ six
  have four := lower_marginal p (k:=4) (by decide) _ five
  let C (x : W) (k : ℕ) : ℝ := (agreements x w).card.choose k
  let P (x : W) := 48*C x 4 - 240*C x 5 + 720*C x 6
  have positive (x : W) : 0 ≤ P x := by
    have bound : (agreements x w).card ≤ 12 := Finset.card_le_univ _
    change 0 ≤ 48 * ((agreements x w).card.choose 4 : ℝ) -
      240 * ((agreements x w).card.choose 5 : ℝ) + 720 * ((agreements x w).card.choose 6 : ℝ)
    generalize (agreements x w).card = t at bound ⊢
    interval_cases t <;> norm_num [Nat.choose]
  have diag : P w = 498960 := by norm_num [P,C,agreements,Nat.choose]
  have le := Finset.single_le_sum (f:=fun x:W => p x * P x) (fun x _ => mul_nonneg (pos x) (positive x)) (Finset.mem_univ w)
  rw [diag] at le
  have linear : ∑ x : W, p x * P x =
      48 * (∑ x : W, p x * C x 4) - 240 * (∑ x : W, p x * C x 5) + 720 * (∑ x : W, p x * C x 6) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    dsimp [P]
    ring
  rw [linear,moment p w 4 _ (fun s h => four s h w),
    moment p w 5 _ (fun s h => five s h w),moment p w 6 _ (fun s h => six s h w)] at le
  norm_num [Nat.choose] at le ⊢
  linarith
end AME12Mass
namespace AME12Density
open OpenQuantumProblem35 AME12Mass Finset
open scoped BigOperators Classical
private abbrev Half := Config 6 6
private abbrev L := leftIndex (n:=12) (m:=6) (by decide)
private abbrev R := rightIndex (n:=12) (m:=6) (by decide)
private def joined (ab : Half × Half) : W := combineFirst 6 (by decide) ab.1 ab.2
private def halves : Half × Half ≃ W where
  toFun := joined
  invFun := fun x => (fun i => x (L i), fun i => x (R i))
  left_inv := by rintro ⟨a,b⟩; ext i <;> simp [joined,L,R]
  right_inv := by
    intro x
    funext i
    by_cases h : i.val < 6
    · change combineFirst 6 _ _ _ i = x i
      simp [combineFirst,h,L,leftIndex]
    · change combineFirst 6 _ _ _ i = x i
      simp [combineFirst,h,R,rightIndex,show 6+(i.val-6) = i.val by omega]
private def shuffle (σ : Equiv.Perm (Fin 12)) : W ≃ W where
  toFun := fun x i => x (σ i)
  invFun := fun x i => x (σ.symm i)
  left_inv := by intro x; ext i; simp
  right_inv := by intro x; ext i; simp

/-- The diagonal of every six-party reduction is the uniform distribution. -/
theorem six_mass (ψ : StateVector 12 6) (ame : IsAME ψ) (s : Finset (Fin 12))
    (size : s.card = 6) (w : W) :
    mass (fun x => Complex.normSq (ψ x)) s w = 1/46656 := by
  classical
  let e : Fin 6 ≃ s := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  let c (i : Fin 6) : Fin 12 := (e i).val
  have ci : Function.Injective c := Subtype.val_injective.comp e.injective
  have li : Function.Injective L := by intro i j h; exact Fin.ext (congrArg (fun t : Fin 12 => t.val) h)
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair c L ci li
  let E := halves.trans (shuffle σ)
  let a : Half := fun i => w (c i)
  have left (ab : Half × Half) (i : Fin 6) : E ab (c i) = ab.1 i := by
    change combineFirst 6 (by decide) ab.1 ab.2 (σ (c i)) = ab.1 i
    rw [hs i]
    exact combineFirst_leftIndex _ _ _ _
  have agrees (ab : Half × Half) : (∀ i ∈ s, E ab i = w i) ↔ ab.1 = a := by
    constructor
    · intro h; funext i; exact (left ab i).symm.trans (h (c i) (e i).property)
    · intro eq i hi
      obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
      have id : c j = i := congrArg Subtype.val hj
      rw [← id,left,eq]
  have diagonal := congrFun (congrFun (ame.2 σ) a) a
  change (∑ b : Half, ψ (E (a,b)) * star (ψ (E (a,b)))) = maximallyMixed 6 6 a a at diagonal
  rw [maximallyMixed_apply] at diagonal
  have real_part := congrArg Complex.re diagonal
  have sum : ∑ b : Half, Complex.normSq (ψ (E (a,b))) = 1/46656 := by
    simpa [Complex.re_sum,Complex.mul_conj,Half,Config] using real_part
  unfold mass
  rw [← E.sum_comp]
  simp_rw [agrees]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simpa using sum
  · intro b _ ne; simp [ne]
  · simp

theorem probability_bound (ψ : StateVector 12 6) (ame : IsAME ψ) (w : W) :
    Complex.normSq (ψ w) ≤ 1/61236 :=
  max_atom _ (fun x => Complex.normSq_nonneg (ψ x)) (six_mass ψ ame) w
end AME12Density
namespace AME12Density
open OpenQuantumProblem35 AME12Mass Finset
open scoped BigOperators Classical
/-- A normalized candidate has at least 61236 nonzero amplitudes. Equality
would force all nonzero probabilities equal, contradicting a six-site marginal. -/
theorem support_strict (ψ : StateVector 12 6) (ame : IsAME ψ) :
    61236 < (univ.filter (fun x : W => ψ x ≠ 0)).card := by
  classical
  let p (x : W) := Complex.normSq (ψ x)
  let S := univ.filter fun x : W => ψ x ≠ 0
  have small (x : W) : p x ≤ 1/61236 := probability_bound ψ ame x
  have all : ∑ x : W, p x = 1 := by
    have h := isNormalized_iff_norm_sq_eq_one ψ |>.mp ame.1
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa only [p,Complex.sq_norm] using h
  have total : ∑ x ∈ S, p x = 1 := by
    rw [← all]
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro x _ out
    have zero : ψ x = 0 := by simpa [S] using out
    simp [p,zero]
  by_contra! few
  change S.card ≤ 61236 at few
  have capacity : ∑ x ∈ S, p x ≤ ∑ _x ∈ S, (1/61236 : ℝ) := Finset.sum_le_sum fun x _ => small x
  rw [total,Finset.sum_const,nsmul_eq_mul] at capacity
  have cap : (S.card : ℝ) ≤ 61236 := by exact_mod_cast few
  have flat (x : W) (hx : x ∈ S) : p x = 1/61236 := by
    by_contra! ne
    have strict := Finset.sum_lt_sum (s:=S) (f:=p) (g:=fun _ => (1/61236:ℝ))
      (fun y _ => small y) ⟨x,hx,lt_of_le_of_ne (small x) ne⟩
    rw [total,Finset.sum_const,nsmul_eq_mul] at strict
    linarith
  let s := (univ : Finset (Fin 12)).filter (fun i => i.val < 6)
  let w : W := fun _ => 0
  have marg := six_mass ψ ame s (by decide) w
  let T := S.filter fun x => ∀ i ∈ s, x i = w i
  have count : mass p s w = (T.card : ℝ) / 61236 := by
    unfold mass
    rw [← sum_filter]
    calc
      _ = ∑ x ∈ T, p x := by
        symm
        apply Finset.sum_subset
        · intro x h
          exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
        · intro x h out
          have bad : x ∉ S := fun hx => out (mem_filter.mpr ⟨hx,(mem_filter.mp h).2⟩)
          have zero : ψ x = 0 := by simpa [S] using bad
          simp [p,zero]
      _ = ∑ _x ∈ T, (1/61236:ℝ) := Finset.sum_congr rfl fun x h => flat x (mem_filter.mp h).1
      _ = _ := by simp [div_eq_mul_inv]
  change mass p s w = 1/46656 at marg
  have impossible : (T.card : ℝ)*46656 = 61236 := by linarith [count,marg]
  have nat_eq : T.card*46656 = 61236 := by exact_mod_cast impossible
  omega
end AME12Density
namespace AME12Density
open OpenQuantumProblem35 AME12Mass Finset
open scoped BigOperators Classical
/-- A state that is flat on its support must have at least two supported
configurations per six-coordinate assignment. -/
theorem flat_support_bound (ψ : StateVector 12 6) (ame : IsAME ψ)
    (q : ℝ) (flat : ∀ x : W, ψ x ≠ 0 → Complex.normSq (ψ x) = q) :
    93312 ≤ (univ.filter (fun x : W => ψ x ≠ 0)).card := by
  classical
  let S := univ.filter fun x : W => ψ x ≠ 0
  let s := (univ : Finset (Fin 12)).filter (fun i => i.val < 6)
  let w : W := fun _ => 0
  let T := S.filter fun x => ∀ i ∈ s, x i = w i
  have same (x : W) : Complex.normSq (ψ x) = if ψ x ≠ 0 then q else 0 := by
    by_cases h : ψ x ≠ 0
    · rw [if_pos h,flat x h]
    · simp [not_ne_iff.mp h]
  have hsum : (S.card : ℝ)*q = 1 := by
    have h := (isNormalized_iff_norm_sq_eq_one ψ).mp ame.1
    rw [EuclideanSpace.norm_sq_eq] at h
    simp only [Complex.sq_norm,same,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at h
    exact h
  have hfiber : (T.card : ℝ)*q = 1/46656 := by
    have h := six_mass ψ ame s (by decide) w
    unfold mass at h
    simp_rw [same,← Finset.sum_filter] at h
    simp only [Finset.sum_const,nsmul_eq_mul] at h
    simpa only [T,S,Finset.filter_filter,and_comm] using h
  have hq : q ≠ 0 := by intro z; simp [z] at hsum
  have eq : (S.card : ℝ) = 46656 * T.card := by
    apply mul_right_cancel₀ hq
    rw [hsum,mul_assoc,hfiber]; norm_num
  have nat_eq : S.card = 46656*T.card := by exact_mod_cast eq
  have lo : 61236 < S.card := support_strict ψ ame
  change 93312 ≤ S.card
  omega
end AME12Density
namespace OMA.R_OpenQuantumProblem35_ame_12_6_open_R1
open OpenQuantumProblem35 Finset
open scoped BigOperators Classical Matrix
private abbrev HalfConfig := Config 6 6
private abbrev Codewords := Fin 6 → Config 11 6 → ℂ

/-- The six slices select the computational-basis value at party zero. -/
private def amplitude (F : Codewords) (x : Config 12 6) := F (x 0) (fun j => x j.succ)

private def table (F : Codewords) (σ : Equiv.Perm (Fin 12)) : Matrix HalfConfig HalfConfig ℂ :=
  fun a b => amplitude F (permuteConfig σ (combineFirst 6 (by decide) a b))

/-- Find six slices with the necessary sharp moment bound and with the specified
Gram matrix only for cuts whose retained side includes party zero. -/
def H1 : Prop :=
  ∃ F : Fin 6 → Config 11 6 → ℂ,
    let amp (x : Config 12 6) := F (x 0) (fun i => x i.succ)
    let matrix (σ : Equiv.Perm (Fin 12)) : Matrix (Config 6 6) (Config 6 6) ℂ :=
      fun a b => amp (permuteConfig σ (combineFirst 6 (by decide) a b))
    IsNormalized (mkStateVector amp) ∧
      (∀ x, Complex.normSq (amp x) ≤ 1/61236) ∧
      61236 < (univ.filter (fun x => amp x ≠ 0)).card ∧
      ∀ σ : Equiv.Perm (Fin 12), (σ 0).val < 6 →
        matrix σ * (matrix σ)ᴴ = ((46656 : ℂ)⁻¹) • 1

/-- A square flattening with a prescribed positive scalar row Gram matrix
has the same column Gram matrix. -/
def H2 : Prop :=
  ∀ (A : Matrix (Config 6 6) (Config 6 6) ℂ), A * Aᴴ = ((46656 : ℂ)⁻¹) • 1 →
    Aᴴ * A = ((46656 : ℂ)⁻¹) • 1

theorem gram_duality : H2 := by
  intro A h
  have inv : A * ((46656 : ℂ) • Aᴴ) = 1 := by
    rw [Matrix.mul_smul,h,smul_smul]; norm_num
  have other := mul_eq_one_comm.mp inv
  rw [Matrix.smul_mul] at other
  calc
    Aᴴ * A = ((46656 : ℂ)⁻¹ * 46656) • (Aᴴ * A) := by norm_num
    _ = _ := by rw [← smul_smul,other]

private def flip (i : Fin 12) : Fin 12 :=
  if h : i.val < 6 then ⟨i.val+6,by omega⟩ else ⟨i.val-6,by omega⟩
private def exchange : Equiv.Perm (Fin 12) where
  toFun := flip
  invFun := flip
  left_inv := by decide
  right_inv := by decide

private lemma swapped (F : Codewords) (σ : Equiv.Perm (Fin 12)) :
    table F (σ.trans exchange) = (table F σ)ᵀ := by
  ext a b
  change amplitude F _ = amplitude F _
  apply congrArg (amplitude F)
  funext i
  change combineFirst 6 _ a b (flip (σ i)) = combineFirst 6 _ b a (σ i)
  by_cases h : (σ i).val < 6
  · simp [combineFirst,flip,h]
  · simp [combineFirst,flip,h,show (σ i).val-6 < 6 by omega]

private lemma gram_density (F : Codewords) (σ : Equiv.Perm (Fin 12)) :
    reducedDensityFirst 6 (n:=12) (by decide) (permuteState σ (mkStateVector (amplitude F))) =
      table F σ * (table F σ)ᴴ := by
  ext a b
  simp [reducedDensityFirst,table,Matrix.mul_apply]
private lemma mixed : maximallyMixed 6 6 = ((46656 : ℂ)⁻¹) • (1 : Matrix HalfConfig HalfConfig ℂ) := by
  norm_num [maximallyMixed,Config]

/-- Every actual AME supplies the six slices, including the support restrictions. -/
theorem necessary : ExistsAME 12 6 → H1 := by
  rintro ⟨ψ,h⟩
  let F : Codewords := fun a y => ψ (Fin.cons a y)
  have same (x : Config 12 6) : amplitude F x = ψ x := by
    change ψ (Fin.cons (x 0) (Fin.tail x)) = ψ x
    rw [Fin.cons_self_tail]
  have vec : mkStateVector (amplitude F) = ψ := by ext x; exact same x
  refine ⟨F,vec ▸ h.1,?_,?_,?_⟩
  · intro x
    change Complex.normSq (amplitude F x) ≤ _
    rw [same]; exact AME12Density.probability_bound ψ h x
  · change 61236 < (univ.filter (fun x => amplitude F x ≠ 0)).card
    simpa only [same] using AME12Density.support_strict ψ h
  · intro σ _
    change table F σ * (table F σ)ᴴ = _
    rw [← gram_density,vec,← mixed]
    exact h.2 σ

theorem main : H1 → H2 → type_of% @OpenQuantumProblem35.ame_12_6_open := by
  rintro ⟨F,norm,_,_,half⟩ dual
  refine ⟨mkStateVector (amplitude F),norm,?_⟩
  intro σ
  change reducedDensityFirst 6 (n:=12) _ _ = maximallyMixed 6 6
  rw [gram_density,mixed]
  by_cases h : (σ 0).val < 6
  · exact half σ h
  have in_left : ((σ.trans exchange) 0).val < 6 := by
    change (flip (σ 0)).val < 6
    simp [flip,h]; omega
  have rev := half _ in_left
  change table F (σ.trans exchange) * (table F (σ.trans exchange))ᴴ = _ at rev
  rw [swapped] at rev
  have cols := dual _ rev
  ext a b
  have ba := congrFun (congrFun cols b) a
  simpa [Matrix.mul_apply,Matrix.one_apply,mul_comm,eq_comm] using ba

end OMA.R_OpenQuantumProblem35_ame_12_6_open_R1
