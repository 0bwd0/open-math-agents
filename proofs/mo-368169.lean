import OMAStatements.S_mo_368169
import Mathlib

open OMA.S_mo_368169
namespace OMA.S_mo_368169
variable {F : Type} [Field F] {n k : ℕ}

private lemma compPoly {α β : Type} {p : (α → F) → F} (hp : Poly p)
    (g : α → (β → F) → F) (hg : ∀ i, Poly (g i)) : Poly (fun x => p (fun i => g i x)) := by
  induction hp with
  | const c => exact Poly.const c
  | var i => exact hg i
  | add _ _ h j => exact h.add j
  | mul _ _ h j => exact h.mul j

private lemma clearPoly {α : Type} {p : (α → F) → F} (hp : Poly p) (i : α) :
    ∃ q d, Poly q ∧ ∀ x : α → F, x i ≠ 0 → q x = x i ^ (d : ℕ) * p (fun j => x j / x i) := by
  have powP (d : ℕ) : Poly (fun x : α → F => x i ^ d) := by
    induction d with
    | zero => simpa using (Poly.const (ι := α) (1 : F))
    | succ d ih => simpa [pow_succ] using (ih.mul (Poly.var i))
  induction hp with
  | const c => exact ⟨_, 0, Poly.const c, by simp⟩
  | var j => exact ⟨_, 1, Poly.var j, by intros; field_simp⟩
  | add _ _ ih jh =>
    obtain ⟨a,d,ha,ea⟩ := ih
    obtain ⟨b,e,hb,eb⟩ := jh
    refine ⟨_,d+e, (ha.mul (powP e)).add (hb.mul (powP d)), ?_⟩
    intro x hx
    simp only [ea x hx, eb x hx, pow_add]; ring
  | mul _ _ ih jh =>
    obtain ⟨a,d,ha,ea⟩ := ih
    obtain ⟨b,e,hb,eb⟩ := jh
    refine ⟨_,d+e, ha.mul hb, ?_⟩
    intro x hx
    simp only [ea x hx, eb x hx, pow_add]; ring

private lemma minorPoly (I : Idx n k) : Poly (fun x : Fin n × Fin k → F => pl (Matrix.of (fun a b => x (a,b))) I) := by
  classical
  have sumP {β : Type} (s : Finset β) (f : β → (Fin n × Fin k → F) → F) (h : ∀ i, Poly (f i)) : Poly (fun x => ∑ i ∈ s, f i x) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Poly.const (ι := Fin n × Fin k) (0 : F))
    | insert a s ha ih => simpa [ha] using (h a).add ih
  have prodP {β : Type} (s : Finset β) (f : β → (Fin n × Fin k → F) → F) (h : ∀ i, Poly (f i)) : Poly (fun x => ∏ i ∈ s, f i x) := by
    induction s using Finset.induction_on with
    | empty => simpa using (Poly.const (ι := Fin n × Fin k) (1 : F))
    | insert a s ha ih => simpa [ha] using (h a).mul ih
  simp only [pl, Matrix.det_apply, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Units.smul_def, zsmul_eq_mul]
  apply sumP
  intro σ
  apply Poly.mul (Poly.const _)
  apply prodP
  intro a
  exact Poly.var _

private noncomputable def normM (A : Frame F n k) (I : Idx n k) := A * (A.submatrix I id)⁻¹

private lemma normEntry (A : Frame F n k) (I : Idx n k) (h : pl A I ≠ 0) (a : Fin n) (j : Fin k) :
    normM A I a j = chart A I (Function.update I j a) := by
  classical
  let D := A.submatrix I id
  have hu : IsUnit D.det := isUnit_iff_ne_zero.mpr h
  have he : normM A I * D = A := by simp [normM,D, Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu]
  have row : (∑ l, normM A I a l • D l) = A a := by
    ext b
    simpa [Matrix.mul_apply] using congrArg (fun M : Frame F n k => M a b) he
  have hm : A.submatrix (Function.update I j a) id = D.updateRow j (A a) := by
    ext r c
    by_cases hr : r = j <;> simp [hr, D, Matrix.updateRow, Function.update]
  apply (eq_div_iff h).2
  change _ = (A.submatrix (Function.update I j a) id).det
  rw [hm, ← row, Matrix.det_updateRow_sum]
  rfl
end OMA.S_mo_368169

theorem OMA.solution : type_of% @OMA.S_mo_368169.main := by
  classical
  intro F _ _ _ n k _ _ U hU horb
  constructor
  · intro ho A hA
    obtain ⟨I, hI⟩ := hU hA
    have hn (B : Frame F n k) (h : pl B I ≠ 0) : normM B I ∈ U ↔ B ∈ U := by
      apply horb B ⟨I,h⟩
      simpa [Matrix.det_nonsing_inv, pl] using inv_ne_zero h
    obtain ⟨p,hp,hpa,hw⟩ := ho _ ((hn A hI).2 hA)
    let g (ij : Fin n × Fin k) (x : Idx n k → F) := x (Function.update I ij.2 ij.1)
    have eqn (B : Frame F n k) (h : pl B I ≠ 0) : (fun ij => g ij (chart B I)) = coords (normM B I) := by
      funext ij; exact (normEntry B I h _ _).symm
    refine ⟨I,_,hI,compPoly hp g (fun _ => Poly.var _), ?_, ?_⟩
    · simpa only [eqn A hI] using hpa
    · intro B hB hpB
      apply (hn B hB).1
      apply hw
      · refine ⟨I, ?_⟩
        change ((B * (B.submatrix I id)⁻¹).submatrix I id).det ≠ 0
        rw [Matrix.submatrix_mul _ _ I id id Function.bijective_id]
        change ((B.submatrix I id) * (B.submatrix I id)⁻¹).det ≠ 0
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB), Matrix.det_one]
        exact one_ne_zero
      · simpa only [eqn B hB] using hpB
  · intro ho A hA
    obtain ⟨I,p,hi,hp,ha,hw⟩ := ho A hA
    obtain ⟨q,d,hq,eqn⟩ := clearPoly hp I
    let g (J : Idx n k) (x : Fin n × Fin k → F) := pl (Matrix.of (fun a b => x (a,b))) J
    refine ⟨_, (minorPoly I).mul (compPoly hq g minorPoly), ?_, ?_⟩
    · change pl A I * q (pl A) ≠ 0
      rw [eqn _ hi]; exact mul_ne_zero hi (mul_ne_zero (pow_ne_zero _ hi) ha)
    · intro B _ hh
      change pl B I * q (pl B) ≠ 0 at hh
      obtain ⟨hb,hqB⟩ := mul_ne_zero_iff.mp hh
      apply hw B hb
      rw [eqn _ hb] at hqB
      exact (mul_ne_zero_iff.mp hqB).2
