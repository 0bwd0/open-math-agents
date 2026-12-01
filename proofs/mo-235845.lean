import OMAStatements.S_mo_235845
import Mathlib
open Polynomial OMA.S_mo_235845
private theorem row_spec (s a : ℚ) (l : List ℚ) : poly (row s a l) = C a + (X-C s)*poly l := by
 induction l generalizing a with
 | nil => simp [row,poly]
 | cons b l ih => simp only [row,poly,ih,map_sub,map_mul]; ring
private theorem shift_spec (s : ℚ) (l : List ℚ) : poly (shift s l) = taylor (-s) (poly l) := by
 induction l with
 | nil => simp [poly,shift]
 | cons a l ih => simp [shift,row_spec,ih,poly,taylor_apply,sub_eq_add_neg]
private theorem rlen (s a : ℚ) (l : List ℚ) : (row s a l).length = l.length+1 := by
 induction l generalizing a with
 | nil => rfl
 | cons b l ih => simp [row,ih]
private theorem slen (s : ℚ) (l : List ℚ) : (shift s l).length = l.length := by induction l <;> simp [shift,rlen, *]
private theorem cb (s : ℚ) (l : List ℚ) : cost s l ≤ l.length^2 := by
 induction l with
 | nil => simp [cost]
 | cons a l ih => simp [cost,slen]; nlinarith
private theorem ev (s : ℚ) (l : List ℚ) (y : ℂ) : aeval y (poly (shift s l)) = aeval (y-(s:ℂ)) (poly l) := by
 rw [shift_spec,taylor_apply,aeval_comp]; simp [sub_eq_add_neg]
theorem OMA.solution : type_of% @OMA.S_mo_235845.main := by
 intro x hx l a b r hl h k hk seed
 let s : ℚ := seed.val
 change x+(s:ℂ) ∈ _ ∧ poly (shift s l) = minpoly ℚ (x+(s:ℂ)) ∧ isolates (poly (shift s l)) (((a+s:ℚ):ℂ)+(b:ℂ)*Complex.I) r (x+(s:ℂ)) ∧ cost s l + 1 ≤ l.length^2 + 1
 obtain ⟨hd,hz,hu⟩ := h
 have he : aeval (x+(s:ℂ)) (poly (shift s l)) = 0 := by simpa [ev] using hz
 have hc : ((a+s:ℚ):ℂ)+(b:ℂ)*Complex.I = ((a:ℂ)+(b:ℂ)*Complex.I)+(s:ℂ) := by push_cast; ring
 refine ⟨IntermediateField.add_mem _ (IntermediateField.subset_adjoin ℚ _ (by simp)) (IntermediateField.algebraMap_mem _ s), ?_, ?_, Nat.add_le_add_right (cb s l) 1⟩
 · refine minpoly.eq_of_irreducible_of_monic ?_ he ?_
   · rw [shift_spec,hl]; exact (minpoly.irreducible hx).map (taylorEquiv (-s))
   · rw [shift_spec,hl]; exact (leadingCoeff_taylor ..).trans (minpoly.monic hx)
 · rw [hc]; refine ⟨by simpa using hd, he, ?_⟩
   intro y hy hyz
   have h1 : dist (y-(s:ℂ)) ((a:ℂ)+(b:ℂ)*Complex.I) < r := by rwa [dist_eq_norm, sub_sub, add_comm (s:ℂ), ← dist_eq_norm]
   have h2 := hu _ h1 ((ev s l y).symm.trans hyz)
   linear_combination h2
