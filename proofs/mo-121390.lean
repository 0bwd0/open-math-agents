import OMAStatements.S_mo_121390
import Mathlib
open OMA.S_mo_121390
private theorem evAll {m n α} (A : Fin m → Fin n → Bool) (b) (l : List α) (f : α → E m n) : (every l f).eval A b = true ↔ ∀ i ∈ l, (f i).eval A b = true := by
 induction l with
 | nil => simp [every,E.eval]
 | cons a l ih => simpa [every,List.foldr,E.eval] using (and_congr_right fun _ => ih : ((f a).eval A b = true ∧ (every l f).eval A b = true) ↔ _)
private theorem evSome {m n α} (A : Fin m → Fin n → Bool) (b) (l : List α) (f : α → E m n) : (someBit l f).eval A b = true ↔ ∃ i ∈ l, (f i).eval A b = true := by
 induction l with
 | nil => simp [someBit,E.eval]
 | cons a l ih => simpa [someBit,List.foldr,E.eval] using (or_congr_right ih : ((f a).eval A b = true ∨ (someBit l f).eval A b = true) ↔ _)
private theorem sz {m n α} (l : List α) (f : α → E m n) (k : ℕ) (h : ∀ i, (f i).size ≤ k) : (every l f).size ≤ 1+l.length*(k+1) ∧ (someBit l f).size ≤ 1+l.length*(k+1) := by
 induction l with
 | nil => simp [every,someBit,E.size]
 | cons a l ih =>
   change (f a).size + (every l f).size + 1 ≤ _ ∧ (f a).size + (someBit l f).size + 1 ≤ _
   simp only [List.length_cons,Nat.add_mul,one_mul]; specialize h a; omega
theorem OMA.solution : type_of% @OMA.S_mo_121390.main := by
 intro m n A b
 have w (j : Fin n) : (witness m n j).eval A b = true ↔ ∀ i, A i j = false ∨ b i = true := by simp [witness, evAll,E.eval]
 have v : (valid m n).eval A b = true ↔ ∀ i, b i = false ∨ ∃ j, A i j = true ∧ (witness m n j).eval A b = true := by simp [valid,evAll,evSome,E.eval]
 refine ⟨?_, ?_, ?_⟩
 · intro hv i; constructor
   · intro hi; simpa [hi] using (v.mp hv i)
   · rintro ⟨j,hj,hx⟩; simpa [hj] using (w j |>.mp hx i)
 · rintro ⟨x,hx⟩; apply v.mpr; intro i; cases hi : b i with
   | false => exact Or.inl rfl
   | true =>
     obtain ⟨j,hj,hxj⟩ := (hx i).mp hi
     refine Or.inr ⟨j,hj,(w j).mpr fun r => ?_⟩
     cases hr : A r j with
     | false => simp
     | true => exact Or.inr ((hx r).mpr ⟨j,hr,hxj⟩)
 · have hw (j : Fin n) : (witness m n j).size ≤ 1+m*5 := by simpa [witness] using (sz (List.finRange m) (fun i => E.disj (.neg (.coeff i j)) (.rhs i)) 4 (fun _ => by simp [E.size])).1
   have hs (i : Fin m) := (sz (List.finRange n) (fun j => E.conj (.coeff i j) (witness m n j)) (3+m*5) (fun j => by simp only [E.size]; have := hw j; omega)).2
   have hv := (sz (List.finRange m) (fun i => E.disj (.neg (.rhs i)) (someBit (List.finRange n) fun j => E.conj (.coeff i j) (witness m n j))) (4+n*(3+m*5+1)) (fun i => by have := hs i; simp only [List.length_finRange] at this; simp only [E.size]; omega)).1
   have ht := List.sum_le_card_nsmul ((List.finRange n).map (fun j => (witness m n j).size)) (1+m*5) (by simpa using hw)
   simp only [List.length_map,List.length_finRange,nsmul_eq_mul,Nat.cast_id] at ht
   change (valid m n).size ≤ _ at hv
   simp only [List.length_finRange] at hv
   calc _ ≤ _ := Nat.add_le_add hv ht
        _ ≤ _ := by ring_nf; omega
