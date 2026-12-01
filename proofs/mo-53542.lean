import OMAStatements.S_mo_53542
import Mathlib
open OMA.S_mo_53542
private abbrev Grid (n k : ℕ) := Fin n → Fin n → Fin (k+1)
private noncomputable def valG {n k} (g : Grid n k) : Mat n := fun i j => (g i j).val / (k:ℝ)
private theorem countG (n k : ℕ) : Fintype.card (Grid n k) = (k+1)^(n*n) := by simp [Grid, pow_mul]
theorem OMA.solution : type_of% @OMA.S_mo_53542.main := by
 classical
 intro n hn e he
 constructor
 · intro q hq hqe
   have hQ : (0:ℝ) < q := by exact_mod_cast hq
   refine ⟨Finset.univ.image (valG (n:=n) (k:=q)), ⟨?_, ?_⟩, ?_⟩
   · intro B hB i j
     obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hB
     unfold valG
     positivity
   · intro A hA
     let g : Grid n q := fun i j => ⟨⌊A i j*q⌋₊, by
       have h := Nat.floor_le (mul_nonneg (hA i j).1 hQ.le)
       have hh : A i j * q ≤ (q:ℝ) := by nlinarith [(hA i j).2]
       have : ⌊A i j*q⌋₊ ≤ q := by exact_mod_cast h.trans hh
       omega⟩
     refine ⟨valG g, Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩, ?_⟩
     intro I J
     have hb (i j : Fin n) : |A i j - valG g i j| ≤ 1/(q:ℝ) := by
       change |A i j - (⌊A i j*q⌋₊:ℝ)/q| ≤ _
       have hl := Nat.floor_le (mul_nonneg (hA i j).1 hQ.le)
       have hu := Nat.lt_floor_add_one (A i j*q)
       rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hQ).mpr hl))]
       rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hQ]
       linarith
     calc
       _ ≤ ∑ i ∈ I, |∑ j ∈ J, (A i j - valG g i j)| := Finset.abs_sum_le_sum_abs ..
       _ ≤ ∑ i ∈ I, ∑ j ∈ J, |A i j - valG g i j| := Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs ..
       _ ≤ ∑ _i ∈ I, ∑ _j ∈ J, (1/(q:ℝ)) := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hb i j
       _ = (I.card:ℝ)*J.card/q := by simp; ring
       _ ≤ e := by
         rw [div_le_iff₀ hQ]
         have hi : (I.card:ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ I).trans_eq (Fintype.card_fin n)
         have hj : (J.card:ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ J).trans_eq (Fintype.card_fin n)
         nlinarith [mul_le_mul hi hj (by positivity : (0:ℝ) ≤ J.card) (by positivity : (0:ℝ) ≤ n)]
   · have hc := Finset.card_image_le (s := Finset.univ) (f := valG (n:=n) (k:=q))
     calc
       (Finset.univ.image (valG (n:=n) (k:=q))).card ≤ Fintype.card (Grid n q) := hc
       _ = (q+1)^(n*n) := countG n q
 · intro m hm hsep S hS
   have hM : (0:ℝ) < m := by exact_mod_cast hm
   have hc (g : Grid n m) : ∃ B : ↥S, Close e (valG g) B.val := by
     obtain ⟨B,hB,h⟩ := hS.2 (valG g) (by
       intro i j
       constructor
       · unfold valG; positivity
       · apply (div_le_iff₀ hM).2
         simp only [one_mul]
         exact_mod_cast Nat.le_of_lt_succ (g i j).isLt)
     exact ⟨⟨B,hB⟩,h⟩
   choose f hf using hc
   have inj : Function.Injective f := by
     intro g h eq
     funext i j
     have a := hf g {i} {j}
     have b := hf h {i} {j}
     rw [eq] at a
     simp only [Finset.sum_singleton, valG, abs_le] at a b
     apply Fin.ext
     by_contra ne
     rcases lt_or_gt_of_ne ne with lt|lt
     · have step : ((g i j).val:ℝ)+1 ≤ (h i j).val := by exact_mod_cast lt
       have hh : ((h i j).val:ℝ)/m - (g i j).val/m ≤ 2*e := by linarith [a.1,b.2]
       rw [← sub_div, div_le_iff₀ hM] at hh
       linarith
     · have step : ((h i j).val:ℝ)+1 ≤ (g i j).val := by exact_mod_cast lt
       have hh : ((g i j).val:ℝ)/m - (h i j).val/m ≤ 2*e := by linarith [a.2,b.1]
       rw [← sub_div, div_le_iff₀ hM] at hh
       linarith
   calc
     (m+1)^(n*n) = Fintype.card (Grid n m) := (countG n m).symm
     _ ≤ Fintype.card ↥S := Fintype.card_le_of_injective f inj
     _ = S.card := Fintype.card_coe _
