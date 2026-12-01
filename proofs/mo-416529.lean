import OMAStatements.S_mo_416529
import Mathlib
open OMA.S_mo_416529
private def top (s : Finset (Fin 5)) := if h : s.Nonempty then s.max' h else 0
private noncomputable def point : Kernel 5 := fun s x => if x = top s then 1 else 0
private noncomputable def score (x : Fin 5) : ℝ := (x.val : ℝ) / 4
private theorem topLaw {k : ℕ} (hk : 0 < k) : Law k point := by
  intro s hs
  have hc := (Finset.mem_powersetCard.mp hs).2
  have hn : s.Nonempty := Finset.card_pos.mp (hc ▸ hk)
  have hm : top s ∈ s := by simp [top, hn, Finset.max'_mem]
  refine ⟨fun x => ?_, ?_, fun x hx => ?_⟩
  · unfold point; split <;> norm_num
  · simp [point]
  · have : x ≠ top s := fun h => hx (h ▸ hm)
    simp [point, this]
private theorem sure {k : ℕ} {P : Finset (Fin 5) → Fin 5 → Prop} (hk : k ≤ 5)
    (h : ∀ s ∈ samples 5 k, P s (top s)) : success k point P = 1 := by
  classical
  have hc : 0 < (samples 5 k).card := by simpa [samples, Finset.card_powersetCard] using Nat.choose_pos hk
  unfold success mean avg
  have hh : ∀ s ∈ samples 5 k, (∑ x, point s x * (if P s x then (1:ℝ) else 0)) = 1 := by
    intro s hs
    rw [Finset.sum_eq_single (top s)]
    · simp [point, h s hs]
    · intro y hy hne
      simp [point, hne]
    · simp
  rw [Finset.sum_congr rfl hh]
  simp [Nat.ne_of_gt hc]

private theorem interval {N k : ℕ} {δ : ℝ} {p : Kernel N} {f : Fin N → ℝ}
    {P : Finset (Fin N) → Fin N → Prop} (hk : k ≤ N) (hp : Law k p) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : 1-δ ≤ success k p P) :
    avg k (floorScore f P) - δ ≤ mean k p (fun _ => f) ∧ mean k p (fun _ => f) ≤ avg k (ceiling f) := by
  classical
  let I := fun s x => if P s x then (1:ℝ) else 0
  have hc : 0 < (samples N k).card := by simpa [samples, Finset.card_powersetCard] using Nat.choose_pos hk
  have upperB (s) (hs : s ∈ samples N k) : (∑ x, p s x * f x) ≤ ceiling f s := by
    calc
      _ ≤ ∑ x, p s x * ceiling f s := Finset.sum_le_sum fun x _ => by
        by_cases hx : x ∈ s
        · exact mul_le_mul_of_nonneg_left (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f hx))) ((hp s hs).1 x)
        · simp [(hp s hs).2.2 x hx]
      _ = _ := by rw [← Finset.sum_mul, (hp s hs).2.1, one_mul]
  have lowerB (s) (hs : s ∈ samples N k) : floorScore f P s + (∑ x, p s x * I s x) - 1 ≤ ∑ x, p s x * f x := by
    have step : (∑ x, p s x * (floorScore f P s + I s x - 1)) ≤ ∑ x, p s x * f x := Finset.sum_le_sum fun x _ => by
      by_cases hx : x ∈ s
      · apply mul_le_mul_of_nonneg_left _ ((hp s hs).1 x)
        by_cases hg' : P s x
        · simp only [I, if_pos hg', add_sub_cancel_right]
          exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hx,hg'⟩)))
        · have hl : floorScore f P s ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self ..)
          simp only [I, if_neg hg', add_zero]; linarith [(hf x).1]
      · simp [(hp s hs).2.2 x hx]
    simpa only [mul_sub, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, (hp s hs).2.1, one_mul] using step
  constructor
  · have ht := div_le_div_of_nonneg_right (Finset.sum_le_sum lowerB) (by positivity : (0:ℝ) ≤ (samples N k).card)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div, add_div, div_self (by exact_mod_cast hc.ne' : ((samples N k).card : ℝ) ≠ 0)] at ht
    change 1-δ ≤ (∑ s ∈ samples N k, ∑ x, p s x * I s x) / (samples N k).card at hg
    unfold mean avg; linarith
  · exact div_le_div_of_nonneg_right (Finset.sum_le_sum upperB) (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_416529.main := by
  classical
  constructor
  · intro h
    have hv : valid 2 (1/2) score point point := by
      refine ⟨by decide, by decide, by norm_num, by norm_num, ?_, topLaw (by decide), topLaw (by decide), ?_, ?_⟩
      · intro x; have hx := x.isLt; unfold score; constructor <;> first | positivity | (apply (div_le_one (by norm_num)).2; exact_mod_cast (by omega : x.val ≤ 4))
      · rw [sure (by decide)]
        · norm_num
        · intro s hs y hy
          have hn : s.Nonempty := ⟨y, hy⟩
          have hl := Finset.le_max' s y hy
          simp only [score, top, dif_pos hn]; gcongr; exact_mod_cast hl
      · rw [sure (by decide)]
        · norm_num
        · intro s hs
          have hc := (Finset.mem_powersetCard.mp hs).2
          have hn : s.Nonempty := Finset.card_pos.mp (by omega)
          unfold upper
          have sub : s.erase (s.max' hn) ⊆ s.filter (fun y => score y < score (top s)) := by
            intro y hy
            refine Finset.mem_filter.mpr ⟨(Finset.erase_subset _ _) hy, ?_⟩
            have hl := s.lt_max'_of_mem_erase_max' hn hy
            simp only [score, top, dif_pos hn]; gcongr; exact_mod_cast hl
          have hh := Finset.card_le_card sub
          rw [Finset.card_erase_of_mem (s.max'_mem hn)] at hh
          omega
    have eqn := h 5 2 _ _ _ _ hv
    simp only [mean, avg, point, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, score, ← Finset.sum_div] at eqn
    have a : (∑ s ∈ samples 5 2, (top s).val) = 30 := by decide
    have b : (∑ s ∈ samples 5 (2*2), (top s).val) = 19 := by decide
    have ar : (∑ s ∈ samples 5 2, ((top s).val : ℝ)) = 30 := by exact_mod_cast a
    have br : (∑ s ∈ samples 5 (2*2), ((top s).val : ℝ)) = 19 := by exact_mod_cast b
    rw [ar,br] at eqn
    norm_num [samples,Finset.card_powersetCard,Nat.choose] at eqn
  · intro N n δ f p q hv
    obtain ⟨_,hk,_,_,hf,hp,hq,hg,hg'⟩ := hv
    obtain ⟨a,b⟩ := interval (by omega : n ≤ N) hp hf hg
    obtain ⟨c,d⟩ := interval hk hq hf hg'
    apply abs_sub_le_iff.mpr
    constructor
    · linarith [le_max_left (avg n (ceiling f) - avg (2*n) (floorScore f (upper n f))) (avg (2*n) (ceiling f) - avg n (floorScore f (best f)))]
    · linarith [le_max_right (avg n (ceiling f) - avg (2*n) (floorScore f (upper n f))) (avg (2*n) (ceiling f) - avg n (floorScore f (best f)))]
