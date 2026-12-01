import OMAStatements.S_mo_218258
import Mathlib
open Finset OMA.S_mo_218258

theorem OMA.solution : type_of% @OMA.S_mo_218258.main := by
  classical
  intro V _ G _ d hG _ v R hR _ b c hb hc hp
  let L := layer G v
  have cnt (x : V) (s : Finset V) : countAdj G x s = ∑ y ∈ s, if G.Adj x y then 1 else 0 := by
    rw [sum_boole]; unfold countAdj; simp only [Nat.cast_id]; apply congrArg Finset.card; ext; simp
  have step (i : ℕ) (hi : i < R) : (L i).card * b i = (L (i+1)).card * c i := by
    calc
      _ = ∑ _x ∈ L i, b i := by simp
      _ = ∑ x ∈ L i, countAdj G x (L (i+1)) := sum_congr rfl (fun x hx => (hb i hi x hx).symm)
      _ = ∑ x ∈ L i, ∑ y ∈ L (i+1), if G.Adj x y then 1 else 0 := by simp only [cnt]
      _ = ∑ y ∈ L (i+1), ∑ x ∈ L i, if G.Adj y x then 1 else 0 := by
        rw [sum_comm]; apply sum_congr rfl; intro y _; apply sum_congr rfl; intro x _
        by_cases h : G.Adj x y
        · simp [h, (G.adj_comm x y).mp h]
        · have hn : ¬ G.Adj y x := fun ha => h ((G.adj_comm x y).mpr ha)
          simp [h, hn]
      _ = ∑ y ∈ L (i+1), countAdj G y (L i) := by simp only [cnt]
      _ = ∑ _y ∈ L (i+1), c i := sum_congr rfl (hc i hi)
      _ = _ := by simp
  have base : L 0 = {v} := by ext x; simp [L, layer, hG.dist_eq_zero_iff, eq_comm]
  have formula (k : ℕ) (hk : k ≤ R) : (L k).card * (∏ i ∈ range k, c i) = ∏ i ∈ range k, b i := by
    induction k with
    | zero => simp [base]
    | succ k ih =>
      rw [prod_range_succ, prod_range_succ, ← ih (by omega)]
      have h := step k (by omega)
      calc
        _ = ((L (k+1)).card * c k) * (∏ i ∈ range k, c i) := by ring
        _ = _ := by rw [← h]; ring
  constructor
  · intro k hk
    have pos : 0 < ∏ i ∈ range k, c i := Finset.prod_pos (fun i hi => hp i (lt_of_lt_of_le (mem_range.mp hi) hk))
    change (L k).card = _
    rw [← formula k hk, Nat.mul_div_cancel _ pos]
  · intro m hm hu hd k
    change (L k).card ≤ (L m).card
    by_cases hk : k ≤ R
    · by_cases hkm : k ≤ m
      · have inc (i : ℕ) (hi : i < m) : (L i).card ≤ (L (i+1)).card := by
          have h := step i (by omega)
          exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left (L i).card (hu i hi)).trans h.le) (hp i (by omega))
        have aux (j : ℕ) (hj : k ≤ j) (hjm : j ≤ m) : (L k).card ≤ (L j).card := by
          induction j, hj using Nat.le_induction with
          | base => exact le_rfl
          | succ j _ ih => exact (ih (by omega)).trans (inc j (by omega))
        exact aux m hkm le_rfl
      · have dec (i : ℕ) (him : m ≤ i) (hi : i < R) : (L (i+1)).card ≤ (L i).card := by
          have h := step i hi
          exact Nat.le_of_mul_le_mul_right (h.ge.trans (Nat.mul_le_mul_left _ (hd i him hi))) (hp i hi)
        have aux (j : ℕ) (hj : m ≤ j) (hjr : j ≤ R) : (L j).card ≤ (L m).card := by
          induction j, hj using Nat.le_induction with
          | base => exact le_rfl
          | succ j hj ih => exact (dec j hj (by omega)).trans (ih (by omega))
        exact aux k (by omega) hk
    · have he : L k = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have e : G.dist v x = k := (mem_filter.mp hx).2
        have := hR x
        omega
      simp [he]
