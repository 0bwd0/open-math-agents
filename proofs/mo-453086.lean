import OMAStatements.S_mo_453086

open OMA.S_mo_453086
open scoped BigOperators

namespace HeatmapTransportProof

private theorem cost_coordinates (x y : Cell) :
    cost x y = |(coordinate x).1 - (coordinate y).1| + |(coordinate x).2 - (coordinate y).2| := by
  rcases x with ⟨p, i⟩
  rcases y with ⟨q, j⟩
  cases p <;> cases i <;> cases q <;> cases j <;> norm_num [cost, coordinate]

private theorem potential_bound {a b : Cell → ℝ} {plan : Cell → Cell → ℝ}
    (hplan : Coupling a b plan) (f : Cell → ℝ)
    (hf : ∀ x y, f x - f y ≤ cost x y) :
    (∑ x, f x * (a x - b x)) ≤ transportCost plan := by
  have hrow : (∑ x, ∑ y, plan x y * f x) = ∑ x, f x * a x := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_mul, hplan.2.1 x, mul_comm]
  have hcol : (∑ x, ∑ y, plan x y * f y) = ∑ y, f y * b y := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.sum_mul, hplan.2.2 y, mul_comm]
  rw [show (∑ x, f x * (a x - b x)) = ∑ x, ∑ y, plan x y * (f x - f y) by
    simp only [mul_sub, Finset.sum_sub_distrib, hrow, hcol]]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hf x y) (hplan.1 x y)

private noncomputable def diagonalPotential (a b : Cell → ℝ) (p : Bool) (x : Cell) : ℝ :=
  if x.1 = p then if 0 ≤ a x - b x then 1 else -1 else 0

private theorem potential_eval (a b : Cell → ℝ) (p : Bool) (x : Cell) :
    diagonalPotential a b p x * (a x - b x) =
      if x.1 = p then |a x - b x| else 0 := by
  by_cases hp : x.1 = p
  · by_cases h : 0 ≤ a x - b x
    · simp [diagonalPotential, hp, h, abs_of_nonneg h]
    · simp [diagonalPotential, hp, h, abs_of_nonpos (le_of_not_ge h)]
  · simp [diagonalPotential, hp]

private theorem diagonal_lower {a b : Cell → ℝ} {plan : Cell → Cell → ℝ}
    (hplan : Coupling a b plan) (p : Bool) : discrepancy a b p ≤ transportCost plan := by
  let f := diagonalPotential a b p
  have hbounds (x : Cell) : -1 ≤ f x ∧ f x ≤ 1 := by
    dsimp [f, diagonalPotential]
    split_ifs <;> norm_num
  have hf (x y : Cell) : f x - f y ≤ cost x y := by
    by_cases heq : x = y
    · subst y
      simp [cost]
    by_cases hclass : x.1 = y.1
    · simp only [cost, if_neg heq, if_pos hclass]
      linarith only [(hbounds x).2, (hbounds y).1]
    simp only [cost, if_neg heq, if_neg hclass]
    by_cases hp : x.1 = p
    · have hn : y.1 ≠ p := fun h => hclass (hp.trans h.symm)
      have hzero : f y = 0 := by simp [f, diagonalPotential, hn]
      linarith only [(hbounds x).2, hzero]
    · have hzero : f x = 0 := by simp [f, diagonalPotential, hp]
      linarith only [(hbounds y).1, hzero]
  have hev : (∑ x, f x * (a x - b x)) = discrepancy a b p := by
    simp only [f, potential_eval, Fintype.sum_prod_type]
    cases p <;> simp [discrepancy]
  rw [← hev]
  exact potential_bound hplan f hf

private def blockTotal (v : Cell → ℝ) (p : Bool) : ℝ :=
  ∑ j : Bool, v (p, j)

private noncomputable def weight (v : Cell → ℝ) (x : Cell) : ℝ :=
  if blockTotal v x.1 = 0 then 1 / 2 else v x / blockTotal v x.1

private theorem weight_nonneg (v : Cell → ℝ) (hv : ∀ x, 0 ≤ v x) (x : Cell) :
    0 ≤ weight v x := by
  unfold weight
  split_ifs
  · norm_num
  · exact div_nonneg (hv x) (Finset.sum_nonneg fun j _ => hv (x.1, j))

private theorem weight_sum (v : Cell → ℝ) (p : Bool) :
    (∑ i : Bool, weight v (p, i)) = 1 := by
  by_cases h : blockTotal v p = 0
  · norm_num [weight, h, Fintype.sum_bool]
  · simp only [weight, h, if_false, ← Finset.sum_div]
    exact div_self h

private theorem weight_mul_total (v : Cell → ℝ) (hv : ∀ x, 0 ≤ v x) (x : Cell) :
    weight v x * blockTotal v x.1 = v x := by
  unfold weight
  split_ifs with h
  · have hip : v x ≤ blockTotal v x.1 := by
      rcases x with ⟨p, i⟩
      exact Finset.single_le_sum (fun j _ => hv (p, j)) (Finset.mem_univ i)
    rw [h, mul_zero]
    exact le_antisymm (hv x) (hip.trans_eq h)
  · exact div_mul_cancel₀ _ h

private def blockPlan (P D : Bool → ℝ) (p q : Bool) : ℝ :=
  if p = q then max 0 (P p - D (!p)) else min (P p) (D q)

private theorem block_nonneg (P D : Bool → ℝ) (hP : ∀ p, 0 ≤ P p) (hD : ∀ p, 0 ≤ D p)
    (p q : Bool) : 0 ≤ blockPlan P D p q := by
  unfold blockPlan
  split_ifs
  · exact le_max_left _ _
  · exact le_min (hP p) (hD q)

private theorem max_add_min (x y : ℝ) : max 0 (x - y) + min x y = x := by
  by_cases h : x ≤ y
  · rw [max_eq_left (sub_nonpos.mpr h), min_eq_left h, zero_add]
  · have h' := le_of_not_ge h
    rw [max_eq_right (sub_nonneg.mpr h'), min_eq_right h']
    ring

private theorem block_row (P D : Bool → ℝ) (p : Bool) :
    (∑ q, blockPlan P D p q) = P p := by
  cases p
  · simpa [blockPlan, Fintype.sum_bool, add_comm] using max_add_min (P false) (D true)
  · simpa [blockPlan, Fintype.sum_bool, add_comm] using max_add_min (P true) (D false)

private theorem block_column (P D : Bool → ℝ) (hbal : P false + P true = D false + D true)
    (q : Bool) : (∑ p, blockPlan P D p q) = D q := by
  have h₀ : P false - D true = D false - P true := by linarith only [hbal]
  have h₁ : P true - D false = D true - P false := by linarith only [hbal]
  cases q
  · simpa [blockPlan, Fintype.sum_bool, h₀, min_comm, add_comm] using max_add_min (D false) (P true)
  · simpa [blockPlan, Fintype.sum_bool, h₁, min_comm, add_comm] using max_add_min (D true) (P false)

private def blockDistance (p q : Bool) : ℝ :=
  if p = q then 2 else 1

private theorem block_cost (P D : Bool → ℝ) (h : P false + P true = D false + D true) :
    (∑ p, ∑ q, blockPlan P D p q * blockDistance p q) =
      max (P false + D false) (P true + D true) := by
  simp only [Fintype.sum_bool, blockPlan, blockDistance]
  by_cases hc : D true ≤ P false
  · have hd : P true ≤ D false := by linarith only [hc, h]
    have hmax : P true + D true ≤ P false + D false := by linarith only [hc, hd]
    simp [max_eq_left hmax, max_eq_right (sub_nonneg.mpr hc), max_eq_left (sub_nonpos.mpr hd),
      min_eq_right hc, min_eq_left hd]
    linarith only [h]
  · have hc' := le_of_not_ge hc
    have hd : D false ≤ P true := by linarith only [hc', h]
    have hmax : P false + D false ≤ P true + D true := by linarith only [hc', hd]
    simp [max_eq_right hmax, max_eq_left (sub_nonpos.mpr hc'), max_eq_right (sub_nonneg.mpr hd),
      min_eq_left hc', min_eq_right hd]
    linarith only [h]


private theorem least_cost (a b : Cell → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (htotal : (∑ x, a x) = ∑ x, b x) :
    IsLeast {c : ℝ | ∃ plan : Cell → Cell → ℝ, Coupling a b plan ∧ transportCost plan = c}
      (max (discrepancy a b false) (discrepancy a b true)) := by
  let common : Cell → ℝ := fun x => min (a x) (b x)
  let supply : Cell → ℝ := fun x => a x - common x
  let demand : Cell → ℝ := fun x => b x - common x
  let P := blockTotal supply
  let D := blockTotal demand
  have hcommon (x : Cell) : 0 ≤ common x := le_min (ha x) (hb x)
  have hs (x : Cell) : 0 ≤ supply x := sub_nonneg.mpr (min_le_left _ _)
  have hd (x : Cell) : 0 ≤ demand x := sub_nonneg.mpr (min_le_right _ _)
  have hP (p : Bool) : 0 ≤ P p := Finset.sum_nonneg fun i _ => hs (p, i)
  have hD (q : Bool) : 0 ≤ D q := Finset.sum_nonneg fun j _ => hd (q, j)
  have hsum : (∑ x, supply x) = ∑ x, demand x := by
    simp only [supply, demand, Finset.sum_sub_distrib, htotal]
  have hbalance : P false + P true = D false + D true := by
    simpa only [Fintype.sum_prod_type, Fintype.sum_bool, P, D, blockTotal, add_comm] using hsum
  have hblock (p : Bool) : P p + D p = discrepancy a b p := by
    change (∑ i : Bool, supply (p, i)) + (∑ i : Bool, demand (p, i)) =
      ∑ i : Bool, |a (p, i) - b (p, i)|
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : a (p, i) ≤ b (p, i)
    · dsimp [supply, demand, common]
      rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · have h' := le_of_not_ge h
      dsimp [supply, demand, common]
      rw [min_eq_right h', abs_of_nonneg (sub_nonneg.mpr h')]
      ring
  let θ := blockPlan P D
  let residual (x y : Cell) := weight supply x * θ x.1 y.1 * weight demand y
  let plan (x y : Cell) := residual x y + if x = y then common x else 0
  have hres (x y : Cell) : 0 ≤ residual x y :=
    mul_nonneg (mul_nonneg (weight_nonneg supply hs x) (block_nonneg P D hP hD x.1 y.1))
      (weight_nonneg demand hd y)
  have hrow (x : Cell) : (∑ y, residual x y) = supply x := by
    rw [Fintype.sum_prod_type]
    simp only [residual, ← Finset.mul_sum, weight_sum, mul_one, θ, block_row, P,
      weight_mul_total supply hs]
  have hcol (y : Cell) : (∑ x, residual x y) = demand y := by
    rw [Fintype.sum_prod_type]
    simp only [residual, ← Finset.sum_mul, weight_sum, one_mul, θ, block_column P D hbalance, D]
    rw [mul_comm]
    exact weight_mul_total demand hd y
  have hdiag_row (x : Cell) : (∑ y, if x = y then common x else 0) = common x := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  have hdiag_col (y : Cell) : (∑ x, if x = y then common x else 0) = common y := by
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  have hplan : Coupling a b plan := by
    refine ⟨fun x y => add_nonneg (hres x y) (by split_ifs <;> simp [hcommon]), ?_, ?_⟩
    · intro x
      simp only [plan, Finset.sum_add_distrib, hrow, hdiag_row, supply, sub_add_cancel]
    · intro y
      simp only [plan, Finset.sum_add_distrib, hcol, hdiag_col, demand, sub_add_cancel]
  have hpair (p q : Bool) :
      (∑ i : Bool, ∑ j : Bool, residual (p, i) (q, j) * blockDistance p q) =
        θ p q * blockDistance p q := by
    calc
      _ = ∑ i : Bool, (weight supply (p, i) * θ p q) * blockDistance p q := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [residual, ← Finset.sum_mul, ← Finset.mul_sum, weight_sum, mul_one]
      _ = _ := by rw [← Finset.sum_mul, ← Finset.sum_mul, weight_sum, one_mul]
  have hgroup :
      (∑ x : Cell, ∑ y : Cell, residual x y * blockDistance x.1 y.1) =
        ∑ p, ∑ q, θ p q * blockDistance p q := by
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun q _ => hpair p q)
  have hcell (x y : Cell) : plan x y * cost x y ≤ residual x y * blockDistance x.1 y.1 := by
    by_cases heq : x = y
    · subst y
      have hh : 0 ≤ residual x x * 2 := mul_nonneg (hres x x) (by norm_num)
      simpa [cost, blockDistance] using hh
    · have hdist : cost x y = blockDistance x.1 y.1 := by simp [cost, heq, blockDistance]
      simp [plan, heq, hdist]
  have hupper : transportCost plan ≤ max (discrepancy a b false) (discrepancy a b true) := by
    calc
      _ ≤ ∑ x : Cell, ∑ y : Cell, residual x y * blockDistance x.1 y.1 :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hcell x y
      _ = _ := by rw [hgroup, show θ = blockPlan P D from rfl, block_cost P D hbalance, hblock, hblock]
  have hlower {Q : Cell → Cell → ℝ} (hQ : Coupling a b Q) :
      max (discrepancy a b false) (discrepancy a b true) ≤ transportCost Q :=
    max_le (diagonal_lower hQ false) (diagonal_lower hQ true)
  refine ⟨⟨plan, hplan, le_antisymm hupper (hlower hplan)⟩, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact hlower hQ

private theorem steps_bound {n : ℕ} (f : Fin n → ℝ)
    (hadj : ∀ a b, a.val + 1 = b.val → |f a - f b| ≤ 1) (a : Fin n) (k : ℕ) :
    ∀ b : Fin n, a.val + k = b.val → |f a - f b| ≤ (k : ℝ) := by
  induction k with
  | zero =>
    intro b h
    have heq : a = b := Fin.ext (by omega)
    subst b
    simp
  | succ k ih =>
    intro b hb
    let c : Fin n := ⟨a.val + k, by omega⟩
    have hcb : c.val + 1 = b.val := by change a.val + k + 1 = b.val; omega
    calc
      |f a - f b| ≤ |f a - f c| + |f c - f b| := abs_sub_le _ _ _
      _ ≤ (k : ℝ) + 1 := add_le_add (ih c rfl) (hadj c b hcb)
      _ = (↑(k + 1) : ℝ) := by norm_num

private theorem line_bound {n : ℕ} (f : Fin n → ℝ)
    (hadj : ∀ a b, a.val + 1 = b.val → |f a - f b| ≤ 1) (a b : Fin n) :
    |f a - f b| ≤ |(a.val : ℝ) - (b.val : ℝ)| := by
  have increasing (u v : Fin n) (huv : u.val ≤ v.val) :
      |f u - f v| ≤ |(u.val : ℝ) - (v.val : ℝ)| := by
    let k := v.val - u.val
    have hk : u.val + k = v.val := by dsimp [k]; omega
    have hcast : (v.val : ℝ) = (u.val : ℝ) + (k : ℝ) := by exact_mod_cast hk.symm
    calc
      |f u - f v| ≤ (k : ℝ) := steps_bound f hadj u k v hk
      _ = |(u.val : ℝ) - (v.val : ℝ)| := by
        rw [hcast, show (u.val : ℝ) - ((u.val : ℝ) + (k : ℝ)) = -(k : ℝ) by ring,
          abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
  rcases le_total a.val b.val with hab | hba
  · exact increasing a b hab
  · rw [abs_sub_comm (f a) (f b), abs_sub_comm (a.val : ℝ) (b.val : ℝ)]
    exact increasing b a hba

private theorem grid_constraints (m n : ℕ) (f : Fin m × Fin n → ℝ) :
    (∀ x y, gridDist x y = 1 → |f x - f y| ≤ 1) ↔
    (∀ x y, |f x - f y| ≤ gridDist x y) := by
  constructor
  · intro hadj x y
    have step_row (a b : Fin m) (hab : a.val + 1 = b.val) :
        |f (a, x.2) - f (b, x.2)| ≤ 1 := by
      apply hadj
      have hcast : (b.val : ℝ) = (a.val : ℝ) + 1 := by exact_mod_cast hab.symm
      change |(a.val : ℝ) - (b.val : ℝ)| + |(x.2.val : ℝ) - (x.2.val : ℝ)| = 1
      rw [hcast, show (a.val : ℝ) - ((a.val : ℝ) + 1) = -1 by ring]
      norm_num
    have step_column (a b : Fin n) (hab : a.val + 1 = b.val) :
        |f (y.1, a) - f (y.1, b)| ≤ 1 := by
      apply hadj
      have hcast : (b.val : ℝ) = (a.val : ℝ) + 1 := by exact_mod_cast hab.symm
      change |(y.1.val : ℝ) - (y.1.val : ℝ)| + |(a.val : ℝ) - (b.val : ℝ)| = 1
      rw [hcast, show (a.val : ℝ) - ((a.val : ℝ) + 1) = -1 by ring]
      norm_num
    calc
      |f x - f y| ≤ |f x - f (y.1, x.2)| + |f (y.1, x.2) - f y| := abs_sub_le _ _ _
      _ ≤ gridDist x y := add_le_add
        (line_bound (fun a => f (a, x.2)) step_row x.1 y.1)
        (line_bound (fun b => f (y.1, b)) step_column x.2 y.2)
  · intro h x y hxy
    rw [← hxy]
    exact h x y

end HeatmapTransportProof

theorem OMA.solution : type_of% @OMA.S_mo_453086.main :=
  ⟨HeatmapTransportProof.cost_coordinates, HeatmapTransportProof.least_cost,
    HeatmapTransportProof.grid_constraints⟩
