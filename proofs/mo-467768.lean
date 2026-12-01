import OMAStatements.S_mo_467768

/-!
# Sharp Euclidean distortion of the permutohedron

The inversion count computes adjacent-swap distance. A three-position inequality
bounds that count by the Euclidean displacement of the ranks. Averaging squared
displacements over translates of a permutation gives a matching obstruction for
every Euclidean embedding by testing the reversal. Consequently the standard
embedding is optimal, with squared distortion 3n(n−1)/(2(n+1)) for n ≥ 2.

Source: Alexander Chervov, MathOverflow question 467768.
Credit: @lozeio
-/

namespace PermutohedronProof

open OMA.S_mo_467768
open Finset

def invCount {n : ℕ} (π : Perm n) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j ∧ π j < π i then 1 else 0

private theorem swap_order {n : ℕ} {a b x y : Fin n} (hab : a.val + 1 = b.val)
    (hex : ¬(x=a ∧ y=b)) (hre : ¬(x=b ∧ y=a)) :
    Equiv.swap a b x < Equiv.swap a b y ↔ x < y := by
  simp only [Equiv.swap_apply_def, Fin.lt_def]
  split_ifs <;> subst_vars <;> simp_all [Fin.ext_iff] <;> omega

private theorem reindex_swap {n : ℕ} (π : Perm n) (a b : Fin n) :
    invCount (π * Equiv.swap a b) = ∑ x : Fin n, ∑ y : Fin n,
      if Equiv.swap a b x < Equiv.swap a b y ∧ π y < π x then 1 else 0 := by
  let s := Equiv.swap a b
  unfold invCount
  calc
    _ = ∑ x : Fin n, ∑ j : Fin n, if s x < j ∧ (π * s) j < (π * s) (s x) then 1 else 0 :=
      (Equiv.sum_comp s (fun i => ∑ j : Fin n, if i < j ∧ (π * s) j < (π * s) i then 1 else 0)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      conv_lhs => rw [← Equiv.sum_comp s (fun j => if s x < j ∧ (π * s) j < (π * s) (s x) then 1 else 0)]
      simp [s,Equiv.Perm.mul_apply]

private theorem swap_descent {n : ℕ} (π : Perm n) {a b : Fin n}
    (hab : a.val+1=b.val) (hd : π b < π a) :
    invCount (π * Equiv.swap a b) + 1 = invCount π := by
  have ab : a < b := by change a.val < b.val; omega
  have hpoint (x y : Fin n) :
      (if Equiv.swap a b x < Equiv.swap a b y ∧ π y < π x then 1 else 0) +
        (if x=a ∧ y=b then 1 else 0) = (if x < y ∧ π y < π x then 1 else 0) := by
    by_cases h : x=a ∧ y=b
    · obtain ⟨rfl,rfl⟩ := h
      simp [ab,hd,not_lt_of_ge ab.le]
    by_cases hr : x=b ∧ y=a
    · obtain ⟨rfl,rfl⟩ := hr
      simp [h,not_lt_of_ge hd.le]
    simp only [swap_order hab h hr, if_neg h, add_zero]
  have H := congrArg (fun f : Fin n → Fin n → ℕ => ∑ x, ∑ y, f x y)
    (funext (fun x => funext (hpoint x)))
  have delta : (∑ x : Fin n, ∑ y : Fin n, if x=a ∧ y=b then 1 else 0) = 1 := by
    simp only [ite_and]
    simp [Finset.sum_ite_irrel]
  rw [reindex_swap]
  unfold invCount
  simpa only [Finset.sum_add_distrib,delta] using H

@[simp] private theorem invCount_one (n : ℕ) : invCount (1 : Perm n) = 0 := by
  have hn (i j : Fin n) : ¬ (i < j ∧ j < i) := by omega
  simp [invCount,hn]

private theorem exists_descent {n : ℕ} (π : Perm n) (hne : π ≠ 1) :
    ∃ a b : Fin n, a.val+1=b.val ∧ π b < π a := by
  cases n with
  | zero => exact False.elim (hne (Subsingleton.elim _ _))
  | succ n =>
    by_contra! h
    have hm : StrictMono π := Fin.strictMono_iff_lt_succ.mpr (fun i =>
      lt_of_le_of_ne (h i.castSucc i.succ rfl) (by
        intro he
        have he' := π.injective he
        have := congrArg Fin.val he'
        simp at this))
    apply hne
    apply Equiv.ext
    exact fun x => hm.apply_eq

private theorem swap_le {n : ℕ} (π : Perm n) {a b : Fin n} (hab : a.val + 1 = b.val) :
    invCount π ≤ invCount (π * Equiv.swap a b) + 1 := by
  have hne : a ≠ b := by intro h; subst b; omega
  rcases lt_or_gt_of_ne (π.injective.ne hne) with hu | hd
  · have he := swap_descent (π * Equiv.swap a b) hab (by simpa [Equiv.Perm.mul_apply] using hu)
    simp only [Equiv.mul_swap_mul_self] at he
    omega
  · exact (swap_descent π hab hd).symm.le

private theorem adjacent_swap {n : ℕ} (σ : Perm n) {a b : Fin n} (h : a.val+1=b.val) :
    (cayley n).Adj σ (σ * Equiv.swap a b) := by
  apply (SimpleGraph.mulCayley_adj' _ _ _).mpr
  have hab : a ≠ b := by intro rfl; omega
  exact ⟨fun he => hab (Equiv.swap_eq_one_iff.mp (mul_eq_left.mp he.symm)),
    Equiv.swap a b, ⟨a,b,h,rfl⟩, Or.inl rfl⟩

private theorem step_inv {n : ℕ} (τ : Perm n) {σ ρ : Perm n} (h : (cayley n).Adj σ ρ) :
    invCount (τ⁻¹ * σ) ≤ invCount (τ⁻¹ * ρ) + 1 := by
  obtain ⟨_,g,⟨a,b,hab,rfl⟩,hdir⟩ := (SimpleGraph.mulCayley_adj' _ _ _).mp h
  have he : ρ = σ * Equiv.swap a b := by
    rcases hdir with he|he
    · exact he.symm
    · rw [he, Equiv.mul_swap_mul_self]
  rw [he, ← mul_assoc]
  exact swap_le _ hab

private theorem walk_lower {n : ℕ} (τ : Perm n) {σ ρ : Perm n} (w : (cayley n).Walk σ ρ) :
    invCount (τ⁻¹ * σ) ≤ w.length + invCount (τ⁻¹ * ρ) := by
  induction w with
  | nil => simp
  | cons e w ih =>
    have h := step_inv τ e
    simp only [SimpleGraph.Walk.length_cons]
    omega

private theorem short_walk {n : ℕ} (σ τ : Perm n) :
    ∃ w : (cayley n).Walk σ τ, w.length = invCount (τ⁻¹ * σ) := by
  suffices H : ∀ k (v : Perm n), invCount (τ⁻¹*v)=k → ∃ w : (cayley n).Walk v τ, w.length=k by
    exact H _ σ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v hv
    by_cases he : v = τ
    · subst v
      exact ⟨.nil, by simpa using hv⟩
    have hn : τ⁻¹*v ≠ 1 := by simpa [inv_mul_eq_one] using Ne.symm he
    obtain ⟨a,b,hab,hd⟩ := exists_descent (τ⁻¹*v) hn
    have hshort := swap_descent (τ⁻¹*v) hab hd
    rw [mul_assoc,hv] at hshort
    obtain ⟨w,hw⟩ := ih _ (by omega : invCount (τ⁻¹ * (v * Equiv.swap a b)) < k)
      (v * Equiv.swap a b) rfl
    exact ⟨.cons (adjacent_swap v hab) w, by simpa [hw] using hshort⟩

theorem dist_eq_invCount {n : ℕ} (σ τ : Perm n) :
    (cayley n).dist σ τ = invCount (τ⁻¹ * σ) := by
  obtain ⟨w,hw⟩ := short_walk σ τ
  refine le_antisymm ((SimpleGraph.dist_le w).trans_eq hw) ?_
  obtain ⟨u,hu⟩ := w.reachable.exists_walk_length_eq_dist
  simpa [hu] using walk_lower τ u

theorem two_mul_invCount_rev (n : ℕ) :
    2 * invCount (Fin.revPerm : Perm n) = n * (n - 1) := by
  have H (y : Fin n) : (∑ x : Fin n, if x < y then 1 else 0) = y.val := by
    simp only [Finset.sum_boole, Finset.filter_gt_eq_Iio, Fin.card_Iio, Nat.cast_id]
  unfold invCount
  rw [Finset.sum_comm]
  simp only [Fin.revPerm_apply,Fin.rev_lt_rev,and_self,H]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => j) n, mul_comm,Finset.sum_range_id_mul_two]



/-- The directed inversion graph and its unsigned and signed incidence weights. -/
private def rankEdge {n : ℕ} (π : Perm n) (i j : Fin n) : ℝ :=
  if i < j ∧ π j < π i then 1 else 0

private def rankDeg {n : ℕ} (π : Perm n) (i j : Fin n) : ℝ :=
  rankEdge π i j + rankEdge π j i

private def rankSign {n : ℕ} (π : Perm n) (i j : Fin n) : ℝ :=
  rankEdge π i j - rankEdge π j i

private def rankScore {n : ℕ} (π : Perm n) (i j k : Fin n) : ℝ :=
  3 * (rankSign π i j * rankSign π i k) - rankDeg π i j * rankDeg π i k -
    (if j = k then 2 * rankDeg π i j else 0)

private def rankCycle {n : ℕ} (π : Perm n) (i j k : Fin n) : ℝ :=
  rankScore π i j k + rankScore π j k i + rankScore π k i j

private lemma rankScore_swap {n : ℕ} (π : Perm n) (i j k : Fin n) :
    rankScore π i j k = rankScore π i k j := by
  by_cases h : j = k
  · subst k
    rfl
  · simp [rankScore, h, Ne.symm h, mul_comm]

private lemma rankCycle_swap {n : ℕ} (π : Perm n) (i j k : Fin n) :
    rankCycle π i j k = rankCycle π j i k := by
  unfold rankCycle
  rw [rankScore_swap π i j k, rankScore_swap π j k i, rankScore_swap π k i j]
  ring

private lemma rankCycle_rotate {n : ℕ} (π : Perm n) (i j k : Fin n) :
    rankCycle π i j k = rankCycle π j k i := by
  unfold rankCycle
  ring

/-- With the vertices ordered, the only strict gain arises from two inversions
meeting at the smallest or largest vertex. A decreasing triple contributes zero. -/
private lemma rankCycle_sorted {n : ℕ} (π : Perm n) (i j k : Fin n) (h₁ : i ≤ j) (h₂ : j ≤ k) :
    0 ≤ rankCycle π i j k := by
  rcases h₁.eq_or_lt with rfl | hij <;> rcases h₂.eq_or_lt with rfl | hjk
  · simp [rankCycle, rankScore, rankDeg, rankSign, rankEdge]
  · by_cases hp : π k < π i <;>
      norm_num [rankCycle, rankScore, rankDeg, rankSign, rankEdge, *, not_lt_of_ge hjk.le,
        hjk.ne, Ne.symm hjk.ne]
  · by_cases hp : π j < π i <;>
      norm_num [rankCycle, rankScore, rankDeg, rankSign, rankEdge, *, not_lt_of_ge hij.le,
        hij.ne, Ne.symm hij.ne]
  · have hik := hij.trans hjk
    by_cases hu : π j < π i <;> by_cases hv : π k < π j <;> by_cases hw : π k < π i <;>
      norm_num [rankCycle, rankScore, rankDeg, rankSign, rankEdge, *, not_lt_of_ge hij.le,
        not_lt_of_ge hjk.le, not_lt_of_ge hik.le, hij.ne, hjk.ne, hik.ne, Ne.symm hij.ne,
        Ne.symm hjk.ne, Ne.symm hik.ne]
    all_goals omega

private lemma rankCycle_nonneg {n : ℕ} (π : Perm n) (i j k : Fin n) :
    0 ≤ rankCycle π i j k := by
  rcases le_total i j with hij | hji
  · rcases le_total j k with hjk | hkj
    · exact rankCycle_sorted π i j k hij hjk
    · rcases le_total k i with hki | hik
      · rw [← rankCycle_rotate π k i j]
        exact rankCycle_sorted π k i j hki hij
      · rw [rankCycle_swap, rankCycle_rotate]
        exact rankCycle_sorted π i k j hik hkj
  · rcases le_total i k with hik | hki
    · rw [rankCycle_swap]
      exact rankCycle_sorted π j i k hji hik
    · rcases le_total j k with hjk | hkj
      · rw [rankCycle_rotate]
        exact rankCycle_sorted π j k i hjk hki
      · rw [rankCycle_swap, ← rankCycle_rotate π k j i]
        exact rankCycle_sorted π k j i hkj hji

private lemma rankIndicatorSum {n : ℕ} (i : Fin n) :
    (∑ j : Fin n, if j < i then (1 : ℝ) else 0) = i.val := by
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun j : Fin n => j < i) = Finset.Iio i := by ext; simp
  simp [h, Fin.card_Iio]

private lemma rankSignRow {n : ℕ} (π : Perm n) (i : Fin n) :
    ∑ j, rankSign π i j = (π i).val - (i.val : ℝ) := by
  have h (j : Fin n) : rankSign π i j =
      (if π j < π i then (1 : ℝ) else 0) - (if j < i then 1 else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [rankSign, rankEdge, hij, not_lt_of_ge hij.le]
    · simp [rankSign, rankEdge]
    · have hne := π.injective.ne hji.ne
      rcases lt_or_gt_of_ne hne with h | h <;>
        simp [rankSign, rankEdge, hji, not_lt_of_ge hji.le, h, not_lt_of_ge h.le]
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← rankIndicatorSum (π i), ← rankIndicatorSum i]
  congr 1
  exact Equiv.sum_comp π (fun j => if j < π i then (1 : ℝ) else 0)

private lemma rankEdgeSum {n : ℕ} (π : Perm n) :
    ∑ i, ∑ j, rankEdge π i j = (invCount π : ℝ) := by
  simp [rankEdge, invCount]

private lemma rankDegSum {n : ℕ} (π : Perm n) :
    ∑ i, ∑ j, rankDeg π i j = 2 * (invCount π : ℝ) := by
  simp only [rankDeg, Finset.sum_add_distrib]
  rw [rankEdgeSum, Finset.sum_comm, rankEdgeSum]
  ring

private lemma rankDegCap {n : ℕ} (π : Perm n) :
    2 * (invCount π : ℝ) ≤ n * ((n : ℝ) - 1) := by
  have h (i j : Fin n) :
      rankDeg π i j + (if i = j then (1 : ℝ) else 0) ≤ 1 := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · by_cases hp : π j < π i <;>
        norm_num [rankDeg, rankEdge, hij, hij.ne, hp, not_lt_of_ge hij.le]
    · simp [rankDeg, rankEdge]
    · by_cases hp : π i < π j <;>
        norm_num [rankDeg, rankEdge, hji, Ne.symm hji.ne, hp, not_lt_of_ge hji.le]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => h i j))
  simp [Finset.sum_add_distrib, rankDegSum] at hh
  linarith

private lemma rankRotateSums {n : ℕ} (f : Fin n → Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

private lemma rankTotalScore {n : ℕ} (π : Perm n) :
    0 ≤ ∑ i, ∑ j, ∑ k, rankScore π i j k := by
  have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ =>
    Finset.sum_nonneg (s := Finset.univ) (fun j _ =>
      Finset.sum_nonneg (s := Finset.univ) (fun k _ => rankCycle_nonneg π i j k)))
  have h₁ := rankRotateSums (rankScore π)
  have h₂ := (rankRotateSums (fun i j k => rankScore π j k i)).trans h₁
  simp only [rankCycle, Finset.sum_add_distrib] at h
  rw [h₁, h₂] at h
  linarith

private lemma rankRowScore {n : ℕ} (π : Perm n) (i : Fin n) :
    (∑ j, ∑ k, rankScore π i j k) =
      3 * ((i.val : ℝ) - (π i).val)^2 - (∑ j, rankDeg π i j)^2 -
        2 * ∑ j, rankDeg π i j := by
  simp only [rankScore, Finset.sum_sub_distrib]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  simp [rankSignRow, ← Finset.mul_sum]
  ring

/-- Sharp finite comparison of inversion count with squared rank displacement.
The symmetrized score on each three positions is nonnegative. Its sum yields
the second moment of the inversion degrees, which bounds their mean by Cauchy. -/
theorem inversion_rank_bound {n : ℕ} (π : Perm n) :
    4 * ((n : ℝ) + 1) * (invCount π : ℝ)^2 ≤
      3 * (n : ℝ) * ((n : ℝ) - 1) * (∑ i : Fin n, ((i.val : ℝ) - (π i).val)^2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [invCount]
  let K : ℝ := invCount π
  let S : ℝ := ∑ i : Fin n, ((i.val : ℝ) - (π i).val)^2
  let M : ℝ := ∑ i, (∑ j, rankDeg π i j)^2
  have hS : M + 4*K ≤ 3*S := by
    have h := rankTotalScore π
    simp_rw [rankRowScore] at h
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, rankDegSum] at h
    dsimp [K, S, M]
    linarith
  have hM : (2*K)^2 ≤ n*M := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1:ℝ))
      (fun i => ∑ j, rankDeg π i j)
    simpa [K, M, rankDegSum] using h
  have hcap : 2*K ≤ (n:ℝ)*(n-1) := rankDegCap π
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have h₁ : 4*K^2 + 4*n*K ≤ 3*n*S := by
    nlinarith [mul_le_mul_of_nonneg_left hS (by positivity : (0:ℝ) ≤ n)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ (n:ℝ)-1)
  have h₃ := mul_le_mul_of_nonneg_right hcap hK
  change 4*((n:ℝ)+1)*K^2 ≤ 3*n*(n-1)*S
  nlinarith



open OMA.S_mo_467768

private def jump {n m : ℕ} (f : Perm n → Space m) (σ p : Perm n) : ℝ :=
  squaredDistance (f σ) (f (σ * p))

private noncomputable def energy {n m : ℕ} (f : Perm n → Space m) (p : Perm n) : ℝ :=
  ∑ σ : Perm n, jump f σ p

private lemma shiftedEnergy {n m : ℕ} (f : Perm n → Space m) (b p : Perm n) :
    (∑ σ : Perm n, jump f (σ * b) p) = energy f p :=
  Equiv.sum_comp (Equiv.mulRight b) (fun σ => jump f σ p)

/-- The quadratic inequality on the alternating matchings of a hexagon. -/
private lemma realHexagon (x y z u v w a : ℝ) :
    a * ((x-v)^2 + (y-w)^2 + (z-u)^2) ≤
      (a+1) * ((x-u)^2 + (y-v)^2 + (z-w)^2) +
      a*(a+1) * ((x-w)^2 + (y-u)^2 + (z-v)^2) := by
  let t := (x + y + z - u - v - w) / 2
  have h₁ := sq_nonneg ((t - (z-w)) - a * (t - (y-u)))
  have h₂ := sq_nonneg ((t - (x-u)) - a * (t - (z-v)))
  have h₃ := sq_nonneg ((t - (y-v)) - a * (t - (x-w)))
  have h₄ := sq_nonneg ((a+1) * t)
  dsimp [t] at h₁ h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄]

private lemma euclideanHexagon {m : ℕ} (x y z u v w : Space m) (a : ℝ) :
    a * (squaredDistance x v + squaredDistance y w + squaredDistance z u) ≤
      (a+1) * (squaredDistance x u + squaredDistance y v + squaredDistance z w) +
      a*(a+1) * (squaredDistance x w + squaredDistance y u + squaredDistance z v) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) =>
    realHexagon (x i) (y i) (z i) (u i) (v i) (w i) a
  simpa only [squaredDistance, Finset.sum_add_distrib, ← Finset.mul_sum] using h

/-- The weighted two-edge comparison for a transposition on three positions. -/
private lemma transpositionChain {n m : ℕ} (f : Perm n → Space m) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a : ℝ) :
    a * energy f (Equiv.swap i k) ≤ (a+1) * energy f (Equiv.swap i j) +
      a*(a+1) * energy f (Equiv.swap j k) := by
  let A := Equiv.swap i j
  let B := Equiv.swap j k
  let C := Equiv.swap i k
  let X := A*B
  let Y := B*A
  have hAA : A*A = 1 := Equiv.swap_mul_self _ _
  have hBB : B*B = 1 := Equiv.swap_mul_self _ _
  have hXA : X*A = C := by
    dsimp [X,A,B,C]
    simpa only [Equiv.swap_comm k j, Equiv.swap_comm j i] using
      (Equiv.swap_mul_swap_mul_swap (x := k) (y := j) (z := i) hjk.symm hik.symm)
  have hYB : Y*B = C := by
    dsimp [Y,A,B,C]
    rw [Equiv.swap_mul_swap_mul_swap hij hik, Equiv.swap_comm]
  have hXB : X*B = A := by dsimp [X]; rw [mul_assoc, hBB, mul_one]
  have hYA : Y*A = B := by dsimp [Y]; rw [mul_assoc, hAA, mul_one]
  have hXC : X*C = B := by rw [← hYB, ← mul_assoc, show X*Y = 1 by dsimp [X,Y]; rw [← mul_assoc, hXB, hAA], one_mul]
  have hYC : Y*C = A := by rw [← hXA, ← mul_assoc, show Y*X = 1 by dsimp [X,Y]; rw [← mul_assoc, hYA, hBB], one_mul]
  have point (σ : Perm n) : a * (jump f σ C + jump f (σ*X) C + jump f (σ*Y) C) ≤
      (a+1) * (jump f σ A + jump f (σ*X) A + jump f (σ*Y) A) +
      a*(a+1) * (jump f σ B + jump f (σ*X) B + jump f (σ*Y) B) := by
    simp only [jump, mul_assoc σ, hXA,hXB,hXC,hYA,hYB,hYC]
    exact euclideanHexagon (f σ) (f (σ*X)) (f (σ*Y)) (f (σ*A)) (f (σ*C)) (f (σ*B)) a
  have h := Finset.sum_le_sum (s := Finset.univ) (fun σ _ => point σ)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, shiftedEnergy] at h
  change a * (energy f C + energy f C + energy f C) ≤
      (a+1) * (energy f A + energy f A + energy f A) +
      a*(a+1) * (energy f B + energy f B + energy f B) at h
  change a * energy f C ≤ (a+1)*energy f A + a*(a+1)*energy f B
  linarith only [h]

private lemma energy_one {n m : ℕ} (f : Perm n → Space m) : energy f 1 = 0 := by
  simp [energy, jump, squaredDistance]

/-- A transposition moving a distance `k` has at most `k²` times the squared-edge budget. -/
private lemma longSwap {n m : ℕ} (f : Perm n → Space m) {G : ℝ}
    (hE : ∀ i j : Fin n, i.val + 1 = j.val → energy f (Equiv.swap i j) ≤ G)
    (start k : ℕ) (hw : start + k < n) :
    energy f (Equiv.swap (⟨start, by omega⟩ : Fin n) ⟨start + k, hw⟩) ≤ (k : ℝ)^2 * G := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, Equiv.swap_self, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
    exact (energy_one f).le
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      simpa using hE ⟨start, by omega⟩ ⟨start + 1, by omega⟩ rfl
    · let x : Fin n := ⟨start, by omega⟩
      let y : Fin n := ⟨start+k, by omega⟩
      let z : Fin n := ⟨start+(k+1), hw⟩
      have hxy : x ≠ y := by intro h; have := congrArg Fin.val h; dsimp [x,y] at this; omega
      have hxz : x ≠ z := by intro h; have := congrArg Fin.val h; dsimp [x,z] at this; omega
      have hyz : y ≠ z := by intro h; have := congrArg Fin.val h; dsimp [y,z] at this; omega
      have hC := transpositionChain f hxy hxz hyz (k:ℝ)
      have hleft : energy f (Equiv.swap x y) ≤ (k:ℝ)^2 * G := ih (by omega)
      have hright : energy f (Equiv.swap y z) ≤ G := hE y z (by dsimp [y,z]; omega)
      have hk' : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      change energy f (Equiv.swap x z) ≤ ((k+1:ℕ):ℝ)^2 * G
      apply (mul_le_mul_iff_right₀ hk').mp
      calc (k:ℝ) * energy f (Equiv.swap x z)
          ≤ ((k:ℝ)+1) * energy f (Equiv.swap x y) + k*((k:ℝ)+1) * energy f (Equiv.swap y z) := hC
        _ ≤ ((k:ℝ)+1) * ((k:ℝ)^2 * G) + k*((k:ℝ)+1) * G := by gcongr
        _ = _ := by push_cast; ring

private lemma fourPoint {m : ℕ} (x y z w : Space m) :
    squaredDistance x z + squaredDistance y w ≤ squaredDistance x y + squaredDistance y z +
      squaredDistance w z + squaredDistance x w := by
  have h (i : Fin m) : (x i-z i)^2 + (y i - w i)^2 ≤ (x i-y i)^2+(y i-z i)^2+
      (w i-z i)^2+(x i-w i)^2 := by nlinarith only [sq_nonneg (x i+z i-y i-w i)]
  simpa only [squaredDistance, Finset.sum_add_distrib] using
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))

private lemma commuteEnergy {n m : ℕ} (f : Perm n → Space m) (p q : Perm n)
    (hpp : p*p = 1) (hqp : q*p = p*q) : energy f (p*q) ≤ energy f p + energy f q := by
  have hP : p*(p*q) = q := by rw [← mul_assoc, hpp, one_mul]
  have point (σ : Perm n) : jump f σ (p*q) + jump f (σ*p) (p*q) ≤ jump f σ p +
      jump f (σ*p) q + jump f (σ*q) p + jump f σ q := by
    simp only [jump, mul_assoc σ, hP, hqp]
    exact fourPoint (f σ) (f (σ*p)) (f (σ*(p*q))) (f (σ*q))
  have h := Finset.sum_le_sum (s := Finset.univ) fun σ _ => point σ
  simp only [Finset.sum_add_distrib, shiftedEnergy] at h
  change energy f (p*q) + energy f (p*q) ≤ energy f p + energy f q + energy f p + energy f q at h
  linarith

private def segmentValue (a w i : ℕ) : ℕ :=
  if a ≤ i ∧ i < a+w then a+(a+w-1-i) else i

private lemma segmentValue_lt {a w i n : ℕ} (h : a+w ≤ n) (hi : i < n) : segmentValue a w i < n := by
  unfold segmentValue
  split_ifs <;> omega

private lemma segmentValue_invol (a w i : ℕ) : segmentValue a w (segmentValue a w i) = i := by
  unfold segmentValue
  split_ifs <;> omega

private def segmentReverse (n a w : ℕ) (h : a+w ≤ n) : Perm n where
  toFun i := ⟨segmentValue a w i.val, segmentValue_lt h i.isLt⟩
  invFun i := ⟨segmentValue a w i.val, segmentValue_lt h i.isLt⟩
  left_inv i := Fin.ext (segmentValue_invol a w i.val)
  right_inv i := Fin.ext (segmentValue_invol a w i.val)

private lemma segment_short (n a w : ℕ) (h : a+w ≤ n) (hw : w ≤ 1) :
    segmentReverse n a w h = 1 := by
  ext i
  change segmentValue a w i.val = i.val
  unfold segmentValue
  split_ifs <;> omega

private lemma segment_full (n : ℕ) : segmentReverse n 0 n (by omega) = Fin.revPerm := by
  ext i
  change segmentValue 0 n i.val = n-(i.val+1)
  simp [segmentValue, i.isLt]
  omega

private lemma segment_step {n a w : ℕ} (h : a+(w+2) ≤ n) :
    let i : Fin n := ⟨a, by omega⟩
    let j : Fin n := ⟨a+(w+1), by omega⟩
    let R := segmentReverse n (a+1) w (by omega)
    segmentReverse n a (w+2) h = Equiv.swap i j * R ∧ R * Equiv.swap i j = Equiv.swap i j * R := by
  let i : Fin n := ⟨a, by omega⟩
  let j : Fin n := ⟨a+(w+1), by omega⟩
  let R := segmentReverse n (a+1) w (by omega)
  change segmentReverse n a (w+2) h = Equiv.swap i j * R ∧ R * Equiv.swap i j = Equiv.swap i j * R
  have hi : R i = i := by
    apply Fin.ext; change segmentValue (a+1) w a = a
    unfold segmentValue; split_ifs <;> omega
  have hj : R j = j := by
    apply Fin.ext; change segmentValue (a+1) w (a+(w+1)) = a+(w+1)
    unfold segmentValue; split_ifs <;> omega
  constructor
  · apply Equiv.ext
    intro x
    change segmentReverse n a (w+2) h x = Equiv.swap i j (R x)
    by_cases hxi : x = i
    · subst x; rw [hi, Equiv.swap_apply_left]
      apply Fin.ext; change segmentValue a (w+2) a = a+(w+1)
      unfold segmentValue; split_ifs <;> omega
    by_cases hxj : x = j
    · subst x; rw [hj, Equiv.swap_apply_right]
      apply Fin.ext; change segmentValue a (w+2) (a+(w+1)) = a
      unfold segmentValue; split_ifs <;> omega
    have hRi : R x ≠ i := fun e => hxi (R.injective (e.trans hi.symm))
    have hRj : R x ≠ j := fun e => hxj (R.injective (e.trans hj.symm))
    rw [Equiv.swap_apply_of_ne_of_ne hRi hRj]
    apply Fin.ext
    have h₁ : x.val ≠ a := fun e => hxi (Fin.ext e)
    have h₂ : x.val ≠ a+(w+1) := fun e => hxj (Fin.ext e)
    change segmentValue a (w+2) x.val = segmentValue (a+1) w x.val
    unfold segmentValue; split_ifs <;> omega
  · rw [Equiv.mul_swap_eq_swap_mul, hi, hj]

private lemma segmentEnergy {n m : ℕ} (f : Perm n → Space m) {G : ℝ}
    (hE : ∀ i j : Fin n, i.val + 1 = j.val → energy f (Equiv.swap i j) ≤ G)
    (a w : ℕ) (h : a+w ≤ n) :
    energy f (segmentReverse n a w h) ≤ (w:ℝ) * ((w:ℝ)^2 - 1) / 6 * G := by
  induction w using Nat.twoStepInduction generalizing a with
  | zero => rw [segment_short _ _ _ _ (by omega), energy_one]; norm_num
  | one => rw [segment_short _ _ _ _ (by omega), energy_one]; norm_num
  | more w ih _ =>
    let i : Fin n := ⟨a, by omega⟩
    let j : Fin n := ⟨a+(w+1), by omega⟩
    let R := segmentReverse n (a+1) w (by omega)
    obtain ⟨hseg, hcomm⟩ := segment_step h
    have hout : energy f (Equiv.swap i j) ≤ ((w+1:ℕ):ℝ)^2 * G := longSwap f hE a (w+1) (by omega)
    have hins : energy f R ≤ (w:ℝ) * ((w:ℝ)^2-1)/6 * G := ih (a+1) (by omega)
    rw [hseg]
    calc energy f (Equiv.swap i j * R) ≤ energy f (Equiv.swap i j) + energy f R :=
        commuteEnergy f _ _ (Equiv.swap_mul_self _ _) hcomm
      _ ≤ ((w+1:ℕ):ℝ)^2 * G + (w:ℝ) * ((w:ℝ)^2-1)/6 * G := add_le_add hout hins
      _ = _ := by push_cast; ring

/-- Some reversed pair has squared distance at most the sum of the squares of the
positions traversed by the disjoint transpositions making up reversal. -/
theorem reversal_energy_bound {n m : ℕ} (_hn : 2 ≤ n) (f : Perm n → Space m) {L : ℝ}
    (_hL : 0 ≤ L) (hE : ∀ (σ : Perm n) (i j : Fin n), i.val+1 = j.val →
      squaredDistance (f σ) (f (σ * Equiv.swap i j)) ≤ L) :
    ∃ σ : Perm n, squaredDistance (f σ) (f (σ * Fin.revPerm)) ≤ ((n:ℝ)*((n:ℝ)^2-1)/6)*L := by
  let card : ℝ := Fintype.card (Perm n)
  have hglobal (i j : Fin n) (hij : i.val+1 = j.val) : energy f (Equiv.swap i j) ≤ card*L := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun σ _ => hE σ i j hij
    simpa [energy, jump, card] using h
  have hsum := segmentEnergy f hglobal 0 n (by omega)
  rw [segment_full] at hsum
  by_contra! hbad
  have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Perm n)))
    Finset.univ_nonempty (fun σ _ => hbad σ)
  change (∑ _σ : Perm n, ((n:ℝ)*((n:ℝ)^2-1)/6)*L) < energy f Fin.revPerm at hlt
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  change card * (((n:ℝ)*((n:ℝ)^2-1)/6)*L) < energy f Fin.revPerm at hlt
  linarith only [hlt, hsum]

private lemma swapOrbit_sq {n : ℕ} (v : Fin n → ℝ) (σ : Perm n) (i j : Fin n)
    (hne : i ≠ j) : squaredDistance (orbit v σ) (orbit v (σ * Equiv.swap i j)) =
      2 * (v i - v j) ^ 2 := by
  classical
  let w (k : Fin n) := (v k - v (Equiv.swap i j k)) ^ 2
  have hcomp : squaredDistance (orbit v σ) (orbit v (σ * Equiv.swap i j)) = ∑ k, w k := by
    change (∑ k, (v (σ.symm k) - v ((σ * Equiv.swap i j).symm k)) ^ 2) = ∑ k, w k
    exact σ.symm.sum_comp w
  rw [hcomp]
  have hs : (∑ k ∈ ({i,j} : Finset (Fin n)), w k) = ∑ k, w k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    have hi : k ≠ i := by intro h; exact hk (by simp [h])
    have hj : k ≠ j := by intro h; exact hk (by simp [h])
    simp [w, Equiv.swap_apply_of_ne_of_ne hi hj]
  rw [← hs]
  simp [w,hne]
  ring

private theorem canonical_distance {n : ℕ} (σ τ : Perm n) :
    squaredDistance (permutohedron σ) (permutohedron τ) =
      ∑ i : Fin n, ((i.val : ℝ) - ((τ⁻¹ * σ) i).val)^2 := by
  let q (i : Fin n) := ((i.val : ℝ) - ((τ⁻¹ * σ) i).val)^2
  change (∑ i : Fin n, (((σ.symm i).val : ℝ) - (τ.symm i).val)^2) = ∑ i, q i
  calc
    _ = ∑ i, q (σ.symm i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [q,Equiv.Perm.mul_apply]
    _ = _ := Equiv.sum_comp σ.symm q

private theorem canonical_edge {n : ℕ} (σ : Perm n) (i j : Fin n) (hij : i.val+1=j.val) :
    squaredDistance (permutohedron σ) (permutohedron (σ * Equiv.swap i j)) = 2 := by
  have hne : i ≠ j := by intro he; subst j; omega
  rw [permutohedron,permutohedron,swapOrbit_sq _ _ _ _ hne]
  have hc : (i.val : ℝ)+1 = j.val := by exact_mod_cast hij
  nlinarith

private theorem reversal_distance {n : ℕ} (hn : 2 ≤ n) (σ : Perm n) :
    ((cayley n).dist σ (σ * Fin.revPerm) : ℝ) = (n : ℝ)*((n : ℝ)-1)/2 := by
  rw [dist_eq_invCount]
  have hr : (σ * Fin.revPerm)⁻¹ * σ = Fin.revPerm := by
    rw [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
    exact Fin.revPerm_symm
  rw [hr]
  have h := two_mul_invCount_rev n
  have hc : (2 : ℝ) * (invCount (Fin.revPerm : Perm n) : ℝ) = (n:ℝ)*((n:ℝ)-1) := by
    have hn' : 1 ≤ n := by omega
    have hx := congrArg (fun k : ℕ => (k:ℝ)) h
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hn',Nat.cast_one] using hx
  linarith


/-- Every Euclidean embedding obeys the sharp lower bound on distortion. -/
theorem distortion_lower_bound {n m : ℕ} (hn : 2 ≤ n) (f : Perm n → Space m)
    {D : ℝ} (hf : RealizesDistortion f D) :
    3 * (n : ℝ) * ((n : ℝ)-1) ≤ 2 * ((n : ℝ)+1) * D^2 := by
  obtain ⟨s,hs,hEdge,hPair⟩ := hf
  let N : ℝ := n
  let Q := N*(N-1)
  have hN : (2:ℝ) ≤ N := by dsimp [N]; exact_mod_cast hn
  have hQ : 0 < Q := mul_pos (by linarith) (by linarith)
  obtain ⟨v,hv⟩ := reversal_energy_bound hn f (by positivity : 0 ≤ D^2*s) hEdge
  have h := (hPair v (v * Fin.revPerm)).trans hv
  rw [reversal_distance hn] at h
  change s*(N*(N-1)/2)^2 ≤ (N*(N^2-1)/6)*(D^2*s) at h
  have hm : (s*Q)*(3*Q) ≤ (s*Q)*(2*(N+1)*D^2) := by
    dsimp [Q]
    linarith only [h]
  rw [mul_assoc]
  exact le_of_mul_le_mul_left hm (mul_pos hs hQ)

private theorem canonical_of_bound {n : ℕ} (hn : 2 ≤ n) {D : ℝ}
    (hbound : 3*(n:ℝ)*((n:ℝ)-1) ≤ 2*((n:ℝ)+1)*D^2) :
    RealizesDistortion (@permutohedron n) D := by
  let N : ℝ := n
  let Q := N*(N-1)
  have hN : (2:ℝ) ≤ N := by dsimp [N]; exact_mod_cast hn
  have hQ : 0 < Q := mul_pos (by linarith) (by linarith)
  have hden : 0 < 3*Q := by positivity
  rw [mul_assoc] at hbound
  change 3*Q ≤ 2*(N+1)*D^2 at hbound
  refine ⟨(4*(N+1))/(3*Q), div_pos (by linarith) hden, ?_, ?_⟩
  · intro σ i j hij
    rw [canonical_edge σ i j hij, ← mul_div_assoc, le_div_iff₀ hden]
    linarith only [hbound]
  · intro σ τ
    rw [dist_eq_invCount,canonical_distance,div_mul_eq_mul_div,div_le_iff₀ hden]
    let W : ℝ := ∑ i : Fin n, ((i.val : ℝ) - ((τ⁻¹ * σ) i).val)^2
    have hr := inversion_rank_bound (τ⁻¹*σ)
    change 4*(N+1)*(invCount (τ⁻¹*σ):ℝ)^2 ≤ 3*N*(N-1)*W at hr
    change (4*(N+1))*(invCount (τ⁻¹*σ):ℝ)^2 ≤ W*(3*Q)
    rw [mul_assoc 3 N (N-1)] at hr
    change 4*(N+1)*(invCount (τ⁻¹*σ):ℝ)^2 ≤ 3*Q*W at hr
    simpa only [mul_comm W (3*Q)] using hr

/-- The canonical permutohedron attains exactly the sharp Euclidean distortion bound. -/
theorem permutohedron_sharp {n : ℕ} (hn : 2 ≤ n) (D : ℝ) :
    RealizesDistortion (@permutohedron n) D ↔
      3*(n:ℝ)*((n:ℝ)-1) ≤ 2*((n:ℝ)+1)*D^2 :=
  ⟨distortion_lower_bound hn _, canonical_of_bound hn⟩

theorem optimal {n m : ℕ} (f : Perm n → Space m) {D : ℝ} (hf : RealizesDistortion f D) :
    RealizesDistortion (@permutohedron n) D := by
  by_cases hn : 2 ≤ n
  · exact canonical_of_bound hn (distortion_lower_bound hn f hf)
  · letI : Subsingleton (Fin n) := ⟨fun i j => Fin.ext (by omega)⟩
    refine ⟨1, by norm_num, ?_, ?_⟩
    · intro σ i j hij
      have he := congrArg Fin.val (Subsingleton.elim i j)
      omega
    · intro σ τ
      have he : σ = τ := Subsingleton.elim _ _
      subst τ
      simp [squaredDistance]
end PermutohedronProof

theorem OMA.solution : type_of% @OMA.S_mo_467768.main :=
  fun _ _ f _ _ _ hf => PermutohedronProof.optimal f hf
