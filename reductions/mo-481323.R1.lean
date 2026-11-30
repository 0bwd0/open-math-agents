import OMAStatements.S_mo_481323

/-!
# Odd quadrant pairs in a unit-sided polygon

Color each vertex by its quadrant, assigning the two center lines consistently.
A unit edge has distinct endpoint colors. The unordered pairs traversed oddly
therefore form an even-degree simple graph on four colors. Its possibilities
are the empty graph, a triangle and a four-cycle. The original question asks
exactly for the triangle case. The two geometric hypotheses exclude the empty
case and the four-cycles separately.
-/

-- Credit: @Katsurado
namespace OMA.R_mo_481323_R1

open OMA.S_mo_481323

/-- Some unordered pair of quadrants occurs an odd number of times. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ v : Fin n → Plane,
  Function.Injective v → (∀ i, v i ∈ unitSquare) →
  (∀ i, dist (v i) (v (finRotate n i)) = 1) →
  (∀ i j, i ≠ j → side v i ∩ side v j ⊆ endpoints v i ∩ endpoints v j) →
  (⋃ i, side v i) ≠ frontier unitSquare →
  let corner (x : Plane) : Fin 4 :=
    if x 0 < 1/2 then (if x 1 < 1/2 then 0 else 1)
    else (if x 1 < 1/2 then 2 else 3)
  let m (a b : Fin 4) : ZMod 2 := ∑ i : Fin n, if
    (corner (v i) = a ∧ corner (v (finRotate n i)) = b) ∨
    (corner (v i) = b ∧ corner (v (finRotate n i)) = a) then 1 else 0
  ∃ a b, m a b = 1

/-- Some quadrant is incident to no unordered pair used oddly. -/
def H2 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ v : Fin n → Plane,
  Function.Injective v → (∀ i, v i ∈ unitSquare) →
  (∀ i, dist (v i) (v (finRotate n i)) = 1) →
  (∀ i j, i ≠ j → side v i ∩ side v j ⊆ endpoints v i ∩ endpoints v j) →
  (⋃ i, side v i) ≠ frontier unitSquare →
  let corner (x : Plane) : Fin 4 :=
    if x 0 < 1/2 then (if x 1 < 1/2 then 0 else 1)
    else (if x 1 < 1/2 then 2 else 3)
  let m (a b : Fin 4) : ZMod 2 := ∑ i : Fin n, if
    (corner (v i) = a ∧ corner (v (finRotate n i)) = b) ∨
    (corner (v i) = b ∧ corner (v (finRotate n i)) = a) then 1 else 0
  ∃ a, ∀ b, m a b = 0

theorem quadrant_separation (x y : Plane) (hx : x ∈ unitSquare)
    (hy : y ∈ unitSquare) (hd : dist x y = 1) :
  let corner (x : Plane) : Fin 4 :=
    if x 0 < 1/2 then (if x 1 < 1/2 then 0 else 1)
    else (if x 1 < 1/2 then 2 else 3)
  corner x ≠ corner y := by
  let corner (x : Plane) : Fin 4 :=
    if x 0 < 1/2 then (if x 1 < 1/2 then 0 else 1)
    else (if x 1 < 1/2 then 2 else 3)
  change corner x ≠ corner y
  intro eq
  have labels : (x 0 < 1/2 ↔ y 0 < 1/2) ∧ (x 1 < 1/2 ↔ y 1 < 1/2) := by
    by_cases a : x 0 < 1/2 <;> by_cases b : x 1 < 1/2 <;>
      by_cases c : y 0 < 1/2 <;> by_cases d : y 1 < 1/2 <;>
      norm_num [corner,a,b,c,d] at eq ⊢
  have bound (a b : ℝ) (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1)
      (sideEq : a < 1/2 ↔ b < 1/2) : (a-b)^2 ≤ 1/4 := by
    obtain ⟨ha0,ha1⟩ := ha
    obtain ⟨hb0,hb1⟩ := hb
    have hab : -(1/2 : ℝ) ≤ a-b ∧ a-b ≤ 1/2 := by
      by_cases h : a < 1/2
      · have := sideEq.mp h
        constructor <;> linarith
      · have := mt sideEq.mpr h
        constructor <;> linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hab.1) (sub_nonneg.mpr hab.2)]
  have ds := EuclideanSpace.dist_sq_eq x y
  rw [hd, Fin.sum_univ_two] at ds
  simp only [Real.dist_eq,sq_abs,one_pow] at ds
  linarith [bound _ _ (hx 0) (hy 0) labels.1,bound _ _ (hx 1) (hy 1) labels.2]

theorem four_color_table : ∀ a b c d e f : ZMod 2,
  let M : Fin 4 → Fin 4 → ZMod 2 :=
    ![![0,a,b,c],![a,0,d,e],![b,d,0,f],![c,e,f,0]]
  (∀ i, (∑ j, M i j) = 0) →
  (a+b+c+d+e+f = 1 ↔ (∃ i j, M i j = 1) ∧ (∃ i, ∀ j, M i j = 0)) := by
  decide

theorem cyclic_quadrant_pairs {n : ℕ} (color : Fin n → Fin 4)
    (different : ∀ i, color i ≠ color (finRotate n i)) :
    let m (a b : Fin 4) : ZMod 2 := ∑ i : Fin n, if
      (color i = a ∧ color (finRotate n i) = b) ∨
      (color i = b ∧ color (finRotate n i) = a) then 1 else 0
    Odd n ↔ (∃ i j, m i j = 1) ∧ (∃ i, ∀ j, m i j = 0) := by
  let hit (a b x y : Fin 4) : ZMod 2 :=
    if (x=a ∧ y=b) ∨ (x=b ∧ y=a) then 1 else 0
  let m (a b : Fin 4) := ∑ i : Fin n, hit a b (color i) (color (finRotate n i))
  change Odd n ↔ (∃ i j, m i j = 1) ∧ (∃ i, ∀ j, m i j = 0)
  have hs (a b : Fin 4) : m a b = m b a := by simp only [m,hit,or_comm]
  have hz (a : Fin 4) : m a a = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi := different i
    simp only [hit,or_self,ite_eq_right_iff]
    intro h
    exact (hi (h.1.trans h.2.symm)).elim
  have rowEdge : ∀ a x y : Fin 4, x ≠ y →
      (∑ b, hit a b x y) = (if x=a then 1 else 0) + (if y=a then 1 else 0) := by decide
  have allEdge : ∀ x y : Fin 4, x ≠ y → hit 0 1 x y + hit 0 2 x y +
      hit 0 3 x y + hit 1 2 x y + hit 1 3 x y + hit 2 3 x y = 1 := by decide
  have rows (a : Fin 4) : (∑ b, m a b) = 0 := by
    dsimp only [m]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i : Fin n, ((if color i = a then (1 : ZMod 2) else 0) +
          (if color (finRotate n i) = a then 1 else 0)) :=
        Finset.sum_congr rfl (fun i _ => rowEdge a _ _ (different i))
      _ = 0 := by
        rw [Finset.sum_add_distrib, (finRotate n).sum_comp
          (fun i => if color i = a then (1 : ZMod 2) else 0)]
        exact CharTwo.add_self_eq_zero _
  have total : m 0 1 + m 0 2 + m 0 3 + m 1 2 + m 1 3 + m 2 3 = (n : ZMod 2) := by
    simp only [m, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _i : Fin n, (1 : ZMod 2) :=
        Finset.sum_congr rfl (fun i _ => allEdge _ _ (different i))
      _ = _ := by simp
  let M : Fin 4 → Fin 4 → ZMod 2 :=
    ![![0,m 0 1,m 0 2,m 0 3],![m 0 1,0,m 1 2,m 1 3],
      ![m 0 2,m 1 2,0,m 2 3],![m 0 3,m 1 3,m 2 3,0]]
  have hm : m = M := by
    funext a b
    fin_cases a <;> fin_cases b <;>
      simp [M,hz,hs 1 0,hs 2 0,hs 3 0,hs 2 1,hs 3 1,hs 3 2]
  have r := four_color_table (m 0 1) (m 0 2) (m 0 3) (m 1 2) (m 1 3) (m 2 3)
  change (∀ a, (∑ b, M a b) = 0) → (_ ↔ (∃ i j, M i j = 1) ∧ (∃ i, ∀ j, M i j = 0)) at r
  rw [← hm] at r
  simpa only [total,ZMod.natCast_eq_one_iff_odd] using r rows

theorem main : H1 → H2 → type_of% @OMA.S_mo_481323.main := by
  intro nonempty missing n hn v hinj hsq hlen hsimple hframe
  let corner (x : Plane) : Fin 4 :=
    if x 0 < 1/2 then (if x 1 < 1/2 then 0 else 1)
    else (if x 1 < 1/2 then 2 else 3)
  have hneq (i : Fin n) : corner (v i) ≠ corner (v (finRotate n i)) :=
    quadrant_separation _ _ (hsq i) (hsq _) (hlen i)
  exact (cyclic_quadrant_pairs (fun i => corner (v i)) hneq).mpr
    ⟨nonempty n hn v hinj hsq hlen hsimple hframe,
      missing n hn v hinj hsq hlen hsimple hframe⟩

end OMA.R_mo_481323_R1
