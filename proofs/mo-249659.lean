import OMAStatements.S_mo_249659

open Set Filter OMA.S_mo_249659
open scoped Topology

namespace OMA.X_mo_249659

abbrev Idx := ℤ × ℤ

def corners (i j : ℤ) : Finset Idx := {(i,j),(i+1,j),(i,j+1),(i+1,j+1)}

lemma cell_index (n : ℕ) (s : ℝ) (hs : 0 ≤ s) (hn : s ≤ (n:ℝ)+1) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ (n:ℤ) ∧ (i:ℝ) ≤ s ∧ s ≤ (i:ℝ)+1 := by
  by_cases h : s ≤ n
  · refine ⟨⌊s⌋, Int.floor_nonneg.mpr hs, ?_, Int.floor_le _, (Int.lt_floor_add_one _).le⟩
    exact_mod_cast (Int.floor_le s).trans h
  · exact ⟨n, by positivity, le_rfl, le_of_not_ge h, hn⟩

lemma tent_nonneg (s t : ℝ) : 0 ≤ tent s t := le_max_left _ _

lemma tent_support {s t : ℝ} (h : tent s t ≠ 0) : |s| < 1 ∧ |t| < 1 := by
  have hh : 0 < 1 - max (max |s| |t|) |s-t| := by
    by_contra hn
    exact h (max_eq_left (le_of_not_gt hn))
  have h' : max |s| |t| < 1 := lt_of_le_of_lt (le_max_left _ _) (by linarith)
  exact max_lt_iff.mp h'

lemma between_corners {s : ℝ} {i k : ℤ} (hs : (i:ℝ) ≤ s) (ht : s ≤ i+1)
    (hk : |s-k| < 1) : k = i ∨ k = i+1 := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hk
  by_contra! h
  by_cases hi : k < i
  · have hc : (k:ℝ)+1 ≤ (i:ℝ) := by exact_mod_cast (show k+1 ≤ i by omega)
    linarith
  · have hc : (i:ℝ)+2 ≤ (k:ℝ) := by exact_mod_cast (show i+2 ≤ k by omega)
    linarith

lemma local_support {s t : ℝ} {i j : ℤ} (hs : (i:ℝ) ≤ s) (hs' : s ≤ i+1)
    (ht : (j:ℝ) ≤ t) (ht' : t ≤ j+1) {k : Idx}
    (hk : tent (s-k.1) (t-k.2) ≠ 0) : k ∈ corners i j := by
  obtain ⟨p,q⟩ := k
  obtain ⟨hp,hq⟩ := tent_support hk
  rcases between_corners hs hs' hp with rfl | rfl <;>
    rcases between_corners ht ht' hq with rfl | rfl <;> simp [corners]

lemma corners_sub {n : ℕ} {i j : ℤ} (hi : 0 ≤ i) (hi' : i ≤ (n:ℤ))
    (hj : 0 ≤ j) (hj' : j ≤ (n:ℤ)) : corners i j ⊆ mesh n := by
  intro k hk
  simp only [corners, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl <;> simp [mesh] <;> omega

lemma cell_values (u v : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    tent u v = 1-max u v ∧ tent (u-1) v = max 0 (u-v) ∧
      tent u (v-1) = max 0 (v-u) ∧ tent (u-1) (v-1) = min u v := by
  unfold tent
  constructor
  · grind [abs_eq_max_neg,max_def]
  constructor
  · grind [abs_eq_max_neg,max_def]
  constructor
  · grind [abs_eq_max_neg,max_def]
  · grind [abs_eq_max_neg,max_def,min_def]

lemma cellsum {n : ℕ} {i j : ℤ} {s t : ℝ} (hi : 0 ≤ i) (hi' : i ≤ (n:ℤ))
    (hj : 0 ≤ j) (hj' : j ≤ (n:ℤ)) (hs : (i:ℝ) ≤ s) (hs' : s ≤ i+1)
    (ht : (j:ℝ) ≤ t) (ht' : t ≤ j+1) (g : Idx → ℝ) :
    (∑ k ∈ mesh n, tent (s-k.1) (t-k.2) * g k) =
      let u := s-i
      let v := t-j
      (1-max u v)*g (i,j) + max 0 (u-v)*g (i+1,j) +
        max 0 (v-u)*g (i,j+1) + min u v*g (i+1,j+1) := by
  rw [← Finset.sum_subset (corners_sub hi hi' hj hj') (fun k _ hk => by
    have hz : tent (s-k.1) (t-k.2) = 0 := by
      by_contra hn
      exact hk (local_support hs hs' ht ht' hn)
    rw [hz, zero_mul])]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := cell_values (s-i) (t-j) (by linarith) (by linarith) (by linarith) (by linarith)
  simp [corners, show s-((i:ℝ)+1) = s-i-1 by ring, show t-((j:ℝ)+1) = t-j-1 by ring,
    h₀,h₁,h₂,h₃]
  ring

lemma box_node {a b : ℝ} (hab : a < b) (n : ℕ) {k : Idx} (hk : k ∈ mesh n) :
    node a ((b-a)/(n+1)) k ∈ Icc (a,a) (b,b) := by
  obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := Finset.mem_product.mp hk
    |>.imp Finset.mem_Icc.mp Finset.mem_Icc.mp
  have hN : 0 < (n:ℝ)+1 := by positivity
  have hb : (b-a)/((n:ℝ)+1)*((n:ℝ)+1) = b-a := div_mul_cancel₀ _ hN.ne'
  have hcoord (z : ℤ) (hz : 0 ≤ z) (hz' : z ≤ (n:ℤ)+1) :
      a ≤ a + (b-a)/((n:ℝ)+1)*z ∧ a + (b-a)/((n:ℝ)+1)*z ≤ b := by
    have hr : 0 ≤ (b-a)/((n:ℝ)+1) := div_nonneg (by linarith) hN.le
    have hc : (z:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast hz'
    constructor
    · linarith [mul_nonneg hr (show (0:ℝ) ≤ z by exact_mod_cast hz)]
    · linarith [mul_le_mul_of_nonneg_left hc hr]
  have h₁ := hcoord _ hx hx'
  have h₂ := hcoord _ hy hy'
  exact ⟨⟨h₁.1,h₂.1⟩,⟨h₁.2,h₂.2⟩⟩

lemma local_dist {a r : ℝ} (hr : 0 < r) {k : Idx} {x : Plane} (h : weight a r k x ≠ 0) :
    dist (node a r k) x ≤ r := by
  obtain ⟨h₁,h₂⟩ := tent_support h
  have hc (z : ℝ) (i : ℤ) (hz : |(z-a)/r-i| < 1) : |a+r*i-z| ≤ r := by
    rw [show a+r*i-z = -(((z-a)/r-i)*r) by field_simp; ring, abs_neg, abs_mul, abs_of_pos hr]
    simpa using mul_le_mul_of_nonneg_right hz.le hr.le
  exact max_le (hc _ _ h₁) (hc _ _ h₂)

lemma weight_lip (a : ℝ) {r : ℝ} (hr : 0 < r) (k : Idx) (x y : Plane) :
    |weight a r k x-weight a r k y| ≤ 2*dist x y/r := by
  let d := dist x y/r
  have h₀ : 0 ≤ d := div_nonneg dist_nonneg hr.le
  have hl (z w : ℝ) (i : ℤ) (hz : dist z w ≤ dist x y) :
      |((z-a)/r-i)-((w-a)/r-i)| ≤ d := by
    rw [show ((z-a)/r-i)-((w-a)/r-i) = (z-w)/r by ring, abs_div, abs_of_pos hr]
    exact div_le_div_of_nonneg_right hz hr.le
  have h₁ := hl x.1 y.1 k.1 (le_max_left _ _)
  have h₂ := hl x.2 y.2 k.2 (le_max_right _ _)
  let A := (x.1-a)/r-k.1
  let B := (x.2-a)/r-k.2
  let C := (y.1-a)/r-k.1
  let D := (y.2-a)/r-k.2
  have hAB : |(A-B)-(C-D)| ≤ 2*d := by
    rw [show (A-B)-(C-D) = (A-C) + -(B-D) by ring]
    have hh := abs_add_le (A-C) (-(B-D))
    rw [abs_neg] at hh
    linarith
  have hinner : abs (max (abs A) (abs B) - max (abs C) (abs D)) ≤ d :=
    (abs_max_sub_max_le_max _ _ _ _).trans (max_le
      ((abs_abs_sub_abs_le_abs_sub _ _).trans h₁) ((abs_abs_sub_abs_le_abs_sub _ _).trans h₂))
  have hmiddle := (abs_max_sub_max_le_max (max |A| |B|) |A-B| (max |C| |D|) |C-D|).trans
    (max_le (hinner.trans (by linarith : d ≤ 2*d)) ((abs_abs_sub_abs_le_abs_sub _ _).trans hAB))
  unfold weight tent
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  simp only [sub_self, abs_zero, abs_nonneg, max_eq_right] 
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  simpa [d, mul_div_assoc] using hmiddle

noncomputable def active (a r : ℝ) (n : ℕ) (x : Plane) : Finset Idx := by
  classical
  exact (mesh n).filter fun k => weight a r k x ≠ 0

structure Partition (a r : ℝ) (n : ℕ) (x : Plane) : Prop where
  total : ∑ k ∈ mesh n, weight a r k x = 1
  center : ∑ k ∈ mesh n, weight a r k x • node a r k = x
  sparse : (active a r n x).card ≤ 4

lemma partition {a b : ℝ} (hab : a < b) (n : ℕ) {x : Plane} (hx : x ∈ Icc (a,a) (b,b)) :
    Partition a ((b-a)/(n+1)) n x := by
  classical
  let r := (b-a)/((n:ℝ)+1)
  have hr : 0 < r := div_pos (sub_pos.mpr hab) (by positivity)
  let s := (x.1-a)/r
  let t := (x.2-a)/r
  have hrN : r*((n:ℝ)+1) = b-a := div_mul_cancel₀ _ (by positivity)
  have range {z : ℝ} (hz : a ≤ z) (hz' : z ≤ b) : 0 ≤ (z-a)/r ∧ (z-a)/r ≤ (n:ℝ)+1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hz) hr.le, (div_le_iff₀ hr).mpr ?_⟩
    linarith [mul_comm r ((n:ℝ)+1)]
  obtain ⟨i, hi, hi', hs, hs'⟩ := cell_index n s (range hx.1.1 hx.2.1).1 (range hx.1.1 hx.2.1).2
  obtain ⟨j, hj, hj', ht, ht'⟩ := cell_index n t (range hx.1.2 hx.2.2).1 (range hx.1.2 hx.2.2).2
  have sum_formula := cellsum hi hi' hj hj' hs hs' ht ht'
  have h₁ : a + r*s = x.1 := by dsimp only [s]; field_simp; ring
  have h₂ : a + r*t = x.2 := by dsimp only [t]; field_simp; ring
  change Partition a r n x
  constructor
  · have h := sum_formula (fun _ => 1)
    change ∑ k ∈ mesh n, tent (s-k.1) (t-k.2) = 1
    simp only [mul_one] at h
    rw [h]
    rcases le_total (s-i) (t-j) with hu | hu
    · simp only [node, Int.cast_add, Int.cast_one, max_eq_right hu, min_eq_left hu, max_eq_left (sub_nonpos.mpr hu), max_eq_right (sub_nonneg.mpr hu)] <;> ring
    · simp only [node, Int.cast_add, Int.cast_one, max_eq_left hu, min_eq_right hu, max_eq_right (sub_nonneg.mpr hu), max_eq_left (sub_nonpos.mpr hu)] <;> ring
  · apply Prod.ext
    · change (∑ k ∈ mesh n, weight a r k x • node a r k).1 = x.1
      rw [Prod.fst_sum]
      change (∑ k ∈ mesh n, tent (s-k.1) (t-k.2)*(node a r k).1) = _
      rw [sum_formula (fun k => (node a r k).1), ← h₁]
      rcases le_total (s-i) (t-j) with hu | hu
      · simp only [node, Int.cast_add, Int.cast_one, max_eq_right hu, min_eq_left hu, max_eq_left (sub_nonpos.mpr hu), max_eq_right (sub_nonneg.mpr hu)] <;> ring
      · simp only [node, Int.cast_add, Int.cast_one, max_eq_left hu, min_eq_right hu, max_eq_right (sub_nonneg.mpr hu), max_eq_left (sub_nonpos.mpr hu)] <;> ring
    · change (∑ k ∈ mesh n, weight a r k x • node a r k).2 = x.2
      rw [Prod.snd_sum]
      change (∑ k ∈ mesh n, tent (s-k.1) (t-k.2)*(node a r k).2) = _
      rw [sum_formula (fun k => (node a r k).2), ← h₂]
      rcases le_total (s-i) (t-j) with hu | hu
      · simp only [node, Int.cast_add, Int.cast_one, max_eq_right hu, min_eq_left hu, max_eq_left (sub_nonpos.mpr hu), max_eq_right (sub_nonneg.mpr hu)] <;> ring
      · simp only [node, Int.cast_add, Int.cast_one, max_eq_left hu, min_eq_right hu, max_eq_right (sub_nonneg.mpr hu), max_eq_left (sub_nonpos.mpr hu)] <;> ring
  · have hh : active a r n x ⊆ corners i j := by
      intro k hk
      exact local_support hs hs' ht ht' (Finset.mem_filter.mp hk).2
    apply (Finset.card_le_card hh).trans
    simp [corners]

lemma remainder_sum {a r : ℝ} {n : ℕ} {x : Plane} (hx : Partition a r n x)
    (f : Plane → ℝ) (A : Plane →L[ℝ] ℝ) (atPoint : Plane) :
    (∑ k ∈ mesh n, weight a r k x *
      (f (node a r k) - f atPoint - A (node a r k-atPoint))) =
      (∑ k ∈ mesh n, weight a r k x*f (node a r k)) - f atPoint - A (x-atPoint) := by
  have hlin : ∑ k ∈ mesh n, weight a r k x * A (node a r k) = A x := by
    conv_rhs => rw [← hx.center, map_sum]; simp only [map_smul, smul_eq_mul]
  simp_rw [map_sub, mul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, hx.total, one_mul, one_mul, hlin]

lemma size_tends (a b : ℝ) : Tendsto (fun n : ℕ => (b-a)/((n:ℝ)+1)) atTop (𝓝 0) := by
  simpa only [mul_one_div, mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (b-a)

lemma weighted_error {a r : ℝ} {n : ℕ} {x : Plane} (p : Partition a r n x)
    (F : Idx → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ k ∈ mesh n, weight a r k x ≠ 0 → |F k| ≤ B) :
    |∑ k ∈ mesh n, weight a r k x * F k| ≤ B := by
  calc
    _ ≤ ∑ k ∈ mesh n, |weight a r k x * F k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ mesh n, weight a r k x * B := by
      apply Finset.sum_le_sum
      intro k hk
      by_cases hh : weight a r k x = 0
      · simp [hh]
      · rw [abs_mul, abs_of_nonneg (show 0 ≤ weight a r k x from tent_nonneg _ _)]
        exact mul_le_mul_of_nonneg_left (hF k hk hh) (tent_nonneg _ _)
    _ = B := by rw [← Finset.sum_mul, p.total, one_mul]

set_option maxHeartbeats 1200000 in
lemma taylor_local {D : Set Plane} (hd : IsCompact D) (hc : Convex ℝ D)
    {f : Plane → ℝ} {A : Plane → Plane →L[ℝ] ℝ} (hA : ContinuousOn A D)
    (hf : ∀ x ∈ D, HasFDerivWithinAt f (A x) D x) {e : ℝ} (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ D, ∀ z ∈ D, dist z x < δ →
      |f z-f x-A x (z-x)| ≤ e*dist z x := by
  obtain ⟨δ,hδ,hmod⟩ := (Metric.uniformContinuousOn_iff.mp (hd.uniformContinuousOn_of_continuous hA)) e he
  refine ⟨δ,hδ,?_⟩
  intro x hx z hz hzx
  let S := D ∩ Metric.ball x δ
  have hS : Convex ℝ S := hc.inter (convex_ball _ _)
  have hder (y : Plane) (hy : y ∈ S) : HasFDerivWithinAt f (A y) S y :=
    (hf y hy.1).mono Set.inter_subset_left
  have hb (y : Plane) (hy : y ∈ S) : ‖A y - A x‖ ≤ e := by
    have hh : dist (A y) (A x) < e := hmod y hy.1 x hx hy.2
    rw [dist_eq_norm] at hh
    exact hh.le
  rw [← Real.norm_eq_abs,dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' hder hb hS
    (show x ∈ S from ⟨hx,Metric.mem_ball_self hδ⟩) (show z ∈ S from ⟨hz,hzx⟩)

lemma mesh_lip {a b : ℝ} (hab : a < b) (n : ℕ) (f : Plane → ℝ)
    (A : Plane → Plane →L[ℝ] ℝ) {e δ : ℝ} (he : 0 < e)
    (ht : ∀ x ∈ Icc (a,a) (b,b), ∀ z ∈ Icc (a,a) (b,b), dist z x < δ →
      |f z-f x-A x (z-x)| ≤ e*dist z x)
    (hrδ : 2*((b-a)/((n:ℝ)+1)) < δ) (x : Plane) (hx : x ∈ Icc (a,a) (b,b))
    (y : Plane) (hy : y ∈ Icc (a,a) (b,b)) :
    |(interp a b n f x-f x)-(interp a b n f y-f y)| ≤ 33*e*dist x y := by
  classical
  let r := (b-a)/((n:ℝ)+1)
  have hr : 0 < r := div_pos (sub_pos.mpr hab) (by positivity)
  change 2*r < δ at hrδ
  let E (v : Plane) := interp a b n f v - f v
  have est (v : Plane) (hv : v ∈ Icc (a,a) (b,b)) : |E v| ≤ e*r := by
    have pv := partition hab n hv
    have hsum := remainder_sum pv f (A v) v
    change _ = E v - A v (v-v) at hsum
    simp only [sub_self, map_zero, sub_zero] at hsum
    rw [← hsum]
    apply weighted_error pv _ (mul_nonneg he.le hr.le)
    intro k hk hne
    have hd := local_dist hr hne
    exact (ht v hv _ (box_node hab n hk) (by linarith)).trans (mul_le_mul_of_nonneg_left hd he.le)
  change |E x - E y| ≤ _
  by_cases hxy : dist x y ≤ r
  · let R (v : Plane) := f v - f x - A x (v-x)
    let U := active a r n x ∪ active a r n y
    have px : Partition a r n x := partition hab n hx
    have py : Partition a r n y := partition hab n hy
    have hU : U ⊆ mesh n := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hcard : U.card ≤ 8 := (Finset.card_union_le _ _).trans (Nat.add_le_add px.sparse py.sparse)
    have hnear (k : Idx) (hk : k ∈ U) : dist (node a r k) x ≤ 2*r := by
      rcases Finset.mem_union.mp hk with h | h
      · exact (local_dist hr (Finset.mem_filter.mp h).2).trans (by linarith)
      · have hz := local_dist hr (Finset.mem_filter.mp h).2
        linarith [dist_triangle (node a r k) y x, dist_comm y x]
    have hsum : |∑ k ∈ mesh n, (weight a r k x-weight a r k y)*R (node a r k)| ≤
        32*e*dist x y := by
      rw [← Finset.sum_subset hU (fun k hk hku => by
        have hzero (z : Plane) (hz : active a r n z ⊆ U) : weight a r k z = 0 := by
          by_contra hh
          exact hku (hz (Finset.mem_filter.mpr ⟨hk,hh⟩))
        rw [hzero x Finset.subset_union_left, hzero y Finset.subset_union_right, sub_self, zero_mul])]
      calc
        _ ≤ ∑ k ∈ U, |(weight a r k x-weight a r k y)*R (node a r k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ U, (2*dist x y/r)*(e*(2*r)) := by
          apply Finset.sum_le_sum
          intro k hk
          have hd := hnear k hk
          have hR := ht x hx _ (box_node hab n (hU hk)) (hd.trans_lt hrδ)
          rw [abs_mul]
          exact mul_le_mul (weight_lip a hr _ _ _) (hR.trans (mul_le_mul_of_nonneg_left hd he.le))
            (abs_nonneg _) (by positivity)
        _ = (U.card:ℝ) * (4*e*dist x y) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          field_simp [hr.ne'] <;> ring
        _ ≤ _ := by
          have hh : (U.card:ℝ) ≤ 8 := by exact_mod_cast hcard
          nlinarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ 4*e*dist x y by positivity)]
    have Hx := remainder_sum px f (A x) x
    have Hy := remainder_sum py f (A x) x
    change (∑ k ∈ mesh n, weight a r k x*R (node a r k)) = E x - A x (x-x) at Hx
    simp only [sub_self,map_zero,sub_zero] at Hx
    have Hy' : (∑ k ∈ mesh n, weight a r k y*R (node a r k)) = E y + R y := by
      dsimp only [E,interp,R,r] at *
      linarith
    simp_rw [sub_mul,Finset.sum_sub_distrib] at hsum
    rw [Hx,Hy'] at hsum
    have hyx := ht x hx y hy (by rw [dist_comm]; linarith)
    rw [dist_comm y x] at hyx
    have HH := abs_add_le (E x-(E y+R y)) (R y)
    rw [show E x-(E y+R y)+R y = E x-E y by ring] at HH
    change |R y| ≤ e*dist x y at hyx
    linarith
  · have H := abs_sub (E x) (E y)
    nlinarith [est x hx, est y hy, mul_le_mul_of_nonneg_left (le_of_not_ge hxy) he.le,
      mul_nonneg he.le (dist_nonneg (x := x) (y := y))]

end OMA.X_mo_249659

open OMA.X_mo_249659

theorem OMA.solution : type_of% @OMA.S_mo_249659.main := by
  intro a b hab f D hf
  have hD : IsCompact D := isCompact_Icc
  constructor
  · intro n
    constructor
    · unfold interp weight tent
      fun_prop
    intro i j hi hi' hj hj' u hu v hv
    let r := (b-a)/((n:ℝ)+1)
    have hr : r ≠ 0 := (div_pos (sub_pos.mpr hab) (by positivity)).ne'
    have hs (k : ℤ) (w : ℝ) : (a+r*(k+w)-a)/r = k+w := by field_simp; ring
    have H := cellsum hi hi' hj hj' (s := (i:ℝ)+u) (t := (j:ℝ)+v)
      (by linarith [hu.1]) (by linarith [hu.2]) (by linarith [hv.1]) (by linarith [hv.2])
      (fun k => f (node a r k))
    change (∑ k ∈ mesh n, weight a r k (a+r*(i+u),a+r*(j+v)) * f (node a r k)) = _
    simpa only [weight, hs, add_sub_cancel_left,mul_div_cancel_left₀ _ hr,mul_div_cancel_left₀] using H
  constructor
  · intro ε hε
    obtain ⟨δ,hδ,hfδ⟩ := Metric.uniformContinuousOn_iff.mp (hD.uniformContinuousOn_of_continuous hf) ε hε
    filter_upwards [(size_tends a b).eventually (gt_mem_nhds hδ)] with n hn
    intro x hx
    let r := (b-a)/((n:ℝ)+1)
    have hr : 0 < r := div_pos (sub_pos.mpr hab) (by positivity)
    have p : Partition a r n x := partition hab n hx
    have h := weighted_error p (fun k => f (node a r k)-f x) hε.le (fun k hk hnz =>
      (hfδ _ (box_node hab n hk) x hx ((local_dist hr hnz).trans_lt hn)).le)
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.total, one_mul] at h
    exact h
  · rintro ⟨A,hA,hder⟩ ε hε
    obtain ⟨δ,hδ,hlocal⟩ := taylor_local hD (by rw [show D = Icc (a,a) (b,b) from rfl,Icc_prod_eq]; exact (convex_Icc a b).prod (convex_Icc a b)) hA hder (show 0 < ε/33 by positivity)
    filter_upwards [(size_tends a b).eventually (gt_mem_nhds (show 0 < δ/2 by positivity))] with n hn
    intro x hx y hy
    simpa only [show (33:ℝ)*(ε/33) = ε by ring] using mesh_lip hab n f A (e := ε/33) (by positivity) hlocal (by linarith : 2*((b-a)/(n+1:ℝ)) < δ) x hx y hy
