import OMAStatements.S_oeis_a299896

/-
Crux: ∀ c : Fin 128,
    ((concreteFan allConeChecks).tileWindow dir rayBound c).all checkPoint = true.
-/


namespace OMA.BarProof

open OMA.S_oeis_a299896

set_option maxRecDepth 4096 in
private def BellmanAt {V : Type*} (G : SimpleGraph V) (root : V)
    (f : V → ℕ) (v : V) : Prop :=
  (∀ w, G.Adj v w → f v ≤ f w + 1) ∧
    (v ≠ root → ∃ w, G.Adj v w ∧ f v = f w + 1)

set_option maxRecDepth 4096 in
private theorem bellman_edist {V : Type*} {G : SimpleGraph V} {root : V}
    {f : V → ℕ} (hroot : f root = 0)
    (h : ∀ v, BellmanAt G root f v) (v : V) :
    G.edist root v = (f v : ℕ∞) := by
  have walk_bound {a b : V} (p : G.Walk a b) : f b ≤ f a + p.length := by
    induction p with
    | nil => simp
    | cons he p ih =>
      have he' := (h _).1 _ he.symm
      simp only [SimpleGraph.Walk.length_cons]
      omega
  apply le_antisymm
  · generalize hn : f v = n
    induction n using Nat.strong_induction_on generalizing v with
    | h n ih =>
      by_cases hv : v = root
      · subst v
        simp [← hn, hroot]
      · obtain ⟨w, hw, hfw⟩ := (h v).2 hv
        have hwlt : f w < n := by omega
        have ihw := ih (f w) hwlt w rfl
        have hd : G.edist root v ≤ G.edist root w + G.edist w v := G.edist_triangle
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hw.symm] at hd
        exact hd.trans (by rw [← hn, hfw, Nat.cast_add, Nat.cast_one]; exact add_le_add_left ihw 1)
  · change (f v : ℕ∞) ≤ ⨅ w : G.Walk root v, (w.length : ℕ∞)
    apply le_iInf
    intro p
    exact_mod_cast (by simpa [hroot] using walk_bound p : f v ≤ p.length)

set_option maxRecDepth 4096 in
private theorem bellman_extend {V : Type*} {G : SimpleGraph V} {root : V}
    {f : V → ℕ} {base : V → Prop}
    (small : ∀ v, base v → BellmanAt G root f v)
    (step : ∀ v, ¬base v → ∃ (u : V) (k : ℕ) (move : V → V),
      0 < k ∧ u ≠ root ∧ f v = f u + k ∧
      (∀ w, G.Adj v w → G.Adj u (move w) ∧ f w = f (move w) + k) ∧
      (∀ z, G.Adj u z → ∃ w, G.Adj v w ∧ move w = z)) :
    ∀ v, BellmanAt G root f v := by
  intro v
  generalize hn : f v = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hv : base v
    · exact small v hv
    · obtain ⟨u, k, move, hk, hur, hfu, hf, hb⟩ := step v hv
      have hu := ih (f u) (by omega) u rfl
      constructor
      · intro w hw
        obtain ⟨huw, hwf⟩ := hf w hw
        have := hu.1 _ huw
        omega
      · intro _
        obtain ⟨z, huz, hfz⟩ := hu.2 hur
        obtain ⟨w, hvw, hmw⟩ := hb z huz
        have hwf := (hf w hvw).2
        rw [hmw] at hwf
        exact ⟨w, hvw, by omega⟩

set_option maxRecDepth 4096 in
private theorem monotone_of_finite_closed_cover {ι : Type*} [Fintype ι]
    (S : ι → Set ℝ) (f : ℝ → ℝ)
    (closed : ∀ i, IsClosed (S i)) (mono : ∀ i, MonotoneOn f (S i))
    {a b : ℝ} (hab : a ≤ b)
    (cover : Set.Icc a b ⊆ ⋃ i, S i) : f a ≤ f b := by
  classical
  have aux : ∀ (I : Finset ι) (x y : ℝ), x ≤ y →
      Set.Icc x y ⊆ ⋃ i ∈ I, S i → f x ≤ f y := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      intro x y hxy hc
      simpa using hc (Set.left_mem_Icc.mpr hxy)
    | @insert i I hi ih =>
      intro x y hxy hc
      let T := Set.Icc x y ∩ S i
      have hTc : IsClosed T := isClosed_Icc.inter (closed i)
      have hTb : BddAbove T := ⟨y, fun _ hz => hz.1.2⟩
      have hTl : BddBelow T := ⟨x, fun _ hz => hz.1.1⟩
      have hI : IsClosed (⋃ j ∈ I, S j) := isClosed_biUnion_finset fun j _ => closed j
      have rest (z : ℝ) (hz : z ∈ Set.Icc x y) (hn : z ∉ S i) : z ∈ ⋃ j ∈ I, S j := by
        simpa [hn] using hc hz
      by_cases hT : T.Nonempty
      · let c := sInf T
        let d := sSup T
        have hcT : c ∈ T := hTc.csInf_mem hT hTl
        have hdT : d ∈ T := hTc.csSup_mem hT hTb
        have hcd : f c ≤ f d := mono i hcT.2 hdT.2 (le_csSup hTb hcT)
        have hxc : f x ≤ f c := by
          by_cases he : x = c
          · exact le_of_eq (congrArg f he)
          · apply ih x c hcT.1.1
            rw [← closure_Ico he]
            apply closure_minimal _ hI
            intro z hz
            have hz' : z ∈ Set.Icc x y := ⟨hz.1, hz.2.le.trans hcT.1.2⟩
            exact rest z hz' (fun hzi => hz.2.not_ge (csInf_le hTl ⟨hz', hzi⟩))
        have hdy : f d ≤ f y := by
          by_cases he : d = y
          · exact le_of_eq (congrArg f he)
          · apply ih d y hdT.1.2
            rw [← closure_Ioc he]
            apply closure_minimal _ hI
            intro z hz
            have hz' : z ∈ Set.Icc x y := ⟨hdT.1.1.trans hz.1.le, hz.2⟩
            exact rest z hz' (fun hzi => hz.1.not_ge (le_csSup hTb ⟨hz', hzi⟩))
        exact hxc.trans (hcd.trans hdy)
      · apply ih x y hxy
        intro z hz
        exact rest z hz (fun hzi => hT ⟨z, hz, hzi⟩)
  refine aux Finset.univ a b hab ?_
  simpa using cover

private abbrev V3 (R : Type*) := Fin 3 → R

set_option maxRecDepth 4096 in
private def dot {R : Type*} [CommRing R] (a p : V3 R) : R :=
  a 0 * p 0 + a 1 * p 1 + a 2 * p 2

set_option maxRecDepth 4096 in
private def castV (v : V3 ℤ) : V3 ℝ := fun i => v i

set_option maxRecDepth 4096 in
private theorem cast_dot (a p : V3 ℤ) : ((dot a p : ℤ) : ℝ) = dot (castV a) (castV p) := by
  simp [dot, castV]

set_option maxRecDepth 4096 in
private theorem dot_smul_add {R : Type*} [CommRing R] (a p d : V3 R) (t : R) :
    dot a (p + t • d) = dot a p + t * dot a d := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

set_option maxRecDepth 4096 in
private theorem dot_smul_right {R : Type*} [CommRing R] (a p : V3 R) (t : R) :
    dot a (t • p) = t * dot a p := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]
  ring

set_option maxRecDepth 4096 in
private theorem dot_zero_left {R : Type*} [CommRing R] (p : V3 R) : dot 0 p = 0 := by
  simp [dot]

set_option maxRecDepth 4096 in
private theorem dot_sub_right {R : Type*} [CommRing R] (a p d : V3 R) :
    dot a (p - d) = dot a p - dot a d := by
  simp only [dot, Pi.sub_apply]
  ring

set_option maxRecDepth 4096 in
private theorem dot_sub_left {R : Type*} [CommRing R] (a b p : V3 R) :
    dot (a - b) p = dot a p - dot b p := by
  simp only [dot, Pi.sub_apply]
  ring

set_option maxRecDepth 4096 in
private theorem dot_smul_left {R : Type*} [CommRing R] (a p : V3 R) (t : R) :
    dot (t • a) p = t * dot a p := by
  simp only [dot, Pi.smul_apply, smul_eq_mul]
  ring

set_option maxRecDepth 4096 in
private structure Fan (C R : Type*) [DecidableEq R] where
  ray : R → V3 ℤ
  key : C → Fin 3 → R
  row : C → Fin 3 → V3 ℤ
  normal : C → V3 ℤ
  weight : R → ℤ
  across : C → Fin 3 → C
  keys_inj : ∀ c, Function.Injective (key c)
  rightInv : ∀ c i j, dot (row c i) (ray (key c j)) = if i = j then 4 else 0
  leftInv : ∀ c x y, (∑ i, ray (key c i) x * row c i y) = if x = y then 4 else 0
  support_le : ∀ c r, dot (normal c) (ray r) ≤ 4 * weight r
  support_eq : ∀ c r, dot (normal c) (ray r) = 4 * weight r ↔ r ∈ Set.range (key c)
  across_pos : ∀ c i, 0 < dot (normal c - normal (across c i)) (ray (key c i))
  across_eq : ∀ c i x,
    4 * (normal c x - normal (across c i) x) =
      dot (normal c - normal (across c i)) (ray (key c i)) * row c i x

namespace Fan

variable {C R : Type*} [DecidableEq R] (F : Fan C R)

set_option maxRecDepth 4096 in
private def coord (c : C) (i : Fin 3) (p : V3 ℝ) : ℝ := dot (castV (F.row c i)) p

set_option maxRecDepth 4096 in
private def score (c : C) (p : V3 ℝ) : ℝ := dot (castV (F.normal c)) p

set_option maxRecDepth 4096 in
private def closedCone (c : C) (p : V3 ℝ) : Prop := ∀ i, 0 ≤ F.coord c i p

set_option maxRecDepth 4096 in
private def rowOf (c : C) (r : R) : V3 ℤ :=
  ∑ i, if F.key c i = r then F.row c i else 0

set_option maxRecDepth 4096 in
private theorem rowOf_key (c : C) (i : Fin 3) : F.rowOf c (F.key c i) = F.row c i := by
  simp [rowOf, (F.keys_inj c).eq_iff]

set_option maxRecDepth 4096 in
private theorem rowOf_absent {c : C} {r : R} (h : r ∉ Set.range (F.key c)) :
    F.rowOf c r = 0 := by
  have he (i : Fin 3) : F.key c i ≠ r := fun hi => h ⟨i, hi⟩
  simp [rowOf, he]

set_option maxRecDepth 4096 in
private theorem decomp (c : C) (p : V3 ℝ) (a : V3 ℝ) :
    4 * dot a p = ∑ i, F.coord c i p * dot a (castV (F.ray (F.key c i))) := by
  have step (x y : Fin 3) :
      (∑ i, (F.ray (F.key c i) x : ℝ) * (F.row c i y : ℝ)) =
        if x = y then 4 else 0 := by
    split_ifs with h
    · exact_mod_cast (by simpa [h] using F.leftInv c x y :
        (∑ i, F.ray (F.key c i) x * F.row c i y) = 4)
    · exact_mod_cast (by simpa [h] using F.leftInv c x y :
        (∑ i, F.ray (F.key c i) x * F.row c i y) = 0)
  have component (x : Fin 3) :
      4 * p x = ∑ i, F.coord c i p * (F.ray (F.key c i) x : ℝ) := by
    calc
      _ = ∑ y : Fin 3, (if x = y then 4 else 0) * p y := by
        simp
      _ = ∑ y : Fin 3, (∑ i, (F.ray (F.key c i) x : ℝ) * (F.row c i y : ℝ)) * p y := by
        simp only [step]
      _ = _ := by
        simp only [Fin.sum_univ_three, coord, dot, castV]
        ring
  simp only [Fin.sum_univ_three, dot, castV] at component ⊢
  linear_combination a 0 * component 0 + a 1 * component 1 + a 2 * component 2

set_option maxRecDepth 4096 in
private theorem score_gap (c d : C) (p : V3 ℝ) :
    4 * (F.score c p - F.score d p) =
      ∑ i, F.coord c i p *
        (4 * (F.weight (F.key c i) : ℝ) -
          dot (castV (F.normal d)) (castV (F.ray (F.key c i)))) := by
  simp only [score]
  rw [mul_sub, F.decomp c p (castV (F.normal c)),
    F.decomp c p (castV (F.normal d)), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hh : dot (castV (F.normal c)) (castV (F.ray (F.key c i))) =
      4 * (F.weight (F.key c i) : ℝ) := by
    rw [← cast_dot]
    exact_mod_cast (F.support_eq c (F.key c i)).mpr ⟨i, rfl⟩
  rw [hh, mul_sub]

set_option maxRecDepth 4096 in
private theorem gap_nonneg (d : C) (r : R) :
    0 ≤ 4 * (F.weight r : ℝ) - dot (castV (F.normal d)) (castV (F.ray r)) := by
  rw [sub_nonneg, ← cast_dot]
  exact_mod_cast F.support_le d r

set_option maxRecDepth 4096 in
private theorem score_max {c : C} {p : V3 ℝ} (hc : F.closedCone c p) (d : C) :
    F.score d p ≤ F.score c p := by
  have ht : 0 ≤ 4 * (F.score c p - F.score d p) := by
    rw [F.score_gap]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (F.gap_nonneg d _)
  linarith

set_option maxRecDepth 4096 in
private theorem overlap_coord_zero {c d : C} {p : V3 ℝ}
    (hc : F.closedCone c p) (hd : F.closedCone d p) (i : Fin 3)
    (hi : F.key c i ∉ Set.range (F.key d)) : F.coord c i p = 0 := by
  have hcd := le_antisymm (F.score_max hd c) (F.score_max hc d)
  have hsum := F.score_gap c d p
  rw [hcd, sub_self, mul_zero] at hsum
  have hp := Finset.single_le_sum
    (f := fun j => F.coord c j p * (4 * (F.weight (F.key c j) : ℝ) -
      dot (castV (F.normal d)) (castV (F.ray (F.key c j)))))
    (fun j _ => mul_nonneg (hc j) (F.gap_nonneg d _)) (Finset.mem_univ i)
  rw [← hsum] at hp
  have hgap : 0 < 4 * (F.weight (F.key c i) : ℝ) -
      dot (castV (F.normal d)) (castV (F.ray (F.key c i))) := by
    rw [sub_pos, ← cast_dot]
    exact_mod_cast lt_of_le_of_ne (F.support_le d _) (fun he => hi ((F.support_eq d _).mp he))
  exact le_antisymm (nonpos_of_mul_nonpos_left hp hgap) (hc i)

set_option maxRecDepth 4096 in
private theorem closed_cover [Fintype C] [Nonempty C] (p : V3 ℝ) :
    ∃ c, F.closedCone c p := by
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image Finset.univ (fun c => F.score c p) Finset.univ_nonempty
  refine ⟨c, fun i => ?_⟩
  let d := F.across c i
  have hn := hc d (Finset.mem_univ d)
  let k : ℤ := dot (F.normal c - F.normal d) (F.ray (F.key c i))
  have hk : (0 : ℝ) < k := by exact_mod_cast F.across_pos c i
  have hv : (4 : ℝ) • (castV (F.normal c) - castV (F.normal d)) = (k : ℝ) • castV (F.row c i) := by
    funext j
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, castV]
    exact_mod_cast F.across_eq c i j
  have he := congrArg (fun a => dot a p) hv
  simp only [dot_smul_left, dot_sub_left] at he
  change 4 * (F.score c p - F.score d p) = (k : ℝ) * F.coord c i p at he
  have hpos : 0 ≤ (k : ℝ) * F.coord c i p := by
    rw [← he]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hn)
  exact (mul_nonneg_iff_of_pos_left hk).mp hpos

set_option maxRecDepth 4096 in
private theorem rowOf_on_ray {c : C} {s r : R} (hs : s ∈ Set.range (F.key c)) :
    dot (castV (F.rowOf c r)) (castV (F.ray s)) = if r = s then 4 else 0 := by
  by_cases hr : r ∈ Set.range (F.key c)
  · obtain ⟨i, hi⟩ := hr
    obtain ⟨j, hj⟩ := hs
    subst r
    subst s
    rw [F.rowOf_key, ← cast_dot, F.rightInv]
    simp [F.keys_inj c |>.eq_iff]
  · have hrs : r ≠ s := fun e => hr (e ▸ hs)
    simp [F.rowOf_absent hr, hrs, dot, castV]

set_option maxRecDepth 4096 in
private theorem rowOf_agree {c d : C} {p : V3 ℝ}
    (hc : F.closedCone c p) (hd : F.closedCone d p) (r : R) :
    dot (castV (F.rowOf c r)) p = dot (castV (F.rowOf d r)) p := by
  apply mul_left_cancel₀ (show (4 : ℝ) ≠ 0 by norm_num)
  rw [F.decomp c p, F.decomp c p]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : F.key c i ∈ Set.range (F.key d)
  · rw [F.rowOf_on_ray (c := c) ⟨i, rfl⟩, F.rowOf_on_ray h]
  · rw [F.overlap_coord_zero hc hd i h, zero_mul, zero_mul]

set_option maxRecDepth 4096 in
private noncomputable def hat [Fintype C] [Nonempty C] (r : R) (p : V3 ℝ) : ℝ :=
  dot (castV (F.rowOf (F.closed_cover p |>.choose) r)) p

set_option maxRecDepth 4096 in
private theorem hat_eq [Fintype C] [Nonempty C] {c : C} {p : V3 ℝ}
    (hc : F.closedCone c p) (r : R) :
    F.hat r p = dot (castV (F.rowOf c r)) p :=
  F.rowOf_agree (F.closed_cover p |>.choose_spec) hc r

set_option maxRecDepth 4096 in
private theorem hat_drop [Fintype C] [Nonempty C] (r : R) (p d : V3 ℝ) (K : ℝ)
    (hK : ∀ c, -K ≤ dot (castV (F.rowOf c r)) d) :
    F.hat r p ≤ F.hat r (p + d) + K := by
  let S (c : C) : Set ℝ := {t | F.closedCone c (p + t • d)}
  let f (t : ℝ) := F.hat r (p + t • d) + t * K
  have hclosed (c : C) : IsClosed (S c) := by
    change IsClosed {t | ∀ i, 0 ≤ F.coord c i (p + t • d)}
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro i
    simp only [coord, dot_smul_add]
    exact isClosed_le continuous_const (by fun_prop)
  have hmono (c : C) : MonotoneOn f (S c) := by
    intro t ht u hu htu
    change F.hat r (p + t • d) + t * K ≤ F.hat r (p + u • d) + u * K
    rw [F.hat_eq ht, F.hat_eq hu, dot_smul_add, dot_smul_add]
    nlinarith [mul_nonneg (sub_nonneg.mpr htu) (show 0 ≤ dot (castV (F.rowOf c r)) d + K by linarith [hK c])]
  have hend := monotone_of_finite_closed_cover S f hclosed hmono
    (a := 0) (b := 1) (by norm_num) (by
      intro t _
      obtain ⟨c, hc⟩ := F.closed_cover (p + t • d)
      exact Set.mem_iUnion.mpr ⟨c, hc⟩)
  simpa [f] using hend

set_option maxRecDepth 4096 in
private theorem strict_unique {c d : C} 
    {p : V3 ℝ} (hc : ∀ i, 0 < F.coord c i p) (hd : F.closedCone d p) :
    ∀ i, F.key c i ∈ Set.range (F.key d) := by
  intro i
  by_contra hm
  have hz := F.overlap_coord_zero (fun j => (hc j).le) hd i hm
  exact (hc i).ne' hz

end Fan

set_option maxRecDepth 4096 in
private theorem castV_add (a b : V3 ℤ) : castV (a + b) = castV a + castV b := by
  funext i
  simp [castV]

set_option maxRecDepth 4096 in
private theorem castV_smul (k : ℤ) (a : V3 ℤ) : castV (k • a) = (k : ℝ) • castV a := by
  funext i
  simp [castV, smul_eq_mul]

set_option maxRecDepth 4096 in
private def perturb (dir p : V3 ℤ) : V3 ℤ := (1000000 : ℤ) • p + dir

set_option maxRecDepth 4096 in
private theorem perturb_add (dir p d : V3 ℤ) :
    perturb dir (p + d) = perturb dir p + (1000000 : ℤ) • d := by
  funext i
  simp only [perturb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

set_option maxRecDepth 4096 in
private theorem perturb_sub (dir p d : V3 ℤ) :
    perturb dir (p - d) = perturb dir p - (1000000 : ℤ) • d := by
  funext i
  simp only [perturb, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

namespace Fan

variable {C R : Type*} [DecidableEq R] (F : Fan C R)

set_option maxRecDepth 4096 in
private def inTile (dir : V3 ℤ) (c : C) (p : V3 ℤ) : Prop :=
  ∀ i, 0 ≤ dot (F.row c i) (perturb dir p)

set_option maxRecDepth 4096 in
private def q (dir : V3 ℤ) (c : C) (p : V3 ℤ) (i : Fin 3) : ℤ :=
  dot (F.row c i) (perturb dir p) / 4000000

set_option maxRecDepth 4096 in
private theorem closed_of_inTile {dir p : V3 ℤ} {c : C} (hc : F.inTile dir c p) :
    F.closedCone c (castV (perturb dir p)) := by
  intro i
  rw [coord, ← cast_dot]
  exact_mod_cast hc i

set_option maxRecDepth 4096 in
private theorem exists_tile [Fintype C] [Nonempty C] (dir p : V3 ℤ) :
    ∃ c, F.inTile dir c p := by
  obtain ⟨c, hc⟩ := F.closed_cover (castV (perturb dir p))
  refine ⟨c, fun i => ?_⟩
  have hi := hc i
  rw [coord, ← cast_dot] at hi
  exact_mod_cast hi

set_option maxRecDepth 4096 in
private theorem tile_unique {dir p : V3 ℤ} {c d : C}
    (short : ∀ c i, -1000000 < dot (F.row c i) dir ∧
      dot (F.row c i) dir < 1000000 ∧ dot (F.row c i) dir ≠ 0)
    (uniq : ∀ c d, (∀ i, F.key c i ∈ Set.range (F.key d)) → c = d)
    (hc : F.inTile dir c p) (hd : F.inTile dir d p) : c = d := by
  apply uniq
  apply F.strict_unique _ (F.closed_of_inTile hd)
  intro i
  rw [coord, ← cast_dot]
  have h := hc i
  have hshort := short c i
  simp only [perturb, add_comm ((1000000 : ℤ) • p), dot_smul_add] at h ⊢
  exact_mod_cast (by omega : (0 : ℤ) < dot (F.row c i) dir + 1000000 * dot (F.row c i) p)

set_option maxRecDepth 4096 in
private theorem tile_sub (dir p : V3 ℤ) (c : C) (i : Fin 3) (hc : F.inTile dir c p)
    (hq : 1 ≤ F.q dir c p i) :
    F.inTile dir c (p - F.ray (F.key c i)) := by
  intro j
  simp only [perturb_sub, dot_sub_right,
    show ∀ a : V3 ℤ, dot a ((1000000 : ℤ) • F.ray (F.key c i)) =
      1000000 * dot a (F.ray (F.key c i)) by
        intro a
        simpa [dot] using dot_smul_add a 0 (F.ray (F.key c i)) (1000000 : ℤ),
    F.rightInv]
  split_ifs with hj
  · subst j
    simp only [q] at hq
    omega
  · have := hc j
    omega

set_option maxRecDepth 4096 in
private theorem q_sub (dir p : V3 ℤ) (c : C) (i j : Fin 3) :
    F.q dir c (p - F.ray (F.key c i)) j = F.q dir c p j - if j = i then 1 else 0 := by
  have hs : dot (F.row c j) ((1000000 : ℤ) • F.ray (F.key c i)) =
      1000000 * dot (F.row c j) (F.ray (F.key c i)) := by
    simpa [dot] using dot_smul_add (F.row c j) 0 (F.ray (F.key c i)) (1000000 : ℤ)
  simp only [q, perturb_sub, dot_sub_right, hs, F.rightInv]
  split_ifs <;> omega

set_option maxRecDepth 4096 in
private theorem q_drop [Fintype C] [Nonempty C] {dir p d : V3 ℤ} {c c' : C}
    (hc : F.inTile dir c p) (hc' : F.inTile dir c' (p + d))
    (i : Fin 3) {K : ℤ} (hb : ∀ l, - (4 * K) ≤ dot (F.rowOf l (F.key c i)) d)
    (hq : 0 ≤ K) (hp : 2 + K < F.q dir c p i) :
    ∃ j, F.key c' j = F.key c i ∧ 2 < F.q dir c' (p + d) j := by
  let r := F.key c i
  let p₀ := perturb dir p
  let d₀ : V3 ℤ := (1000000 : ℤ) • d
  have he : castV (perturb dir (p + d)) = castV p₀ + castV d₀ := by
    rw [perturb_add, castV_add]
  have hsc (l : C) : -(4000000 * (K : ℝ)) ≤ dot (castV (F.rowOf l r)) (castV d₀) := by
    have hd₀ : castV d₀ = (1000000 : ℝ) • castV d := by
      change castV ((1000000 : ℤ) • d) = (1000000 : ℝ) • castV d
      rw [castV_smul] <;> norm_num
    rw [hd₀, dot_smul_right]
    have hx : -(4 * (K : ℝ)) ≤ dot (castV (F.rowOf l r)) (castV d) := by
      rw [← cast_dot]
      exact_mod_cast hb l
    linarith
  have hh := F.hat_drop r (castV p₀) (castV d₀) (4000000 * (K : ℝ)) hsc
  rw [← he, F.hat_eq (F.closed_of_inTile hc), F.hat_eq (F.closed_of_inTile hc'),
    show r = F.key c i by rfl, F.rowOf_key, ← cast_dot, ← cast_dot] at hh
  have hhZ : dot (F.row c i) p₀ ≤
      dot (F.rowOf c' r) (perturb dir (p + d)) + 4000000 * K := by
    exact_mod_cast hh
  have hpZ : 2 + K < dot (F.row c i) p₀ / 4000000 := hp
  have hr : r ∈ Set.range (F.key c') := by
    by_contra hn
    rw [F.rowOf_absent hn] at hhZ
    rw [dot_zero_left, zero_add] at hhZ
    omega
  obtain ⟨j, hj⟩ := hr
  refine ⟨j, hj, ?_⟩
  rw [← hj, F.rowOf_key] at hhZ
  unfold q
  omega

end Fan

set_option maxRecDepth 4096 in
private def cellVec (p : Cell) : V3 ℤ := ![p.1, p.2.1, p.2.2]

set_option maxRecDepth 4096 in
private def vecCell (p : V3 ℤ) : Cell := (p 0, p 1, p 2)

set_option maxRecDepth 4096 in
private theorem cellVec_vecCell (p : V3 ℤ) : cellVec (vecCell p) = p := by
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 4096 in
private theorem vecCell_cellVec (p : Cell) : vecCell (cellVec p) = p := by
  rfl

set_option maxRecDepth 4096 in
private theorem cellVec_sub (p d : Cell) : cellVec (p - d) = cellVec p - cellVec d := by
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 4096 in
private theorem cellVec_zero : cellVec 0 = 0 := by
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 4096 in
private def moveBack (d : V3 ℤ) (v : Vertex) : Vertex := (v.1, v.2 - vecCell d)

set_option maxRecDepth 4096 in
private def moveForward (d : V3 ℤ) (v : Vertex) : Vertex := (v.1, v.2 + vecCell d)

set_option maxRecDepth 4096 in
private theorem moveBack_forward (d : V3 ℤ) (v : Vertex) :
    moveBack d (moveForward d v) = v := by simp [moveBack, moveForward]

set_option maxRecDepth 4096 in
private theorem moveBack_adj (d : V3 ℤ) (v w : Vertex) :
    bar.Adj (moveBack d v) (moveBack d w) ↔ bar.Adj v w := by
  simp only [bar, SimpleGraph.fromRel_adj, moveBack]
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨fun he => hn (congrArg (moveBack d) he), h⟩
  · rintro ⟨hn, h⟩
    refine ⟨fun he => hn (Prod.ext ?_ ?_), h⟩
    · have hp := congrArg (fun z : Vertex => z.1) he
      exact hp
    · have hs := congrArg (fun z : Vertex => z.2) he
      change v.2 - vecCell d = w.2 - vecCell d at hs
      exact sub_left_inj.mp hs

namespace Fan

variable {C R : Type*} [DecidableEq R] (F : Fan C R)

set_option maxRecDepth 4096 in
private def excess (dir : V3 ℤ) (c : C) (p : V3 ℤ) (i : Fin 3) : ℕ :=
  (F.q dir c p i - 2).toNat

set_option maxRecDepth 4096 in
private def trim (dir : V3 ℤ) (c : C) (p : V3 ℤ) : V3 ℤ :=
  p - ∑ i, (F.excess dir c p i : ℤ) • F.ray (F.key c i)

set_option maxRecDepth 4096 in
private def tileValue (dir : V3 ℤ) (L : R → ℕ) (table : Fin 48 → V3 ℤ → ℕ)
    (c : C) (u : Fin 48) (p : V3 ℤ) : ℕ :=
  table u (F.trim dir c p) + ∑ i, F.excess dir c p i * L (F.key c i)

set_option maxRecDepth 4096 in
private theorem tileValue_sub (dir : V3 ℤ) (L : R → ℕ)
    (table : Fin 48 → V3 ℤ → ℕ) (c : C) (u : Fin 48)
    (p : V3 ℤ) (i : Fin 3) (hq : 2 < F.q dir c p i) :
    F.tileValue dir L table c u p =
      F.tileValue dir L table c u (p - F.ray (F.key c i)) + L (F.key c i) := by
  let r := F.ray (F.key c i)
  have e (j : Fin 3) : F.excess dir c p j =
      F.excess dir c (p - r) j + (if j = i then 1 else 0) := by
    simp only [excess, r, F.q_sub]
    split_ifs with h
    · subst j
      omega
    · simp
  have htrim : F.trim dir c p = F.trim dir c (p - r) := by
    have hs : (∑ j, (F.excess dir c p j : ℤ) • F.ray (F.key c j)) =
        (∑ j, (F.excess dir c (p - r) j : ℤ) • F.ray (F.key c j)) + r := by
      calc
        _ = (∑ j, ((F.excess dir c (p - r) j : ℤ) • F.ray (F.key c j) +
              (if j = i then r else 0))) := by
            apply Finset.sum_congr rfl
            intro j _
            rw [e, Nat.cast_add, add_smul]
            split_ifs with he <;> simp [he, r]
        _ = _ := by simp [Finset.sum_add_distrib]
    simp only [trim, hs]
    abel
  have hs : (∑ j, F.excess dir c p j * L (F.key c j)) =
      (∑ j, F.excess dir c (p - r) j * L (F.key c j)) + L (F.key c i) := by
    calc
      _ = ∑ j, (F.excess dir c (p - r) j * L (F.key c j) +
          (if j = i then L (F.key c i) else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [e, add_mul]
        split_ifs with he <;> simp [he]
      _ = _ := by simp [Finset.sum_add_distrib]
  simp only [tileValue, htrim, hs, add_assoc, r]

set_option maxRecDepth 4096 in
private theorem tile_q_zero (dir : V3 ℤ) {c : C} (hc : F.inTile dir c 0)
    (small : ∀ i, dot (F.row c i) dir < 1000000) (i : Fin 3) : F.q dir c 0 i = 0 := by
  have hi := hc i
  have hsmall := small i
  simp only [perturb, smul_zero, zero_add] at hi
  simp only [q, perturb, smul_zero, zero_add]
  omega

set_option maxRecDepth 4096 in
private def globalValue (dir : V3 ℤ) (L : R → ℕ) (table : Fin 48 → V3 ℤ → ℕ)
    (locate : V3 ℤ → C) (v : Vertex) : ℕ :=
  F.tileValue dir L table (locate (cellVec v.2)) v.1 (cellVec v.2)

set_option maxRecDepth 4096 in
private def inWindow (dir : V3 ℤ) (bound : R → ℤ) (locate : V3 ℤ → C)
    (p : V3 ℤ) : Prop :=
  ∀ i, F.q dir (locate p) p i ≤ 2 + bound (F.key (locate p) i)

set_option maxRecDepth 4096 in
private theorem bar_bellman_of_window [Fintype C] [Nonempty C]
    (dir : V3 ℤ) (L : R → ℕ) (bound : R → ℤ) (table : Fin 48 → V3 ℤ → ℕ)
    (locate : V3 ℤ → C) (good : ∀ p, F.inTile dir (locate p) p)
    (short : ∀ c i, -1000000 < dot (F.row c i) dir ∧
      dot (F.row c i) dir < 1000000 ∧ dot (F.row c i) dir ≠ 0)
    (uniq : ∀ c d, (∀ i, F.key c i ∈ Set.range (F.key d)) → c = d)
    (positive : ∀ r, 0 < L r) (nonneg : ∀ r, 0 ≤ bound r)
    (slopes : ∀ v w : Vertex, bar.Adj v w → ∀ c r,
      -(4 * bound r) ≤ dot (F.rowOf c r) (cellVec (w.2 - v.2)))
    (hbase : ∀ v, F.inWindow dir bound locate (cellVec v.2) →
      BellmanAt bar origin (F.globalValue dir L table locate) v) :
    ∀ v, BellmanAt bar origin (F.globalValue dir L table locate) v := by
  let f := F.globalValue dir L table locate
  apply bellman_extend (f := f) hbase
  intro v hv
  let p := cellVec v.2
  let c := locate p
  obtain ⟨i, hi⟩ : ∃ i, 2 + bound (F.key c i) < F.q dir c p i := by
    simpa [inWindow, not_le, p, c] using hv
  let r := F.key c i
  let shift := F.ray r
  let u := moveBack shift v
  have hvq : 2 < F.q dir c p i := by
    have h := nonneg (F.key c i)
    omega
  have hshift (w : Vertex) (j : Fin 3)
      (hr : F.key (locate (cellVec w.2)) j = r)
      (hq : 2 < F.q dir (locate (cellVec w.2)) (cellVec w.2) j) :
      f w = f (moveBack shift w) + L r := by
    let t := cellVec w.2
    let d := locate t
    change 2 < F.q dir d t j at hq
    have hmv : cellVec (moveBack shift w).2 = t - shift := by
      simp [moveBack, cellVec_sub, cellVec_vecCell, t]
    have ht := F.tile_sub dir t d j (good t) (by omega : 1 ≤ F.q dir d t j)
    change F.key d j = r at hr
    rw [hr] at ht
    have hloc := F.tile_unique short uniq (good (t - shift)) ht
    have hh := F.tileValue_sub dir L table d w.1 t j hq
    rw [hr] at hh
    change F.tileValue dir L table d w.1 t =
      F.tileValue dir L table (locate (cellVec (moveBack shift w).2))
        w.1 (cellVec (moveBack shift w).2) + L r
    rw [hmv, hloc]
    exact hh
  have hu : u ≠ origin := by
    intro h
    have hp : p - shift = 0 := by
      have he := congrArg (fun w : Vertex => cellVec w.2) h
      have hz : cellVec (0, 0, 0) = 0 := cellVec_zero
      simpa [u, origin, p, moveBack, cellVec_sub, cellVec_vecCell, hz] using he
    have ht := F.tile_sub dir p c i (good p) (by omega : 1 ≤ F.q dir c p i)
    have hq' := F.q_sub dir p c i i
    change F.inTile dir c (p - shift) at ht
    change F.q dir c (p - shift) i = F.q dir c p i - (if i = i then 1 else 0) at hq'
    rw [hp] at ht hq'
    rw [F.tile_q_zero dir ht (fun j => (short c j).2.1) i, if_pos rfl] at hq'
    omega
  refine ⟨u, L r, moveBack shift, positive r, hu, hshift v i rfl hvq, ?_, ?_⟩
  · intro w hw
    have hpw : p + cellVec (w.2 - v.2) = cellVec w.2 := by
      rw [cellVec_sub]
      abel
    have hci : F.inTile dir (locate (cellVec w.2)) (p + cellVec (w.2 - v.2)) := by
      rw [hpw]
      exact good _
    obtain ⟨j, hj, hjq⟩ := F.q_drop (good p) hci i (fun d => slopes v w hw d r)
      (nonneg r) hi
    rw [hpw] at hjq
    exact ⟨(moveBack_adj shift v w).mpr hw, hshift w j hj hjq⟩
  · intro z hz
    let w := moveForward shift z
    have he : moveBack shift w = z := moveBack_forward shift z
    exact ⟨w, (moveBack_adj shift v w).mp (he.symm ▸ hz), he⟩

end Fan
set_option maxRecDepth 4096 in
private noncomputable def weightSeries {V : Type*} (f : V → ℕ) (A : Set V) : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((A ∩ {v | f v = n}).ncard : ℤ)

set_option maxRecDepth 4096 in
private theorem weightSeries_shift {V : Type*} (f : V → ℕ) (A : Set V) (k : ℕ)
    (m : V → V) (hm : Function.Injective m) (hf : ∀ v ∈ A, f (m v) = f v + k) :
    weightSeries f (m '' A) = PowerSeries.X ^ k * weightSeries f A := by
  ext n
  rw [PowerSeries.coeff_X_pow_mul']
  simp only [weightSeries, PowerSeries.coeff_mk]
  split_ifs with h
  · have he : (m '' A) ∩ {v | f v = n} = m '' (A ∩ {v | f v = n - k}) := by
      ext v
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hv⟩
        have ht := hf u hu
        change f (m u) = n at hv
        exact ⟨u, ⟨hu, by exact show f u = n - k by omega⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hv⟩, rfl⟩
        have ht := hf u hu
        change f u = n - k at hv
        exact ⟨⟨u, hu, rfl⟩, by exact show f (m u) = n by omega⟩
    rw [he, Set.ncard_image_of_injective _ hm]
  · have he : (m '' A) ∩ {v | f v = n} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro v ⟨⟨u, hu, rfl⟩, hv⟩
      have ht := hf u hu
      change f (m u) = n at hv
      omega
    simp [he]

set_option maxRecDepth 4096 in
private theorem weightSeries_sdiff {V : Type*} (f : V → ℕ)
    (A B : Set V) (hB : B ⊆ A)
    (finite : ∀ n, (A ∩ {v | f v = n}).Finite) :
    weightSeries f (A \ B) = weightSeries f A - weightSeries f B := by
  ext n
  simp only [weightSeries, map_sub, PowerSeries.coeff_mk]
  have he : (A \ B) ∩ {v | f v = n} =
      (A ∩ {v | f v = n}) \ (B ∩ {v | f v = n}) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    tauto
  rw [he]
  have h := Set.ncard_sdiff_add_ncard_of_subset
    (Set.inter_subset_inter_left {v | f v = n} hB) (finite n)
  exact eq_sub_of_add_eq (by exact_mod_cast h)

set_option maxRecDepth 4096 in
private theorem weightSeries_freeze {V : Type*} (f : V → ℕ) (A : Set V) (k : ℕ)
    (m : V → V) (hm : Function.Injective m) (hf : ∀ v ∈ A, f (m v) = f v + k)
    (hA : m '' A ⊆ A) (finite : ∀ n, (A ∩ {v | f v = n}).Finite) :
    (1 - PowerSeries.X ^ k) * weightSeries f A = weightSeries f (A \ (m '' A)) := by
  rw [weightSeries_sdiff f _ _ hA finite, weightSeries_shift f A k m hm hf, sub_mul, one_mul]

set_option maxRecDepth 4096 in
private def walkBall {V : Type*} (G : SimpleGraph V) (u : V) (n : ℕ) : Set V :=
  {v | ∃ p : G.Walk u v, p.length ≤ n}

set_option maxRecDepth 4096 in
private theorem walkBall_finite {V : Type*} (G : SimpleGraph V)
    (finite : ∀ v, (G.neighborSet v).Finite) (u : V) (n : ℕ) :
    (walkBall G u n).Finite := by
  induction n generalizing u with
  | zero =>
    apply (Set.finite_singleton u).subset
    rintro v ⟨p, hp⟩
    cases p with
    | nil => exact Set.mem_singleton _
    | cons he p => simp at hp
  | succ n ih =>
    have H : (({u} : Set V) ∪ ⋃ w ∈ G.neighborSet u, walkBall G w n).Finite :=
      (Set.finite_singleton u).union ((finite u).biUnion fun w _ => ih w)
    apply H.subset
    rintro v ⟨p, hp⟩
    cases p with
    | nil => exact Or.inl (Set.mem_singleton _)
    | @cons _ w _ he p =>
      refine Or.inr (Set.mem_iUnion₂.mpr ⟨w, he, p, ?_⟩)
      simp only [SimpleGraph.Walk.length_cons] at hp
      omega

set_option maxRecDepth 4096 in
private noncomputable def listSeries (l : List ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => l.getD n 0

set_option maxRecDepth 4096 in
private theorem finish_by_series (f : Vertex → ℕ)
    (H : ∀ v, bar.edist origin v = (f v : ℕ∞))
    (D : PowerSeries ℤ) (hD : D ≠ 0)
    (series : listSeries denominator * (weightSeries f Set.univ * D) =
      listSeries numerator * D) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1),
      denominator.getD j 0 * (coordination (n - j) : ℤ)) = numerator.getD n 0 := by
  have hs : listSeries denominator * weightSeries f Set.univ = listSeries numerator :=
    mul_right_cancel₀ hD (by simpa only [mul_assoc] using series)
  intro n
  have hn := congrArg (PowerSeries.coeff n) hs
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hn
  have he (k : ℕ) : {v | bar.edist origin v = (k : ℕ∞)} = {v | f v = k} := by
    ext v
    change bar.edist origin v = (k : ℕ∞) ↔ f v = k
    rw [H]
    exact ⟨fun h => by simpa using congrArg ENat.toNat h, fun h => by rw [h]⟩
  simpa only [listSeries, weightSeries, PowerSeries.coeff_mk, Set.univ_inter,
    coordination, he, Nat.succ_eq_add_one] using hn


namespace Fan

variable {C R : Type*} [DecidableEq R] (F : Fan C R)

set_option maxRecDepth 4096 in
private def offset (dir : V3 ℤ) (c : C) (i : Fin 3) : ℤ :=
  if dot (F.row c i) dir < 0 then 1 else 0

set_option maxRecDepth 4096 in
private theorem q_eq_div (dir : V3 ℤ) (c : C) (p : V3 ℤ) (i : Fin 3)
    (short : -1000000 < dot (F.row c i) dir ∧ dot (F.row c i) dir < 1000000) :
    F.q dir c p i = (dot (F.row c i) p - F.offset dir c i) / 4 := by
  unfold q perturb offset
  rw [add_comm ((1000000 : ℤ) • p), dot_smul_add]
  split_ifs <;> omega

set_option maxRecDepth 4096 in
private theorem q_nonneg {dir p : V3 ℤ} {c : C} (hc : F.inTile dir c p) (i : Fin 3) :
    0 ≤ F.q dir c p i := by
  have hi := hc i
  unfold q
  omega

set_option maxRecDepth 4096 in
private def scaledResidue (dir : V3 ℤ) (c : C) (s : Fin 3 → Fin 4) : V3 ℤ :=
  ∑ i, (F.offset dir c i + (s i).val) • F.ray (F.key c i)

set_option maxRecDepth 4096 in
private def residue (dir : V3 ℤ) (c : C) (s : Fin 3 → Fin 4) : V3 ℤ :=
  fun x => F.scaledResidue dir c s x / 4

set_option maxRecDepth 4096 in
private def translate (c : C) (e : Fin 3 → ℤ) (a : V3 ℤ) : V3 ℤ :=
  a + ∑ i, e i • F.ray (F.key c i)

set_option maxRecDepth 4096 in
private theorem decomp_int (c : C) (p : V3 ℤ) (x : Fin 3) :
    4 * p x = ∑ i, dot (F.row c i) p * F.ray (F.key c i) x := by
  calc
    _ = ∑ y : Fin 3, (if x = y then 4 else 0) * p y := by simp
    _ = ∑ y : Fin 3, (∑ i, F.ray (F.key c i) x * F.row c i y) * p y := by
      simp only [F.leftInv]
    _ = _ := by simp only [Fin.sum_univ_three, dot]; ring

set_option maxRecDepth 4096 in
private theorem exists_residue (dir : V3 ℤ) (c : C) (p : V3 ℤ)
    (short : ∀ i, -1000000 < dot (F.row c i) dir ∧ dot (F.row c i) dir < 1000000) :
    ∃ s : Fin 3 → Fin 4,
      (∀ x, F.scaledResidue dir c s x % 4 = 0) ∧
      F.translate c (F.q dir c p) (F.residue dir c s) = p := by
  let m (i : Fin 3) := (dot (F.row c i) p - F.offset dir c i) % 4
  let s (i : Fin 3) : Fin 4 := ⟨(m i).toNat, by
    have hn : 0 ≤ m i := Int.emod_nonneg _ (by decide)
    have hh : m i < 4 := Int.emod_lt_of_pos _ (by decide)
    omega⟩
  have hs (i : Fin 3) : (s i).val + F.offset dir c i =
      dot (F.row c i) p - 4 * F.q dir c p i := by
    rw [F.q_eq_div dir c p i (short i)]
    have hm : 0 ≤ m i := Int.emod_nonneg _ (by decide)
    change ((m i).toNat : ℤ) + _ = _
    rw [Int.toNat_of_nonneg hm]
    dsimp only [m]
    omega
  have he (x : Fin 3) : F.scaledResidue dir c s x =
      4 * (p x - (∑ i, F.q dir c p i • F.ray (F.key c i)) x) := by
    simp only [scaledResidue, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_comm (F.offset dir c _),
      hs, sub_mul, Finset.sum_sub_distrib, ← F.decomp_int c p x, mul_assoc, ← Finset.mul_sum]
    ring
  refine ⟨s, fun x => by rw [he]; omega, ?_⟩
  funext x
  simp only [translate, residue, he, Pi.add_apply]
  omega

end Fan


set_option maxRecDepth 4096 in
private def v3 {A : Type*} (x y z : A) : V3 A := ![x, y, z]

set_option maxRecDepth 4096 in
private structure RayRow where
  cell : V3 ℤ
  length : ℕ
  weight : ℤ
  bound : ℤ

set_option maxRecDepth 4096 in
private def rayRow (k : Fin 66) : RayRow :=
  if k.val < 33 then
    if k.val < 16 then
      if k.val < 8 then
        if k.val < 4 then
          if k.val < 2 then
            if k.val < 1 then
              ⟨v3 (-4) 1 1, 26, 2600083, 1⟩
            else
              ⟨v3 (-4) 1 3, 26, 2600061, 1⟩
          else
            if k.val < 3 then
              ⟨v3 (-4) 3 1, 26, 2600089, 1⟩
            else
              ⟨v3 (-4) 3 3, 26, 2600035, 1⟩
        else
          if k.val < 6 then
            if k.val < 5 then
              ⟨v3 (-2) (-1) (-1), 26, 2600036, 1⟩
            else
              ⟨v3 (-2) (-1) 3, 26, 2600025, 1⟩
          else
            if k.val < 7 then
              ⟨v3 (-2) 0 1, 14, 1400009, 1⟩
            else
              ⟨v3 (-2) 1 0, 14, 1400008, 1⟩
      else
        if k.val < 12 then
          if k.val < 10 then
            if k.val < 9 then
              ⟨v3 (-2) 1 1, 12, 1200032, 2⟩
            else
              ⟨v3 (-2) 1 2, 14, 1400069, 2⟩
          else
            if k.val < 11 then
              ⟨v3 (-2) 2 1, 14, 1400042, 2⟩
            else
              ⟨v3 (-2) 3 (-1), 26, 2600032, 1⟩
        else
          if k.val < 14 then
            if k.val < 13 then
              ⟨v3 (-2) 3 3, 26, 2600047, 1⟩
            else
              ⟨v3 (-1) (-1) 0, 14, 1400051, 2⟩
          else
            if k.val < 15 then
              ⟨v3 (-1) (-1) 1, 14, 1400023, 2⟩
            else
              ⟨v3 (-1) 0 (-1), 14, 1400031, 2⟩
    else
      if k.val < 24 then
        if k.val < 20 then
          if k.val < 18 then
            if k.val < 17 then
              ⟨v3 (-1) 0 0, 8, 800030, 3⟩
            else
              ⟨v3 (-1) 0 1, 8, 800062, 3⟩
          else
            if k.val < 19 then
              ⟨v3 (-1) 0 2, 14, 1400009, 2⟩
            else
              ⟨v3 (-1) 1 (-1), 14, 1400093, 2⟩
        else
          if k.val < 22 then
            if k.val < 21 then
              ⟨v3 (-1) 1 0, 8, 800081, 3⟩
            else
              ⟨v3 (-1) 1 1, 8, 800073, 3⟩
          else
            if k.val < 23 then
              ⟨v3 (-1) 1 2, 14, 1400083, 2⟩
            else
              ⟨v3 (-1) 2 0, 14, 1400010, 2⟩
      else
        if k.val < 28 then
          if k.val < 26 then
            if k.val < 25 then
              ⟨v3 (-1) 2 1, 14, 1400078, 2⟩
            else
              ⟨v3 0 (-3) (-1), 26, 2600054, 1⟩
          else
            if k.val < 27 then
              ⟨v3 0 (-3) 1, 26, 2600099, 1⟩
            else
              ⟨v3 0 (-1) (-3), 26, 2600053, 1⟩
        else
          if k.val < 30 then
            if k.val < 29 then
              ⟨v3 0 (-1) (-1), 12, 1200094, 2⟩
            else
              ⟨v3 0 (-1) 0, 8, 800006, 3⟩
          else
            if k.val < 31 then
              ⟨v3 0 (-1) 1, 12, 1200084, 2⟩
            else
              if k.val < 32 then
                ⟨v3 0 (-1) 3, 26, 2600056, 1⟩
              else
                ⟨v3 0 0 (-1), 8, 800044, 3⟩
  else
    if k.val < 49 then
      if k.val < 41 then
        if k.val < 37 then
          if k.val < 35 then
            if k.val < 34 then
              ⟨v3 0 0 1, 8, 800001, 3⟩
            else
              ⟨v3 0 1 (-3), 26, 2600082, 1⟩
          else
            if k.val < 36 then
              ⟨v3 0 1 (-1), 12, 1200061, 2⟩
            else
              ⟨v3 0 1 0, 8, 800032, 3⟩
        else
          if k.val < 39 then
            if k.val < 38 then
              ⟨v3 0 1 1, 12, 1200017, 2⟩
            else
              ⟨v3 0 1 3, 26, 2600078, 1⟩
          else
            if k.val < 40 then
              ⟨v3 0 3 (-1), 26, 2600043, 1⟩
            else
              ⟨v3 0 3 1, 26, 2600078, 1⟩
      else
        if k.val < 45 then
          if k.val < 43 then
            if k.val < 42 then
              ⟨v3 1 (-2) (-1), 14, 1400083, 2⟩
            else
              ⟨v3 1 (-2) 0, 14, 1400029, 2⟩
          else
            if k.val < 44 then
              ⟨v3 1 (-1) (-2), 14, 1400090, 2⟩
            else
              ⟨v3 1 (-1) (-1), 8, 800067, 3⟩
        else
          if k.val < 47 then
            if k.val < 46 then
              ⟨v3 1 (-1) 0, 8, 800018, 3⟩
            else
              ⟨v3 1 (-1) 1, 14, 1400012, 2⟩
          else
            if k.val < 48 then
              ⟨v3 1 0 (-2), 14, 1400050, 2⟩
            else
              ⟨v3 1 0 (-1), 8, 800096, 3⟩
    else
      if k.val < 57 then
        if k.val < 53 then
          if k.val < 51 then
            if k.val < 50 then
              ⟨v3 1 0 0, 8, 800038, 3⟩
            else
              ⟨v3 1 0 1, 14, 1400095, 2⟩
          else
            if k.val < 52 then
              ⟨v3 1 1 (-1), 14, 1400004, 2⟩
            else
              ⟨v3 1 1 0, 14, 1400099, 2⟩
        else
          if k.val < 55 then
            if k.val < 54 then
              ⟨v3 2 (-3) (-3), 26, 2600087, 1⟩
            else
              ⟨v3 2 (-3) 1, 26, 2600067, 1⟩
          else
            if k.val < 56 then
              ⟨v3 2 (-2) (-1), 14, 1400010, 2⟩
            else
              ⟨v3 2 (-1) (-2), 14, 1400021, 2⟩
      else
        if k.val < 61 then
          if k.val < 59 then
            if k.val < 58 then
              ⟨v3 2 (-1) (-1), 12, 1200058, 2⟩
            else
              ⟨v3 2 (-1) 0, 14, 1400090, 2⟩
          else
            if k.val < 60 then
              ⟨v3 2 0 (-1), 14, 1400019, 2⟩
            else
              ⟨v3 2 1 (-3), 26, 2600033, 1⟩
        else
          if k.val < 63 then
            if k.val < 62 then
              ⟨v3 2 1 1, 26, 2600069, 1⟩
            else
              ⟨v3 4 (-3) (-3), 26, 2600006, 1⟩
          else
            if k.val < 64 then
              ⟨v3 4 (-3) (-1), 26, 2600022, 1⟩
            else
              if k.val < 65 then
                ⟨v3 4 (-1) (-3), 26, 2600083, 1⟩
              else
                ⟨v3 4 (-1) (-1), 26, 2600001, 1⟩

set_option maxRecDepth 4096 in
private structure ConeRow where
  key : V3 (Fin 66)
  row : V3 (V3 ℤ)
  normal : V3 ℤ
  across : V3 (Fin 128)

set_option maxRecDepth 4096 in
private def coneRow (i : Fin 128) : ConeRow :=
  if i.val < 64 then
    if i.val < 32 then
      if i.val < 16 then
        if i.val < 8 then
          if i.val < 4 then
            if i.val < 2 then
              if i.val < 1 then
                ⟨ ![0, 6, 8], ![v3 (-2) 0 (-4), v3 0 (-4) 4, v3 2 4 4], v3 (-2800102) (-799908) (-168),  ![6, 2, 1]⟩
              else
                ⟨ ![0, 6, 16], ![v3 0 4 0, v3 0 (-4) 4, v3 (-4) (-8) (-8)], v3 (-3200120) (-1599944) (-800204),  ![29, 3, 0]⟩
            else
              if i.val < 3 then
                ⟨ ![0, 7, 8], ![v3 (-2) (-4) 0, v3 0 4 (-4), v3 2 4 4], v3 (-2800102) (-172) (-799904),  ![11, 0, 3]⟩
              else
                ⟨ ![0, 7, 16], ![v3 0 0 4, v3 0 4 (-4), v3 (-4) (-8) (-8)], v3 (-3200120) (-800208) (-1599940),  ![31, 1, 2]⟩
          else
            if i.val < 6 then
              if i.val < 5 then
                ⟨ ![1, 3, 8], ![v3 0 (-2) 2, v3 2 2 2, v3 (-6) 0 (-8)], v3 (-2000122) (-52) 799936,  ![9, 6, 5]⟩
              else
                ⟨ ![1, 3, 9], ![v3 (-3) (-2) (-2), v3 (-1) 2 (-2), v3 6 0 8], v3 (-1999804) (-52) 800360,  ![14, 8, 4]⟩
            else
              if i.val < 7 then
                ⟨ ![1, 6, 8], ![v3 2 0 4, v3 (-4) (-4) (-4), v3 (-2) 4 (-4)], v3 (-2799978) (-799908) 80,  ![0, 4, 7]⟩
              else
                ⟨ ![1, 6, 17], ![v3 0 4 0, v3 (-4) (-4) (-4), v3 4 (-8) 8], v3 (-2399788) (-1600288) 800460,  ![30, 8, 6]⟩
        else
          if i.val < 12 then
            if i.val < 10 then
              if i.val < 9 then
                ⟨ ![1, 9, 17], ![v3 (-4) 0 (-4), v3 4 4 4, v3 4 (-8) 8], v3 (-1599720) (-800220) 1600528,  ![34, 7, 5]⟩
              else
                ⟨ ![2, 3, 8], ![v3 0 2 (-2), v3 2 2 2, v3 (-6) (-8) 0], v3 (-2000122) 799992 (-108),  ![4, 11, 10]⟩
            else
              if i.val < 11 then
                ⟨ ![2, 3, 10], ![v3 (-3) (-2) (-2), v3 (-1) (-2) 2, v3 6 8 0], v3 (-2000050) 800088 (-108),  ![15, 13, 9]⟩
              else
                ⟨ ![2, 7, 8], ![v3 2 4 0, v3 (-4) (-4) (-4), v3 (-2) (-4) 4], v3 (-2799918) 196 (-799904),  ![2, 9, 12]⟩
          else
            if i.val < 14 then
              if i.val < 13 then
                ⟨ ![2, 7, 20], ![v3 0 0 4, v3 (-4) (-4) (-4), v3 4 8 (-8)], v3 (-2399708) 800616 (-1600324),  ![33, 13, 11]⟩
              else
                ⟨ ![2, 10, 20], ![v3 (-4) (-4) 0, v3 4 4 4, v3 4 8 (-8)], v3 (-1599864) 1600460 (-800480),  ![37, 12, 10]⟩
            else
              if i.val < 15 then
                ⟨ ![3, 9, 21], ![v3 (-4) 0 (-4), v3 0 (-4) 4, v3 12 8 8], v3 (-799264) 800308 1600720,  ![36, 15, 5]⟩
              else
                ⟨ ![3, 10, 21], ![v3 (-4) (-4) 0, v3 0 4 (-4), v3 12 8 8], v3 (-799264) 1600612 800416,  ![38, 14, 10]⟩
      else
        if i.val < 24 then
          if i.val < 20 then
            if i.val < 18 then
              if i.val < 17 then
                ⟨ ![4, 13, 16], ![v3 0 0 (-4), v3 0 (-4) 4, v3 (-4) 4 4], v3 (-3200120) (-2400084) (-1599820),  ![29, 18, 17]⟩
              else
                ⟨ ![4, 13, 25], ![v3 (-1) 1 (-3), v3 (-2) (-2) 6, v3 1 (-1) (-1)], v3 (-2800084) (-2800120) (-1999856),  ![53, 20, 16]⟩
            else
              if i.val < 19 then
                ⟨ ![4, 15, 16], ![v3 0 (-4) 0, v3 0 4 (-4), v3 (-4) 4 4], v3 (-3200120) (-1599900) (-2400004),  ![31, 16, 19]⟩
              else
                ⟨ ![4, 15, 27], ![v3 (-1) (-3) 1, v3 (-2) 6 (-2), v3 1 (-1) (-1)], v3 (-2800045) (-1999975) (-2800079),  ![56, 21, 18]⟩
          else
            if i.val < 22 then
              if i.val < 21 then
                ⟨ ![4, 25, 28], ![v3 (-2) 0 0, v3 0 (-2) 2, v3 2 2 (-6)], v3 (-2799884) (-2799920) (-2000456),  ![64, 21, 17]⟩
              else
                ⟨ ![4, 27, 28], ![v3 (-2) 0 0, v3 0 2 (-2), v3 2 (-6) 2], v3 (-2799884) (-2000458) (-2799918),  ![70, 20, 19]⟩
            else
              if i.val < 23 then
                ⟨ ![5, 14, 17], ![v3 4 0 4, v3 (-4) (-4) (-4), v3 (-8) 4 (-4)], v3 (-1600488) (-2399844) 1599760,  ![30, 24, 23]⟩
              else
                ⟨ ![5, 14, 26], ![v3 2 1 3, v3 (-8) (-2) (-6), v3 2 (-1) 1], v3 (-799936) (-2800120) 2000036,  ![54, 26, 22]⟩
        else
          if i.val < 28 then
            if i.val < 26 then
              if i.val < 25 then
                ⟨ ![5, 17, 18], ![v3 0 (-4) 0, v3 (-8) 4 (-4), v3 4 4 4], v3 (-800460) (-1599816) 2399788,  ![34, 25, 22]⟩
              else
                ⟨ ![5, 18, 31], ![v3 (-2) (-3) (-1), v3 0 6 2, v3 2 (-1) 1], v3 62 (-2000077) 2800049,  ![58, 27, 24]⟩
            else
              if i.val < 27 then
                ⟨ ![5, 26, 30], ![v3 (-2) 0 0, v3 (-2) (-2) (-2), v3 8 2 6], v3 (-799576) (-2800030) 2000306,  ![68, 27, 23]⟩
              else
                ⟨ ![5, 30, 31], ![v3 (-2) 0 0, v3 0 (-6) (-2), v3 2 2 2], v3 62 (-2000392) 2799944,  ![74, 25, 26]⟩
          else
            if i.val < 30 then
              if i.val < 29 then
                ⟨ ![6, 13, 14], ![v3 (-2) 2 0, v3 (-2) (-2) (-4), v3 2 (-2) 4], v3 (-2800074) (-2800130) (-112),  ![52, 30, 29]⟩
              else
                ⟨ ![6, 13, 16], ![v3 0 0 4, v3 0 (-4) 0, v3 (-4) 4 (-8)], v3 (-3200120) (-2400084) (-800204),  ![16, 1, 28]⟩
            else
              if i.val < 31 then
                ⟨ ![6, 14, 17], ![v3 (-4) 0 (-4), v3 0 (-4) 0, v3 4 4 8], v3 (-2399788) (-2399844) 800460,  ![22, 7, 28]⟩
              else
                ⟨ ![7, 15, 16], ![v3 0 4 0, v3 0 0 (-4), v3 (-4) (-8) 4], v3 (-3200120) (-800208) (-2400004),  ![18, 3, 32]⟩
    else
      if i.val < 48 then
        if i.val < 40 then
          if i.val < 36 then
            if i.val < 34 then
              if i.val < 33 then
                ⟨ ![7, 15, 19], ![v3 (-2) 0 2, v3 (-2) (-4) (-2), v3 2 4 (-2)], v3 (-2799892) 248 (-2800232),  ![55, 33, 31]⟩
              else
                ⟨ ![7, 19, 20], ![v3 (-4) (-4) 0, v3 0 0 (-4), v3 4 8 4], v3 (-2399708) 800616 (-2400048),  ![40, 12, 32]⟩
            else
              if i.val < 35 then
                ⟨ ![9, 17, 18], ![v3 0 4 0, v3 (-8) (-8) (-4), v3 4 0 4], v3 (-800460) (-800220) 2399788,  ![24, 35, 8]⟩
              else
                ⟨ ![9, 18, 22], ![v3 (-4) 0 (-2), v3 0 (-4) 2, v3 4 4 2], v3 56 296 2800046,  ![57, 36, 34]⟩
          else
            if i.val < 38 then
              if i.val < 37 then
                ⟨ ![9, 21, 22], ![v3 (-4) (-4) 0, v3 0 8 (-4), v3 4 0 4], v3 56 800308 2400040,  ![46, 35, 14]⟩
              else
                ⟨ ![10, 20, 23], ![v3 0 0 4, v3 (-8) (-4) (-8), v3 4 4 0], v3 (-800608) 2399716 (-800480),  ![42, 39, 13]⟩
            else
              if i.val < 39 then
                ⟨ ![10, 21, 24], ![v3 (-4) 0 (-4), v3 0 (-4) 8, v3 4 4 0], v3 144 2400020 800416,  ![47, 39, 15]⟩
              else
                ⟨ ![10, 23, 24], ![v3 (-4) (-2) 0, v3 0 2 (-4), v3 4 2 4], v3 144 2800092 272,  ![61, 38, 37]⟩
        else
          if i.val < 44 then
            if i.val < 42 then
              if i.val < 41 then
                ⟨ ![11, 19, 20], ![v3 4 4 0, v3 (-4) (-4) (-4), v3 (-8) (-4) 4], v3 (-1600892) 1599432 (-2400048),  ![33, 42, 41]⟩
              else
                ⟨ ![11, 19, 34], ![v3 2 3 1, v3 (-8) (-6) (-2), v3 2 1 (-1)], v3 (-800516) 1999620 (-2800236),  ![59, 44, 40]⟩
            else
              if i.val < 43 then
                ⟨ ![11, 20, 23], ![v3 0 0 (-4), v3 (-8) (-4) 4, v3 4 4 4], v3 (-800608) 2399716 (-1599764),  ![37, 43, 40]⟩
              else
                ⟨ ![11, 23, 39], ![v3 (-2) (-1) (-3), v3 0 2 6, v3 2 1 (-1)], v3 22 2800031 (-2000079),  ![62, 45, 42]⟩
          else
            if i.val < 46 then
              if i.val < 45 then
                ⟨ ![11, 34, 35], ![v3 (-2) 0 0, v3 (-2) (-2) (-2), v3 8 6 2], v3 (-799740) 2000202 (-2800042),  ![81, 45, 41]⟩
              else
                ⟨ ![11, 35, 39], ![v3 (-2) 0 0, v3 0 (-2) (-6), v3 2 2 2], v3 22 2799964 (-2000280),  ![83, 43, 44]⟩
            else
              if i.val < 47 then
                ⟨ ![12, 21, 22], ![v3 4 4 0, v3 (-12) (-4) (-4), v3 0 (-4) 4], v3 799312 1599564 2400040,  ![36, 48, 47]⟩
              else
                ⟨ ![12, 21, 24], ![v3 4 0 4, v3 (-12) (-4) (-4), v3 0 4 (-4)], v3 799312 2400020 1599584,  ![38, 49, 46]⟩
      else
        if i.val < 56 then
          if i.val < 52 then
            if i.val < 50 then
              if i.val < 49 then
                ⟨ ![12, 22, 38], ![v3 1 3 (-1), v3 (-6) (-6) 2, v3 3 1 1], v3 1999783 1999721 2800197,  ![60, 50, 46]⟩
              else
                ⟨ ![12, 24, 40], ![v3 1 (-1) 3, v3 (-6) 2 (-6), v3 3 1 1], v3 1999813 2800187 1999751,  ![63, 51, 47]⟩
            else
              if i.val < 51 then
                ⟨ ![12, 37, 38], ![v3 (-2) 0 0, v3 6 6 (-2), v3 0 (-2) 2], v3 2000008 1999946 2800122,  ![87, 48, 51]⟩
              else
                ⟨ ![12, 37, 40], ![v3 (-2) 0 0, v3 6 (-2) 6, v3 0 2 (-2)], v3 2000008 2800122 1999946,  ![88, 49, 50]⟩
          else
            if i.val < 54 then
              if i.val < 53 then
                ⟨ ![13, 14, 29], ![v3 (-4) 0 (-4), v3 0 0 4, v3 4 (-4) 0], v3 (-2400180) (-3200024) (-112),  ![54, 53, 28]⟩
              else
                ⟨ ![13, 25, 29], ![v3 (-4) 0 0, v3 0 0 (-4), v3 4 (-4) 12], v3 (-2400180) (-3200024) (-800144),  ![65, 52, 17]⟩
            else
              if i.val < 55 then
                ⟨ ![14, 26, 29], ![v3 (-4) 0 0, v3 4 0 4, v3 (-8) (-4) (-12)], v3 (-1599744) (-3200024) 800324,  ![67, 52, 23]⟩
              else
                ⟨ ![15, 19, 32], ![v3 (-4) (-4) 0, v3 0 4 0, v3 4 0 (-4)], v3 (-2399948) 248 (-3200176),  ![59, 56, 32]⟩
        else
          if i.val < 60 then
            if i.val < 58 then
              if i.val < 57 then
                ⟨ ![15, 27, 32], ![v3 (-4) 0 0, v3 0 (-4) 0, v3 4 12 (-4)], v3 (-2399948) (-799684) (-3200176),  ![71, 55, 19]⟩
              else
                ⟨ ![18, 22, 33], ![v3 (-4) (-4) 0, v3 0 4 0, v3 8 0 4], v3 799972 296 3200004,  ![60, 58, 35]⟩
            else
              if i.val < 59 then
                ⟨ ![18, 31, 33], ![v3 (-4) 0 0, v3 0 (-4) 0, v3 8 12 4], v3 799972 (-800212) 3200004,  ![75, 57, 25]⟩
              else
                ⟨ ![19, 32, 34], ![v3 (-4) 0 0, v3 (-8) (-12) (-4), v3 4 4 0], v3 (-1600396) 799800 (-3200176),  ![77, 41, 55]⟩
          else
            if i.val < 62 then
              if i.val < 61 then
                ⟨ ![22, 33, 38], ![v3 (-4) 0 0, v3 (-4) (-12) 4, v3 4 4 0], v3 1599976 800300 3200004,  ![79, 48, 57]⟩
              else
                ⟨ ![23, 24, 36], ![v3 (-4) 0 (-4), v3 0 0 4, v3 8 4 0], v3 800216 3200128 272,  ![63, 62, 39]⟩
            else
              if i.val < 63 then
                ⟨ ![23, 36, 39], ![v3 (-4) 0 0, v3 8 4 12, v3 0 0 (-4)], v3 800216 3200128 (-799788),  ![84, 43, 61]⟩
              else
                ⟨ ![24, 36, 40], ![v3 (-4) 0 0, v3 (-4) 4 (-12), v3 4 0 4], v3 1599872 3200128 799928,  ![85, 49, 61]⟩
  else
    if i.val < 96 then
      if i.val < 80 then
        if i.val < 72 then
          if i.val < 68 then
            if i.val < 66 then
              if i.val < 65 then
                ⟨ ![25, 28, 53], ![v3 0 (-2) 2, v3 (-6) 2 (-6), v3 2 0 0], v3 (-2000390) (-2799920) (-2000456),  ![70, 66, 20]⟩
              else
                ⟨ ![25, 29, 41], ![v3 (-4) 0 (-4), v3 4 (-4) 12, v3 4 0 0], v3 (-1599860) (-3200024) (-800144),  ![73, 66, 53]⟩
            else
              if i.val < 67 then
                ⟨ ![25, 41, 53], ![v3 (-3) (-1) (-1), v3 6 (-2) 6, v3 (-1) 1 (-3)], v3 (-1999751) (-2800133) (-1999817),  ![93, 64, 65]⟩
              else
                ⟨ ![26, 29, 42], ![v3 0 0 4, v3 (-8) (-4) (-12), v3 4 0 0], v3 (-799932) (-3200024) 800324,  ![73, 69, 54]⟩
          else
            if i.val < 70 then
              if i.val < 69 then
                ⟨ ![26, 30, 54], ![v3 (-2) (-2) (-2), v3 0 2 6, v3 2 0 0], v3 (-64) (-2800030) 2000306,  ![74, 69, 26]⟩
              else
                ⟨ ![26, 42, 54], ![v3 (-2) (-1) 1, v3 0 (-2) (-6), v3 2 1 3], v3 (-64) (-2800090) 2000126,  ![95, 68, 67]⟩
            else
              if i.val < 71 then
                ⟨ ![27, 28, 53], ![v3 0 2 (-2), v3 (-6) (-6) 2, v3 2 0 0], v3 (-2000390) (-2000458) (-2799918),  ![64, 72, 21]⟩
              else
                ⟨ ![27, 32, 43], ![v3 (-4) (-4) 0, v3 4 12 (-4), v3 4 0 0], v3 (-1599676) (-799684) (-3200176),  ![78, 72, 56]⟩
        else
          if i.val < 76 then
            if i.val < 74 then
              if i.val < 73 then
                ⟨ ![27, 43, 53], ![v3 (-3) (-1) (-1), v3 6 6 (-2), v3 (-1) (-3) 1], v3 (-1999706) (-1999774) (-2800146),  ![97, 70, 71]⟩
              else
                ⟨ ![29, 41, 42], ![v3 (-8) (-4) 0, v3 0 0 (-4), v3 4 0 4], v3 (-799932) (-3200024) (-216),  ![92, 67, 65]⟩
            else
              if i.val < 75 then
                ⟨ ![30, 31, 54], ![v3 (-8) (-6) (-2), v3 2 2 2, v3 2 0 0], v3 799574 (-2000392) 2799944,  ![76, 68, 27]⟩
              else
                ⟨ ![31, 33, 46], ![v3 (-4) (-4) 0, v3 8 12 4, v3 4 0 0], v3 1599832 (-800212) 3200004,  ![80, 76, 58]⟩
          else
            if i.val < 78 then
              if i.val < 77 then
                ⟨ ![31, 46, 54], ![v3 (-2) (-1) 1, v3 8 6 2, v3 (-2) (-3) (-1)], v3 799850 (-2000185) 2800013,  ![102, 74, 75]⟩
              else
                ⟨ ![32, 34, 47], ![v3 (-8) (-12) (-4), v3 0 4 0, v3 4 0 0], v3 (-800152) 799800 (-3200176),  ![82, 78, 59]⟩
            else
              if i.val < 79 then
                ⟨ ![32, 43, 47], ![v3 (-8) 0 (-4), v3 0 (-4) 0, v3 4 4 0], v3 (-800152) (-160) (-3200176),  ![99, 77, 71]⟩
              else
                ⟨ ![33, 38, 50], ![v3 (-4) (-12) 4, v3 0 4 0, v3 4 0 0], v3 2400376 800300 3200004,  ![89, 80, 60]⟩
      else
        if i.val < 88 then
          if i.val < 84 then
            if i.val < 82 then
              if i.val < 81 then
                ⟨ ![33, 46, 50], ![v3 (-4) 0 4, v3 0 (-4) 0, v3 4 4 0], v3 2400376 332 3200004,  ![106, 79, 75]⟩
              else
                ⟨ ![34, 35, 60], ![v3 (-2) (-2) (-2), v3 0 6 2, v3 2 0 0], v3 (-98) 2000202 (-2800042),  ![83, 82, 44]⟩
            else
              if i.val < 83 then
                ⟨ ![34, 47, 60], ![v3 (-2) 1 (-1), v3 0 (-6) (-2), v3 2 3 1], v3 (-98) 1999881 (-2800149),  ![108, 81, 77]⟩
              else
                ⟨ ![35, 39, 60], ![v3 (-8) (-2) (-6), v3 2 2 2, v3 2 0 0], v3 799664 2799964 (-2000280),  ![90, 81, 45]⟩
          else
            if i.val < 86 then
              if i.val < 85 then
                ⟨ ![36, 39, 51], ![v3 8 4 12, v3 (-4) 0 (-4), v3 4 0 0], v3 1600100 3200128 (-799788),  ![90, 86, 62]⟩
              else
                ⟨ ![36, 40, 52], ![v3 (-4) 4 (-12), v3 0 0 4, v3 4 0 0], v3 2400268 3200128 799928,  ![91, 86, 63]⟩
            else
              if i.val < 87 then
                ⟨ ![36, 51, 52], ![v3 (-4) 4 0, v3 0 0 (-4), v3 4 0 4], v3 2400268 3200128 380,  ![119, 85, 84]⟩
              else
                ⟨ ![37, 38, 61], ![v3 (-2) 6 (-2), v3 0 (-2) 2, v3 2 0 0], v3 2800104 1999946 2800122,  ![89, 88, 50]⟩
        else
          if i.val < 92 then
            if i.val < 90 then
              if i.val < 89 then
                ⟨ ![37, 40, 61], ![v3 (-2) (-2) 6, v3 0 2 (-2), v3 2 0 0], v3 2800104 2800122 1999946,  ![91, 87, 51]⟩
              else
                ⟨ ![38, 50, 61], ![v3 (-1) 1 1, v3 2 (-6) 2, v3 1 3 (-1)], v3 2800181 1999715 2800199,  ![114, 87, 79]⟩
            else
              if i.val < 91 then
                ⟨ ![39, 51, 60], ![v3 (-2) 1 (-1), v3 8 2 6, v3 (-2) (-1) (-3)], v3 799880 2800018 (-2000118),  ![110, 83, 84]⟩
              else
                ⟨ ![40, 52, 61], ![v3 (-1) 1 1, v3 2 2 (-6), v3 1 (-1) 3], v3 2800189 2800207 1999691,  ![116, 88, 85]⟩
          else
            if i.val < 94 then
              if i.val < 93 then
                ⟨ ![41, 42, 55], ![v3 (-4) (-2) (-4), v3 0 (-2) 4, v3 4 2 0], v3 (-292) (-2800204) (-216),  ![96, 94, 73]⟩
              else
                ⟨ ![41, 44, 53], ![v3 0 (-4) 4, v3 12 4 4, v3 (-4) 0 (-4)], v3 (-799544) (-2400064) (-1599748),  ![97, 66, 94]⟩
            else
              if i.val < 95 then
                ⟨ ![41, 44, 55], ![v3 (-4) (-4) 0, v3 0 4 (-8), v3 4 0 4], v3 (-292) (-2400064) (-800496),  ![100, 92, 93]⟩
              else
                ⟨ ![42, 45, 54], ![v3 (-4) (-4) (-4), v3 8 4 (-4), v3 0 0 4], v3 800028 (-2400044) 1600080,  ![102, 69, 96]⟩
    else
      if i.val < 112 then
        if i.val < 104 then
          if i.val < 100 then
            if i.val < 98 then
              if i.val < 97 then
                ⟨ ![42, 45, 55], ![v3 (-4) (-4) 0, v3 8 4 8, v3 0 0 (-4)], v3 800028 (-2400044) 800104,  ![104, 92, 95]⟩
              else
                ⟨ ![43, 44, 53], ![v3 0 4 (-4), v3 12 4 4, v3 (-4) (-4) 0], v3 (-799544) (-1599720) (-2400092),  ![93, 72, 98]⟩
            else
              if i.val < 99 then
                ⟨ ![43, 44, 56], ![v3 (-4) 0 (-4), v3 0 (-8) 4, v3 4 4 0], v3 (-276) (-800452) (-2400092),  ![101, 99, 97]⟩
              else
                ⟨ ![43, 47, 56], ![v3 (-4) (-4) (-2), v3 0 4 (-2), v3 4 0 2], v3 (-276) (-160) (-2800238),  ![107, 98, 78]⟩
          else
            if i.val < 102 then
              if i.val < 101 then
                ⟨ ![44, 55, 62], ![v3 (-12) (-8) (-8), v3 0 (-4) 4, v3 4 4 0], v3 799220 (-1600552) (-800496),  ![120, 101, 94]⟩
              else
                ⟨ ![44, 56, 62], ![v3 (-12) (-8) (-8), v3 0 4 (-4), v3 4 0 4], v3 799220 (-800452) (-1600596),  ![121, 100, 98]⟩
            else
              if i.val < 103 then
                ⟨ ![45, 46, 54], ![v3 8 4 (-4), v3 4 4 4, v3 (-4) (-4) 0], v3 1599924 (-1600148) 2399976,  ![76, 95, 103]⟩
              else
                ⟨ ![45, 46, 58], ![v3 (-4) (-8) (-4), v3 0 0 4, v3 4 4 0], v3 2400288 (-799784) 2399976,  ![106, 105, 102]⟩
        else
          if i.val < 108 then
            if i.val < 106 then
              if i.val < 105 then
                ⟨ ![45, 55, 63], ![v3 (-4) (-8) 8, v3 (-4) (-4) (-4), v3 4 4 0], v3 1599976 (-1600096) 800104,  ![120, 105, 96]⟩
              else
                ⟨ ![45, 58, 63], ![v3 (-4) (-8) 8, v3 4 4 4, v3 0 0 (-4)], v3 2400288 (-799784) 1600416,  ![126, 104, 103]⟩
            else
              if i.val < 107 then
                ⟨ ![46, 50, 58], ![v3 (-2) (-4) 2, v3 2 4 2, v3 2 0 (-2)], v3 2800346 332 2800034,  ![113, 103, 80]⟩
              else
                ⟨ ![47, 48, 56], ![v3 (-4) 0 (-4), v3 8 8 4, v3 0 (-4) 0], v3 800568 800684 (-2399816),  ![111, 99, 108]⟩
          else
            if i.val < 110 then
              if i.val < 109 then
                ⟨ ![47, 48, 60], ![v3 (-4) (-4) (-4), v3 8 (-4) 4, v3 0 4 0], v3 800568 1599548 (-2399816),  ![110, 82, 107]⟩
              else
                ⟨ ![48, 51, 59], ![v3 (-4) (-4) (-8), v3 0 4 0, v3 4 0 4], v3 2399692 2399632 (-800692),  ![119, 112, 110]⟩
            else
              if i.val < 111 then
                ⟨ ![48, 51, 60], ![v3 8 (-4) 4, v3 4 4 4, v3 (-4) 0 (-4)], v3 1600652 2399632 (-1599732),  ![90, 108, 109]⟩
              else
                ⟨ ![48, 56, 64], ![v3 (-4) 8 (-8), v3 (-4) (-4) (-4), v3 4 0 4], v3 1599864 800684 (-1600520),  ![121, 112, 107]⟩
      else
        if i.val < 120 then
          if i.val < 116 then
            if i.val < 114 then
              if i.val < 113 then
                ⟨ ![48, 59, 64], ![v3 (-4) 8 (-8), v3 4 4 4, v3 0 (-4) 0], v3 2399692 1600512 (-800692),  ![127, 111, 109]⟩
              else
                ⟨ ![49, 50, 58], ![v3 4 8 (-4), v3 0 0 4, v3 0 (-4) 0], v3 3200152 799944 2400228,  ![106, 117, 114]⟩
            else
              if i.val < 115 then
                ⟨ ![49, 50, 61], ![v3 4 (-4) (-4), v3 0 (-4) 4, v3 0 4 0], v3 3200152 1599744 2400228,  ![89, 116, 113]⟩
              else
                ⟨ ![49, 52, 59], ![v3 4 (-4) 8, v3 0 4 0, v3 0 0 (-4)], v3 3200152 2400244 800228,  ![119, 118, 116]⟩
          else
            if i.val < 118 then
              if i.val < 117 then
                ⟨ ![49, 52, 61], ![v3 4 (-4) (-4), v3 0 4 (-4), v3 0 0 4], v3 3200152 2400244 1599728,  ![91, 114, 115]⟩
              else
                ⟨ ![49, 58, 65], ![v3 4 8 8, v3 0 (-4) 4, v3 0 0 (-4)], v3 3200152 799944 1600660,  ![126, 118, 113]⟩
            else
              if i.val < 119 then
                ⟨ ![49, 59, 65], ![v3 4 8 8, v3 0 4 (-4), v3 0 (-4) 0], v3 3200152 1600376 800228,  ![127, 117, 115]⟩
              else
                ⟨ ![51, 52, 59], ![v3 (-2) 2 (-4), v3 2 2 4, v3 2 (-2) 0], v3 2800228 2800168 380,  ![115, 109, 86]⟩
        else
          if i.val < 124 then
            if i.val < 122 then
              if i.val < 121 then
                ⟨ ![55, 62, 63], ![v3 (-6) (-8) 0, v3 1 2 (-2), v3 3 2 2], v3 2000012 (-800024) 32,  ![122, 104, 100]⟩
              else
                ⟨ ![56, 62, 64], ![v3 (-6) 0 (-8), v3 1 (-2) 2, v3 3 2 2], v3 2000129 154 (-799990),  ![123, 111, 101]⟩
            else
              if i.val < 123 then
                ⟨ ![57, 62, 63], ![v3 6 8 0, v3 (-2) (-2) (-2), v3 0 (-2) 2], v3 2000336 (-799592) 32,  ![120, 124, 123]⟩
              else
                ⟨ ![57, 62, 64], ![v3 6 0 8, v3 (-2) (-2) (-2), v3 0 2 (-2)], v3 2000336 154 (-799714),  ![121, 125, 122]⟩
          else
            if i.val < 126 then
              if i.val < 125 then
                ⟨ ![57, 63, 65], ![v3 (-2) 0 (-8), v3 0 (-2) 2, v3 2 2 2], v3 2799886 (-42) 799582,  ![126, 125, 122]⟩
              else
                ⟨ ![57, 64, 65], ![v3 (-2) (-8) 0, v3 0 2 (-2), v3 2 2 2], v3 2799886 799704 (-164),  ![127, 124, 123]⟩
            else
              if i.val < 127 then
                ⟨ ![58, 63, 65], ![v3 2 0 8, v3 (-1) (-2) (-2), v3 1 2 (-2)], v3 2800159 (-42) 800674,  ![124, 117, 105]⟩
              else
                ⟨ ![59, 64, 65], ![v3 2 8 0, v3 (-1) (-2) (-2), v3 1 (-2) 2], v3 2799956 799984 (-164),  ![125, 118, 112]⟩

set_option maxRecDepth 4096 in
private def offsets : List (V3 ℤ) := [v3 (-1) 0 0, v3 (-1) 0 1, v3 (-1) 1 0, v3 (-1) 1 1, v3 0 (-1) 0, v3 0 0 (-1), v3 0 0 0, v3 0 0 1, v3 0 1 0, v3 1 (-1) (-1), v3 1 (-1) 0, v3 1 0 (-1), v3 1 0 0]
set_option maxRecDepth 4096 in
private def dir : V3 ℤ := v3 1 123 13291

set_option maxRecDepth 4096 in
private def indexedKeys (c : Fin 128) := (coneRow c).key
set_option maxRecDepth 4096 in
private def indexedRows (c : Fin 128) := (coneRow c).row
set_option maxRecDepth 4096 in
private def indexedNormal (c : Fin 128) := (coneRow c).normal
set_option maxRecDepth 4096 in
private def indexedAcross (c : Fin 128) := (coneRow c).across
set_option maxRecDepth 4096 in
private def rayCell (r : Fin 66) := (rayRow r).cell
set_option maxRecDepth 4096 in
private def rayLength (r : Fin 66) := (rayRow r).length
set_option maxRecDepth 4096 in
private def rayBound (r : Fin 66) := (rayRow r).bound
set_option maxRecDepth 4096 in
private def rayWeight (r : Fin 66) := (rayRow r).weight

set_option maxRecDepth 4096 in
private def coneCode (c : Fin 128) : ℕ :=
  (indexedKeys c 0).val * 4356 + (indexedKeys c 1).val * 66 + (indexedKeys c 2).val

set_option maxRecDepth 4096 in
private def codeReader (n : ℕ) : Fin 128 :=
  if n < 110801 then
    if n < 31501 then
      if n < 18298 then
        if n < 4967 then
          if n < 4562 then
            if n < 470 then
              if n < 412 then
                0
              else
                1
            else
              if n < 478 then
                2
              else
                3
          else
            if n < 4760 then
              if n < 4563 then
                4
              else
                5
            else
              if n < 4769 then
                6
              else
                7
        else
          if n < 9194 then
            if n < 8920 then
              if n < 8918 then
                8
              else
                9
            else
              if n < 9182 then
                10
              else
                11
          else
            if n < 13683 then
              if n < 9392 then
                12
              else
                13
            else
              if n < 13749 then
                14
              else
                15
      else
        if n < 22920 then
          if n < 19102 then
            if n < 18430 then
              if n < 18307 then
                16
              else
                17
            else
              if n < 18441 then
                18
              else
                19
          else
            if n < 22721 then
              if n < 19234 then
                20
              else
                21
            else
              if n < 22730 then
                22
              else
                23
        else
          if n < 27008 then
            if n < 23526 then
              if n < 22999 then
                24
              else
                25
            else
              if n < 23791 then
                26
              else
                27
          else
            if n < 27077 then
              if n < 27010 then
                28
              else
                29
            else
              if n < 31498 then
                30
              else
                31
    else
      if n < 53762 then
        if n < 49190 then
          if n < 40612 then
            if n < 40344 then
              if n < 31766 then
                32
              else
                33
            else
              if n < 40414 then
                34
              else
                35
          else
            if n < 44970 then
              if n < 44903 then
                36
              else
                37
            else
              if n < 45102 then
                38
              else
                39
        else
          if n < 50195 then
            if n < 49259 then
              if n < 49204 then
                40
              else
                41
            else
              if n < 49473 then
                42
              else
                43
          else
            if n < 53680 then
              if n < 50265 then
                44
              else
                45
            else
              if n < 53682 then
                46
              else
                47
      else
        if n < 67154 then
          if n < 57581 then
            if n < 54752 then
              if n < 53896 then
                48
              else
                49
            else
              if n < 54754 then
                50
              else
                51
          else
            if n < 62729 then
              if n < 58307 then
                52
              else
                53
            else
              if n < 66626 then
                54
              else
                55
        else
          if n < 98048 then
            if n < 80487 then
              if n < 79893 then
                56
              else
                57
            else
              if n < 84910 then
                58
              else
                59
          else
            if n < 102603 then
              if n < 101808 then
                60
              else
                61
            else
              if n < 106960 then
                62
              else
                63
  else
    if n < 185977 then
      if n < 146834 then
        if n < 120503 then
          if n < 115290 then
            if n < 111659 then
              if n < 110855 then
                64
              else
                65
            else
              if n < 115212 then
                66
              else
                67
          else
            if n < 119513 then
              if n < 116082 then
                68
              else
                69
            else
              if n < 119767 then
                70
              else
                71
        else
          if n < 138126 then
            if n < 132780 then
              if n < 129072 then
                72
              else
                73
            else
              if n < 137260 then
                74
              else
                75
          else
            if n < 142277 then
              if n < 141683 then
                76
              else
                77
            else
              if n < 146306 then
                78
              else
                79
      else
        if n < 163873 then
          if n < 159441 then
            if n < 151266 then
              if n < 150474 then
                80
              else
                81
            else
              if n < 155094 then
                82
              else
                83
          else
            if n < 160234 then
              if n < 159508 then
                84
              else
                85
            else
              if n < 163741 then
                86
              else
                87
        else
          if n < 181423 then
            if n < 173310 then
              if n < 168889 then
                88
              else
                89
            else
              if n < 177733 then
                90
              else
                91
          else
            if n < 181555 then
              if n < 181553 then
                92
              else
                93
            else
              if n < 185976 then
                94
              else
                95
    else
      if n < 213046 then
        if n < 199713 then
          if n < 195356 then
            if n < 190268 then
              if n < 190265 then
                96
              else
                97
            else
              if n < 190466 then
                98
              else
                99
          else
            if n < 199110 then
              if n < 195422 then
                100
              else
                101
            else
              if n < 199114 then
                102
              else
                103
        else
          if n < 207960 then
            if n < 203734 then
              if n < 199911 then
                104
              else
                105
            else
              if n < 207956 then
                106
              else
                107
          else
            if n < 212514 then
              if n < 212513 then
                108
              else
                109
            else
              if n < 212848 then
                110
              else
                111
      else
        if n < 243735 then
          if n < 216937 then
            if n < 216805 then
              if n < 216802 then
                112
              else
                113
            else
              if n < 216935 then
                114
              else
                115
          else
            if n < 217403 then
              if n < 217337 then
                116
              else
                117
            else
              if n < 225647 then
                118
              else
                119
        else
          if n < 252515 then
            if n < 252447 then
              if n < 248092 then
                120
              else
                121
            else
              if n < 252448 then
                122
              else
                123
          else
            if n < 256871 then
              if n < 252581 then
                124
              else
                125
            else
              if n < 261293 then
                126
              else
                127

set_option maxRecDepth 4096 in
private def checkCone (c : Fin 128) : Prop :=
  (indexedKeys c 0 < indexedKeys c 1 ∧ indexedKeys c 1 < indexedKeys c 2) ∧
  codeReader (coneCode c) = c ∧
  (∀ i j, dot (indexedRows c i) (rayCell (indexedKeys c j)) = if i = j then 4 else 0) ∧
  (∀ x y, (∑ i, rayCell (indexedKeys c i) x * indexedRows c i y) = if x = y then 4 else 0) ∧
  (∀ r, dot (indexedNormal c) (rayCell r) ≤ 4 * rayWeight r ∧
    (dot (indexedNormal c) (rayCell r) = 4 * rayWeight r ↔ ∃ i, indexedKeys c i = r)) ∧
  (∀ i,
    let k := dot (indexedNormal c - indexedNormal (indexedAcross c i)) (rayCell (indexedKeys c i))
    0 < k ∧ ∀ x, 4 * (indexedNormal c x - indexedNormal (indexedAcross c i) x) =
      k * indexedRows c i x) ∧
  (∀ i, -1000000 < dot (indexedRows c i) dir ∧
    dot (indexedRows c i) dir < 1000000 ∧ dot (indexedRows c i) dir ≠ 0) ∧
  (∀ (i : Fin 3) (d : Fin 13), -(4 * rayBound (indexedKeys c i)) ≤
    dot (indexedRows c i) (offsets.getD d.val 0))

private instance (c : Fin 128) : Decidable (checkCone c) := by
  unfold checkCone
  infer_instance

set_option maxRecDepth 4096 in
private def coordinateCone (x y z : ℤ) : Fin 128 :=
  if 1 ≤ (-x) + (-y) + (-z) then
    if 1 ≤ (-x) then
      if 1 ≤ (-y) then
        if 1 ≤ (-z) then
          if 0 ≤ (-y) + z then
            if 0 ≤ (-x) + (-y) + (3) * z then
              if 1 ≤ (-x) + y + (-3) * z then
                if 0 ≤ (-x) + y + z then
                  16
                else
                  17
              else
                53
            else
              20
          else
            if 0 ≤ (-x) + (-3) * y + z then
              if 0 ≤ (-x) + y + z then
                18
              else
                if 1 ≤ (-x) + (3) * y + (-z) then
                  19
                else
                  21
            else
              56
        else
          if 1 ≤ (-x) + (-z) then
            if 1 ≤ (-x) + (-y) + (-2) * z then
              if 1 ≤ (-x) + y + (-2) * z then
                29
              else
                if 0 ≤ (-x) + y then
                  28
                else
                  52
            else
              30
          else
            if 1 ≤ (-4) * x + (-y) + (-3) * z then
              if 1 ≤ (-2) * x + (-y) + (-3) * z then
                54
              else
                if 1 ≤ (-2) * x + y + (-z) then
                  22
                else
                  23
            else
              26
      else
        if 1 ≤ (-z) then
          if 1 ≤ (-x) + (-y) then
            if 1 ≤ (-x) + (-2) * y + (-z) then
              if 0 ≤ (-x) + (-2) * y + z then
                31
              else
                if 0 ≤ (-x) + z then
                  32
                else
                  55
            else
              33
          else
            if 1 ≤ (-4) * x + (-3) * y + (-z) then
              if 1 ≤ (-2) * x + (-3) * y + (-z) then
                59
              else
                if 0 ≤ (-2) * x + (-y) + z then
                  40
                else
                  41
            else
              44
        else
          if 0 ≤ (-y) + z then
            if 1 ≤ (-x) + (-2) * z then
              if 1 ≤ (-x) + (-2) * y + (-2) * z then
                1
              else
                0
            else
              if 1 ≤ (-x) + (2) * y + (-2) * z then
                6
              else
                7
          else
            if 1 ≤ (-x) + (-2) * y then
              if 1 ≤ (-x) + (-2) * y + (-2) * z then
                3
              else
                2
            else
              if 0 ≤ (-x) + (-2) * y + (2) * z then
                11
              else
                12
    else
      if 1 ≤ (-x) + (-y) then
        if 1 ≤ (-x) + (-z) then
          if 0 ≤ (-y) + z then
            if 1 ≤ (-3) * x + (-y) + (-z) then
              if 1 ≤ (-3) * x + y + (-3) * z then
                64
              else
                if 1 ≤ (-x) + y + (-3) * z then
                  66
                else
                  65
            else
              93
          else
            if 0 ≤ (-3) * x + (-3) * y + z then
              70
            else
              if 1 ≤ (-3) * x + (-y) + (-z) then
                if 0 ≤ (-x) + (-3) * y + z then
                  72
                else
                  71
              else
                97
        else
          if 1 ≤ (-z) then
            if 1 ≤ (-2) * x + (-y) + (-2) * z then
              if 1 ≤ (-2) * x + (-y) then
                73
              else
                if 0 ≤ (-y) + (2) * z then
                  92
                else
                  94
            else
              96
          else
            if 1 ≤ (-2) * x + (-y) + (-3) * z then
              67
            else
              if 0 ≤ (-2) * x + (-y) + z then
                if 1 ≤ (-y) + (-3) * z then
                  69
                else
                  68
              else
                95
      else
        if 1 ≤ (-x) + (-z) then
          if 1 ≤ (-y) then
            if 1 ≤ (-2) * x + (-2) * y + (-z) then
              if 1 ≤ (-2) * x + (-z) then
                78
              else
                if 0 ≤ (-2) * y + z then
                  98
                else
                  99
            else
              107
          else
            if 1 ≤ (-2) * x + (-3) * y + (-z) then
              77
            else
              if 1 ≤ (-2) * x + y + (-z) then
                if 1 ≤ (-3) * y + (-z) then
                  82
                else
                  81
              else
                108
        else
          if 0 ≤ (-y) + z then
            if 1 ≤ (-3) * x + (-4) * y then
              if 1 ≤ (-3) * x + (-2) * y + (-2) * z then
                100
              else
                if 0 ≤ (-x) + (-2) * y + (2) * z then
                  104
                else
                  120
            else
              122
          else
            if 1 ≤ (-3) * x + (-2) * y + (-2) * z then
              101
            else
              if 1 ≤ (-3) * x + (-4) * z then
                if 1 ≤ (-x) + (2) * y + (-2) * z then
                  111
                else
                  121
              else
                123
  else
    if 1 ≤ (-x) then
      if 1 ≤ (-x) + (-y) then
        if 1 ≤ (-x) + (-z) then
          if 0 ≤ (-y) + z then
            if 1 ≤ (-3) * x + (-2) * y + (-2) * z then
              if 1 ≤ (-3) * x + (-4) * z then
                4
              else
                if 1 ≤ (-x) + (2) * y + (-2) * z then
                  5
                else
                  8
            else
              14
          else
            if 1 ≤ (-3) * x + (-4) * y then
              9
            else
              if 1 ≤ (-3) * x + (-2) * y + (-2) * z then
                if 0 ≤ (-x) + (-2) * y + (2) * z then
                  10
                else
                  13
              else
                15
        else
          if 1 ≤ (-y) then
            if 1 ≤ (-2) * x + (-3) * y + (-z) then
              if 1 ≤ (-2) * x + y + (-z) then
                24
              else
                if 1 ≤ (-3) * y + (-z) then
                  27
                else
                  25
            else
              58
          else
            if 1 ≤ (-2) * x + (-2) * y + (-z) then
              34
            else
              if 1 ≤ (-2) * x + (-z) then
                if 0 ≤ (-2) * y + z then
                  35
                else
                  36
              else
                57
      else
        if 1 ≤ (-x) + (-z) then
          if 1 ≤ (-z) then
            if 1 ≤ (-2) * x + (-y) + (-3) * z then
              if 0 ≤ (-2) * x + (-y) + z then
                42
              else
                if 1 ≤ (-y) + (-3) * z then
                  45
                else
                  43
            else
              62
          else
            if 1 ≤ (-2) * x + (-y) + (-2) * z then
              37
            else
              if 1 ≤ (-2) * x + (-y) then
                if 0 ≤ (-y) + (2) * z then
                  38
                else
                  39
              else
                61
        else
          if 0 ≤ (-y) + z then
            if 0 ≤ (-3) * x + (-3) * y + z then
              if 1 ≤ (-3) * x + (-y) + (-z) then
                46
              else
                if 0 ≤ (-x) + (-3) * y + z then
                  60
                else
                  48
            else
              50
          else
            if 1 ≤ (-3) * x + (-y) + (-z) then
              47
            else
              if 1 ≤ (-3) * x + y + (-3) * z then
                if 1 ≤ (-x) + y + (-3) * z then
                  63
                else
                  49
              else
                51
    else
      if 1 ≤ (-y) then
        if 1 ≤ (-z) then
          if 0 ≤ (-y) + z then
            if 1 ≤ (-x) + (-2) * y + (-2) * z then
              if 0 ≤ (-x) + (-2) * y + (2) * z then
                105
              else
                if 1 ≤ (-x) + (-4) * z then
                  124
                else
                  126
            else
              117
          else
            if 1 ≤ (-x) + (-4) * y then
              125
            else
              if 1 ≤ (-x) + (-2) * y + (-2) * z then
                if 1 ≤ (-x) + (2) * y + (-2) * z then
                  112
                else
                  127
              else
                118
        else
          if 1 ≤ (-x) + (-y) then
            if 1 ≤ (-4) * x + (-3) * y + (-z) then
              74
            else
              if 1 ≤ (-2) * x + (-3) * y + (-z) then
                if 0 ≤ (-2) * x + (-y) + z then
                  76
                else
                  102
              else
                75
          else
            if 1 ≤ (-x) + (-2) * y + (-z) then
              103
            else
              if 0 ≤ (-x) + (-2) * y + z then
                if 0 ≤ (-x) + z then
                  80
                else
                  106
              else
                113
      else
        if 1 ≤ (-z) then
          if 1 ≤ (-x) + (-z) then
            if 1 ≤ (-4) * x + (-y) + (-3) * z then
              83
            else
              if 1 ≤ (-2) * x + (-y) + (-3) * z then
                if 1 ≤ (-2) * x + y + (-z) then
                  90
                else
                  110
              else
                84
          else
            if 1 ≤ (-x) + (-y) + (-2) * z then
              109
            else
              if 1 ≤ (-x) + y + (-2) * z then
                if 0 ≤ (-x) + y then
                  86
                else
                  119
              else
                115
        else
          if 0 ≤ (-y) + z then
            if 0 ≤ (-x) + (-3) * y + z then
              79
            else
              if 0 ≤ (-x) + y + z then
                if 1 ≤ (-x) + (3) * y + (-z) then
                  87
                else
                  89
              else
                114
          else
            if 0 ≤ (-x) + (-y) + (3) * z then
              88
            else
              if 1 ≤ (-x) + y + (-3) * z then
                85
              else
                if 0 ≤ (-x) + y + z then
                  91
                else
                  116

private def guessCone (p : V3 ℤ) : Fin 128 := coordinateCone (p 0) (p 1) (p 2)

set_option maxRecDepth 4096 in
private theorem sorted_fin_three {R : Type*} [Preorder R] (f : Fin 3 → R)
    (h01 : f 0 < f 1) (h12 : f 1 < f 2) : StrictMono f := by
  intro i j hij
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  all_goals first | exact h01 | exact h12 | exact h01.trans h12 | omega

set_option maxRecDepth 4096 in
private theorem keys_mono (hc : ∀ c, checkCone c) (c : Fin 128) :
    StrictMono (indexedKeys c) :=
  sorted_fin_three _ (hc c).1.1 (hc c).1.2

set_option maxRecDepth 4096 in
private def concreteFan (hc : ∀ c, checkCone c) : Fan (Fin 128) (Fin 66) where
  ray := rayCell
  key := indexedKeys
  row := indexedRows
  normal := indexedNormal
  weight := rayWeight
  across := indexedAcross
  keys_inj c := (keys_mono hc c).injective
  rightInv c := (hc c).2.2.1
  leftInv c := (hc c).2.2.2.1
  support_le c r := ((hc c).2.2.2.2.1 r).1
  support_eq c r := ((hc c).2.2.2.2.1 r).2
  across_pos c i := ((hc c).2.2.2.2.2.1 i).1
  across_eq c i := ((hc c).2.2.2.2.2.1 i).2

set_option maxRecDepth 4096 in
private theorem concreteShort (hc : ∀ c, checkCone c) (c : Fin 128) (i : Fin 3) :
    -1000000 < dot ((concreteFan hc).row c i) dir ∧
      dot ((concreteFan hc).row c i) dir < 1000000 ∧
      dot ((concreteFan hc).row c i) dir ≠ 0 :=
  (hc c).2.2.2.2.2.2.1 i

set_option maxRecDepth 4096 in
private theorem sorted_three_unique {R : Type*} [LinearOrder R] (f g : Fin 3 → R)
    (hf : StrictMono f) (hg : StrictMono g) (h : ∀ i, f i ∈ Set.range g) : f = g := by
  choose j hj using h
  have hmono : StrictMono j := by
    intro a b hab
    apply hg.lt_iff_lt.mp
    simpa only [hj] using hf hab
  have h01 := hmono (show (0 : Fin 3) < 1 by decide)
  have h12 := hmono (show (1 : Fin 3) < 2 by decide)
  have h0 : j 0 = 0 := Fin.ext (by omega)
  have h1 : j 1 = 1 := Fin.ext (by omega)
  have h2 : j 2 = 2 := Fin.ext (by omega)
  funext i
  fin_cases i
  · change f 0 = g 0
    simpa only [h0] using (hj 0).symm
  · change f 1 = g 1
    simpa only [h1] using (hj 1).symm
  · change f 2 = g 2
    simpa only [h2] using (hj 2).symm

set_option maxRecDepth 4096 in
private theorem concreteUnique (hc : ∀ c, checkCone c) (c d : Fin 128)
    (h : ∀ i, (concreteFan hc).key c i ∈ Set.range ((concreteFan hc).key d)) :
    c = d := by
  have he := sorted_three_unique _ _ (keys_mono hc c) (keys_mono hc d) h
  have hcode : coneCode c = coneCode d := by simp only [coneCode, he]
  exact ((hc c).2.1).symm.trans (hcode.symm ▸ (hc d).2.1)

private instance (hc : ∀ c, checkCone c) (p : V3 ℤ) (c : Fin 128) :
    Decidable ((concreteFan hc).inTile dir c p) := by
  unfold Fan.inTile
  infer_instance

set_option maxRecDepth 4096 in
private def concreteLocate (hc : ∀ c, checkCone c) (p : V3 ℤ) : Fin 128 :=
  let c := guessCone p
  if (concreteFan hc).inTile dir c p then c
  else ((List.finRange 128).find? (fun d => decide ((concreteFan hc).inTile dir d p))).getD 0

set_option maxRecDepth 4096 in
private theorem concreteGood (hc : ∀ c, checkCone c) (p : V3 ℤ) :
    (concreteFan hc).inTile dir (concreteLocate hc p) p := by
  dsimp only [concreteLocate]
  split
  · assumption
  · obtain ⟨c, hc'⟩ := (concreteFan hc).exists_tile dir p
    generalize hfind : (List.finRange 128).find?
      (fun d => decide ((concreteFan hc).inTile dir d p)) = y
    cases y with
    | none => exact False.elim ((List.find?_eq_none.mp hfind c (List.mem_finRange c))
        (decide_eq_true hc'))
    | some d =>
      have hx := List.find?_some hfind
      exact of_decide_eq_true hx


set_option maxRecDepth 4096 in
private theorem offset_of_edge (u v : ℕ) (p : Cell) (h : (u, v, p) ∈ edgeOrbits) :
    cellVec p ∈ offsets ∧ cellVec (-p) ∈ offsets := by
  have hlist : ∀ a ∈ edgeOrbits, cellVec a.2.2 ∈ offsets ∧ cellVec (-a.2.2) ∈ offsets := by
    have hbool : edgeOrbits.all (fun a =>
        decide (∃ i : Fin 13, offsets.getD i.val 0 = cellVec a.2.2) &&
        decide (∃ i : Fin 13, offsets.getD i.val 0 = cellVec (-a.2.2))) = true := by
      decide +kernel
    intro a ha
    obtain ⟨hp, hm⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hbool a ha)
    have hmemb (p : V3 ℤ) (h : ∃ i : Fin 13, offsets.getD i.val 0 = p) :
        p ∈ offsets := by
      obtain ⟨i, rfl⟩ := h
      have hi : i.val < offsets.length := by simpa [offsets] using i.isLt
      exact List.mem_iff_getElem.mpr ⟨i.val, hi, by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]⟩
    exact ⟨hmemb _ (of_decide_eq_true hp), hmemb _ (of_decide_eq_true hm)⟩
  exact hlist _ h

set_option maxRecDepth 4096 in
private theorem offset_of_adj (v w : Vertex) (h : bar.Adj v w) :
    cellVec (w.2 - v.2) ∈ offsets := by
  simp only [bar, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact (offset_of_edge _ _ _ h).1
  · have he : w.2 - v.2 = -(v.2 - w.2) := by abel
    exact he.symm ▸ (offset_of_edge _ _ _ h).2

set_option maxRecDepth 4096 in
private theorem concreteSlopes (hc : ∀ c, checkCone c)
    (nonneg : ∀ r, 0 ≤ rayBound r) (v w : Vertex) (h : bar.Adj v w)
    (c : Fin 128) (r : Fin 66) :
    -(4 * rayBound r) ≤ dot ((concreteFan hc).rowOf c r) (cellVec (w.2 - v.2)) := by
  by_cases hr : r ∈ Set.range ((concreteFan hc).key c)
  · obtain ⟨i, rfl⟩ := hr
    rw [Fan.rowOf_key]
    have hd := offset_of_adj v w h
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hd
    have hn : j < 13 := by simpa [offsets] using hj
    have hget : offsets.getD j 0 = cellVec (w.2 - v.2) := by
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] using he
    rw [← hget]
    exact (hc c).2.2.2.2.2.2.2 i ⟨j, hn⟩
  · rw [Fan.rowOf_absent _ hr, dot_zero_left]
    have h := nonneg r
    omega


set_option maxRecDepth 4096 in
private def allFin (n : ℕ) (p : Fin n → Bool) : Bool :=
  (List.finRange n).all p

set_option maxRecDepth 4096 in
private theorem allFin_eq {n : ℕ} {p : Fin n → Bool} :
    allFin n p = true ↔ ∀ i, p i = true := by
  simp [allFin, List.all_eq_true, List.mem_finRange]

set_option maxRecDepth 4096 in
private def sameTruth (a b : Bool) : Bool := a == b

set_option maxRecDepth 4096 in
private theorem sameTruth_eq (a b : Bool) :
    sameTruth a b = true ↔ (a = true ↔ b = true) := by
  cases a <;> cases b <;> decide

set_option maxRecDepth 4096 in
private def checkConeFast (c : Fin 128) : Bool :=
  decide (indexedKeys c 0 < indexedKeys c 1 ∧ indexedKeys c 1 < indexedKeys c 2) &&
  decide (codeReader (coneCode c) = c) &&
  allFin 3 (fun i => allFin 3 (fun j =>
    decide (dot (indexedRows c i) (rayCell (indexedKeys c j)) = if i = j then 4 else 0))) &&
  allFin 3 (fun x => allFin 3 (fun y =>
    decide ((∑ i, rayCell (indexedKeys c i) x * indexedRows c i y) = if x = y then 4 else 0))) &&
  allFin 66 (fun r =>
    let z := dot (indexedNormal c) (rayCell r)
    let w := 4 * rayWeight r
    decide (z ≤ w) && sameTruth (decide (z = w)) ((List.finRange 3).any (fun i => decide (indexedKeys c i = r)))) &&
  allFin 3 (fun i =>
    let k := dot (indexedNormal c - indexedNormal (indexedAcross c i)) (rayCell (indexedKeys c i))
    decide (0 < k) && allFin 3 (fun x =>
      decide (4 * (indexedNormal c x - indexedNormal (indexedAcross c i) x) =
        k * indexedRows c i x))) &&
  allFin 3 (fun i =>
    let t := dot (indexedRows c i) dir
    decide (-1000000 < t ∧ t < 1000000 ∧ t ≠ 0)) &&
  allFin 3 (fun i => allFin 13 (fun d =>
    decide (-(4 * rayBound (indexedKeys c i)) ≤ dot (indexedRows c i) (offsets.getD d.val 0))))

set_option maxRecDepth 4096 in
private theorem checkConeFast_spec (c : Fin 128) (h : checkConeFast c = true) :
    checkCone c := by
  simpa only [checkConeFast, checkCone, Bool.and_eq_true, allFin_eq, decide_eq_true_eq,
    sameTruth_eq, List.any_eq_true, List.mem_finRange, true_and,
    and_assoc] using h

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem allConeChecks (c : Fin 128) : checkCone c := by
  apply checkConeFast_spec
  fin_cases c <;> decide +kernel


namespace Fan

variable {C R : Type*} [DecidableEq R] (F : Fan C R)

set_option maxRecDepth 4096 in
private def triples {A : Type*} (a b c : List A) : List (Fin 3 → A) :=
  a.flatMap fun x => b.flatMap fun y => c.map fun z => ![x, y, z]

set_option maxRecDepth 4096 in
private theorem triples_mem {A : Type*} {a b c : List A} (f : Fin 3 → A)
    (ha : f 0 ∈ a) (hb : f 1 ∈ b) (hc : f 2 ∈ c) :
    f ∈ triples a b c := by
  apply List.mem_flatMap.mpr
  refine ⟨f 0, ha, List.mem_flatMap.mpr ⟨f 1, hb, List.mem_map.mpr ⟨f 2, hc, ?_⟩⟩⟩
  funext i
  fin_cases i <;> rfl

set_option maxRecDepth 4096 in
private def residues (dir : V3 ℤ) (c : C) : List (V3 ℤ) :=
  let inds := List.finRange 4
  ((triples inds inds inds).filter fun s =>
    (List.finRange 3).all (fun x => decide (F.scaledResidue dir c s x % 4 = 0))).map
    (F.residue dir c)

set_option maxRecDepth 4096 in
private def tileWindow (dir : V3 ℤ) (bound : R → ℤ) (c : C) : List (V3 ℤ) :=
  let steps (i : Fin 3) := List.range ((2 + bound (F.key c i)).toNat + 1)
  (F.residues dir c).flatMap (fun a =>
    (triples (steps 0) (steps 1) (steps 2)).map fun e =>
      F.translate c (fun i => e i) a)

set_option maxRecDepth 4096 in
private theorem mem_tileWindow (dir : V3 ℤ) (bound : R → ℤ) (c : C) (p : V3 ℤ)
    (hc : F.inTile dir c p)
    (short : ∀ i, -1000000 < dot (F.row c i) dir ∧ dot (F.row c i) dir < 1000000)
    (h : ∀ i, F.q dir c p i ≤ 2 + bound (F.key c i)) :
    p ∈ F.tileWindow dir bound c := by
  obtain ⟨s, hs, hq⟩ := F.exists_residue dir c p short
  have hr : F.residue dir c s ∈ F.residues dir c := by
    apply List.mem_map.mpr
    refine ⟨s, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact triples_mem s (List.mem_finRange _) (List.mem_finRange _) (List.mem_finRange _)
    · exact List.all_eq_true.mpr (fun x _ => decide_eq_true (hs x))
  let e (i : Fin 3) := (F.q dir c p i).toNat
  have he (i : Fin 3) : (e i : ℤ) = F.q dir c p i := Int.toNat_of_nonneg (F.q_nonneg hc i)
  have hb (i : Fin 3) : e i ∈ List.range ((2 + bound (F.key c i)).toNat + 1) := by
    rw [List.mem_range]
    have := h i
    have := he i
    omega
  apply List.mem_flatMap.mpr
  refine ⟨_, hr, List.mem_map.mpr ⟨e, triples_mem e (hb 0) (hb 1) (hb 2), ?_⟩⟩
  simpa only [he] using hq

end Fan

private abbrev ProfileRun := ℕ

private def ProfileRun.start (r : ProfileRun) : ℤ := ((r % 128 : ℕ) : ℤ) - 64
private def ProfileRun.size (r : ProfileRun) : ℕ := r / 128 % 128
private def ProfileRun.base (r : ProfileRun) : ℤ := (r / 16384 % 512 : ℕ)
private def ProfileRun.slope (r : ProfileRun) : ℤ := ((r / 8388608 % 32 : ℕ) : ℤ) - 16
private def ProfileRun.bits (r : ProfileRun) : ℕ := r / 268435456 % 32

private def profileXm41 (y : ℤ) : List ProfileRun :=
  if y < 20 || 21 < y then [] else List.getD [[0x1090889420160],[0x1090889420160]] ((y - (20)).toNat % 8) []

private def profileXm40 (y : ℤ) : List ProfileRun :=
  if y < 19 || 28 < y then [] else List.getD (if y < 27 then [[0x1088840c0e0],[0x5090908894041df],[0x1088840c0e0],[],[],[],[],[]] else [[0x79f2783e4153],[0x79f2783ec153]]) ((y - (19)).toNat % 8) []

private def profileXm39 (y : ℤ) : List ProfileRun :=
  if y < 19 || 28 < y then [] else List.getD (if y < 27 then [[0x109090800010908893c83da],[0x109090800010908893c83da],[],[],[],[],[],[0x3cf9f2783c81d2]] else [[0xbcf9f2783d01d2],[0xf2783d80d3]]) ((y - (19)).toNat % 8) []

private def profileXm38 (y : ℤ) : List ProfileRun :=
  if y < 18 || 31 < y then [] else List.getD (if y < 26 then [[0x1090800000108893b435a],[0x4509090801090908893ac3d9],[0x1090800000108893b435a],[],[],[],[],[0x79f2783ac152]] else [[0xde7cf9f2783b4251],[0x79f2783bc152],[],[],[0x3cf9f2783d41d2],[0x3cf9f2783dc1d2]]) ((y - (18)).toNat % 8) []

private def profileXm37 (y : ℤ) : List ProfileRun :=
  if y < 17 || 31 < y then [] else List.getD (if y < 25 then [[0x10908893b815d],[0x4109090908010908893983d9],[0x4109090908010908893983d9],[0x10908893b815d],[],[],[],[]] else [[0x3cf9f2783981d1],[0xbcf9f2783a01d1],[0xf2783a80d2],[],[0x3cf9f2783b81d1],[0xde7cf9f2783c0251],[0x79f2783c8152]]) ((y - (17)).toNat % 8) []

private def profileXm36 (y : ℤ) : List ProfileRun :=
  if y < 16 || 30 < y then [] else List.getD (if y < 24 then [[0x108883a40dd],[0x41090908000109088937c3d8],[0x65090909090909088937c3d8],[0x41090908000109088937c3d8],[0x108883a40dd],[],[],[]] else [[0x1e7cf9f27837c250],[0xde7cf9f278384250],[0x79f27838c151],[],[0x3cf9f27839c1d1],[0xde7cf9f2783a4250],[0x3cf9f2783ac1d1]]) ((y - (16)).toNat % 8) []

private def profileXm35 (y : ℤ) : List ProfileRun :=
  if y < 16 || 29 < y then [] else List.getD (if y < 24 then [[0x109090800010908893603d7],[0x4509090909090908893603d7],[0x4509090909090908893603d7],[0x109090800010908893603d7],[],[],[],[0xf3e7cf9f2783602cf]] else [[0xef3e7cf9f2783682cf],[0xbcf9f2783701d0],[0xf2783780d1],[0x3cf9f2783801d0],[0xde7cf9f278388250],[0x3cf9f2783901d0]]) ((y - (16)).toNat % 8) []

private def profileXm34 (y : ℤ) : List ProfileRun :=
  if y < 15 || 28 < y then [] else List.getD (if y < 23 then [[0x10908000001088934c357],[0x4509090801090908893443d6],[0x6d09090909090908893443d6],[0x4509090801090908893443d6],[0x10908000001088934c357],[],[],[0x1e7cf9f27834424f]] else [[0xf79f3e7cf9f27834c34e],[0xde7cf9f27835424f],[0x79f27835c150],[0x3cf9f2783641d0],[0x6f3e7cf9f27836c2cf],[0xf3e7cf9f2783742cf]]) ((y - (15)).toNat % 8) []

private def profileXm33 (y : ℤ) : List ProfileRun :=
  if y < 12 || 28 < y then [] else List.getD (if y < 20 then [[0x5dba77348148],[0x5dba77348148],[0x109088935015a],[0x4109090908010908893303d6],[0x6509090909090908893303d6],[0x6509090909090908893303d6],[0x4109090908010908893303d6],[0x109088935015a]] else (if y < 28 then [[],[],[0xf3e7cf9f2783302ce],[0xef3e7cf9f2783382ce],[0xbcf9f2783401cf],[0x3cf9f2783481cf],[0xcf3e7cf9f2783502ce],[0xf79f3e7cf9f27835834e]] else [[0x1e7cf9f27836024f]])) ((y - (12)).toNat % 8) []

private def profileXm32 (y : ℤ) : List ProfileRun :=
  if y < 8 || 28 < y then [] else List.getD (if y < 16 then [[0x66cc7832c153],[0x66cc78324153],[],[0xba7832c0c8],[0xaeddba773341c7],[0x3900000000000000000000000000000000000000000000005d522b83249c8],[0x4109090800010908893143d5],[0x6509090909090908893143d5]] else (if y < 24 then [[0x7d09090909090908893143d5],[0x6509090909090908893143d5],[0x4109090800010908893143d5],[0x3900000000000000000000000000000000000000000000005d522b83249c8],[0x5dba7732c148],[0x79f3e7cf9f27831434d],[0xf79f3e7cf9f27831c34d],[0xde7cf9f27832424e]] else [[0x3cf9f27832c1cf],[0x6f3e7cf9f2783342ce],[0xf79f3e7cf9f27833c34d],[0x4e5562000000000f21e43c8790f2b834454e],[0x7dfa7935c156]])) ((y - (8)).toNat % 8) []

private def profileXm31 (y : ℤ) : List ProfileRun :=
  if y < 7 || 28 < y then [] else List.getD (if y < 15 then [[0xcc783180d3],[0x8066cd980000000066cc7831054b],[0xcd980000000066cc783084cb],[],[0x2eddba773181c7],[0xaeddba773181c7],[0x1b797112a8000000570108000000000000000000000000000000000df2c82f89c8],[0x4509090909090908892f83d4]] else (if y < 23 then [[0x6d09090909090908892f83d4],[0x6d09090909090908892f83d4],[0x4509090909090908892f83d4],[0x1b797112a8000000570108000000000000000000000000000000000df2c82f89c8],[0xaeddba773181c7],[0x3c8790f21e43c8790f200000000df2b82f85c8],[0xfbcf9f3e7cf9f2783003cc],[0xef3e7cf9f2783082cd]] else [[0xbcf9f2783101ce],[0xcf3e7cf9f2783182cd],[0xf79f3e7cf9f27832034d],[0x1e5998000000000790f21e43c879000000003a4bb0b83287c8],[0x80013955887d00000000000000000000000000000028a97cb833c848],[0xfa783540d6]])) ((y - (7)).toNat % 8) []

private def profileXm30 (y : ℤ) : List ProfileRun :=
  if y < 7 || 27 < y then [] else List.getD (if y < 15 then [[0xcd980000000000cc782fc4cb],[0x2052a4c080000000000000000cc30053400000000000103926d4a0c8ad08ca],[0x12a4c080000000000000000cc30000000000000000103926cc8acc84b],[0x5dba772fc147],[0xd76eddba77304246],[0x17112a800000000010800000000000000000000000000000052298adf2c82e49c7],[0x4509090801090908892dc3d3],[0x6d09090909090908892dc3d3]] else (if y < 23 then [[0x7d09090909090908892dc3d3],[0x6d09090909090908892dc3d3],[0x4509090801090908892dc3d3],[0x17112a800000000010800000000000000000000000000000052298adf2c82e49c7],[0x2fdce178eab4c9879000000bba91756b7af05c7],[0xfde7cf9f3e7cf9f2782e444b],[0x7b052bc0000000000000000000079326ab5e3ce1bf6b8ad87cc],[0x34f034400000000000000000000001e4c9aad78eb8ae874d]] else [[0x6f3e7cf9f2782fc2cd],[0x7bcf9f3e7cf9f2783043cc],[0x272ab11000003c8790f21e43c8790f20000028a97cb830c7c8],[0x80053955887d0000000000000000000000000001454bede4b831c847],[0x5623e800000000000000000000000000000514a83347c8]])) ((y - (7)).toNat % 8) []

private def profileXm29 (y : ℤ) : List ProfileRun :=
  if y < 6 || 26 < y then [] else List.getD (if y < 14 then [[0xcc782e80d2],[0x201fdc0000000000000000cc0cc0cc0000000000000000cc0ccc82e084a],[0x102059412a4c080000000000000cc30053400000000000103926d4a0c8ab48ca],[0x1fdd7120000000000000000cc0cc0000000000000000cc0ccc82d084a],[0x176eddba772e8246],[0xd2a8e400000000000000000000000000000000000000000ba52298adf2c82d09c6],[0x40001b797112a8e4000057010800000000000000000000000000000098adf2c82c89c7],[0x6509090909090908892c83d3]] else (if y < 22 then [[0x7d09090909090908892c83d3],[0x7d09090909090908892c83d3],[0x6509090909090908892c83d3],[0x40001b797112a8e4000057010800000000000000000000000000000098adf2c82c89c7],[0xd2a8e400000000000000000000000000000000000000000ba52298adf2c82d09c6],[0x3c8790f21e43c8790f2000004c5df2b82c85c7],[0xfb052bd000000000000000003c99355af1e70dfbe2ab8ab87cb],[0x401d07c9e03440000000000000000000000f232655a78e9c2c8ac87cc]] else [[0x64f000000000000000000000000f264d56bc79c2b8ad074c],[0xf3cf9f3e7cf9f2782e83cb],[0x1f81e59980f21e43c8790f21e43c8790f2000b83a4bb0b82f07c7],[0xc005066bfe7963300000f20f20f20f20f20f2000000748bb1018c82f8847],[0x15887d00000000000000000000000000000028a97cb83147c7]])) ((y - (6)).toNat % 8) []

private def profileXm28 (y : ℤ) : List ProfileRun :=
  if y < 6 || 25 < y then [] else List.getD (if y < 14 then [[0xcd980000000000cc782cc4ca],[0x20570d0709d40000000000000cc30053400000000000103926d4a0c8aa08c9],[0x1020570d0709d40000000000000cc30053400000000000103926d4a0c8a988c9],[0x1da94e00000000000000cc0cc0000000000000000cc0cc00052298adf4c82b49c6],[0x1d2ae0000000000000000000000000000000000000000ba52298adf325cc82b49c5],[0x40005b7f7112a800000057010800000000000000000000000052298adf325ac82ac9c6],[0x32001b797112a8e409d857010800000000000000000000000000098adf2c82ac947],[0x7d09090909090908892ac3d2]] else (if y < 22 then [[0x7d09090909090908892ac3d2],[0x7d09090909090908892ac3d2],[0x32001b797112a8e409d857010800000000000000000000000000098adf2c82ac947],[0x40005b797112a800000057010800000000000000000000000052298adf325ac82ac9c6],[0x17100000000000000000f20f20f20f20f20f20f20f252298adf325ac82ac946],[0xfdb812b40000000000000000f20f20f20f20f20f20f20f2c82b47ca],[0x403d07c9e03440000000000000000000f232655a78e9c2bf6c8aa87cb],[0xd07c9e03440000000000000000000f232655a78e9c2c8ab474c]] else [[0x7bcf9f3e7cf9f2782cc3cb],[0xfc272ab11001e43c8790f21e43c8790f21e43da8a97cb82d47c7],[0xc00ce329ca5621000f20f20f20f20f20f20f200051497cde524cc82dc846],[0x272ab10fa00000000000000000000000000028a97cb82f47c7]])) ((y - (6)).toNat % 8) []

private def profileXm27 (y : ℤ) : List ProfileRun :=
  if y < 5 || 25 < y then [] else List.getD (if y < 13 then [[0xcc782b80d1],[0x201b740000000000000cc0cc0cc0000000000000000cc0ccc82b07c9],[0x830404889b74952000000000006603301980cc00000000000cc0660330000000000000350a354d82a8b43],[0x820404889b74955000000000006603301980cc00000000000cc0660330000000000000350a354d82a0b43],[0x1b7b4da0000000000000cc0cc0000000000000000cc0cc52298adf325ec82989c5],[0x1ddab7112a800000057010800000000000000000000052298adf325b6c2c82909c5],[0x22005b797112a8e409d857010800000000000000000000000098adf325ac8290946],[0x1b001b797112a8e409d8570108000000000000000000000000000df2c82908c7]] else (if y < 21 then [[0x7d09090909090908892903d1],[0x7d09090909090908892903d1],[0x1b001b797112a8e409d8570108000000000000000000000000000df2c82908c7],[0x22005b797112a8e409d857010800000000000000000000000098adf325ac8290946],[0x1db797112a80000005701080f20f20f20f20f20f20f252298adf325b6c2c82909c5],[0xfe194f2a80000000000000f20f20f20f20f20f20f20f20f252298adf2c8298946],[0x80f80443994c83f000000000000000001e40f207903c81e40f2079000000000000000031ae1a6d82a0b43],[0x80700443994c83e000000000000000000000f207903c81e40f2000000000000000000031ae1a6d82a8b43]] else [[0x1e4f0000000000000000003c99355af1e70dfbe2ab8a9874a],[0x1f81e59980f21e43c8790f21e43c8790f21e8b83a4bb0b82b87c6],[0xe00d066bfe7963300f20f20f20f20f20f20f20f42e0748bb1018c82c0846],[0x800272ab10fa0000000000000000000000001454bede4b82d47c6],[0xfa782ec0d3]])) ((y - (5)).toNat % 8) []

private def profileXm26 (y : ℤ) : List ProfileRun :=
  if y < 3 || 24 < y then [] else List.getD (if y < 11 then [[0x64c8792c0152],[0x64c8792b0152],[0xd5980000000000d07829c4c9],[0x8102210ca041c000000000003301980cc000000000000006603301a00000000000002120d8294ac3],[0x830c14421940838000000000006603301980cc00000001980cc066033000000000061442429f0d828cb42],[0x208102210ca041e000000000003301980cc00000000000cc06603301985224c63e030a2120d8284ac3],[0x3d9492ae0000000001080cc0000000000000000cc0cc52298adf325d850c827c9c4],[0x2200db7f7112a80009d857010800000000000000000052298adf325b6c2c8274945]] else (if y < 19 then [[0x1b001b797112a8e409d857010800000000000000000000098adf325ac82748c6],[0x7d09090909090908892743d0],[0x7d09090909090908892743d0],[0x7d09090909090908892743d0],[0x1b001b797112a8e409d857010800000000000000000000098adf325ac82748c6],[0x2200db797112a80009d85701080f20f20f20f20f20f252298adf325b6c2c8274945],[0x1fe171d2a80000000001080f20f20f20f20f20f20f20f252298adf325ac827c945],[0x103f01fe9718e4c0000000000000f20f20f20f20f20f20f20f20000000000016a3f72c8284ac3]] else [[0x80f013fd1718724000000000000000001e40f207903c81e40f200000000000000005a8bee6842d828cb42],[0x1e01fe9718e480000000000000f20f20f20f20f20f20f2000000000000000001f72c8294ac3],[0xfc272ab11001e43c8790f21e43c8790f21e43da8a97cb829c7c6],[0xe01ce329ca5621000f20f20f20f20f20f20f20f651497cde524cc82a4845],[0x400b8cce55621f40000000000000000000001454bede4b82b47c6],[0x5623e8000000000000000000000000514a82cc6c7]])) ((y - (3)).toNat % 8) []

private def profileXm25 (y : ℤ) : List ProfileRun :=
  if y < 2 || 23 < y then [] else List.getD (if y < 10 then [[0xc8782b80d2],[0x8004cc5301900000000000000000000000002458f2b82a0746],[0x76460432800000000000000000000035fb26b828c6c6],[0x20170c0000000002fe0cc0cc0000000000000000cc0d6c8280748],[0x218201fdcb8638f000000006603301980cc00000000000cc06603300000000005873dda7bcd8278ac2],[0xc30c15159fdcb86390800000006603301980cc00000001980cc06603300000000005873dda7bcd8270b42],[0x84081fdd7130720000001080cc0cc0cc0000000000cc0cc0cc52298adf761deecc8268a43],[0x4003dfe39432a8e400005701080cc0000000000000000cc52298adf325b6c6c82609c4]] else (if y < 18 then [[0x3200ddab7112a8e409d857010800000000000000000000052298adf325ac8260945],[0x1f001b797112a8e409d857010800000000000000000000000098adf2c82608c6],[0x7d09090909090908892603d0],[0x7d09090909090908892603d0],[0x1f001b797112a8e409d857010800000000000000000000000098adf2c82608c6],[0x3200db797112a8e409d857010800000000000000000000052298adf325ac8260945],[0x4003ddb77112a8e400005701080f20f20f20f20f20f20f252298adf325b6c8c82609c4],[0x83f81db54e6e400000000000f20f20f20f20f20f20f20f20f252298adf946fd3ec8268a43]] else [[0xc0f814d09db4a72305800000000000001e40f207903c81e40f2079000000000000051bba7e60ed8270b42],[0x207801db4a72305000000000000001e40f207903c81e40f2079000000000000051bba7e60ed8278ac2],[0xfc14e40007963300f20f20f20f20f20f20f20f20f20f42e0748bb0c82808c5],[0xfffd066bfe7963300f20f20f20f20f20f20f20f42e0748bb1018c8288845],[0x6009066bfe7963300f20f20f20f20f20f42e0748bb1019480c82907c5],[0x5621f400000000000000000000000028a97cb82ac6c6]])) ((y - (2)).toNat % 8) []

private def profileXm24 (y : ℤ) : List ProfileRun :=
  if y < 2 || 22 < y then [] else List.getD (if y < 10 then [[0x53032000000000000000000000000048aa82986c6],[0x8014cc530190000000000000000000000122c79d5ab8280745],[0xbccec8c186a0000000000000000095b5fb26b826c6c6],[0x2041da94d8c080000000d40cc0cc0000000000000cc0d0256000000001cb8c82649c3],[0x10c30a678ed4536181000000003301980cc06600000000cc06603301a00000004fa3972588d825cac2],[0x30c30a678ed4536182000000003301980cc06600000000cc066033019852458c4fa3972588d8254ac2],[0x4207dda94e0e460000001080cc0cc0000000000cc0cc0cc52298adf53e9cb8c824c9c3],[0x3201ddb17172a8e409d85701080000000000000000cc52298adf325b6c4c8244944]] else (if y < 18 then [[0x1f005b7f7112a8e409d857010800000000000000000052298adf325ac82448c5],[0xf801b797112a8e409d857010800000000000000000000098adf2c8244846],[0x7d09090909090908892443cf],[0xf801b797112a8e409d857010800000000000000000000098adf2c8244846],[0x1f005b797112a8e409d857010800000000000000000052298adf325ac82448c5],[0x3201db857112a8e409d85701080f20f20f20f20f20f252298adf325b6c2c8244944],[0x43fc1b812b4e400000001080f20f20f20f20f20f20f20f252298adf3263b0ac824c9c3],[0x307e0a450dc04ac13c800000000001e40f207903c81e40f207903c800000000048eb6163dad8254ac2]] else [[0x103c0a450dc04ac13c000000000001e40f207903c81e40f2079000000000000048eb6163dad825cac2],[0x1f81b812b09e05621000f20f20f20f20f20f20f20f20f20f651497c001b0ac82649c3],[0xfffce329ca5621000f20f20f20f20f20f20f20f651497cde524cc826c844],[0x300d29ae329ca5621000f20f20f20f20f20f651497cde524cc82747c5],[0x9caac43e800000000000000000000028a97cb828c6c6]])) ((y - (2)).toNat % 8) []

private def profileXm23 (y : ℤ) : List ProfileRun :=
  if y < 2 || 22 < y then [] else List.getD (if y < 10 then [[0x5301900000000000000000000000002458f2b82786c5],[0xc01700998a60338000000000000000000122c79d5ab8260745],[0x8012a40009985362fe0cc0000000000000000d648a8f2d5ac82507c5],[0x230406dd25489d40000bf81980cc066000000000006603301ac00000046d350a354d82489c2],[0xc71852226dd25489da00003301980cc06603300000cc066033019800000046d350a354d8240a42],[0xc61852226dd2554c0a00004201980cc06603300000cc06603301985224c746d350a354d8238a42],[0x2207db7b4dae409d85701080cc0cc0000000000cc0cc52298adf325fa84c8230943],[0x1b01ddab7112a8e409d857010800000000000000052298adf325b6c2c82288c4]] else (if y < 18 then [[0xf805b797112a8e409d857010800000000000000000098adf325ac8228845],[0x7c01b797112a8e409d8570108000000000000000000000df2c82287c6],[0x7c01b797112a8e409d8570108000000000000000000000df2c82287c6],[0xf805b797112a8e409d857010800000000000000000098adf325ac8228845],[0x1b01db797112a8e409d85701080f20f20f20f20f252298adf325b6c2c82288c4],[0x23ffd94f2a8e409d85701080f20f20f20f20f20f20f252298adf32618d6c8230943],[0xc3f8510e65320fc9d800000001e40f207903c81e40f207903c81e45224c8401b1ae1a6d8238a42],[0xc1f0510e65320f87ae00000000000f207903c81e40f207903c8000000000401b1ae1a6d8240a42]] else [[0x21f8065320f87ac19803c81e40f207903c81e40f207903c81e82e03a4401b1ae1a6d82489c2],[0xfffd07cbfe7963300f20f20f20f20f20f20f20f42e0748bb1018c8250844],[0x7019066bfe7963300f20f20f20f20f20f42e0748bb1019480c82587c4],[0x8009caac43e80000000000000000001454bede4b826c6c5],[0xfa782840d0]])) ((y - (2)).toNat % 8) []

private def profileXm22 (y : ℤ) : List ProfileRun :=
  if y < 2 || 21 < y then [] else List.getD (if y < 10 then [[0x998a603200000000000000000000002458f2b82586c5],[0x300ce009985300d200000000000000000048a8f2d5b1c2c8240744],[0x1021941070bcc7643060d40cc0000000000000d02566beb26001850c82348c3],[0x1186288432810703d000001a80cc066033000000006603301a02560003e030a2120d822c9c2],[0xc738d10865020e07a800003301980cc06603301980cc06603301a06b07c061442429f0d8224a41],[0x3187e88432810784ef00002100cc06603300000cc06603301985224c63e030a2120d821c9c2],[0x1b03d9492aee409d85701080cc0000000000cc0cc52298adf325d850c82148c3],[0xf80db7f7112a8e409d857010800000000000052298adf325b6c2c820c844]] else (if y < 18 then [[0x7c01b797112a8e409d857010800000000000000098adf325ac820c7c5],[0x7d090909090909088920c3cd],[0x7c01b797112a8e409d857010800000000000000098adf325ac820c7c5],[0xf80db797112a8e409d85701080f20f20f20f252298adf325b6c2c820c844],[0x1bffd71d2a8e409d85701080f20f20f20f20f20f252298adf325b6cac82148c3],[0x63fc5fe9718e4c9d80001080f20f20f20f20f20f20f20f252298adfb6a3f72c821c9c2],[0xc3f0cff45c61c9057c00000001e40f207903c81e40f207903c80000006e95a8bee6842d8224a41],[0x21f85fe9718e485781000f20f20f20f20f20f20f20f20f20f6514dd36a3f72c822c9c2]] else [[0xfffd718e489ca5621000f20f20f20f20f20f20f20f651497cde56a2c82348c3],[0x381d29ae329ca5621000f20f20f20f20f20f651497cde524cc823c7c4],[0x402e333955887d00000000000000001454bede4b824c6c5],[0x5623e80000000000000000000514a82645c6]])) ((y - (2)).toNat % 8) []

private def profileXm21 (y : ℤ) : List ProfileRun :=
  if y < 1 || 20 < y then [] else List.getD (if y < 9 then [[0xc8782500cf],[0x800998a60320000000000000000000122c79d5ab82386c4],[0x380d034bcc7643020ca0000000000000002566beb26f8ec8224744],[0x1304170ce3c9985362fe0cc0cc0000000000cc0d648a8f2d5b61deecc82188c2],[0x338c47f72e18e3c2b90bf81980cc06603300000cc06603301ac0006a65873dda7bcd82109c1],[0xe738d4567f72e18e423d104201980cc06603301980cc06603301985266a65873dda7bcd8208a41],[0x330fdfdd7130729d85701080cc0cc0cc0000cc0cc0cc52298adf761deecc8200942],[0x1f03dfe39432a8e409d85701080cc0000000000cc52298adf325b6c6c81f88c3]] else (if y < 17 then [[0xf80ddab7112a8e409d857010800000000000000052298adf325ac81f8844],[0x7c01b797112a8e409d857010800000000000000000098adf2c81f87c5],[0x7c01b797112a8e409d857010800000000000000000098adf2c81f87c5],[0xf80db797112a8e409d857010800000000000000052298adf325ac81f8844],[0x1f03ddb77112a8e409d85701080f20f20f20f20f252298adf325b6c8c81f88c3],[0x33ffddb54e6e409d85701080f20f20f20f20f20f20f252298adf946fd3ec8200942],[0x38fe3673f681800000000009a11db45390c1615c000003c80f203c80f203c80f203c80f203c85282e7946e74fa60ee8208cc1],[0x18fc2673f681800000000000001db45390c140d180f203c80f203c80f203c80f203c80f203d02e02e7946e74fa60ee8210cc1]] else [[0x1fff94e4c147963300f20f20f20f20f20f20f20f42e0748bb146fd3ec82188c2],[0x7ff9066bfe7963300f20f20f20f20f20f42e0748bb1019480c82207c3],[0x1809066bfe7963300f20f20f20f42e0748bb1019480c82286c4],[0x15887d000000000000000000028a97cb82445c5]])) ((y - (1)).toNat % 8) []

private def profileXm20 (y : ℤ) : List ProfileRun :=
  if y < 1 || 29 < y then [] else List.getD (if y < 17 then (if y < 9 then [[0x530320000000000000000000048aa82305c5],[0x402e013314c0640000000000000000122c79d5ab82186c4],[0x381d4d9034bcc7643060d40000000000002566beb26f8f3f6c82047c3],[0x9865da94d8c087643060d40cc0cc0000000cc0d02566beb273e9cb8c81fc8c2],[0x19ce699e3b514d86040d001a80cc06603301980cc06603301a025658c4fa3972588d81f49c1],[0x39cfe99e3b514d860815d82100cc06603301980cc066033019852458c4fa3972588d81ec9c1],[0x1f87dda94e0e469d85701080cc0cc0000cc0cc0cc52298adf53e9cb8c81e48c2],[0xf81ddb17172a8e409d85701080000000000cc52298adf325b6c4c81dc843]] else [[0x7c05b7f7112a8e409d857010800000000000052298adf325ac81dc7c4],[0x3e01b797112a8e409d857010800000000000000098adf2c81dc745],[0x7c05b797112a8e409d857010800000000000052298adf325ac81dc7c4],[0xf81db857112a8e409d85701080f20f20f20f252298adf325b6c2c81dc843],[0x1fffdb812b4e409d85701080f20f20f20f20f20f252298adf3263b0ac81e48c2],[0x73fcd942d7d32a6800000024506e012b0279057004200f203c80f203c80f203c80f203c8522264923a6c2a3dae81ecc41],[0x40c7e37243942d7d32a6800000024506e012b0278011403c80f203c80f203c80f203c80f203c80f625a923a6c2a3dae81f4cc1],[0x3fff650a000000000000000001b804ac09e0158810003c80f203c80f203c80f203c80f6145097c48e9b0ae81fcbc2]]) else (if y < 25 then [[0x3ffd2b0e329ca5621000f20f20f20f20f20f651497cde524cc82047c3],[0xc0d29ae329ca5621000f20f20f20f651497cde524cc820c6c4],[0x272ab10fa000000000000000028a97cb82245c5],[],[],[],[0x7cf87928414e],[0x7cf87929c14e]] else [[],[],[],[0x59b2782fc149],[0x59b278318149]])) ((y - (1)).toNat % 8) []

private def profileXm19 (y : ℤ) : List ProfileRun :=
  if y < -5 || 29 < y then [] else List.getD (if y < 11 then (if y < 3 then [[0x62c4792a014e],[0x723393e80000000000000000000000000000000000052c03100000000000000000000000000000000000000000000000000000000000000000000000001b8efb72e82892b7],[0xf0e1d6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b1784ec832d2b7],[],[],[],[0x14c06400000000000000000002458f2b82105c4],[0x1808e009985300ce00000000000000048a8f2d5b1c2c81f86c3]] else [[0x78392a4e009985362fe0cc0000000000d648a8f2d5b1c3a84c81e87c2],[0x6e3264ff5f1800000000000001b744a909d414d82fe03300cc033000003300cc035848a23c91b46a12354e81e0bc1],[0xef7364ff5f1800000000009111b744a909da0ce80cc03300cc03300cc03300cc03300d623911b46a12354e81d8bc1],[0xee7f4889b749553028ae010806603301980cc06603301985224c746d350a354d81d0941],[0xf87db7b4dae409d85701080cc0cc0000cc0cc52298adf325fa84c81c8842],[0x7c1ddab7112a8e409d857010800000000052298adf325b6c2c81c07c3],[0xf81673770cd12e0000000000000000000000000000042010804201080420108042000000000000001f92a18b132e9188cc4],[0xf81673770cd12e0000000000000000000000000000042010804201080420108042000000000000001f92a18b132e9188cc4]]) else (if y < 19 then [[0x7c1db797112a8e409d85701080f20f20f252298adf325b6c2c81c07c3],[0xfffd94f2a8e409d85701080f20f20f20f20f252298adf32618d6c81c8842],[0xefff62d7567c866ecb8000887194c41f89d815c010803c80f203c80f203c80f203c85222641006635a1a6e81d0bc1],[0x30e7f301c03e2d7567c866ecb8000887194c41f07ae04200f203c80f203c80f203c80f203c80f41cd9006635a1a6000000000000017d6ec92e81d8f3b],[0x7ffe01c03e2d756780000000000000194c41f07ac0cc00f203c80f203c80f203c80f203d02e01d21006635a1a6000000000000017d6ec92e81e0f3b],[0x7ff907cbfe7963300f20f20f20f20f20f42e0748bb10198d6c81e87c2],[0x1c19066bfe7963300f20f20f20f42e0748bb1019480c81f06c3],[0x80272ab10fa00000000000001454bede4b82045c4]] else (if y < 27 then [[0xfa7821c0cd],[],[0x7cf87924c14d],[0x15807c000000000000000000028997ab82645c4],[0x8013915807c000000000000000000028997ab827c644],[0xf87829c0ce],[],[0x2cd9b2782c41c8]] else [[0x2cd9b2782e01c8],[0xacd9b2782fc1c8],[0xb2783180c9]]))) ((y - (-5)).toNat % 8) []

private def profileXm18 (y : ℤ) : List ProfileRun :=
  if y < -8 || 28 < y then [] else List.getD (if y < 8 then (if y < 0 then [[0x54d1ca00000000000000000000000000000000000000000000000000000000000035ef8cb8314d3c],[0x54d1ca00000000000000000000000000000000000000000000000000000000000035ef8cb82fcd3c],[0xc4782a00ce],[0x1000001b7280000000000000000000000000000000000099414b00c4000000000000000000000000000012108ec00000000000000000000000000000000000000770ae8281237],[0x8000000013fb57232c9f55f08000000000000000000000000000000000052c018800000000000000000000000000000012104760000000000000000000000000000000000c205b8ebdb988aaf8269336],[0x1da6e96370a8000000000000000000000000000000014b00c4000000000000000000000000000000000000000000000000000000000000000000656bca8ffdae8251237],[],[]] else [[],[0x2662980c800000000000000002458f2b81f05c4],[0xc0d268e009985300d200000000000048a8f2d5b1c2c81d86c3],[0xf0f62ca00000000000000000194041c0bcc1d9030603500cc000000003402561af8b263e39850e81ccac2],[0x10373b70038b2d5932168000000221065010701e8030603500cc03300cc03300cc03402561af8f806142120e81c4bc1],[0xefff62cb564c85a0000000884194041c07a804380cc03300cc03300cc03300cc03406b03e0185084829f2e81bcbc0],[0x3f9fa210ca041e13bc57008403301980cc06603301985224c63e030a2120d81b48c1],[0x7c3d9492aee409d85701080cc0000cc0cc52298adf325d850c81ac7c2]]) else (if y < 16 then [[0xf83673770cd12f18a80000000000000000000000000438108042010804201080420000000125a6caa3fab32b59ae916ccc3],[0x6007c0723b9cddc3344bc62a000000000000000000000000010804201080420108042010800000000001b2a8feaccae9174cc4],[0xf83673770cd12f18a8000000000000000000000000042010804201080420108042055a270925a6caa3fab32b59ae916ccc3],[0x7ffd71d2a8e409d85701080f20f20f20f252298adf325b6cac81ac7c2],[0x1fffd828d36b18cb8faaf09fe85c60e4c276057004200f203c80f203c80f203c85222628dfa5a89f72e81b4b41],[0x71dfee06ddb828d36b18cb8faaf09fe85c60e4815f010803c80f203c80f203c80f203c80f214a8dd25a89f72a1180000004fef749ea5ee81bcebb],[0x207ffe05b76e0a34dac63200000007fa1718392057804000f203c80f203c80f203c80f203d851437496a27dc800000000013fbdd27a97f796e81c4f3a],[0x1ffe018288000000000000000005c60e48272856204000f203c80f203c80f203d851425f0de45a88000000000000000000006a5ee81cce3b]] else (if y < 24 then [[0xe1d29ae329ca5621000f20f20f20f651497cde524cc81d46c3],[0x40b8cce55621f400000000001454bede4b81e45c4],[0x5623e800000000000000514a81fc4c5],[0x7cf87921414c],[0x2b00f8000000000000000028997ab822c544],[0x802722b00f8000000000000000028997ab82445c4],[0x8053915807c0000000000000000144cbdde2b825c643],[0x5603e00000000000000000000512a827c5c4]] else [[0x166cd9b27828c247],[0x6d5edde0000000000000000000000000000002c81640b20590000000000000000000000000000066b7c2ad82a8d3c],[0x180068f6baa0000000000000000000000000000002c81640b205900000000000000000000000000000624f9f6d82c4d3c],[0xacd9b2782e01c8],[0x59b2782fc148]]))) ((y - (-8)).toNat % 8) []

private def profileXm17 (y : ℤ) : List ProfileRun :=
  if y < -9 || 27 < y then [] else List.getD (if y < 7 then (if y < -1 then [[0x300e000000000000000000000000000000000030018000000000000000000000000000000000003500d82c8cbc],[0x10000013b12c90a97200000000000000000000000000000000018006000000000000000000000000000000000002e64dcd4004e82acdbb],[0xa9a39400000000000000000000000000000000000000000000000000000000035ef8cb82dccbc],[0x300f39f000000000000014b01880000000000000000000000000000024200000000000000005863500d8280cbc],[0x8020007b02db95824800000000000000000000000000000000009940a5803100000000000000000000000000012104760d540000000000000000000000000000000001a74bb858442f82612b6],[0xc008000067f6ae46593eabe14a8a0000000000000000000000000009940a58031000000000000000000000000000121047600000000000000000000000000000053cac205b8ebdb988aaf82492b6],[0x769ba58dc2b3bc8000000000000000000000000000052c031000000000000000000000000012108ec000000000000000000000000000160ce56bca8ffdae82311b7],[0x6dcb8248000000000000000000000000000000014b00c4000000000000000000000000000000000000000000000000000000000000001a74f70ae82190b8]] else [[],[0xc8781e80cc],[0x802662980c80000000000000122c79d5ab81d05c3],[0x1c19034bcc7643020ca0000000002566beb26f8f3f6c81bc6c2],[0x1f1e01b73e0974d780000000000000170c38f099814d82fe03300cc00000cc035848a23c8d5a5871eec00000000000001727e9d6e81b0e3b],[0xc3fbb01b73e0974d7c626e3b80007f7170c38f05720bf80cc03300cc03300cc03300d61228d4c5871eec9ef80000000001727e9d6e81a8e3b],[0x3fffd825d35f189b8eeaed9fdc5c30e421e8810803300cc03300cc03300cc0330526353161c7bb27bee81a0b40],[0xfcfdfdd7130729d85701080cc0cc0cc0cc0cc52298adf761deecc8198841]]) else (if y < 15 then [[0x7c3df4ff0078b3d5960000000000000000012aa38f89d81e905700cf01080c000001da0df25239b2a871a866e8970c42],[0x601f060005e91adb73c963b7bfb97006000000000000000000076a8b8812a81c8027602b80108000000000000522131437c892d0000000000000000000000000000000000000271c55eebb48f8191336],[0x601f060005e91adb73c963b7bfb9700600000000000000000006de0b8812a81c8027602b80108000000000000522131437c892d0000000000000000000000000000000000000271c55eebb48f8191336],[0x7c3df4ff0078b3d59600000000000000000107e30309d81e905700cf01080c9855a1e38df25239b2a871a868e8970c42],[0x3fff5e6f44dc3fedb1a98e76d14e639009d815c010803c80f203c80f203c85222628df851b9d3ee8198ac1],[0xf7fff81ae9de6f44dc3fedb1a98e76d14e4305857004200f203c80f203c80f203c80f214a0b9e51b9d3e9848001020cdbb6bce82ae81a0e3b],[0x61fff836ba779bd1370ffb6c60001db45390c140d180f203c80f203c80f203c80f203d02e02e7946e74fa612000408336edaf3a0af562e81a8eba],[0xfff006ba779bd136000000000000005390c141e5833003c80f203c80f203c80f40b807482ec146e74f800000000000005af3a0af562e81b0eba]] else (if y < 23 then [[0x1ff9066bfe7963300f20f20f20f42e0748bb1019480c81b86c2],[0x609066bfe7963300f20f42e0748bb1019480c81c05c3],[0x5621f4000000000000028a97cb81dc4c4],[0x5601f0000000000000028997ab81f44c4],[0x80000724194200000000000000000000000000000000272056003e000000000000000000144897a00000000000000000000000000000000001bb17bfce820d0b8],[0x808006dd982800000000000000000000000000000000272056003e000000000000000000144897a37880000000000000000000000000000001a977794e82250b8],[0xc05c62722b00f80000000000000144cbdde2b823c643],[0x2722b00001642c8590b216c004bdde2b82545c3]] else [[0x36af6ef0000000000000000000000000002c81640b205902d0000000000000000000000000066b7c2ad8270cbc],[0xe00347b5d50000000000000000000000000002c81640b205902c80000000000000000000000000624f9f6d828ccbc],[0x10030013b16c91a976000000000000000000000000000002c80b202c80b200000000000000000000000000000002ef2df0c092e82a8dbb],[0x40030120000000000000000000000000000000001640b205900000000000000000000000000000000358ed82c4cbc],[0x59b2782e0148]]))) ((y - (-9)).toNat % 8) []

private def profileXm16 (y : ℤ) : List ProfileRun :=
  if y < -10 || 26 < y then [] else List.getD (if y < 6 then (if y < -2 then [[0x18482c80c8],[0x10006d56dda00000000000000000000000000000006003001800000000000000000000000000000000659bb9cd82acd3b],[0x80000171bf00f39f00000000000000000000000000006003001800000000000000000000000000000b0c6a03dd0d8290d3b],[0x2000004ec4b242a5ca0a20000000000000000000000000018006001800000000000000000000000000009652e64dcd4004e8274d3b],[0x18079cfbcdc0000000000a580c40000000000000000000000000024223b00000000008d85863500d8260c3c],[0x1804000f605b72b049535a00000001a3b2ba6000000000000dfc132814b00620000000000000000000000012104760d540000000000000006130e5a00000000b935a74bb858442f8241236],[0xe0080401cfed5c8cb27d57c29514f5480000000000000000000000132814b00620000000000000000000000012104760d540000000000000000000000234953cac205b8ebdb988aaf8229236],[0x200400005da6e96370acef306e800000000000000000000099414b00c400000000000000000000012108ec0000000000000000000000004afb60ce56bca8ffdae8211137]] else [[0x1b72e0934d68000000000000000000000000000052c031000000000000000000000048423b00000000000000000000000000005c9ba74f70ae81f9038],[0x62c4791e014b],[0x5303200000000000000048aa81c84c4],[0x40b804cc5301900000000000122c79d5ab81b05c3],[0x70e0179880000000000000000053610342f307640c180d4000000009586be2c98f8e4fd80000000000000000000067a2e819cd3b],[0x81f3e05ae6de6344ac3f2000000076a14d830207640c180d403300cc03300d009586be2c993e872e0000000000134cda6b9e8f4dae8194e3a],[0x1c7ffe06b9b798d12b0fcb6baa609da85360c080d000d403300cc03300cc03300d00958b184fa1cb896280000004d3369ae7a2e818cdbb],[0x7fff5e6344ac3f2daea98276a14d8304057604200cc03300cc03300cc03305242c613e872e258ae8184ac0]]) else (if y < 14 then [[0x1f9f6dd3826d3652168000000000000012a430407aa15c033c042030014d076826710265b09d60962308ce8958bc1],[0x603e1c0015b6e792c76f7f72e00d8268000000000000000ed81716255039004ec0570021000000660522131437c892d16c40000000000000000000000000000011a0a71c55eebb48f8175236],[0xf01f040035e91adb73c963b7bfb97006c1340000000000000006df8b8812a81c8027602b8010800000000291098a1be449680000000000000000000000000000000008d0538e2af75da4cab4f8175335],[0x603e1c0015b6e792c76f7f72e00d8268000000000000000dc21710255039004ec0570021003c80790522131437c892d16c20000000000000000000000000000011a0a71c55eebb48f8175236],[0x1fff6dd3826d36318dbb2ec0aa526688907c27907a415c033c0420326156878e27090265b09d5e900aedee8958bc1],[0x1ffffe0697370ecf03072b4929d69b804ac09e415c010803c80f203c80f203c80f2148899248e9b0a8f7b116f93cb8762fe5f6e8184dbb],[0xe3fff1da5cdc3b3c0c1cad24a75a6e012b0278011403c80f203c80f203c80f203c80f625a923a6c2a3dec45be4f2e1d8bf97df32ee818ce3a],[0x81ffe05a5cdc3b3c0c1ca00000006e012b0278056204000f203c80f203c80f203d851425f123a6c2800000000012e1d8bf97df32ee8194e3a]] else (if y < 22 then [[0x7fe0170e8000000000000000004ac0e32272856204000f203c80f203d851425f0de449300000000000000000000065f6e819cd3b],[0x30d29ae329ca5621000f20f651497cde524cc81a45c3],[0x9caac43e8000000000028a97cb81bc4c4],[0x809c8ac03e0000000000028997ab81d44c4],[0x102001c9065095f4000000000000000000000000000009c815800f800000000000000144897a3788000000000000000000000000000618dbb17bfce81ed038],[0x801810013d886dd8c1414da00000000000000000000000000038c04e4056001f000000000000000014484bd0de2000000000000000000000000000000ba49a973bca84ccf8205137],[0x303001a5c0000000000000000000000000000000038c09c815800fe02c80b202c80b6144897a378924a0000000000000000000000000000000732ce821d038],[0x1b57b77800000000000017f879419602c81640b205902d05bc7465d7000000000000000066b7c2ad8238c3c]] else [[0x7801a3daeac5b4000000000000000000002c81640b205902c816c0000000000000000000a15e24f9f6d8254c3c],[0x200e004ec5b246a5da0a600000000000000000000002c80b202c80b202c8000000000000000000000000988aef2df0c092e8270d3b],[0x80180171c70133a10000000000000000000000000002c81640b205900000000000000000000000000b2feb1fe5ed828cd3b],[0x10006d5edde0000000000000000000000000000002c81640b20000000000000000000000000000000066b7c2ad82a8d3b],[0x59b2782c4147]]))) ((y - (-10)).toNat % 8) []

private def profileXm15 (y : ℤ) : List ProfileRun :=
  if y < -10 || 25 < y then [] else List.getD (if y < 6 then (if y < -2 then [[0x198482ac147],[0x40034775d300000000000000000000000000000003001800c000000000000000000000000000006133968d8290cbb],[0x200c00b6ab6ed94280000000000000000000000006003001800c00000000000000000000000000a7f659bb9cd8274cbb],[0x300001b8df8079cfbcdc0000000000000000000006003001800c000000000000000000000011b0b0c6a03dd0d8258cbb],[0x4000013b12c90a97282880000000bc81d802f800000180060018006000000006b82c8000000000009652e64dcd4004e823ccbb],[0x180c001ec0b6e56092a6b518880003476574c8b5800000001bf8265029600c6000000000000000000012104760d542378000000027c86130e5a00004f62b935a74bb858486f82211b6],[0xf01808079fdab91964faaf852a29ea93476574c000000000001bf8265029600c4000000000000000000012104760d540000000000000006130e5a234953cac205b8ebdb988aaf82091b6],[0x60080803769ba58dc2b3bcc1bad20800000000000000000265052c03100000000000000000012108ec355000000000000000000f70cafb60ce56bca8ffdae81f10b7]] else [[0x400006dcb824d35b188800000000000000000000099414b00c400000000000000000048423b00000000000000000000000013d8dc9ba74f70ae81d8fb8],[0x64fb5f08000000000000000000000000000052c03100000000000000000012108ec0000000000000000000000000001840ee3ae81c0eb9],[0x53019000000000000002458f2b81a84c3],[0x608e009985300ce00000000048a8f2d5b1c2c81905c2],[0x3c700696770bcef6000000000000004a90e0026605360bf80cc00000d612288f235691c26a100000000000000583795bf2a6e8180dba],[0x187ef83696770bcef706fb4860001b744a909d414d82fe03300cc03300cc035848a23c91b46a123560003dc72bfd83795bf2a6e8178dba],[0x3dfff81a59dc2f3bdc1bed21a74e6dd12a4276833a03300cc03300cc03300cc03588e446d1a848d58000f71caff60de56ee8170d3b],[0xfffdda9696770bcef706fb4869d39b744aa8c0a15c010803300cc03300cc033052226391b46a12356e8168b40]]) else (if y < 14 then [[0x607cf80099e314edec2b5cf5c349dec0000000000036f4536872009d80ae0042006600cc019814884c50df224bc6a100000000000000000000000f2622274c04a774f81610b7],[0x781f1c00cbd235b6e792c76f7f72e00d826a897000000000000ed51710255039004ec057002100000291098a1be44968b61000000000000000000000000003ecc8d0538e2af75da4cab4f81592b5],[0x781f1c00cbd235b6e792c76f7f72e00d826a897000000000000dbc1710255039004ec0570021003c8291098a1be44968b61000000000000000000000000003ecc8d0538e2af75da4cab4f81592b5],[0x607ff80099e314edec2b5cf5c3299a4fe5992f2526329c4aa072009d80ae0042007900f201e414884c50df224c063580000000000000000000000f2622274c04a774f81610b7],[0xffffe076a39d0da07333bf96c97a526653107e276057004200f203c80f203c80f2148899040198d686aaee2f06c9535a2e55ce8168dbb],[0x1efffcf673f681cccefe5b25e949994c41f07ae04200f203c80f203c80f203c80f41cd9006635a1aabb8bc1b254d68b8f0f0fae8170dba],[0x187ff83673f681cccefe5b25e000194c41f07ac0cc00f203c80f203c80f203d02e01d21006635a1aa0003c1b254d68b8f0f0fae8178dba],[0x3ff00673f681ccce0000000000000041f0bfe1e5833003c80f203c80f40b807482ec101863580000000000000568b8f0f0fae8180dba]] else (if y < 22 then [[0x719066bfe7963300f20f42e0748bb1019480c81885c2],[0x809caac43e800000001454bede4b819c4c3],[0x10400697170e000000000000000000000000000009c815800f80000000000051225e8de2000000000000000000000000000197d732ce81b4eb9],[0x60800724194257d12a60000000000000000000000e30272056003e00000000000144897a3788000000000000000000000001515618dbb17bfce81ccfb8],[0xc01830067b10dbb182829b446300000000000000000000000071809c80ac003f805900b2016c14484bd0de2249400000000000000000000004fecba49a973bca84ccf81e50b7],[0x1c180074759cf5a040000000dabadde000000000010642ff07940cb00b202c80b202d02de1d18bae40580000000000000335af0a800000063c1c3e7e30e82010b7],[0x3e00d1ed7562da00000000009c82b003f81640b205902c816c5124bd3788000000000a15e24f9f6d821cbbc],[0x403c013b16c91a97682980000000000000000002c80b202c80b202c80b4000000000000000000000988aef2df0c092e8238cbb]] else [[0x300e01b8e38099d0bce4000000000000000000002c81640b205902c800000000000000000011f7b2feb1fe5ed8254cbb],[0x200c00b6af6ef9438000000000000000000000002c81640b205900000000000000000000000000aa2e6b7c2ad8270cbb],[0x400347b5d50000000000000000000000000000001640b205900000000000000000000000000000624f9f6d828ccbb],[0x59b2782a8147]]))) ((y - (-10)).toNat % 8) []

private def profileXm14 (y : ℤ) : List ProfileRun :=
  if y < -10 || 24 < y then [] else List.getD (if y < 6 then (if y < -2 then [[0x19848290146],[0x2001921a5c80000000000000000000000000003001800c000000000000000000000000000005ccb77ed8274c3b],[0x803005a3bae9c5ac0000000000000000000000003001800c006000000000000000000000009f26133968d8258c3b],[0xc0700db55b76ca15c3a0000000000000000006003001800c00600000000000000000001096a7f659bb9cd823cc3b],[0xc0000dc6fc03ce7de6eacf000132852c063006003001800c00600004844763550001a911b0b0c6a03dd0d8220c3b],[0x43818203c686b96bcbd449a1f73b126484a5c905117d220602f203b002f80030006000c00180034094035c0b201f100000e6225945cc8dcd20024d2eb4cd9e7ba8d8484f8205136],[0xf818181f3fb57232c9f55f0a5453d5268ecae9916b0000000037f04ca052c018c00000000000000012104760d542378000000027c86130e5a234953cac205b8ebdb988eef81e9136],[0xe030201dda6e96370acef306eb482ae98000000000037f099414b00c40000000000000012108ec355000000000000003098f70cafb60ce56bca8ffdae81d1037]] else [[0x20081005b72e0934d6c622e3a800000000000000000265052c03100000000000000048423b0d5400000000000000000422b3d8dc9ba74f70ae81b8f38],[0x4000193ed7c32a2800000000000000000000099414b00c40000000000000012108ec00000000000000000000000053cb840ee3ae81a0e39],[0x998a6032000000000002458f2b81884c3],[0x186015f180000000000000000049a0e0026605300348000000048a23c8d5a4708000000000000000000006106e8170c3b],[0x2079e059ccd9fb330bf8a000000065010702f307640c180d403300d009586be2c98f8e61400000000001232d6038cef072e8164d3a],[0x38fff1d9ccd9fb330bf8ac94a51a65010701e8030603500cc03300cc03402561af8f806142122b96bb93232d6038cef072e815cd3a],[0x7ffff0673367eccc2fe2b252946994041c07a804380cc03300cc03300cc03406b03e01850848ae5aee4c8cb580e33ae8154cbb],[0x61fff00430776a2ce7167ea6613f8a64a49468ca0107813bc15c008400cc01980330066052213183e00c282122000000000000000cab9d32421a93a0f814cf38]]) else (if y < 14 then [[0x783e780654a799e314edec2b5cf5c329990fe28000000032904ab872009d80ae0042006600cc0a4426286f9125c30a000000000000000000034e27931113a60253bab6e0f8145136],[0xfc1f1803d7a46b6dcf258edefee5c01b04d512e838400000001b7e2e204aa072009d80ae00420291098a1be44968b6100000000000000000000001b8b3ecc8d0538e2af75da4cab4f813d235],[0x783ff80654a799e314edec2b5cf5c32998cf59981522f22e384aa072009d80ae0042007900f20a4426286f9125a2d9400000000000000000034e27931113a60253bab6e0f8145136],[0x7ffff00430776a2ce6d5f5a54d3d6260548bc8b8c0e4c13b015c008400f201e403c80790522131437e8b511f76595ce79a38f55f0cab9d32421a93a0f814cf38],[0x3fffffd942d7d32a6bd62c0aa2f25c60e4815f010803c80f203c80f203c80f214a8dd25a89f76b2bb9e71c7d457863f060e8154d3a],[0x38fff1d942d7d32a6bd62c0aa2f25c60e4815e010003c80f203c80f203c80f61450dd25a89f76b2bb9e71c7d457863eec6e815cd3a],[0x207fe05942d7d32a6bd6200000005c60e48272856204000f203c80f203d851425f0de45a8800000000011c7d457863eec6e8164d3a],[0x1ce015f48000000000000000004a68e32272856204000f203d851425f0de4493000000000000000000000618ee816cc3b]] else (if y < 22 then [[0x42e333955887d000001454bede4b817c4c3],[0x61001a5c5c393c00000000000000000000000e30272056003e0000000051225e8de200000000000000000000000058bd97d732ce8194e39],[0x200c3005c9065095f44a98f5800000000000000000038c09c815800fe02c80b6144897a378924a00000000000000000471d515618dbb17bfce81acf38],[0xe038601cf1b9ae92f36513487f8db116ef0000000000008320bfc0f280cb005900b201680b783a30bae202c000000000000000cd6a0404db8b5e1a0a3ab08298f81c9037],[0x3ff001c9065095f44a98000347aaeaa2da000000038c09c815800fe02c80b202c80b6144897a378924a0000000a15b126e7d8001515618dbb17bfce81e5037],[0x80f804ec5b246a5da0a65f580002ff07940cb00b202c80b202c80b40b787462eb80000001d52988aef2df0c092e8200c3b],[0xc0780dc71c04ce85e72ad1000000000000002c81640b205902c816c0000000000001b1f1f7b2feb1fe5ed821cc3b],[0xc0700db57b77ca1dc3e000000000000000002c81640b205902c800000000000000000010ddaa2e6b7c2ad8238c3b]] else [[0x803005a3daeac5b4000000000000000000000001640b205902c80000000000000000000000a15e24f9f6d8254c3b],[0x2001923a5d8000000000000000000000000001640b2059000000000000000000000000000005de7868d8270c3b],[0x59b27828c146]]))) ((y - (-10)).toNat % 8) []

private def profileXm13 (y : ℤ) : List ProfileRun :=
  if y < -20 || 33 < y then [] else List.getD (if y < 4 then (if y < -12 then [[0x175c65c2c138],[0xc7817400000000000000000000000000000000000000000000000000000000000000000000000000092d430c83eceb8],[0x1d58ea00000000000000000000000000000000000000000000000000000000000000000002eb60b83cce39],[0x1d58ea00000000000000000000000000000000000000000000000000000000000000000002eb60b83b0e39],[0xc7817400000000000000000000000000000000000000000000000000000000000000000000092d430c8384db9],[0x7563a800000000000000000000000000000000000000000000000000000000000002eb60b8364d3a],[0x7563a800000000000000000000000000000000000000000000000000000000000002eb60b8348d3a],[0xc7817400000000000000000000000000000000000000000000000000000000000000092d430c831ccba]] else (if y < -4 then [[0x1d58ea000000000000000000000000000000000000000000000000000000002eb60b82fcc3b],[0x1d58ea000000000000000000000000000000000000000000000000000000002eb60b82e0c3b],[0xc034a180000000000000000000000000001800c0000000000000000000000000000058ef770d8274bbb],[0x800c044e7c0000000000000000000000000001800c006000000000000000000000008d858f777ad8258bbb],[0x201802c90d2e60a20000000000000000000003001800c006000000000000000000000009655ccb77ed823cbbb],[0x180e030000fa6eeb02db960000000000000000000000000000000000000000000034762ba622d61a060000000000000000000000180018001800180018000000000000000000001ef827c83098396800000000000000000000000000000000000000000000e7a6f713067f082219ad],[0x1c1e070000fed6ef6adffed092c126b1ba0000000000000000000000000000000036aa2dda250a1c3a136a0bc8076002f800180018001800180018001a025006b80b200000185c212c29fc32cc3b9c00000000000000000000000000000000bdcacd36dca2ec0efb7b0ae7082059ad],[0x18e0e3000d4fb8b1ed88d35b974b0fbde3334b25c2a9de506e9c6f300e4e7c79b8acf0dfc132814b006300180030006000c001e090823b06aa11c035208d8161835007ba12beac1965aeea32120c9f7a35b658f08ce8cfe10af81e96b0]] else [[0x1f87060fc2ac7cdd98ca0fa71bffb163558e90acec79921297241445f488180bc80ec00be000c00180030006812806b816403e200001cc44b28b991b9a445ea32d7b3b603798311da615d3e1b72ef81cd3b3],[0x7818303c83d2ed35a58ae154ef28374d2095d322d6000000006fe09940a5803180000000000012104760d542378000000027c86130f70a57d5832cad5ca8bfed8d56f81b10b6],[0x60304036dcb824d35b188b8eaaec8000000000037f099414b00c40000000000048423b0d5400000000000000d3cc22b3d8dc9ba74f70ae8198eb8],[0x820064fb5f0ca8af54800000000000000000265052c0310000000000012108ec3550000000000000000011a4d3cb840ee3ae8180db9],[0x40005c2f3bd800000000000000000000099814c00c80000000000048a23c8d5a00000000000000000000160de56ee8168cba],[0xe30062cb564c85a0000000000000040d0bcc1d90302032800009586be2c98f8e4fd80000000000000519b7b4ec0ae8154cba],[0x61f78364ff5f1ca8ef55b01e000170c38f099814d82fe03300cc035848a23c8d5a5871eee000395f1a5d3cf841ee3ee8148cba],[0x7bffcf64ff5f1ca8ef55b01e8b9970c38f05720bf80cc03300cc03300d61228d4c5871eeeb09b95f1a5d3cf841ee3ee8140cba]])) else (if y < 20 then (if y < 12 then [[0xffffc0723d93fd7c72a3bd56c07a2e65c30e421e8810803300cc03300cc0330526353161c7bbac26e57c6974f3e107c187fcce8138db9],[0x78fff03255ec30776a2ce6d5f325473d56603c8b98b89107213b015c008400cc01980330291098a1bec5870f77000000000002af8655ce99210d49d0a30cf8130fb7],[0x7e3e780f2e2ed4a799e314edec2b5cf5c32998cf57180f242c32844aa072009d80ae004200660522131437c892d16c6000000000000000b4b1a713c98889d30129dd5b70c64cf81291b5],[0x7e3e780f2e2ed4a799e314edec2b5cf5c32998cf5696fd21fc2e204aa072009d80ae004200790522131437c892d16c8000000000000000b4b1a713c98889d30129dd5b70c64cf81291b5],[0x7ffff03255ec30776a2ce6d5f2a4353b2e5bec82f8a730e4013b015c008400f201e403c8291098a1bf051b8ea12a7a6f651a12af8655ce99210d49d0a30cf8130fb7],[0xfffffe723b8b6d59f219bb2eb7da0be5390c1615c010803c80f203c80f203c85282e7946e750aa7adecc4eb488e0f5c187fcce8138db9],[0x7bffcf62d7567c866ecbadf682f94e4305034603c80f203c80f203c80f40b80b9e51b9d42a9eb7b313ad2237d6ec92e8140cba],[0x61ff8362d7567c866ecbadf600014e430507960cc00f203c80f203d02e01d20bb051b9d4200037b313ad2237d6ec92e8148cba]] else [[0xff0062d7567c866000000000000004198bfe1e5833003c80f40b807482ec10185200000000000000052237d6ec92e8150cba],[0x620060a34da8000000000000000000000e32272856203f00ac145097c379124c000000000000000000001749ea5ee815ccba],[0xc600697170e4f0107200000000000000000038c09c815800fe02d851225e8de24928000000000000000012e158bd97d732ce8174db9],[0x6038c03700d8b5559d2193b2cb7d000000000004190bfc1e5032c02c80b40b787462eb901600000000000000dec44e94885f59b2479c8e8190eb8],[0x781ff03c83e0ed51a5c2e1c4f008390d2415d522da0000000071809c80ac003f805900b2016c14484bd0de2249400000002856624cf9325c258bccbe9ccb40328e1cf81ad0b6],[0x87fe0802ad94dfc8cc0fab5c03316a559c90c8ecb19232976414c5f588320bfc0f280cb005900b2016402d016f0746175c40580001d524c44bbc9be144e8a4417d636487a4913666475444b7f4f81c93b3],[0x181f03000d5418baad9a537e979110480000000000000000001c7130124e8479c8ad100001390158007f00b2016402c805900b60a2425e86f10000363c8fb965f358e7cbc0000000000000000004a5aa421671b0be6932e1d0f81e56b0],[0x1c1e070000ff1cefb0e044d0d8c16cb2000000000000000000000000000000000036ae2dde250e1c3e136e00000000000000b200b200b200b200b200b4000000000000000018ea21ba2a8a335a3c2a00000000000000000000000000000000be90cdfcdd68ecd4fc410bad082019ad]]) else (if y < 28 then [[0x180e030000fab4eb48dbdc00000000000000000000000000000000000000000000347a2baa22da1a0a0000000000000000000000b200b200b200b200b2000000000000000000001f862856312639f600000000000000000000000000000000000000000000e86cf7d907450821d9ad],[0x201802c91d2ee0a6000000000000000000001640b205902c80000000000000000000000988dde7868d8238bbb],[0x800c05ce84000000000000000000000000000b205902c800000000000000000000008fbdacb866d8254bbb],[0xc054a24000000000000000000000000000b2059000000000000000000000000000005ac7864d8270bbb],[0x1decfc80000000000000000000000000000000000000000000000000000000a8c54b82dcc3b],[0x1decfc80000000000000000000000000000000000000000000000000000000a8c54b82f8c3b],[0xcc21be000000000000000000000000000000000000000000000000000000000000000a21524c8318cba],[0x77b3f20000000000000000000000000000000000000000000000000000000000000a8c54b8344d3a]] else [[0x77b3f20000000000000000000000000000000000000000000000000000000000000a8c54b8360d3a],[0xcc21be000000000000000000000000000000000000000000000000000000000000000000000a21524c8380db9],[0x1decfc8000000000000000000000000000000000000000000000000000000000000000000a8c54b83ace39],[0x1decfc8000000000000000000000000000000000000000000000000000000000000000000a8c54b83c8e39],[0xcc21be000000000000000000000000000000000000000000000000000000000000000000000000000a21524c83e8eb8],[0x1515085c28138]]))) ((y - (-20)).toNat % 8) []

private def profileXm12 (y : ℤ) : List ProfileRun :=
  if y < -21 || 33 < y then [] else List.getD (if y < 3 then (if y < -13 then [[0x5c6842c0b8],[0x43a800000000000000000000000000000000000000000000000000000000000000000000000000005cb61664c83fceb7],[0x100000019b0eac3a800000000000000000000000000000000000000000000000000000000000000000000005cb61664c83cceb8],[0x100000059b0eac3a800000000000000000000000000000000000000000000000000000000000000000000005cb61664c83b0eb8],[0x577cc7817400000000000000000000000000000000000000000000000000000000000000000092d431f34c8384e38],[0x40000019b0eac3a800000000000000000000000000000000000000000000000000000000000000005cb61664c8364db9],[0x40000059b0eac3a800000000000000000000000000000000000000000000000000000000000000005cb61664c8348db9],[0x577cc7817400000000000000000000000000000000000000000000000000000000000092d431f34c831cd39]] else (if y < -5 then [[0x10000019b0eac3a800000000000000000000000000000000000000000000000000000000005cb61664c82fccba],[0x10000059b0eac3a800000000000000000000000000000000000000000000000000000000005cb61664c82e0cba],[0x577cc7817400000000000000000000000000000000000000000000000000000092d431f34c82b4c3a],[0x200000eaf5f725080000000000000000000000000000c0060000000000000000000000085cd8db770d8258bbb],[0x200802eaf601a50c0000000000000000000000001800c0060000000000000000000000085dd8ef770d823cbbb],[0x806010000f606e69a0000000000000000000000000000000000000000000000003010273e1e6e000000000000000000000000001800180018001800000000000000000000000023602c7a377a000000000000000000000000000000000000000000000000f2ab02170822192d],[0xc00181c06000d09dafa6eeb02db96cc2abcbe0000000000000000000000000000000000003242297220a217d2000000000000000000180018001800180018000000000000000000001cc425942e64377e000000000000000000000000000000000000c8ced83ae7a6f713067f15eb08205a2c],[0x1801c1e0e00610e42fed6ef6adffed092c126b1baa24e92e200000000000000000000000034762ba622d61a0611360994052c00c600180018001800180018001e048408ec0d5816281ef827c8309839680000000000000000000000009ef2ae5ebdcacd36dca2ec0efb7b0ae71a53081e9a2c]] else [[0x180effe70187233d4fb8b1ed88d35b974b0fbde1cb4b059f8997cfe19b552dda4a1470e89b50bc80ec00be000c00180030006000d02500d702c807c6185c4258a7f19663b9c918d590b2d6751709064fbd1adb2c78467467f085f076f81cd72f],[0x1fe3871fe17516ac7cdd98c46fa69b733049535a8c44e3a9807273e3cdc56786fe09940a58031800c00180030007824208ec1aa84700d4823605860d4021154f62b935a85bcc088eb30ae9f0db97c69af81b1432],[0x3e1c307c488481a0e8cd9cbacfb4cbe7f0cc9394b920a22fa440c05e4076005f0006000c001a04a01ae05900f88000073112ca2e64771d231aaff6336e0ddf7ac6aa9cbef8195135],[0xe06181db72e0934d6c622e3aabb28b580000000dfc265052c0318000000048423b0d5446f000000027c8d3cc22b3d8dc9ba74f70ae8178e38],[0x203080593ed7c32a2bd52c068000000000037f099414b00c4000000012108ec35500000000000000395b1a4d3cb840ee3ae8160d39],[0x840170bcef706f800000000000000e0026605300320000000048a23c8d5a000000000000000004aff60de56ee8148c3a],[0x81ce058b2d593216bb22000000053610342f307640c180d409586be2c98f8e4fd80000000001118d19b7b4ec0ae8134c3a],[0xe3ff1d8b2d593216bb22b7aa0b25360c081d9030603500cc03402561af8b264fa1cbaa7cb72b118d19b7b4ec0ae812cc3a]])) else (if y < 19 then (if y < 11 then [[0xfffffd8b2d593216bb22b7aa0b25360c080d000d403300cc03300d00958b184fa1cbaa7cb72b118d19b7b4ec0ae8124c3a],[0x7fffe19034dc8eb168559290b4ec896f520b229b030402bb01080198033006600cc0a482c609f41cba53e4dcaa231519ac1e9c183fe68f38f811ce38],[0x7e7ff07949ce55ec30776a2ce6d5f2a4303b225bd482c8a700e4613b015c008400cc019814884c50df427d072e800000008d0957c32ae74c9086a4e85186b278f8115036],[0xff3e703f5c5da94f33c629dbd856b9eb8653319ead2df043f45c589540e4013b015c00840522131437c892d16c4000000000004aecb4b1a713c98889d30129dd5b70c64cf810d135],[0x7ffff07949ce55ec30776a2ce6d5f2a42f38fe57847a2895a0e4013b015c008400f201e414884c50df224c46c3942337188d0957c32ae74c9086a4e85186b278f8115036],[0x7fffff9034dc8eb167536e8c64e3e95e11e8a256027902b8010801e403c807900f20a44264891d1b0e508cd5fa15b5188c1e9c183fe68f38f811ce38],[0xfffffd828d36b18cb8faaf09e8a4ac09e004500f203c80f203c80f203d896a48e9b0ea11b57f0adcfef749ebf8e8124c3a],[0xe3ff1d828d36b18cb8faaf09e8a4ac09e0158810003c80f203c80f6145097c48e9b0ea11b57f0adcfef749ea5ee812cc3a]] else [[0x81fe05828d36b18cb8fa00000004ac0e32272856204000f203d851425f0de4493000000000010adcfef749ea5ee8134c3a],[0xcc01828d36b18c80000000000000129a38c89ca1588102145097c379124c000000000000000004fef749ea5ee813cc3a],[0x20398059cf5a053333f94c97000000000004190bfc1e5032c02d02de1d18bae405800000000000003c1925456898f070f8e8158d39],[0xe07f81db7660a14da4630e3e2bc08b680000000e30272056003f80b202d851225e8de249280000002856d5f42b53fb5d25a977794e8174e38],[0x3e1ff07c489481c2e8e99cf2d024ccc7f28c9714bb20a62fac41905fe0794065802c805900b405bc1d185d71016000075493112ef278312542b4463c0e1f1fac470d9d84f8191135],[0x1863ff186175a2ad94dfc8c8cfaa9b7bb05053688c60e3e180927423ce4568871809c80ac003f805900b2016402d8289097a1bc44938d8f23ee597cd63a15a4fecba49ab73d2389b1323aa225bfac760f81ad432],[0x180e1f070187256d5418baad9a537e97911049e2e34c0000000000001b572dde4a1c70f89b70bfc0f280cb005900b2016402c805a02de0e8c2eb880d18ea4374aa299ad3c2a0000000000075dd0a9252d5210b38d85f349970e8f13cf81c972f],[0x1801c1e0e00610e88ff1cefb0e044d0d8c16cb200a2949328000000000000000000000000347a2baa22da1a0a113a00000000000000b200b200b200b200b200b600000000000016b61f862856312639f60000000000000000000000009fb8af24be90cdfcdd68ecd4fc410bad1b19081e5a2c]]) else (if y < 27 then [[0xc00181c06000d0a20fab4eb48dbdccc70bd040000000000000000000000000000000000003246297620a617d6000000000000000000b200b200b200b200b2000000000000000000001d5226222ef23868000000000000000000000000000000000000c994d900e86cf7d9074516b108201a2c],[0x806010000f64ce6e0000000000000000000000000000000000000000000000000301627421e7200000000000000000000000000b200b200b200b200000000000000000000000023ee2d643866000000000000000000000000000000000000000000000000f37102dd0821d92d],[0x200802ec1e02a512000000000000000000000000b205902c800000000000000000000008985ac7864d8238bbb],[0x200000ec1e0065100000000000000000000000000005902c80000000000000000000000897dac3864d8254bbb],[0x4be3330837c00000000000000000000000000000000000000000000000000000000002882a4a028d82b0c3a],[0x10000059faef63f2000000000000000000000000000000000000000000000000000000000150c55758c82dccba],[0x10000019faef63f2000000000000000000000000000000000000000000000000000000000150c55758c82f8cba],[0x12f8ccc20df000000000000000000000000000000000000000000000000000000000000000002882a4a028d8318d39]] else [[0x40000059faef63f2000000000000000000000000000000000000000000000000000000000000000150c55758c8344db9],[0x40000019faef63f2000000000000000000000000000000000000000000000000000000000000000150c55758c8360db9],[0x4be3330837c000000000000000000000000000000000000000000000000000000000000000000000002882a4a028d8380e38],[0x100000059faef63f2000000000000000000000000000000000000000000000000000000000000000000000150c55758c83aceb8],[0x100000019faef63f2000000000000000000000000000000000000000000000000000000000000000000000150c55758c83c8eb8],[0x43f2000000000000000000000000000000000000000000000000000000000000000000000000000150c55758c83f8eb7],[0x150884280b8]]))) ((y - (-21)).toNat % 8) []

private def profileXm11 (y : ℤ) : List ProfileRun :=
  if y < -21 || 32 < y then [] else List.getD (if y < 3 then (if y < -13 then [[0x175c65c24137],[0xeac3a800000000000000000000000000000000000000000000000000000000000000000000000005cb61664c83e0eb7],[0x200000199b07560ea00000000000000000000000000000000000000000000000000000000000000000000000002e2d82cca168d83b0eb7],[0x80000051405df18f01740000000000000000000000000000000000000000000000000000000000000000000024b2861f34d8384e38],[0xc00000525a66c1d583a80000000000000000000000000000000000000000000000000000000000000000002e2d82cca168d8364e38],[0x200000666c1d583a80000000000000000000000000000000000000000000000000000000000000000002e2d82cca168d8348db8],[0x800001450177c63c05d0000000000000000000000000000000000000000000000000000000000000024b2861f34d831cd39],[0xc0000149699b07560ea0000000000000000000000000000000000000000000000000000000000002e2d82cca168d82fcd39]] else (if y < -5 then [[0x20000199b07560ea0000000000000000000000000000000000000000000000000000000000002e2d82cca168d82e0cb9],[0x8000051405df18f0174000000000000000000000000000000000000000000000000000000024b2861f34d82b4c3a],[0xc0000525a66c1d583a8000000000000000000000000000000000000000000000000000002e2d82cca168d8294c3a],[0x1000033abcbee24b40000000000000000000000000018006000000000000000000000000085a2c6cddc4274e823cbba],[0x80201757afb92846820000000000000000000000c0060030000000000000000000085cd8db770d8220b3b],[0x180c0200010572f606e69ad72e00000000000000000000000000000000000000003abc300c250c1c3a00000000000000000000001800180018001800000000000000000000185c21762c76377000000000000000000000000000000000000000000000e33ef2ab02171183082059ac],[0x1e00181c0c003d194709dafa6eeb02db96cc2abcbead52000000000000000000000000000000003010273e1e6e159e00000000000000000018001800180018001800000000000000001a9023602c7a377a00000000000000000000000000000000b962c8ced83ae7a6f713067f15eb2557081e9aab],[0x1e00e1e0e00f10e42fed6ef6adffed092c126b1baa24e92e28376000000000000000000003242297220a217d20f02076002f800180018001800180018001a025006b80b2413f41cc425942e64377e000000000000000000008f869ef2ae5ebdcacd36dca2ec0efb7b0ae71a53081cd9ac]] else [[0x1e07ffff03c3cf4f233d4fb8b1ed88d35b974b0fbde1cb48359f49518f549a3b2ba645ac681889b09940a58031800c00180030006000f048411d83560b141ef84f90c261cb446d6ac8196aba8b848327de8d6d963c233a33f842f83bffe2f81b17ae],[0x1ffbff3ff0c9f77516ac7cdd98c46f9b5b722f30512687dcdad96ed250a38744da85e4076005f0006000c00180034094035c0b201f18617109629fc6598ffda6975aaad429e5fc47598574f86dcbe34dd606f81954b1],[0x1f8e38fc2806c857819ce46993eabe14a8a7aa4c06939f1e6e2b3c37f04ca052c018c006000c001e090823b06aa11c035208d81618395a8d254f2b0816e7efbd2354ce5fac2af81791b4],[0x787183c78ced72d797a89343ee6d6ca5f905117d220602f203b002f80030006812806b816403e200001cc44b28caf9ffb4d2eb4cd9e7ba6b8252f815ceb7],[0x60630364fb5f0ca8af54b01a8b880000000dfc265052c031800012108ec35511bc0000000b08b95b1a4d3cb840ee3ae8140cb9],[0x31005c2f3bdc1bed2180000000000380099814c00ce000048a23c8d5a47080000000000f71caff60de56ee8128bba],[0x187b8360974d7c626e3babb600012a4380099814d82fe036048a23c8d5a4709a8600034f708bcf67727e9d6e8118bba],[0x1effcf60974d7c626e3babb679f92a427505360bf80cc03300d612288f246d1a869efb4f708bcf67727e9d6e8110bba]])) else (if y < 19 then (if y < 11 then [[0x3ffffe6dd5825d35f189b8eeaed9e7e4a909da0ce80cc03300cc03300d623911b46a1a7bed3dc22f3d9dc9fafe7b64e8108cb9],[0x7fffe3c9113034dc8eb16753648c4ce3b95db1e7e255430282b80108019803300660522131c46d0d4327be69ed08ba8c460f4e0c1ff3479c9ea4f8100eb7],[0x7fbff0fcb45349ce55ec30776a2ce6d5f2a42f38f4576c7f10a6d0e4013b015c008400cc0a4426286f9125e350c0001b8c4684abe19573a64843527428c3593cc212f80f90b5],[0x7ffff0fcb45349ce55ec30776a2ce6d5f2a42f38f2532476509540e4013b015c008400f20a4426286f9126031b49eb1b8c4684abe19573a64843527428c3593cc212f80f90b5],[0x7fffffc9113034dc8eb16753628804db194c71c5620fc27602b8010801e403c8079052213204018c6d2612669508728c460f4e0c1ff3479c9ea4f8100eb7],[0x3ffffe6dd379cd1370ffb6c6a639c5641f07ae04200f203c80f203c80f41cd9006636a612cd2c08336edc8dafe7b64e8108cb9],[0x1effcf5e6f44dc3fedb1a98e715907c1eb033003c80f203c80f40b8074840198da984b34b020cdbb6bce82ae8110bba],[0x187f835e6f44dc3fedb1a98e000107c2ff87960cc00f203d02e01d20bb040618da000334b020cdbb6bce82ae8118bba]] else [[0x3b005c3b3c0c1cad248000000000038c89ca15880fc02b051425f0de449300000000000f93cb8762fe5f6e8124bba],[0x607f0365095f44a98f5830288bc00000000e30272056003f80b6144897a378924a0000000b2b39e51c754558636ec4e813ccb9],[0x787f83c78dcd74979b289a43fc6d88a63105317d620c82ff03ca032c016402d016f0746175c40580001d524c44cd220404db8b5e1a0a3ab08318f8158eb7],[0x1f8ff8fc2818487a81bce4ad9422be84a987ac0c0a13a11e722b4438c04e4056001fc02c805900b60a2425e86f1124e363c8fb965f39e48e3951530c66f44fd5e3864ec2acf0f81751b4],[0x1e3bff38f0ca3d75a2ad94dfc8c8cfa41b7a2f41513487f8db116ef250e387c4db85fe0794065802c805900b201680b783a30bae203463a90dd2a8a66b502026dc5b70d5b5e9144d8991d5112dfd63b0d6ccf81914b1],[0xf03c7c781e0f418e4acd540c5d4b668a6fc9790882478b8694c5a1400000000347a2baa22da1a0a113a09c8056000fe00b200b200b200b200b60512097a0de616b61f862856312639f600000000667075dc854894b4a420b38cc2f8d264e1d0f13d00a9081ad7ae],[0x1e00e1e0e00f10e88ff1cefb0e044d0d8c16cb200a294932883bc000000000000000000003246297620a617d60f060000000000b200b200b200b200b200b400000000000014821d5226222ef2386800000000000000000000904c9fb8af24be90cdfcdd68ecd4fc410bad1b19081c99ac],[0x1e00181c0c003d198d0a20fab4eb48dbdccc70bd04ad9800000000000000000000000000000000301627421e7215a2000000000000000000b200b200b200b200b200000000000000001b1e23ee2d64386600000000000000000000000000000000ba28c994d900e86cf7d9074516b1261d081e5aab]]) else (if y < 27 then [[0x180c02000105b8f64ce6e0d77400000000000000000000000000000000000000003b06301425121c3e0000000000000000000000b200b200b200b20000000000000000000018ea22602d62386400000000000000000000000000000000000000000000e404f37102dd1249082019ac],[0x80201760f0032886838000000000000000000005902c81640000000000000000000897dac3864d821cb3b],[0x1000033b06c00a4fe00000000000000000000000000b202c80000000000000000000000008972d60e194368e8238bba],[0xc0000527f67e9dec3f200000000000000000000000000000000000000000000000000000a83152eb225cd8290c3a],[0x8000051655f199841be00000000000000000000000000000000000000000000000000000002882a4a028d82b0c3a],[0x20000199fa77b0fc800000000000000000000000000000000000000000000000000000000000a83152eb225cd82dccb9],[0xc0000149fd9fa77b0fc800000000000000000000000000000000000000000000000000000000000a83152eb225cd82f8d39],[0x80000145957c666106f800000000000000000000000000000000000000000000000000000000000002882a4a028d8318d39]] else [[0x200000667e9dec3f2000000000000000000000000000000000000000000000000000000000000000000a83152eb225cd8344db8],[0xc00000527f67e9dec3f2000000000000000000000000000000000000000000000000000000000000000000a83152eb225cd8360e38],[0x80000051655f199841be000000000000000000000000000000000000000000000000000000000000000000002882a4a028d8380e38],[0x200000199fa77b0fc8000000000000000000000000000000000000000000000000000000000000000000000000a83152eb225cd83aceb7],[0xef63f2000000000000000000000000000000000000000000000000000000000000000000000000150c55758c83dceb7],[0x1515085c20137]]))) ((y - (-21)).toNat % 8) []

private def profileXm10 (y : ℤ) : List ProfileRun :=
  if y < -20 || 30 < y then [] else List.getD (if y < 4 then (if y < -12 then [[0xeac3a800000000000000000000000000000000000000000000000000000000000000000000005cb61664c83c4e37],[0x8cd83ab07500000000000000000000000000000000000000000000000000000000000000000000002e2d82cca168d8394e37],[0xc00000d25a66c1d583a80000000000000000000000000000000000000000000000000000000000000005c5b059942d2c6cd8364e37],[0x300000692d3360eac1d40000000000000000000000000000000000000000000000000000000000000002e2d82cca168d8348db8],[0x3000006b61450177c63c05d0000000000000000000000000000000000000000000000000000000000049650c3e6aa38d831cdb8],[0x300000d1703abcbee24b40000000000000000000000000000017805e0000000000000000000000002168b1b377109d4d78e82c0d38],[0x60000347f4f3c31ec9ba0000000000000000000000000000005e01780000000000000000000000008e72ea0e6944a8e82a0cb9],[0x6000034a28fc93420a471e18000000000000000000000000005e017800000000000000000000000097430d4ef646dce8280cb9]] else (if y < -4 then [[0xc0000d0563654ad4204c000000000000000000000000005e0178000000000000000000001d00a013308f834910e8260c39],[0x180003438ce222d848a00000000000000000000000000017805e0000000000000000000007cd2a38d4f4040e8240bba],[0x18000345c0eaf2fb892d19b0000000000000000000000019006400000000000000000000085a2c6cddc4274e8220bba],[0x30100ceaf2fb892d1a04000000000000000000018006001800000000000000000166e85a2c6cddc4274e8204b3a],[0x180c0c000114df0572f606e69ad72ec7c20000000000000000000000000000000000003abc2fb825081a080000000000000000000000180018001800180000000000000000167221722c6c37700000000000000000000000000000000000000000d3d2e33ef2ab0217118320ef081e9a2b],[0x7801c1c0c0079194709dafa6eeb02db96cc2abcbead529de60000000000000000000000003abc300c250c1c3a136a000000000000001800180018001800180000000000000000185c21762c7637700000000000000000000000000000a9f6b962c8ced83ae7a6f713067f15eb2557081cda2b],[0xfc03878700fcfed6ef6adffed092c126b1baa24e92e28376740a00000000000000003010273e1e6e159e0cce052c00c600180018001800180018001e048408f011c01a9023602c7a377a0000000000000000801a8f869ef2ae5ebdcacd36dca2ec0efb7b0ae7081b182d],[0x1f83ffff07e1033ef3d2e466d4fac58eb622a6b6974a87de78726906599a4a883b203242297220a217d20f02076002f80018001800180018001a025006b80b2413f41cc425942e64377e46d4563e65aa7516848293eea35ab2c6c232d19ee10af076ffe30f4f0819582d]] else [[0x1ffffffff86cb1c9f77516ac7cdd98c46f9b5b5baf2e4ef48374d2095d322d6340c44d84ca052c018c006000c0018003c12104760d582c507be13e430987b852cfad546a12f2fe23acc2ba7c36e5f1a6eb03e572f8179530],[0x1feff9fe15f0e806c8578142e4618b22ac74856763cb7992851c3a26d42f203b002f80030006000d02500d702c807c6185c4258a7f1b93445ea32d7c4b73e7de71aa672fd615bb96f815d233],[0x3e39c7c4302769cd2c570aa77941ba69049d28f37159e1bf8265029600c60030007824208ec1aa84700d4823606114f70a57d5832cad5cb9c12891baf8140f36],[0xe1cc1d8b1d58f215bb1eb79a0ae5f490302f207600be001a09406b82c80f880001cc4a7bb727117d1977b3ec06e8124c39],[0x20660570bcef706fb4869d3800049a0e002660530036848a23c8d5a4708000000308ef71caff60de56ee8108b3a],[0x38ff1d798d12b0fcb6baa609c4a41c0bcc1d9030603502561af8b263e39852962b2c2ffecd3369ae7a2e80fcb3a],[0x3ffffd798d12b0fcb6baa609c4a41c07a00c180d403300d009586be3e01852962b2c2ffecd3369ae7a2e80f4b3a],[0x7ffffe3e9f6dd2bcd144aa1f936ba5304712883807a8021c033006600cc01a01ac07c018524b14cb09ffd4d32b919afe3db28ad0f80ecd38]])) else (if y < 20 then (if y < 12 then [[0x3ffff3f00f67ee4ded33ec19eb004a07e911281a6723a62ce536243f836ba29821c4a107809de0570010800cc00cc0522098c0f801852258a32c2421c518860f470607fcc8f389ea4ae3ebfded17ee31ef4bf065f080e5431],[0xffffe3fc0fae6e946d7a6c606b46ca4e6957a860e76a2673657ca485e38f229881d9212ae0e4009d8057001080522098a0df2125c185227ac3718468455f0655c74c8843493a0a30cb2a6c446d5e6e786f9270ac7080dd431],[0x7fffffe503f9113034dc8eb167536287ecd2593ad1a221c9827602b8010801e403c8291098a1bf45a991ef32b08439462307a7060ff9a3ce4f52ae3ef80e4f36],[0x7ffffe3e9f6dd2bccd3c1a0e534924eb46888724057c021003c807900f201e414a86e916a647bcc459f274d20b919afe3db28ad0f80ecd38],[0x3ffffd70ecf03072b4929d69a22392057804000f203c80f203d851437496a68f7b116f93cb8762fe790e80f4b3a],[0x38ff1d70ecf03072b4929d69a2239209ca158810003c80f6145097c37916a68f7b116f93cb8762fe5f6e80fcb3a],[0x207e0570ecf03072b4929d680004a68e322728562040851425f0de449300000003116f93cb8762fe5f6e8104b3a],[0xe1fc1d8b5559d2193b2cb7d20bc5f590642ff07940cb00b40b787462eb90160001d52a9e37b113a52217d66c90e8120c39]] else [[0x3e3fc7c431276bed2e170e278041c869209d60f3915a21c6027202b000fe016402d8289097a1bc44938d8f23ee6228f9325c258bccbe9ceb418b9280f813cf36],[0x1feff9fe15f9a818487a8188e4a18baaace48647658b7d12871c3e26dc2ff03ca032c016402c805a02de0e8c2eb880d18ea4374aa29bd844e8a4417f637a17ead1c327615678bc5cf8159233],[0x1f9ffff9f86cd4ca3d75a2ad94dfc8c8cfa41b6d2f3e4f168390d2415d522da341444e84e4056001fc02c805900b2016c14484bd0de62d6c7e1942b31267c993012db76ad8f48a26c4c8ea8896feb1d86b66e638f8175530],[0x1f83cf8f07e10384f418e4acd540c5d4b668a6fc9790882478b8694c59e04aa800003246297620a617d60f060794032c00b200b200b200b200b402de07460bb214821d5226222ef2386800005704667075dc854894b4a420b38cc2f8d264e1d0f13d00a910150819182d],[0xfc03878700fcff1cefb0e044d0d8c16cb200a294932883bc74500000000000000000301627421e7215a20cd20000000000b200b200b200b200b200b600000000124e1b1e23ee2d643866000000000000000080e0904c9fb8af24be90cdfcdd68ecd4fc410bad081ad82d],[0x7801c1c0c0079198d0a20fab4eb48dbdccc70bd04ad989e2c0000000000000000000000003b06301425121c3e136e00000000000000b200b200b200b200b2000000000000000018ea22602d6238640000000000000000000000000000aabcba28c994d900e86cf7d9074516b1261d081c9a2b],[0x180c0c0001152505b8f64ce6e0d774c8080000000000000000000000000000000000003b06300225101a0e0000000000000000000000b200b200b200b20000000000000000175c225e2d6038640000000000000000000000000000000000000000d498e404f37102dd124921b5081e5a2b],[0x30100cec1b00293f9a0c0000000000000000000b202c80b200000000000000000175a8972d60e194368e8200b3a]]) else (if y < 28 then [[0x180003460aec1b00293f99fa00000000000000000000005601580000000000000000000008972d60e194368e821cbba],[0x18000343d6e34adce8b28000000000000000000000000055815600000000000000000000080a2b2cd8c4134e823cbba],[0xc0000d068b69eae6a09600000000000000000000000001560558000000000000000000001df4a3e33fcfc04a04e825cc39],[0x6000034a72fdbb46aa599e62000000000000000000000000015605580000000000000000000000009b131c8f3347d0e827ccb9],[0x600003483ef4eb2369cc8000000000000000000000000000015605580000000000000000000000009242f94ea6459ce829ccb9],[0xc0000349fd9fa77b0fc8000000000000000000000000000000000000000000000000000000015062a5d644bad60d82f8d38],[0x3000006b73c5957c666106f800000000000000000000000000000000000000000000000000000000005105494052b2cd8318db8],[0x300000693fb3f4ef61f9000000000000000000000000000000000000000000000000000000000000000a83152eb225cd8344db8]] else [[0xc00000d27f67e9dec3f20000000000000000000000000000000000000000000000000000000000000015062a5d644bad60d8360e37],[0x8cfd3bd87e4000000000000000000000000000000000000000000000000000000000000000000000a83152eb225cd8390e37],[0xef63f2000000000000000000000000000000000000000000000000000000000000000000000150c55758c83c0e37]]))) ((y - (-20)).toNat % 8) []

private def profileXm9 (y : ℤ) : List ProfileRun :=
  if y < -20 || 29 < y then [] else List.getD (if y < 4 then (if y < -12 then [[0xa44174000000000000000000000000000000000000000000000000000000000000000000000000000000d95accc8b8cf38],[0x11703abcbee000066c0eac0ea0000000000000000000000000000000000000000000000000000000000000000000000005c2d8166485a0000ddc4274e8379134],[0x100000c143145c0eaf2fb892d19b03ab03a80000000000000000000000000000000000000000000000000000000000000000170b605992168b1b377109d4d78e8349134],[0xc0000384e910e33888b6122805df0c7805d00000000000000000000000000000000000000000000000000000000000024b14307cd2a38d4f40412d15648e831d0b4],[0x1c000061b5a62655d84c5d0563654ad4204c000000000000000000000000000001780000000000000000000000007402804cc23e0d24454157c66a1ce82c9035],[0x1c0100e1be764996654e910e33888b612280000000000000000000000000005e017805e0000000000000000000007cd2a38d4f40412d156498536c50e82a9035],[0x300403866cd6f250c51703abcbee24b466c000000000000000000000005e017805e00000000000000000000085a2c6cddc427535e587d8e06e84e8288fb5],[0x7008061a405dfd4be47f4f3c31ec9ba1be4000000000000000000000017805e017800000000000000000626239cba839a512a4fad6ac65b4e8268f36]] else (if y < -4 then [[0xe0101c000ed37bb9739780000000000000000000000d66980c2a964a287e48d08148e1e180000000000000000000000002f005e00bc0000000000000000000d6625d061a8ef6236e51e0b9c99fa00000000000000000000000000369bf4edf946f82498ac],[0x60101c000f3d3c8cf53ee2c7b6234d6c0000000000000018992bb04c5c82b0d9515a8204c2a90000000000000000000002f005e00bc0000000000000000000e8028046610f8324885414be31a870000000000000005963c233a33f842f83bffe2f82298ac],[0xe02030003ac0edcbcc2b797eb54cef38e7afe1c000324c59949d210e31c442d8445005df0000000000000000000005e00bc0178000000000000000a181f345470d4f20204b44ac9185300000001163e6a2d4fbb963919f60ef3d3f712f82097ad],[0x1c040e000e233a58f0d6d9f7a4832a2e16abb1f66d2b79143122e03abc5f7092d0cd8000000000000000000000c80190032000000000000000166442d0b1b1bb842749af161f31c072e3049e46ed093b0937fff3daef6bee42f81e96ae],[0x6060700010572f606e69ad72ec7c2b856a8ea997e8a127aa66b3a5bce50c445c03abc2fb824b41a040f0400000000000000180018001800180000000000000000166e21682c6c377042744d78587c67de774a86b69622a58eb4fac466d3d2e33ef2ab02171183081cd8ac],[0xf0070706007909dafa6eeb02db96cc2abcbead529de68e7a7f0e6fa2603650ca45c03abc2fb825081a08113600000000000000180018001800180018000000000d58167221722c6c377042744d785cda6c467bb28b1e9a8aa9f6b962c8ced83ae7a6f713067f15eb081b18ac],[0x1fe078f0e03fd0e42fed6ef6adffed092c126b1baa24e92e28376740a649e553245c63abc300c250c1c3a136a0a9a02f800180018001800180018001a025006bc0f8c185c21762c763770427451d6614270ae801a8f869ef2ae5ebdcacd36dca2ec0efb7b0ae71a53081958ac],[0x1fe1ffff0ff1033ef3d2e466d4fac58eb622a6b6974a87de78726906599a4a2e3b1c3010273e1e6e159e0cce052c00c60018001800180018001e048408f011c01a9023602c7a377a46d2563e65aa7516848293eea35ab2c6c232d19ee10af076ffe30f4f081797ad]] else [[0x1ffffffffc3a33ecb1c9f77516ac7cdd98c46f9b5b5baf014ef07f10c9394b920a22fa43c083b002f80030006000c001a04a01ae059213f4398896517323bd296796a9b509797f11d6615d3e1b72f8d37581f2b9f4def815d5af],[0x1fffffff0bef35f0e806c8578142e3ad8b129ae462271d4aec916b1a06226c265029600c60030006000f048411d83560b141ef84f90d3ca1154fa6be21b9ebef38d53397eb0addcbcb02f81412b2],[0x1fbfcfc2545c2d57698ce6167da65f3f86649c9458e1d136a17901d8017c00180034094035c0b201f1861710962e56771d231aaff637ae5ca093c8dda126f8124fb5],[0x3c771e6dcb824d35b188b8eaaec9e7a5678dfc265052c031801e12108ec35511c06a427bad3cc22b3d8dc9ba74f74ee8108cb8],[0x61d8357c72a3bd56c07a2e656b8e002660530033802212288f235691c47bbac26e57c6974f3e106e80f0aba],[0x7bfcf5c2f3bdc1bed21a74e6858e3c26605360bf80d812288f2356961e8d5b08ef71caff60de56ee80e0aba],[0xffffe696d70bcef706fb4869d39a1638f05720bf80cc03300d61228d4c587a356c23bdc72bfd8379e476fce80d8bb9],[0xfffffe00f44ae2aad10abf6aadca9c308caa7d3e6dd25e664efc41be3486274e1a160e4207a2010800cc00cc00cc05260d4c161e2356308e3dc64d205c8c6bf87b648ad09a6aac0abdaacf4ae0eaf28b042b080d13b1]])) else (if y < 20 then (if y < 12 then [[0x1fffffefffd0a52f8b2e712d572c3d2b232a098911281a6723a62ce536243f6348c274e1b5c107209d80570010800cc0522098a0df6161e235632b0421c518860f470607fcc8f389ed2b072c212d3b2e552f6f308931a33080c94b0],[0x3ffffff80f8b2e712d572c3d2b232a098911281a6723a62ce536243f6348a252a192c0e4009d80570010800f20522098a0df81472234432b0421c518860f470607fcc8f389ed2b072c212d3b2e552f6f30893080c93b1],[0x7fffff232abe9f6dd2bccd3be9fcd325e4a4c5fb860b0570021003c807900f20a502e78a3921aa5dc4f6d26905c8cd7f1ed945689a6af80d0db7],[0xffffe696b682cccefe5b25e94997ee305034603c80f203c80f40b80b9e51ca1aabb8bc1b254d8259e476fce80d8bb9],[0x7bfcf5a07333bf96c97a5265fb8c141e5833003c80f40b807482ec147286aaee2f06c9535a2e3c2e80e0aba],[0x61f8357d32a6bd62c0aa2f256e8e32272856203f00ac145097c37912507ddacaee79c71f515e18ee80ecaba],[0x3c7f1e6dd9828536918c38f8af01e885688e30272056003f80b6144897a378924e6c7a844d5f42b53fb5d25a977814e8104cb8],[0x1fbfcfc255742f876b8cea568126663f9464b89490e1f136e17f81e5019600b201680b783a30bae203463a90dd2ee078312542b446440e7560c54940a1ecf8120fb5]] else [[0x1fffffff0bf395f9a818487a8188e4398b929bf463071f0af0116d1a0a227427202b000fe016402c805b051212f43798b5b1f8650acd5f215a506cbfadbd03f568e193b0ab3c5e2ecbc8f813d2b2],[0x1feffffbfc3a456cd4ca3d75a2ad94dfc8c8cfa41b6d2f244f107f54c9714bb20a62fac3c183ca032c016402c805900b405bc1d185d914823aa498897793c9898056db356c7a4513626475444b7f58ec35b3731cf5a4f81595af],[0x1fe1e7cf0ff10384f418e4acd540c5d4b668a6fc9790882478b8694c59e04a743b3c301627421e7215a20cd2056000fe00b200b200b200b200b60512097e124e1b1e23ee2d64386647985704667075dc854894b4a420b38cc2f8d264e1d0f13d00a91015081757ad],[0x1fe078f0e03fd0e88ff1cefb0e044d0d8c16cb200a294932883bc745064e45578460c3b06301425121c3e136e0a9e000000b200b200b200b200b200b400000000101a18ea22602d6238644368529c6208717480e0904c9fb8af24be90cdfcdd68ecd4fc410bad1b19081918ac],[0xf007070600790a20fab4eb48dbdccc70bd04ad989e2c8ec07f546fe8607c5110460a3b06300225101a0e113a00000000000000b200b200b200b200b2000000000de6175c225e2d60386443684e6c5da06d0c7c788be49b50aabcba28c994d900e86cf7d9074516b1081ad8ac],[0x60607000105b8f64ce6e0d774c808b89ca93099c48a587aec6b805c14510e460a3b06300224fe1a0c0f0a00000000000000b200b200b200b20000000000000000175a225c2d60386443684e6c597068a47810877c96e8a654b5c0c52cd498e404f37102dd1249081c98ac],[0x1c040e000e279a61b0e85a1aa4c92aba17c3b426718b825443a3053b06600493f8cfd000000000000000000002b005600ac000000000000000175844b8b581c3243689cd965c323a73a9062a4a050f6b159818b40c6fceef08f81e56ae],[0xe02030003ad26deecc717a0ab664f168ec0fea8000327159de9db50f59c692dce45945f18000000000000000000015602ac0558000000000000000a9220285658d8c209a4c38ae798900000000117ca6d4555eba29932b6407436f7d8f82057ad]]) else (if y < 28 then [[0xc02038000f418e4acd540c5d4b668a6fc000000000000000062ae57aa4ca641a2369e2b9a2096159200000000000000000000015601560156000000000000000000001df428f833fc3f004a045508600c6b100000000000000000b38cc2f8d264e1d0f13d00a9082258ac],[0xe0101c000ed7dbc233a900000000000000000000000d6fd81eaabb4a727edcd1a94b31e62000000000000000000000000ab015602ac0000000000000000000de026c46390f3323e852d4bbb1a370000000000000000000000000036cd7550fa0cf82458ac],[0x7008061a52de474d0c83ef4eb2369cc9c2e00000000000000000000005581560558000000000000000006632490be53a9916750a16e966a8e8264f36],[0x30040386717704d10f182bb06c00a4fe67e800000000000000000000015605581560000000000000000000008972d60e19436939b597191d6f78e8284fb5],[0x1c0000e1bf9e4e3677cedb0f5b8d2b73a2ca0000000000000000000000000000055800000000000000000000000080a2b2cd8c413530e573d8906d44e82a5035],[0x1c000061443c60aec1b00293f99fa3bd83f2000000000000000000000000000000000000000000000000000000000540c545d6225cb5838650da4e6ce82f9035],[0xc0000384edb0f5b8d2b73a2ca5f18cc206f800000000000000000000000000000000000000000000000000000000000288152480a2b2cd8c413530e573ce83190b4],[0x100000c1443c60aec1b00293f99fa3bd83f20000000000000000000000000000000000000000000000000000000000000000540c545d6225cb5838650da4e6ce8345134]] else [[0x1182bb06c00800067e8ef60fc8000000000000000000000000000000000000000000000000000000000000000000000015031517588970000e194368e8375134],[0xa8e1be000000000000000000000000000000000000000000000000000000000000000000000000000000e89bc0c8b88f38]]))) ((y - (-20)).toNat % 8) []

private def profileXm8 (y : ℤ) : List ProfileRun :=
  if y < -21 || 29 < y then [] else List.getD (if y < 3 then (if y < -13 then [[0x174884100d4],[0x20000000177cc7817400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092cc83e1134],[0x18000000150c51703abcbee00000000eac0ea00000000000000000000000000000000000000000000000000000000000000000000170b605990000000377109d4d78e835d1b3],[0x30000010d43145c0eaf2fb892d19b03ab03a800000000000000000000000000000000000000000000000000000000000005c2d8166485a2c6cddc427535e587ce832d133],[0x730000335bc943145c0eaf2fb892d19b03ab03a80000000000000000000000000000000000000000000000000000005c2d8166485a2c6cddc427535e587ce82fd0b4],[0x7f00007f7639acd603154b4a28fc93420a471e18000000000000000000000000005e0178000000000000000000001acc97430d4ef646dd4785ce59fa72ece82b10b4],[0xfc0001fdb5a62655d84c5d0563654ad4204c552000000000000000000000005e0178000000000000000000001d00a013308f8349115055f19a877520e8291034],[0x1fc0603f6f9d92659953a4438ce222d848a0177c00000000000000000005e017805e0178000000000000014307cd2a38d4f40412d156498536c50e8270fb5]] else (if y < -5 then [[0xfe0303f801c8cf53e80000000000000000000000e3a19b32de450c48b80eaf17dc24b43360000000000000000000002f005e00bc0178000000000000000b32216858d8ddc213a4d78b0f98e03742000000000000000000000000007085f076f825182c],[0x300fc0607f00cfa6eeb02db96cc2abcbead52000000000000000069005dfc52f847f43cf031ec26e81be410e00000000000000000005e005e005e005e00000000000000001898239c2ea039a444a84fac5ab065b470b80000000000000000b962c8ced83ae7a6f713067f0823192b],[0xf07f0303f03de33f88ce963c35b67de920ca8b85aa0001acd3018552c9450fc91a10291c3c304c5000000000000000002f005e00bc0178000000000003f20d6625d061a8ef6236e51e0b9c99fa000000012376849d849bfff9ed77b5f721fdaef821182c],[0xfcfe060fe3f7467d96393eeea2d58f9bb3188df36b6b76264aec131720ac365456a08130aa4000000000000000005e00bc017802f0000000000008fe1d005008cc21f064910a8297c6350e797f11d6615d3e1b72f8d37581f2b9f4def81f172d],[0xfffc0c1fffdbfff424e093b1bb449e4b8c1bb740ac93d6652748438c7110b611140177c18f00000000000000bc017802f005e0000000000014303e68a8e1a9e4040968959230a670af00363e1cf79ae5f7b9734dee51ec0ef81d162e],[0xfffc183fff0f606e69ad72ec7c2b856a8ea997e8a127aa66b3a5bce50c445c03abc2fb824b419b00f000000000000000064006400640064000000000b6a166421682c6c377042744d78587c67de774a86b69622a58eb4fac466d3d2e33ef2ab0217081b172d],[0x3fff870ffff109dafa6eeb02db96cc2abcbead529de68e7a7f0e6fa2603650ca45c03abc2fb824b41a040f040000000000180018001800180018000000000b6e166e21682c6c377042744d785cda6c467bb28b1e9a8aa9f6b962c8ced83ae7a6f713067f15eb0819582c],[0x7fffc78ffff90e42fed6ef6adffed092c126b1baa24e92e28376740a649e553245c63abc2fb825081a081136086600c600180018001800180018001e04880d58167221722c6c3770427451d6614270ae801a8f869ef2ae5ebdcacd36dca2ec0efb7b0ae71a530817982c]] else [[0xffffffffffde7a7919ea7dc58f6c469adcba587def0e5a41accd4a2e7584c0312861c3a26d42a6817c00180030006000c001a04a01af07c6185c42ecb1d9bb846d2ac7d96aba8b848327de8d6d963c233a33f842f83bffe2f815d62e],[0x1ffffffffe0f83ae8ced962c9f6ba8aab1e9bb28c467cda6d6e5e024e963f84301c273e1e6e159e0cce052c00c6001800180018001e048408f011c01a9023602c7a3bd04b3a5aa66a12797e88ea9856a7c2b72ec69ad606e572f4df044b0814162e],[0x1fffffff8672fbef35f0e806c8578142e3ad89aa9ac43f06d6ca5f905117d21e041d8017c00180030006812806b816484fd0e622594657d00ea7d25f0edcf5f79c6a99cbf5856ee5e581da6ef8125331],[0x1fffffe14906545c2d5763ece595f125453d5260348b88d031136132814b00630018003c12104760d582c507be1611395a8d25503b1bc72e3049e46ed093b092f8109034],[0x3efe7c3d806b98bcbd449a1f736b652fc71189b50bc80ec00be000d02500d702c807c6185c4b0ccaf9ffb4d2eb4cd9f8bba686b6f80ecd37],[0xe3f1d5f1ca8ef55b01e8b995ae380099814c00da12288f235691c47bbac26e57c6974f3e106e80d0a3a],[0xffffd67eccc2fe2b25294697e230207640c180d409586be2c993ea848ae5aee4c8cb580e33ae80c4a3a],[0x1ffffe01c0ef3b5de9bab9733ee2173c6b696ab4013309fc532524a345f88604034001a80330068025616304fa90912e5a7725232ac126790edfa1a5cc1ba9d776ef345ef5bf056f80bd232]])) else (if y < 19 then (if y < 11 then [[0x7ffffffff9081ef67ee4ded33ec19eaffe9e5e8cc47d3e6dd25e664efa3f903252251a17e20c100576010800cc00cc05240b1813ea21222e5a3db44d205c8c6bf87b648afe9c9eae3ebfded17ee31ef4bf065f17ff080b5430],[0x7ffffffff90c86fae6e946d7a6c606b466a2c6912c81a6723a62ce536243f6348a2520192a0e4609d8057001080522098a0df413ea234432b0421c518860f470607fcc8f66a106b2a6c446d5e6e786f9270ac71c67080ad430],[0x7fffff81c9bf4cfe0cfafff3cbe3313e9f6dd2bccd3be9fc7302e45e456e84f20570021003c80790522132448f8fbb2e487b693482e466bf8f6ca2bfce4fae3f7fbf45ff18ff4bef80b5232],[0x7ffff8f1ada5aacff4a9e7ac4c0a917915ba13c0045007900f201e403d84b5123e3eecb2b9cf348b8b0499e43b7e8696f80bcc38],[0xffffd5f4ca9af58b02a8bc95ba278056204000f203d851425f123e7ddacaee79c71f515e328e80c4a3a],[0xe3f1d5f4ca9af58b02a8bc95ba38c89ca1588102145097c37912507ddacaee79c71f515e18ee80cca3a],[0x3efe7c3d906bbabcd944d21fe36c4531871509b70bfc0f280cb005a02de0e8c2eb880d18ea4c20cd220404db8b5e1a2a3c098782f80e8d37],[0x1fffffe1499255742f87684ce995f9a54c3d6060508bc0d05113a1390158007f00b2016c14484bd0de62d6c7e1965639e48e39535321f73a9062a4a050f6b15ef8105034]] else [[0x1fffffff86752bf395f9a818487a8188e4398ac29bc44126d88a63105317d61e0c1e5019600b2016402d016f074617645208ea92622669104028355fd4de81fab470c9d8559e2f1765e4db3af8121331],[0x1ffffffffe0f880e914d9a8ca3cbad0ab649bf88c8c7d206db45e484edc3fa4303e27421e7215a20cd2056000fe00b200b200b200b60512097e124e1b1e23ee2d643c964c005b6c6ad87a4489b0991ca888b7f4c760d6cce638f5a505170813d62e],[0xffffbe7fffcf418e4acd540c5d4b668a6fc9790882478b8694c59e04a743b08301425121c3e136e0a9e032c00b200b200b200b200b402de074a101a18ea22602d62386447985704667075dc854894b4a420b38cc2f8d264e1d0f13d00a90815962e],[0x7fffc78ffff90e88ff1cefb0e044d0d8c16cb200a294932883bc745064e45578460c3b06300225101a0e113a086a000000b200b200b200b200b200b600000de6175c225e2d6038644368529c6208717480e0904c9fb8af24be90cdfcdd68ecd4fc410bad1b190817582c],[0x3fff870ffff10a20fab4eb48dbdccc70bd04ad989e2c8ec07f546fe8607c5110460a3b06300224fe1a0c0f0a0000000000b200b200b200b200b2000000000c58175a225c2d60386443684e6c5da06d0c7c788be49b50aabcba28c994d900e86cf7d9074516b10819182c],[0xfffc183fff0f64ce6e0d774c808b89ca93099c48a587aec6b805c14510e460a3b06300224fe19fa0f080000000000000158015801580158000000000c561758225c2d60386443684e6c597068a47810877c96e8a654b5c0c52cd498e404f37102dd081ad72d],[0xfffc0c1fffdc08b43660b6b201452a4ca41de7450c9c9677a76d43d671a4b73916517c619840000000000002ac05580ab01560000000000015244050acb1b18413498715cf3120717501c24134fdcaf257d2337f6eb4ecd4f81cd62e],[0xfcfe060fe3f748ad9a9947aeb455b29bf91919f4836da62aeaf55329a0d1369e57348258ac9000000000000000015602ac05580ab0000000000009781df451f0cff1f804a04aa1180335887a4513626475444b7f58ec35b3731cf5a4f81ed72d]]) else (if y < 27 then [[0xf07f0303f03de3cb89e6986c3a1686a9324aae85f00001adfb03d557694e4fdb9a3529663cc44d780000000000000000ab015602ac05580000000000042f0de026c46390f3323e852d4bbb1a3700000001250287b58acc0c5a0637e77784fe74f820d82c],[0x300fc0607f00cfab4eb48dbdccc70bd04ad980000000000000000694a5e465342483e3d3a323627321c2e112a000000000000000001560156015601560000000000000000198c24902f943a98459c50a05ba466a871ac0000000000000000ba28c994d900e86cf7d907450822d92b],[0xfe0303f801c95b55000000000000000000000000e4359c5ae09510e8c14ec1980124fe33f400000000000000000000ab015602ac0558000000000000000bac225c5ac0e1921b44e6cb2e191d37bc0000000000000000000000000070e8f13cf824d82c],[0x1fc0003f6fe7938d9df3b6c3d6e34adce8b297c6000000000000000000000055815600000000000000000152480a2b2cd8c413530e573d8906d44e826cfb5],[0xfc0001fdb6ce2af5eacca7068b69eae6a09656480000000000000000000001560558000000000000000000001df4a3e33fcfc04a05542600dac47614e828d034],[0x7f00007f5c13443c60aec1b00293f99fa3bd83f20000000000000000000000000000000000000000000000000000015031517588972d60e19436939b5970e82dd0b4],[0x730000335c13443c60aec1b00293f99fa3bd83f20000000000000000000000000000000000000000000000000000015031517588972d60e19436939b5970e82f90b4],[0x30000010d443c60aec1b00293f99fa3bd83f200000000000000000000000000000000000000000000000000000000000015031517588972d60e19436939b5970e8329133]] else [[0x180000001510f182bb06c0080000000ef60fc80000000000000000000000000000000000000000000000000000000000000000000540c545d6000000038650da4e6ce83591b3],[0x2000000017c6cc21be000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a20c83dd134],[0x1be8840c0d4]]))) ((y - (-21)).toNat % 8) []

private def profileXm7 (y : ℤ) : List ProfileRun :=
  if y < -21 || 28 < y then [] else List.getD (if y < 3 then (if y < -13 then [[0x175748abf4153],[0x20000000177cc7817400000000000000000000000000000000000000000000000000000000000000000000000000000000000000092d430c83c5133],[0x10000000543145c0eaf2fb8000000000000000000000000000000000000000000000000000000000000000000000000000000170b600000000000377109d4d78e8341133],[0x6000000250c51703abcbee000066c0eac0ea00000000000000000000000000000000000000000000000000000000005c2d8166485a0000ddc427535e587ce83110b3],[0xe200018d6f250c51703abcbee24b466c0eac0ea0000000000000000000000000000000000000000000000000005c2d8166485a2c6cddc427535e587ce82e1034],[0x760001dd92659953a4438ce222d848a0177c31e018c000000000000000000000000000000000000000000000092c50c1f34a8e353d0104b45592614ce82b5034],[0x1fc0007e6b3580c552d28a3f24d08291c786132a00000000000000000005e017805e000000000000003f21acc97430d4ef646dd4785ce59fa72ece8278fb4],[0x3f8001fdb5a62655d84c5d0563654ad4204c552000000000000000000017805e0178000000000000011fc7402804cc23e0d24454157c66a1ce8258f35]] else (if y < -5 then [[0x3f0383f800f19fc4674b180000000000000000000000df399262cca4e908718e2216c222802ef8324000000000000017802f005e00bc01780000000000050c0f9a2a386a7901025a25648c299b140000000000000000000000000037b5f721fdaef82398ab],[0x1007f0707e004f83ae8ced962c9f6ba8aab1e000000000000000066cc5bc850c445c03abc2fb824b419b00ec2000000000000005e005e005e005e005e000000000b60166421682c6c377042744d78587c63806e840000000000000000b72ec69ad606e572f4df044b082198ab],[0xe07f070fe03bbdaefffd093824ec6ed12792e306ec00034805dfca5f11fd1e7831ec4dd06f9087000000000000002f005e00bc017802f000000003650c4c239c5d40e6922544facb56196d000000011f0e7bcd72fbdcb9a6f728f607fb7af81f97ac],[0xf87e0e1fc3ee69bae5f1f0dc2ba8eb32fe284bd536b3ac06154b25143f246840a470f0c131410500000000005e00bc017802f005e000000007e41acc4ba0c351dec46dca3c173933f4774b0d6e588d2c7b4fb88cf4f4f19ff2aaf81d96ad],[0xfefe1c3f3fb772e72fbef35f0e806c8578142e3ad89aabb04c5c82b0d9515a8204c2a902968000000000bc017802f005e00bc000037c11fc3a00a0119843e0c92215052f8c6e7afbce354ce5fac2b772f2c0ed37e9daf81b95ae],[0x7ffe1c7fff3919ea7dc58f6c469adcba587def0e5a41accd4e908718e2216c222802ef831e0000000000bc017802f005e00bc000049614303e68a8e1a9e4040968959232d5751709064fbd1adb2c78467467f085f076f81995ae],[0x7ffe1c7fff0fa6eeb02db96cc2abcbead529de68e7a7f0e6fa2603650ca45c03abc2fb824b419b00f0006ac00000064006400640064006400000b6a166421682c6c377042744d785cda6c467bb28b1e9a8aa9f6b962c8ced83ae7a6f713067f081796ad],[0xffff3c7fff8fed6ef6adffed092c126b1baa24e92e28376740a649e553245c63abc2fb824b41a040f04075400180018001800180018001a02540b6e166e21682c6c3770427451d6614270ae801a8f869ef2ae5ebdcacd36dca2ec0efb7b0ae70815d6ad]] else [[0x1ffffffffffd033ef3d2e466d4fac58eb622a6b6974a87de78726906599a4a2e3ac22fb825081a081136086600c60018001800180018001e04880d58167221722c6c377046d2563e65aa7516848293eea35ab2c6c232d19ee10af076ffe30f4f081416ad],[0x1fffffffff0f83ae8ced962c9f6ba8aab1e9bb28c467cda6d6e5e024e963f2a3018250c1c3a136a0a9a02f8001800180018001a025006bc0f8c185c21762c763bce4b3a5aa66a12797e88ea9856a7c2b72ec69ad606e572f4df0451081255ae],[0x1fffffffc3773672fbef35f0e806c8578142e3ad89aa97f43ec69089d28f37159e199c14b006300180030007824208f023806a411b030ce80713e8af876e7afbce354ce5fac2b772f2c0ed3ae9e2f81093b0],[0x1ffffff0b3f14906545c2d5763ecda55f0242c3b1e5bcc82b8be90f020ec00be000c001a04a01ae059213f43988a7b9b9344a2a8198ddb971824f2376849d84cc006f80ed0b3],[0x1ffffc22853d536b94b8593bca0dd34824e94684889b09940a58031800f048411d83560b1423526114f70a57d5876cfc1dd2c35e962af80d0db6],[0x3df9e60974d7c626e3babb679f91462660530033802212288f23571a869efb4f708bcf67727ebfae80b8ab9],[0x1ffff00cca37606a58cbe18622e911941abe34a8e7aacc07917315ae13a814d817f00d8091423c88db1eee584ce57a34b53cec655cb0c23196034f46e50e571dc82f80a90b3],[0xffffffff8f44ae2aad10abf6aadca9c2a8a8a78f0696a59fe4a943d56301e22e615ae09da033a00cc00cc00d608e411b61eee2c26395e48b858246790772a88ca9a6aac0abdaacf4ae0eaf28b042b080a12b1]])) else (if y < 19 then (if y < 11 then [[0xffffffff8f8b2e712d572c3d2b232a0928ef27d586dd25e664efa3f8e302422e616f40c0a0570010800cc0522098e11b61eee2e483db44d205c8c6bf87b928d329ed2b072c212d3b2e552f6f30893080992b1],[0xffffffff8f8b2e712d572c3d2b232a0928ef27d586dd25e664efa3f8e302220c214c409d80570010800f205220990100a1edc2e483db44d205c8c6bf87b928d329ed2b072c212d3b2e552f6f30893080992b1],[0x7ffffc0d10b7ed6b72ce158a8af1e1a5aacff4a927664b7d905f13860f5c042007900f201e81cd88051d4254f4e53245c5824cf21dcac4659a6b5816f6ae7a5e0eaf80a10b3],[0x3fffe6503568c866ecbadf682f93861eb033003c80f40b807484029d42a9eb7b313ad3bd8ca72c2e80a8ab9],[0x3df9e60a34dac632e3eabc27a29152272856203f00ac145097c37a1b0ea11b57f0adcfef749ec26e80b4ab9],[0x1ffffc2296bd776bb4b89d3c020e434904eb0688089d09c80ac003f805b051212f43798b5b23dc6228f9325c2593cd14de05c3c29834f80ccdb6],[0x1ffffff0b437499655742f87684ce315f8243d3b2c5be882f0beb0f060f280cb005900b405bc1d185d914823aa4a9e1bd84568a9a590f39d48315250287cd8b0c210f80e90b3],[0x1fffffffc3784e753bf395f9a818487a8188e4398ac29a2440c694c9d60f3915a219a4158007f00b2016402d8289097e249c6c791f7319481fd41a2fea6f40fd5a3864ec2acf178bb2f3ed9eebecf81053b0]] else [[0x1fffffffff0f882e914d9a8ca3cbad0ab649bf88c8c7d206db45e484edc3f70303825121c3e136e0a9e032c00b200b200b200b402de074a101a18ea22602d623c944c005b6c6ad87a4489b0991ca888b7f4c760d6cce638f5ab0519081215ae],[0x1ffffbeffffd0384f418e4acd540c5d4b668a6fc9790882478b8694c59e04a743b08300225101a0e113a086a00fe00b200b200b200b200b605160de6175c225e2d60386447985704667075dc854894b4a420b38cc2f8d264e1d0f13d00a910150813d6ad],[0xffff3c7fff8ff1cefb0e044d0d8c16cb200a294932883bc745064e45578460c3b06300224fe1a0c0f0a078600b200b200b200b200b200b402e20c58175a225c2d6038644368529c6208717480e0904c9fb8af24be90cdfcdd68ecd4fc410bad081596ad],[0x7ffe1c7fff0fab4eb48dbdccc70bd04ad989e2c8ec07f546fe8607c5110460a3b06300224fe19fa0f08074400000158015801580158015800000c561758225c2d60386443684e6c5da06d0c7c788be49b50aabcba28c994d900e86cf7d90745081756ad],[0x7ffe1c7fff392b6aa0c5d56cd29bf4bc88824f171a532cf04eda87ace3496e722ca2f8c3308000000002ac05580ab015602ac000051015244050acb1b18413498715cf333875dd0a9252d5210b38d85f349970e8f13cf81955ae],[0xfefe1c3f3fb7846752bf395f9a818487a8188e4398ac2bd54ca68344da795cd20962b242b58000000002ac05580ab015602ac00003f612f03be8a3e19fe3f00940954230066f40fd5a3864ec2acf178bb2f26d9aeaa0f81b55ae],[0xf87e0e1fc3ee6e1aeeb2025c4ea931338a2963d766b80c0f555da5393f6e68d4a598f31135e11480000000015602ac05580ab01560000000085e1bc04d88c721e6647d0a5a9776346e78110efa5ba532ab5c18a5b5267202f370f81d56ad],[0xe07f070fe03bbec7022d0d982dac80514a9329077800034a55e46a68520f9e9d32364e6470b88950000000000000ab015602ac05580ab000000003a20cc624905f28ea622ce50a0b7499aa00000001209a7ee5792be919bfb75a766afc40f81f57ac]]) else (if y < 27 then [[0x1007f0707e004f880e914d9a8ca3cbad0ab64000000000000000067165c12510e460a3b06300224fe19fa0f3e00000000000001560156015601560156000000000c541758225c2d60386443684e6c597064746f780000000000000000b7f4c760d6cce638f5a50511082158ab],[0x3f0003f800f1e5c4f34c300000000000000000000000dfcd938acef4eda87ace3496e722ca2f8c34300000000000000000ab015602ac00000000000000054910142b2c6c6104d261c573cc481b510000000000000000000000000037e77784fe74f82358ab],[0x3f8001fdb6ce2af5eacca7068b69eae6a09656480000000000000000005581560558000000000000012f077d28f8cff3f0128155098036b10e8254f35],[0x1fc0007e5c13443c60aec1b00293f99fa3bd843a0000000000000000000000000000000000000000000540c545d6225cb5838650da4e6d65c6474e8290fb4],[0x760001dd938d9df3b6c3d6e34adce8b297c633082080000000000000000000000000000000000000000000000a205492028acb363104d4c395cf6240e82b1034],[0xe200018d704d10f182bb06c00a4fe67e8ef60fc8000000000000000000000000000000000000000000000000015031517588972d60e19436939b5970e82dd034],[0x60000002510f182bb06c00800067e8ef60fc80000000000000000000000000000000000000000000000000000000015031517588970000e19436939b5970e830d0b3],[0x100000005443c60aec1b002000000000000000000000000000000000000000000000000000000000000000000000000000000540c54000000000038650da4e6ce833d133]] else [[0x2000000017c6cc21be000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a21524c83c1133],[0x1bfbe8abf0153]]))) ((y - (-21)).toNat % 8) []

private def profileXm6 (y : ℤ) : List ProfileRun :=
  if y < -22 || 28 < y then [] else List.getD (if y < 2 then (if y < -14 then [[0x18606736013c],[0x10205d0000000000000000000000000000000000000000000000000000000264d98b9328c3c],[0x690177f52f800000000000000000000000005f00620000000000000000000000000000000000002941bf00000000000000000000000016ac65b4e83150b3],[0x80000001899576131700000000000000000000008240ef0000000000000000000000000000000001804c824c80000000000000000000054157c66a1ce82f1033],[0x1800000164996654e910e3000000022805df000020903bc00000000000000000000000000000000060132093850c1f34a8e00000004b45592614ce82d0fb4],[0xc000043690177f52f91fd3cf0c7b26e86f910f629605f0062000000000000000000000000000002941bf0d94626239cba839a512a4fad6ac65b4e82acfb4],[0x3980019989957613174158d952b50813154832308240ef000000000000000000000000001804c824c91fc7402804cc23e0d24454157c66a1ce8288f34],[0x7f0007f64996654e910e33888b6122805df0c9020903bc0000000000000000000000000060132093850c1f34a8e353d0104b45592614ce8268eb5]] else (if y < -6 then [[0x3f0007f6b3580c552d28a3f24d08291c786132a32308240ef0000017805e017805e00004c824c0fc86b325d0c353bd91b751e173967e8e8240eb5],[0x3f8007e001ded77ff8000000000000000000000000000003132576098b90561b2a2b504098552064608240778000002f005e00bc017803004c8126447f0e8028046610f8324885414be31a870000000000000000000000000000007607fb7af822182b],[0x3f878fe000f606e69ad72ec7c2b85600000000000000000000649859944e90438c38882d842280177c0c90082403bc005e005e005e005e005e006004c8093814301f342a38353c40404b445648614c000000000000000000000000c466d3d2e33ef2ab02170820182b],[0xc03f0f1fc03769bddcb9cbefbcd7c3a01b215c000000066ccb79143122e03abc5f7092d0cd80ec210480ef002f005e00bc017802f006009902d80b32216858d8ddc213a4d78b0f98e000000000000272fd615bb97960769bf4edf946f81e172c],[0xf07f1e3f03dc8cf53ee2c7b6234d6e5d2c3ef7872d20d77f297c47f479e0c7b13741be421c020901de005e00bc017802f005e00c013286ca18984738ba81cd244a89f596ac32da751709064fbd1adb2c78467467f085f076f81c162d],[0xfcfe3cfe3f6dcbcc2b797eb54cef38e7afe1dbe8b01b552c9450fc91a10291c3c304c5041403bc00bc017802f005e00bc01802680fc83598974186a3bd88db94782e726c46f7662c7cd45a9f772c7233ec1de7a6f81a152e],[0xfffc79fffda58f0d6d9f7a4832a2e16abb1f66d2aecd31720ac365456a08130aa40a5a0778017802f005e00bc017803006f823f8740140233087c192442a0a6376e5c6093c8dda1276126fffe7b5ded6f818142f],[0x3fff3cfffc7467d96393eeea2d58f9bb3188df36b6b75e029d2d0e31c442d8445005df063c04b000bc017802f005e00bc018849614303e68a8e1a9e404096896a9b509797f11d6615d3e1b72f8d37581f2b9f4def816152e]] else [[0x3fff9effff0fed6ef6adffed092c126b1baa24e92e28376740a649e553245c63abc2fb824b419b00f0006ac00640064006400640064006c0b6a166421682c6c3770427451d6614270ae801a8f869ef2ae5ebdcacd36dca2ec0efb7b0ae70814162d],[0x7fffffffff9033ef3d2e466d4fac58eb622a6b6974a87de78726906599a4a2e3ac22fb824b41a040f0407540018001800180018001a02540b6e166e21682c6c377046d2563e65aa7516848293eea35ab2c6c232d19ee10af076ffe30f4f0812562d],[0x3fffffffff014c653ac52925178707a8f83ce8ced962c9f6ba8aab1e9bb28c467cda6d6e5e024e963f2a2fbe25081a081136086600c6001800180018001e04880d58167221722c6c3bce4b3a5aa66a12797e88ea9856a7c2b72ec69ad606e572f4e5045315c7276739074aa75c4708109a29],[0x7fffffff801576945c93429228910e8ff48edaaddccce60bef2af86a01a90ae814271d6626a52fe4392348025181c3a136a0a9a02f800180018001a025006bc0f8c185c217630cc40364fa25f0e6e7a7de68d529cbeac2abb96cb08da76ebeafd8b0f2b20cb326b440b55ab674b080eda29],[0x1ffffff8012d8d1bed0a4cf8ace70cd56cc3ceb3f0a484951685aa763e66d25766485438ec2bb21e7a159e0cce052c00c60018001e048408f011c01a9027ba353644a0540a637672e2824e91baa12cb09ac20ed3aee54ef6ef088f1a2f2bcf3d6f080d172c],[0x7ffff80103b0f210e070ced0bd30ab9099f28a147aa86b3a5c284cc03f86324e251617de0f02076002f8001a025006b80b2413f4211e2e563b8e490a587467de775086be9832a9d2bb72cd12deb2f05301f31393080b542f],[0xffff006cedc83b6d3693ec9ad81bae041827a9af462671dcaed8f3f1146133014c006d048a11e43570d4327be69ed08ba7b35ec2dcb5ffec8cda33b69b719eec0de9baf8099132],[0x7ffffffe703bced77a6eae5ccfb8856ed6d9472acd485a7644b7a9059137a0f400c1806a02560d7c3e08e5d29f26e55118a9df6356e9ee1a5cc1ba9d776ef345ef5bf056f808d132]])) else (if y < 18 then (if y < 10 then [[0x7ffffffe726fd33f833ebffcf2f8cbef63da612cff4a927650b7a9059137a0f50043806600d00d603e08e5d29f2729922e2c1267bef2be2bfce4fae3f7fbf45ff18ff4bef8085132],[0x7ffffffe74a3d7a78c0ed19d1639126ff0db7b2f334efa7f1cc08905c14c213bc15c0084052213183e08f6e2e487b693482e466c26fb8e3d9d083b2a7888f579f3c3f926f807d132],[0x7ffffffe726fd33f833ebffcf2f8cbef63da612cff4a92764caf18f4511520af8042007900f20a543758d8729e0729922e2c1267bef2be2bfce4fae3f7fbf45ff18ff4bef8085132],[0x7fffe05e9bab9733ee215bb5b651cab2d18d9c7d2bc23d1445482bc010001e403d828a0dd6361ca119abf4450a7798d5ba7b8697306ea75ddbbcd16f808cf34],[0xffff006e07ca6f719e9cbcac783eee49d82e29b5463271f4af08f45115213941588081051412f837a0d8728466afd0ada7f75eeee11e08bc9e7a56f6e1f22bed27ebeef8095132],[0x7ffff80105e8f448e2a8d108bf68adc89c288a8e7aee6b825c484ce23f94325c252417ec0f060794032c00b402de07460bb2148221a82ee03c1849d0593a68aa781888c89a68ac08bda8cf48e0e8f289042915c9080b142f],[0x1ffffff8012fc51e250c84fae4e944d7a4c604b46aa4ca955e85f07684671857ac4874390e2bc01e8815a20cd2056000fe00b200b60512097e124e1b1e284435fc456654d0643c73a883149286a1f4b2a4c444d5e4e784f9250ac51c652e053fa5080cd72c],[0xffffffff0124c113210180efe0de46cea6bf3aafcca06090f48188721c62b0534443d834a0253a1c3e136e0a9e032c00b200b200b402de074a101a18ea2260319240fc50685fd46f407eac8e189d84acf0bc62cbd0dc80ee20ffc11161230134a1080e972c]] else [[0xfffffffffdd22f66a651ebad156ca6fe46467d20db69792276e3f7060089440d07113a10d403f805900b2016402d828b0de62eb889796b03c9498016db356c7a4513626475444b7f58ec35b3731ff5acf810542f],[0x7ffffeffff90384f418e4acd540c5d4b668a6fc9790882478b8694c59e04a743b08300224fe1a0c0f0a078600b200b200b200b200b402e20c58175a225c2d60386447985704667075dc854894b4a420b38cc2f8d264e1d0f13d00a9101b0812162d],[0x3fff9effff0ff1cefb0e044d0d8c16cb200a294932883bc745064e45578460c3b06300224fe19fa0f0807440158015801580158015801600c561758225c2d6038644368529c6208717480e0904c9fb8af24be90cdfcdd68ecd4fc410bad0813d62d],[0x3fff3cfffc748ad9a9947aeb455b29bf91919f4836da5e489db90f59c692dce45945f1866105b002ac05580ab015602ac057051015244050acb1b18413498716db356c7a4513626475444b7f58ec35b3731cf5a4f815d52e],[0xfffc79fffda61b0e85a1aa4c92aba17c3b426718af59329a0d1369e57348258ac90ad6087005580ab015602ac05580ad07ec25e077d147c33fc7e012812a84643ce7520c54940a1ed62b30316818df9cf817d42f],[0xfcfe3cfe3f6deecc717a0ab664f168ec0fea9bfa303e557694e4fdb9a3529663cc44d78452043802ac05580ab015602ac05682e310bc37809b118e43ccc8fa14b52eec6d0cf8f22f94da8aabd74532656c80e86cf819d52e],[0xf07f1e3f03dc95b55062eab6694dfa5e4441278b8d299791a9a1483e7a74c8d93991c2e2254228021c015602ac05580ab015602b41710744198c4920be51d4c459ca1416e9335475dd0a9252d5210b38d85f349970e8f13cf81bd62d],[0xc03f0f1fc0376bede119d4afce57e6a06121e800000006716b825443a3053b06600493f8cfd0f3e114010e00ab015602ac05580ab015a0b843150bac225c5ac0e1921b44e6cb2e191d0000000000027615678bc5d97936cd7550fa0cf81dd72c]]) else (if y < 26 then [[0x3f800fe000f64ce6e0d774c808b89c0000000000000000000064e259de4eda43d638d22dce22ca17c60d0c08a0043800000156015601560156015a05c20a2e152420282b2c363041344c38573c6240000000000000000000000000c52cd498e404f37102dd081fd82b],[0x3f8007e001df63811000000000000000000000000000000315757aa994d0689b4f2b9a412c564868408a0087000000ab015602ac05580ad05c214584bc0efa28f867f8fc025025508c019ac4000000000000000000000000000000766afc40f821d82b],[0x3f0007f694b791d34320fbd3ac8da73270b91722b5066c081000000000000000000000038e1fd8e886632490be53a9916750a16e966a8e8240eb5],[0x7f0007f64e3677cedb0f5b8d2b73a2ca5f18d0c2280438000000000000000000000000015a1708a2e5492028acb363104d4c395cf6240e8264eb5],[0x398001998abd7ab329c1a2da7ab9a825959234208a010e000000000000000000000000005685c228b12f077d28f8cff3f0128155098036b10e8284f34],[0xc000043694b791d34320fbd3ac8da73270b91722b5066c0810000000000000000000000000000038e1fd8e886632490be53a9916750a16e966a8e82a8fb4],[0x1800000164e3677cedb0f5800000022ca5f1800022804380000000000000000000000000000000015a1708a2e5492028acb00000004c395cf6240e82ccfb4],[0x800000018abd7ab32980000000000000000000008a010e0000000000000000000000000000000005685c228b00000000000000000000055098036b10e82ed033]] else [[0x694b791d342000000000000000000000000066c08100000000000000000000000000000000000038e1fd80000000000000000000000016e966a8e83110b3],[0x10b46f80000000000000000000000000000000000000000000000000000002e1e92b9324c3c],[0x15b5a8735c13c]]))) ((y - (-22)).toNat % 8) []

private def profileXm5 (y : ℤ) : List ProfileRun :=
  if y < -23 || 28 < y then [] else List.getD (if y < 1 then (if y < -15 then [[0x60683680bc],[0x161860673501bb],[0x11de000000000000000000000000000018264932b832073b],[0x10015bc94310000000000000000000000a5817c0188000000000000000000000000000000002941bf0b6ce82fcbbb],[0x2020060180c552d28a00000000000000000032308240ef0000000000000000000000000000006013209303f20000000000000000014785ce4e82d8f34],[0x10200605899576131741580000000000000032308240ef00000000000000000000000000000060132093247f1d00000000000049115055f18e82b8f34],[0x60c01825bc943145c0eaf000092d19b03b10a5817c018800000000000000000000000002941bf0b6c5992168b1b000109d4d7961f6380e8294eb4],[0xe38078d80c552d28a3f24d08291c786132a32308240ef000000000000000000000006013209303f21acc97430d4ef646dd4785ce4e8270e35]] else (if y < -7 then [[0x77807dd89957613174158d952b50813154832308240ef0000000000000000000000060132093247f1d00a013308f8349115055f18e8250e35],[0x1ff01fe5bc943145c0eaf2fb892d19b03b10a5817c01880000000000000000002941bf0b6c5992168b1b377109d4d7961f6380e822cdb5],[0x3fe07fd80c552d28a3f24d08291c786132a32308240ef005e017805e017806013209303f21acc97430d4ef646dd4785ce4e8208d36],[0x3fc0ff800e467a9f716380000000000000000000000c4c95d8262e41586ca8ad410261548191820901de005e00bc017802f0060099024c88fe1d005008cc21f064910a8297c6000000000000000000000000003467f085f076f81e96ac],[0x803fffff002eb03b72f30ade5fad533bcc0000000000000016652748438c7110b611140177c192020901de005e00bc017802f0060099024e0a181f345470d4f20204b44ac9185300000000000000054fbb963919f60ef3d3f712f81c96ac],[0xe07ffffe03b88ce963c35b67de920ca8b85aaec7c0002de450c48b80eaf17dc24b433603b0841203bc00bc017802f005e00c013205b0166442d0b1b1bb842749af161f00000001049e46ed093b0937fff3daef6bee42f81a95ad],[0xf87ffffc3ed96393eeea2d58f9bb3188df36b6b75e02a5f11fd1e7831ec4dd06f9087008240778017802f005e00bc01802650d9431308e7175039a489513eb2d586a12f2fe23acc2ba7c36e5f1a6eb03e572f81894ae],[0xfefffff3fb424e093b1bb449e4b8c1bb740ac93d54ca5143f246840a470f0c131410500ef002f005e00bc017803004d01f906b312e830d477b11b728f06142e15e006c7c39ef35cbef72e69bdca2f81693af]] else [[0x7ffffffff35cbe3e1b85751d665fc5097aa6d6756f3a63141586ca8ad41026154814b40ef002f005e00bc017803006f823f8740140233087c192442c3967deee961adcb11a58f69f7119e9e9e33ef81493af],[0x3ffffffff8ed37bb97397df79af87403642bc0a171d6c4d54bfa1c938885b088a00bbe0c780960017802f005e00bc018849614303e68a8e1a9e40409f457c3b73d7de71aa672fd615bb97960769bf4edf946f81294ae],[0x1fffffffff01439531f7221912ad033ef3d2e466d4fac58eb622a6b6974a87de78726906599a4a2e3ac22fb824b419b00f0006ac0064006400640064006c0b6a166421682c6c377046d2563e65aa7516848293eea35ab2c6c232d19ee10af076ffe30f551ec3303741d75377081099a9],[0x1ffffffffffffd60394e993cf92b5919b9081af83ce8d0d962c9f6ba8aab1e9bb28c467cda6d6e5e024e963f2a2fbe24b41a040f040754001800180018001a02540b6e166e21682c6c3bce4b3a5aa66a12797e88ea9856a7c2b72ec69ad606e578f4e7065b17fb299b3b3b4cdb5e7b701b080edaa8],[0x1fffffffffff1599d47fd365d24bd131d017cefdcde3ece60bef4af86a01a90ae814271d6626a52fe4392342625141a081136086600c600180018001e04880d581672217230ca40364fa25f0e6e7a7de68d529cbeac2abb9ccb0adc7eee1effbf115f22ff349f463f57df697f080d19a9],[0x7fffffffff12fc11e210c80fae0e940d7a0c600b462a484951885aa763e66d2576647fa38e829801c46136a0a9a02f80018001a025006bc0f8c185c25ca3534449e540a637672e2824e91c0a12eb2a2c442d5e2e782f9230ac31c632e033fa3080b56ac],[0x1ffffffff105e4f444e2a4d104bf64adc49c248a867aa86b3c5bce4cbc3d54301a22e215aa0cce052c00c6001e048408f011c01eea2c22399e4908587267e4775288c69a66ac06bda6cf46e0e6f287042715c7080993af],[0x3ffffff8d9db9076da6d27d935b0375c06af404efe837cd2193a71a1619bc14c00670022091423d0b0f2356611cf71a6915cbadcb5ffec8cda33b69b719eec0de9baf80810b2]])) else (if y < 17 then (if y < 9 then [[0x7ffffff3442dfb5adcb38562a2bc75674aab6118b9c772bb63cfc45182b902fe01b012286a71a864f7cd3da22953eacb15dcac4659a6b5816f6ae7a5e0eaf8070fb3],[0x7ffffff355ce1e9b23341263bcbea96bb2b4312a49d932bbc3cfc4a303d10108019814986a71a8653c0e53245c5852d3e5ee4c6999ed360e7084e9d9e552f8068fb3],[0x7ffffff355ce1e9b23341263bcbea96bb2b4312a49d932bba38b441702b8010801e414a05d11a7453c0e53245c5852d3e5ee4c6999ed360e7084e9d9e552f8068fb3],[0x7ffffff3442dfb5adcb38562a2bc75674aab6118a9b65298e38ac3c781a300f201e80b805d118da4c24d39222853eacb15dcac4659a6b5816f6ae7a5e0eaf8070fb3],[0x3ffffff8dc0f94dee33d397958f07ddc93b0574f188394d2493ad1a2219d4158807e00ac0a282600b5323de622cf93a6a75eeee11e08bc9e7a56f6e1f22bed27ebeef807d0b2],[0x1ffffffff1081cf67ce4dcd33cc19caffc9e5c8cbc7b226b825c164cdc3d76302822f015b80cd2056000fe00b60512097e124e1f742cac3a6449ce593e68ac795c8afc9c9cae3cbfdcd17ce31cf4bd065d17fd080953af],[0x7fffffffff131f920590eb8fd18eb78d9d8c838b698a4fe955e85f27684671857ac4840390829a21c54136e0a9e032c00b200b402de074a101a18ea269035fa456454d0643c73a8831a9288a338b4d8c678d818e9b8fb590cf91e99303941d9080b16ac],[0x7ffffffffffd389526f5155503b4f214e074cedabf3aafcea06090f48188721c62b0534443d8346c25341a0e113a086a00fe00b200b200b605160de6175c225e319040fc50685fd46f407eac8e189d84acf6bc64cd14deb4f05501f51395253536d54875080cd7ab]] else [[0x7fffffffff11bf10a50f8b6e916d9aaca3cbad0ab649bf88c8c7d206db45e484edc3f70300424fe1a0c0f0a078600b200b200b200b402e20c58175a225c2d603c944c005b6c6ad87a4489b0991ca888b7f4c760d6d2e640f6f108911a312bd1080e96ac],[0xfffffffff8f418e4acd540c5d4b668a6fc9790882478b8694c59e04a743b08300224fe19fa0f080744015801580158015801600c561758225c2d60386447985704667075dc854894b4a420b38cc2f8d264e1d0f13d00af081054ae],[0x3ffffffff8ed7dbc233a95f9cafcd40c243d40c4721cc5614d121ec38d25b9c8b28be30cc20b6005580ab015602ac057051015244050acb1b184134a0d17f537a07ead1c327615678bc5d97936cd7550fa0cf81254ae],[0x7ffffffff35dd6404b89d5262671452c7aecd701705265441a26d3cae6904b159215ac10e00ab015602ac05580ad07ec25e077d147c33fc7e012812c9c68a4f0221df4b74a6556b8314b6a4ce404f81453af],[0xfefffff3fb43660b6b201452a4ca41de7450c9c955e25393f6e68d4a598f31135e114810e00ab015602ac05580ad05c621786f0136231c879991f4296a6208e2ea03848269fb95e4afa466fedd68f81653af],[0xf87ffffc3ed9a9947aeb455b29bf91919f4836da5e48a68520f9e9d32364e6470b889508a0087005580ab015602ac05682e20e88331892417ca3a988b394282dd26ad8f48a26c4c8ea8896feb1d86b66e638f81854ae],[0xe07ffffe03b89e6986c3a1686a9324aae85f0ed080002e09510e8c14ec1980124fe33f43cf8450043802ac05580ab015602b4170862a175844b8b581c3243689cd965c00000001062a4a050f6b159818b40c6fceef08f81a55ad],[0x803fe0ff002eb49b7bb31c5e82ad993c58000000000000001677a76d43d671a4b73916517c61a18228021c015602ac05580ab015a0b8428b8a9220285658d8c209a4c38ae79890000000000000000555eba29932b6407436f7d8f81c56ac]]) else (if y < 25 then [[0x3fc0ff800e4adaa8317500000000000000000000000c55d5eaa65341a26d3cae6904b15921a10228021c015602ac05580ab015a0b8428b09781df451f0cff1f804a04aa1180300000000000000000000000000349970e8f13cf81e56ac],[0x3fe07fd81ed57729cbf6ed1aa96679893a634208a010e00000000000000015a1708a2a42f1bc09b131c8f3347d14b55dd8e8204d36],[0x1ff01fe5c13443c60aec1b00293f99fa3d00ad419b020400000000000000000038e1fd8c625d6225cb5838650da4e6d65c6474e8228db5],[0x77807dd8abd7ab329c1a2da7ab9a825959234208a010e000000000000000000000015a1708a2c4bc1df4a3e33fcfc04a05542600ce824ce35],[0xe38078d81ed57729cbf6ed1aa96679893a634208a010e000000000000000000000015a1708a2a42f1bc09b131c8f3347d14b55dd8e826ce35],[0x60c01825c13443c60aec1800093f99fa3d00ad419b0204000000000000000000000000038e1fd8c625d6225cb5800010da4e6d65c6474e8290eb4],[0x102006058abd7ab329c1a20000000000000034208a010e0000000000000000000000000000015a1708a2c4bc1df400000000004a05542600ce82b4f34],[0x2020060181ed57729c80000000000000000034208a010e0000000000000000000000000000015a1708a2a42f0000000000000000014b55dd8e82d4f34]] else [[0x10015c134438000000000000000000000ad419b02040000000000000000000000000000000038e1fd8c62e82f8bbb],[0x121c000000000000000000000000000056ae1a2cb831c73b],[0x55b5b5a8734c1bb],[0x15a883640bc]]))) ((y - (-23)).toNat % 8) []

private def profileXm4 (y : ℤ) : List ProfileRun :=
  if y < -23 || 27 < y then [] else List.getD (if y < 1 then (if y < -15 then [[0x18606735813b],[0x18606733813b],[0x14123bc000000000000000000000000018264930b830873b],[0x15b0a6e80000000000000000000031018800000000000000000000000000000a8f661bbded928cb3b],[0x400805bc943145c0000000000000000000a5817c018800000000000000000000000000000a506fc2db00000000000000000135e587ce82c4eb4],[0x810060154b4a28fc9000000000000000c8c20903bc000000000000000000000000006013209303f20000000000000046dd4785ce4e82a0e34],[0x18200c157613174158d950000000154832308240ef000000000000000000000000001804c824c91fc74000000003e0d2445414e8280db5],[0xc300c35bc943145c0eaf2fb892d19b03b10a5817c01880000000000000000000000a506fc2db166485a2c6cddc427535e587ce825cdb5]] else (if y < -7 then [[0x39c079954b4a28fc93420a471e184ca8c8c20903bc00000000000000000006013209303f21acc97430d4ef646dd4785ce4e8238d35],[0x7f80ff57613174158d952b50813154832308240ef00000000000000000001804c824c91fc7402804cc23e0d2445414e8218cb6],[0x3fc0ff5bc943145c0eaf2fb892d19b03b10a5817c0188000000000000000a506fc2db166485a2c6cddc427535e587ce81f4cb6],[0x3fc1fe001c4674b18000000000000000000000000000002a964a287e48d08148e1e182654323041203bc00bc017802f0060099024c07e41acc4ba0c351dec46dca3c17390000000000000000000000000000006f6bee42f81d162c],[0x3fc1fe001d19f658e4fbba8b563c0000000000000000002bb04c5c82b0d9515a8204c2a90323041203bc00bc017802f0060099024c88fe1d005008cc21f064910a8280000000000000000000000b72f8d37581f2b9f4def81b162c],[0xc03ffffc036fffd093824ec6ed12792e306ec000000059949d210e31c442d8445005df064808240778017802f005e00c0132049c14303e68a8e1a9e404096895920000000000023e1cf79ae5f7b9734dee51ec0ef819152d],[0xf07ffff03dae5f1f0dc2ba8eb32fe284bd536b3ab79d43122e03abc5f7092d0cd80ec210480ef002f005e00bc01802640b602cc885a1636377084e935e2c3e67deee961adcb11a58f69f7119e9e9e33ef817142e],[0xfcffffe3f672fbef35f0e806c8578142e3ad89aa97f47f479e0c7b13741be421c020901de005e00bc017803004ca1b2862611ce2ea0734912a27d65f0edcf5f79c6a99cbf5856ee5e581da6ef815132f]] else [[0xffffffffd8b1ed88d35b974b0fbde1cb483599a945cfc91a10291c3c304c5041403bc00bc017802f006009a03f20d6625d061a8ef6236e563ecb55d45c24193ef46b6cb1e119d19ef8131230],[0x3fffffffc6dcbcc2b797eb54cef38e7afe1dbe8b01b50ca82bcd9515a8204c2a9029681de005e00bc017803006f823f8740140233087c1935bae6d6c46f7662c7cd45a9f772c7233ec1de7a6f811132f],[0xffffffffc015535439531f520571079010cf19ee232d2c6c35ab3eea482951685aa763e66d2576647fa388e2d842280177c0c7804b0005e005e005e0062092c14301f342a38353c449e540a637672e2824e91baa126b092bffecf6aded6ee42fdb50d231e97303741d753776517080f1a28],[0x7fffffffffff9626d50cd3f2d2d8d1bed0a4cf8aee8d0d964c9f6ba8aab1e9bb28c467cda6d6e5e024e963f2a2fbe24b419b00f0006ac006400640064006c0b6a166421682c6c3bce4b3a5aa66a12797e88ea9856a7c2b72ec69ad60ce57af6ef088f1a2f2bcf3d6f4f0f60af724f080d1a28],[0x3ffffffffff14a31389126f1155103b0f210e070ced2bef4af88a01a90ae814271d6626a52fe4392342624ba1a040f04075400180018001a02540b6e166e216830ca40364fa25f0e6e7a7de68d529cbeac30bb9ecd12deb2f05301f31393253336d348735a13080b582a],[0xfffffffff120550eb4fd14eb74d9d4c834b694a4f6951885ac763e66d2576647fa388e297c1a141136086600c60018001e04880d58167225c83532449e540a637672e2825491c2a336b4d6c676d816e9b6fb570cf71e9730370809952d],[0x3fffffff0f678e4d8d338c198aff89e588cb87b1a6b3c5bd04c623d502de820ae13760a9a02f8001a025006bc0f8c1cb62a32399c4906587867e6795a8afa9c9aae3abfdad17ae31af4bb065b0807d230],[0x3fffffc6651bb0352c65f0c3117482c5c545220e334864e9c685866f053001b4122847a161e46acc239ff54f82c245cb0c23196034f46e50e571dc82f8060f33]])) else (if y < 17 then (if y < 9 then [[0x7fffff9833ebffcf2f8cbef63da5fabef46446d84a608e250f120680035012b0b1a30a49629a73447eac3d9efbcaf8aff393eb8fdfefd17ef8054e34],[0x7fffff98c0ed19d1639126ff0db79ae234aac764caee8e28105a0aec04202920b1a34e8a781ca648e6b50db09bee38f67420eca9e223d5e6f804ce34],[0x7fffff9833ebffcf2f8cbef63da5fabef46446d7c9d78d110cea022803c807b096e2d4c95e1a72447eac3d9efbcaf8aff393eb8fdfefd17ef8054e34],[0x3fffffc676bbd37572e67dc42b76b6ca2d4dda0f034924eb468886750562020414504c016a647bcc45a00b51b6c6add3dc34b983753aeedde68bdeb6f805cf33],[0x3fffffff0f8b0e710d570c3d0b230a0908ef07d506bb65c164caa3d702e0a20bc13840a9e032c00b402de074a101a1d402af83a6249d2594069f07b908d309ed0b070c210d3b0e550f6f1089108079230],[0xfffffffff1228d10ecff4cedacdc0cca6cb8cca72c959285f27686671857ac484038d4299c1a36113a086a00fe00b200b605160de6175c268e35f8456454d0643c73ae831c93cca56cb70cc8acda4cebecfd8d0f2d20cd326d0809552d],[0x1ffffffffff93ac92929178905e8f448e2a8d108bf6eafcea06290f48188721c62b0534443d8346c25001a0c0f0a078600b200b200b402e20c58175a225c319040fc50685fd46f407eac8e189d8aacf8bda8cf48e0e8f289042915c9276939094aa9080b172b],[0x3ffffffffc12fc51e250c84fae4e94ad9aaca3ebad0ab649bf88c8c7d206db45e484edc3f70300424fe19fa0f08074401580158015801600c561758225c2d603c944c005b6c6ad87a4489b0991ca888b7f4c766d6d4e784f9250ac51c652e053fa5080cd72b]] else [[0x3ffffffff1e3cf89e6986c3a1686a9324aae85f0ed099c62bd6484071a8b73916517c6198416c00ab015602ac057051015244050acb1b184564a9a190f39d48315250287b58acc0c5a0637e77787fe7cf80ed42e],[0x3fffffffc6deecc717a0ab664f168ec0fea9bfa303e51108348da795cd20962b242b5821c015602ac05580ad07ec25e077d147c33fc7e0138d2ed06d0cf8f22f94da8aabd74532656c80e86cf810d32f],[0xffffffffd8baad9a537e97911049e2e34a659e094e8fdb9a3529663cc44d78452043802ac05580ab015a0b8c42f0de026c46390f3323e85704cce1d7742a494b54842ce3617cd264f812d230],[0xfcffffe3f6752bf395f9a818487a8188e4398ac29a2483e7a74c8d93991c2e2254228021c015602ac05580ad05c41d1066312482f94753116728505fd4de81fab470c9d8559e2f1765e4db34f814d32f],[0xf07ffff03daeeb2025c4ea931338a2963d766b80b829443a3053b06600493f8cfd0f3e114010e00ab015602ac05682e10c542eb089716b0386486d139b2cb868a4f0221df4b74a6556b8314b6a4ce404f816d42e],[0xc03fc3fc037022d0d982dac80514a93290778000000059de9db50f59c692dce45945f1868608a0087005580ab015602b4170851715244050acb1b18413498715cf0000000000024134fdcaf257d2337f6eb4ecd4f818d52d],[0x3fc1fe001d22b66a651ebad156c80000000000000000002bd54ca68344da795cd20962b243420450043802ac05580ab015a0b8428b09781df451f0cff1f804a04aa100000000000000000000000b7f58ec35b3731cf5a4f81ad62c],[0x3fc1fe001c4f34c30000000000000000000000000000002abb4a727edcd1a94b31e62274c3420450043800000000000015a0b8428a885e1bc04d88c721e6647d0a5a97760000000000000000000000000000006fceef08f81cd62c]]) else (if y < 25 then [[0x3fc0ff5c13443c60aec1b00293f99fa3d00ad419b0204000000000000000e387f631897588972d60e19436939b5970e81f0cb6],[0x7f80ff57ab329c1a2da7ab9a825959234208a010e00000000000000000005685c228b12f077d28f8cff3f012815508e8214cb6],[0x39c079955dca72fdbb46aa599e624e98d08228043800000000000000000015a1708a2a42f1bc09b131c8f3347d14b55dd8e8234d35],[0xc300c35c13443c60aec1b00293f99fa3d00ad419b02040000000000000000000000e387f631897588972d60e19436939b5970e8258db5],[0x18200c157ab329c1a2da78000000159234208a010e000000000000000000000000005685c228b12f077d00000003f012815508e827cdb5],[0x810060155dca72fdb800000000000000d082280438000000000000000000000000015a1708a2a42f0000000000000047d14b55dd8e829ce34],[0x400805c13443c60a000000000000000000ad419b020400000000000000000000000000000e387f631880000000000000000139b5970e82c0eb4],[0x15b9e7320000000000000000000040820400000000000000000000000000000acde80fcd8d9288b3b]] else [[0x1450438000000000000000000000000056ae1a2ab830473b],[0x15b5a8733413b],[0x15b5a8735413b]]))) ((y - (-23)).toNat % 8) []

private def profileXm3 (y : ℤ) : List ProfileRun :=
  if y < -22 || 25 < y then [] else List.getD (if y < 2 then (if y < -14 then [[0x18606732013b],[0x18606730013b],[0x2824778000000000000000000000018264930b82d06bb],[0x5c44bee000000000000000003bc0c4000000000000000000000000004803139f3ad8a88a3b],[0x204010143145c0eaf000000000000000a5817c018800000000000000000000000002941bf0b6c0000000000000109d4d78e828cd35],[0x104030554b4a28fc9342000000000000c8c20903bc00000000000000000000001804c824c0fc800000000003bd91b751e0e8268d35],[0x6100c24c5d0563654ad400005520c8c20903bc00000000000000000000001804c824c91fc7400000cc23e0d2445414e8248cb5],[0xe3018d43145c0eaf2fb892d19b03b10a5817c01880000000000000000002941bf0b6c5992168b1b377109d4d78e8224c36]] else (if y < -6 then [[0x7703dd54b4a28fc93420a471e184ca8c8c20903bc0000000000000001804c824c0fc86b325d0c353bd91b751e0e8200c36],[0x1fc0fe4c5d0563654ad4204c5520c8c20903bc0000000000000001804c824c91fc7402804cc23e0d2445414e81e0bb6],[0x3fc1fd43145c0eaf2fb892d19b03b10a5817c0188000000000002941bf0b6c5992168b1b377109d4d78e81bcb37],[0x3f87f800d72f8f86e1580000000000000000000000aa5928a1f923420523878609950c8c10480ef002f005e00c013204980fc83598974186a3bd88db9478000000000000000000000000003119e9e9e33ef81994ad],[0x803f87f002ddcb9cbefbcd7c3a01b215c00000000000000131720ac365456a08130aa40c8c10480ef002f005e00c0132049911fc3a00a0119843e0c92215050000000000000004e5fac2b772f2c0ed37e9daf81794ad],[0xe07fffe03b53ee2c7b6234d6e5d2c3ef7872d20c0002748438c7110b611140177c192020901de005e00bc0180264093828607cd151c353c80812d100000000ea2e120c9f7a35b658f08ce8cfe10af81593ae],[0xf87fffc3ecc2b797eb54cef38e7afe1dbe8b01b50ca8b80eaf17dc24b433603b0841203bc00bc017803004c816c059910b42c6c6ee109d26bc5cdad88deecc58f9a8b53eee58e467d83af81392af],[0xfeffff3fb0d6d9f7a4832a2e16abb1f66d2aecd1fe9e7831ec4dd06f9087008240778017802f006009943650c4c239c5d40e692254540ac6edcb8c12791bb424ec24dfffcf6af81191b0]] else [[0x7fffffff327ddd45ab1f3766311be6d6d6ebc053a59f9534205238786098a08280778017802f006009a03f20d6625d061a8ef6259d5aa6d425e5fc47598574f86dcbe34dd606f80f91b0],[0x1fffffffc01439531f520550eb6fed8ef6cdffed092c126b1baa24e92e28376740a649e553245c6365a2b50204c15480a5a03bc005e005e006006f811fc1d0028043308426a51d6614270ae801a8f869ef2ae5ebdcacd36dca2ec14fb830cf71e97303741d75377080d98a9],[0xfffffffffff950cd3f2d2d8d1bed0a4cf8ace70ed730c7c4b856a8ea997e8a127aa66b3a5bce4c623cf62d8a2280177c0c7804b0005e005e0062092c14301f342a38399a4906587267de774a86b69622a58eb4fac46cd3dae54ef6ef088f1a2f2bcf3d6f4f0f60af080b98a9],[0x7fffffffff13ac52925178505e4f444e2a4d104bf66af88a01c90ae814271d6626a52fe4392342624ba19b00f0006ac00640064006c0b6a1664216830ca40364fa25f0e6e7a7de68d529cc4ac32bda6cf46e0e6f287042715c7276739074aa7080996ab],[0x1ffffffff110e8ff48eda8dc08ca68b8c8a728958a85ac764066d2576647fa388e29221a100f0407540018001a02540b6e166e25c63532449e540a637672e8825693caa56ab70ac8aada4aebeafd8b0f2b20cb0807d3ae],[0x3ffffff8e70daadb0f35916a08d1dd9f5335d75bd098c8f3d96f21e7c22842198063001e09103560d632a3073352432c3d69eef71e34bcf67b06f841f4ebf2a7f6eef80610b1],[0x3ffffe2ec0d4b197c30c45d20b17151427f50c09917315ae10ec0338011048c236c7bb97253de29f05848b96184632c069e8dca1cae2f8048db4],[0x7ffffcb23341263bcbea96bb2b42521c9b6c2756342c389019d00d811cc58792bd35128d65614b4f97b931a667b4d839c212f8038cb5]])) else (if y < 10 then [[0x7ffffcb23341263bcbea96bb2b42521c9b6c27522fe42fd008400f40e7458312bc35128d65614b4f97b931a667b4d839c212f8038cb5],[0x3ffffe2f4dd5cb99f710addadb28b537683acc10117915ba110403f00560518247c7dd973b4016a36d8d5ba7b8697306ea75ddbbcd16f8044db4],[0x3ffffff8e945af4b1815a32a2c52249fe136f25c4a9954f4f97021e9e22a021a807f00b60a2c3798dc62af674cd2752d426c24fb8a3d95082b2a5888b57973c2f924f805d0b1],[0x1ffffffff113210180efe0de40cca0bb00a96097c086267686671a57ac484038d429681a300f0a078600b200b402e20c58175a268c35f8456454d0644273b084609600a7a0b940cae0dc80ee20ffc111612301080793ae],[0x3fffffffff92b5d19bd081cf67ce4dcd33cc19cb002a06290f68188721c62b0534443d8346c250019fa0f0807440158015801600c561758225c319040fc50685fd46f407eac8e1e9d8cae3cbfdcd17ce31cf4bd065d17fd299d3b3d080955ac],[0x7fffffffc11e250c84fae4e944d7aac80ab89ea93099c48a587aec6b805c144ca83d3c2dd022ca17c60cc205b001560156015c0a20152420282b2c3a6049cc593868a47810877c96e8a654b5c6c534d5e4e784f9250ac51c652e05080b55ac],[0x3fffffff8e047a1b305b5900a29526520ef3a2864e4aaf11831b502b9a412c564856b043802ac05580ad07ec25e077d147c33fc86614a73104717501c24134fdcaf257d2337f6eb7ecdcf80d52af],[0x7fffffff328f5d68ab6537f23233e906db4bc913b71fb8346a52cc79889af08a4087005580ab015a0b8c42f0de026c46390f3326005b6cd5b1e9144d8991d5112dfd63b0d6ccf80f51b0]] else (if y < 18 then [[0xfeffff3fb0e85a1aa4c92aba17c3b426718af592101e9d32364e6470b889508a0087005580ab015a0b883a20cc624905f28ea622ce54d0c879cea418a928143dac566062d030f81151b0],[0xf87fffc3ecc717a0ab664f168ec0fea9bfa303e51108c14ec1980124fe33f43cf8450043802ac05580ad05c218a85d6112e2d6070c90da27365da0da19f1e45f29b51557ae8a64cad900f81352af],[0xe07f8fe03b55062eab6694dfa5e4441278b8d298000276d43d671a4b73916517c61a18228021c015602ac05682e10a2e2a4880a15963630826930e00000000ebba1524a5aa421671b0be6932e1d0f81553ae],[0x803f87f002de119d4afce57e6a06121e8000000000000001329a0d1369e57348258ac90d08114010e00ab015602b4170851612f03be8a3e19fe3f0094095420000000000000004ec2acf178bb2f26d9aeaa0f81754ad],[0x3f87f800d7759012e2700000000000000000000000aaed29c9fb7346a52cc79889d30d08114010e0000000002b4170851510bc37809b118e43ccc8fa14b500000000000000000000000000314b6a4ce404f81954ad],[0x3fc1fd443c60aec1b00293f99fa3d00ad419b02040000000000038e1fd8c625d6225cb5838650da4e6ce81b8b37],[0x1fc0fe4ca7068b69eae6a0965648d0822804380000000000000005685c228b12f077d28f8cff3f012815508e81dcbb6],[0x7703dd55dca72fdbb46aa599e624e98d0822804380000000000000005685c228a90bc6f026c4c723ccd1f452d4e81fcc36]] else [[0xe3018d443c60aec1b00293f99fa3d00ad419b020400000000000000000038e1fd8c625d6225cb5838650da4e6ce8220c36],[0x6100c24ca7068b69eae680005648d08228043800000000000000000000005685c228b12f077d0000cff3f012815508e8244cb5],[0x104030555dca72fdbb46a00000000000d08228043800000000000000000000005685c228a90bc00000000003ccd1f452d4e8264d35],[0x2040101443c60aec1800000000000000ad419b0204000000000000000000000000038e1fd8c62000000000000010da4e6ce8288d35],[0x5c69c0080000000000000000438102000000000000000000000000004beb32e034d8a84a3b],[0x28a0870000000000000000000000056ae1a2ab82cc6bb],[0x15b5a872fc13b],[0x15b5a8731c13b]]))) ((y - (-22)).toNat % 8) []

private def profileXm2 (y : ℤ) : List ProfileRun :=
  if y < -21 || 23 < y then [] else List.getD (if y < 3 then (if y < -13 then [[0x1860672e813b],[0x1860672c813b],[0x2d955b0800000000000000001de062000000000000000000000003f32cd1d04d8a749bb],[0x404c5d05636540000000000000020903bc0000000000000000000000000060132093200000000000000f834910e8278cb5],[0x8201011703abcbee0000000000029605f006200000000000000000000002941bf0b6c0000000000377109d4d78e8254c35],[0x1840614a28fc93420a4700000000c8c20903bc00000000000000000006013209303f2000000030d4ef646dce8230bb6],[0xc40634c5d0563654ad4204c5520c8c20903bc000000000000000000060132093247f1d00a013308f834910e8210bb6],[0x3981991703abcbee24b466c0ec429605f00620000000000000002941bf0b6c5992168b1b377109d4d78e81ecb36]] else (if y < -5 then [[0x7f07f4a28fc93420a471e184ca8c8c20903bc0000000000006013209303f21acc97430d4ef646dce81c8ab7],[0x3f07f4c5d0563654ad4204c5520c8c20903bc00000000000060132093247f1d00a013308f834910e81a8ab7],[0x3f87e001a58f0d680000000000000000000000000000022e03abc5f7092d0cd80ec414b017c00c4000000000a5037e0b6c2cc885a1636377084e935e00000000000000000000000000000067b5ded6f818542d],[0x3f8fe001b72f30ade5fad533bcc00000000000000000025143f246840a470f0c132a191820901de005e00c013204980fc83598974186a3bd88db80000000000000000000000a9f772c7233ec1de7a6f816142d],[0xc03f1fc036963c35b67de920ca8b85aaec7c00000004c5c82b0d9515a8204c2a90323041203bc00bc0180264093223f8740140233087c19244000000000002093c8dda1276126fffe7b5ded6f814132e],[0xf07fff03d93eeea2d58f9bb3188df36b6b75e029d2d0e31c442d8445005df064808240778017803004c8127050c0f9a2a386a7901025a25aa6d425e5fc47598574f86dcbe34dd606f812122f],[0xfcfffe3f6093b1bb449e4b8c1bb740ac93d54ca2e33abc5f7092d0cd80ec210480ef002f006009902d80b32216858d8ddc213a51d6c285c2bc00d8f873de6b97dee5cd36f8101130],[0xfffffffd70aea3accbf8a12f54daceade74c6279ecc7b13741be421c020901de005e00c013286ca18984738ba81cd24906b0e59f7bba586b72c46963da7dc466f80e1031]] else [[0x3ffffffc0131f520550eb4fd16ed38ddccce5ebef2af86a01a90ae814271d6626a52fe43923426291c1e181314082803bc005e006004d00fc81acc25d030d440364fa25f0e6e7a7de68d529cbeac2abb96cb02da74e9e2fb570cf71e97303741d7080c172a],[0x1ffffffffff93f2d2d8d1bed0a4cf8ace70cd56ec590b624a6b6974a87de78726906599a4a2e3ac22b56204c15480a5a03bc005e006006f811fc1d002804376646d2563e65aa7516848293eea35ab2ccc23ad3aee54ef6ef088f1a2f2bcf3d6f4f0f080a172a],[0xfffffffff12925178505e4f444e2a4d104bf64adc69de88e7c7f0e6fa2603650ca415e31f22286177c0c7804b0005e0062092c14301f342e963e024d6e5cda6c467bb28b249a92ac06bda6cf46e0e6f287042715c7276739070808152c],[0x3fffffff1017cefdcde3ccc9cbafca95c97bc861e764066d4576647fa388e292219b60f0006ac0064006c0b6a166425c63532449e540a637c72ea845e95fea79eb93ecadedc7eee1effbf115f0806122f],[0x3fffffc6bd0c60168c28b048907f80dbc1710a6323cf85b1479e07880754003409505b71ac4545ce6824875a82d845f70c7b1a1036547110eaf1e782f8044f32],[0x3ffff15b9670ac54578eace9556aa205327045dc56b843b00da091846d908930aa84954fab2c5772b119669ad605bdaaf8028c35],[0x7fffe51639126ff0db79ae234aa6720c9db0bf50bf2021c1ac8b0725a66e8d239ad436c26fb8e3d9d083b2a6f801cb36],[0x3ffff15ffe797c65f7b1ed2fd5f7a31f349e461056e844101020a3048f909f32de88fd587b3df795f15fe727d71fbfdef8024c35]])) else (if y < 11 then [[0x3fffffc6cecc8396d3293e49ac81b8e03179e266f3d3e5ba47a60799078601680b8862c1b8a55f4e9a258c5cb8dcb1ffe48cca33969b319e6c0ce9b8f8040f32],[0x3fffffff103b4f214e074ced4bd34ab9499f4885476ba671a57ae484038d4296819fc0f080744015801600c561758268c35f8456454d6644474f486949834a9d4bb74cd14deb4f05501f513950805d22f],[0x7ffffffff919bd081cf67ce4dcd33cc19caffc9e628ec27f566fe8607c511041a4323822cc17c60cc205b00156015c0a20152420282f5c3ec84e345da06d0c7c7e8bec9c9cae3cbfdcd17ce31cf4bd065d17fd299d0807d42d],[0xfffffffc10c84fae4e944d7a4c60ab66aa6fe9790882478b8694c59e04a743b082b9c209615920ad604380156015a07ec12f01df428f8382c47985704667075dc854894b4a426b394c444d5e4e784f9250ac51c650809d42d],[0x3ffffffc6753bf395f9a818487a8188e4398ac29a243d868d8a598f31135e114810e00ab015a0b8c42f0de026c4639103f28345fd4de81fab470c9d8559e2f1765e7db3cf80bd130],[0xfffffffd713aa4c4ce28a58f5d9ae02e0a4ca87a78c8d93991c2e2254228021c015602b41710744198c4920be51d4c49ccb271a293c08877d2dd29955ae0c52cf80dd031],[0xfcfffe3f60b6b201452a4ca41de7450c9c955e23063b06600493f8cfd0f3e114010e00ab015a0b843150bac225c5ac0e1921b4529cc411c5d4070904d3f72bc95f48cdfcf80fd130],[0xf07f3f03d947aeb455b29bf91919f4836da5e489db90f59c692dce45945f1868608a0087005580ad05c2145c54910142b2c6c6104d261c5b6cd5b1e9144d8991d5112dfd63b0d6ccf811d22f]] else (if y < 19 then [[0xc03f1fc036986c3a1686a9324aae85f0ed0800000004ca68344da795cd20962b243420450043802ac05682e10a2c25e077d147c33fc7e012810000000000020c54940a1ed62b30316818df9cf813d32e],[0x3f8fe001b7bb31c5e82ad993c5800000000000000000025393f6e68d4a598f3113a61a10228021c000002b4170851510bc37809b118e43ccc8fa00000000000000000000000aabd74532656c80e86cf815d42d],[0x3f87e001a61b0e800000000000000000000000000000023053b06600493f8cfd0f4015a819b0102000000000e383fb0c622eb089716b0386486d139b0000000000000000000000000000006818df9cf818142d],[0x3f07f4ca7068b69eae6a0965648d0822804380000000000015a1708a2c4bc1df4a3e33fcfc04a04e81a4ab7],[0x7f07f4a72fdbb46aa599e624e98d0822804380000000000015a1708a2a42f1bc09b131c8f3347d0e81c4ab7],[0x398199182bb06c00a4fe67e8f402b5066c08100000000000000038e1fd8c625d6225cb5838650da4e6ce81e8b36],[0xc40634ca7068b69eae6a0965648d08228043800000000000000000015a1708a2c4bc1df4a3e33fcfc04a04e820cbb6],[0x1840614a72fdbb46aa5980000000d08228043800000000000000000015a1708a2a42f000000031c8f3347d0e822cbb6]] else [[0x820101182bb06c00800000000002b5066c081000000000000000000000038e1fd8c62000000000038650da4e6ce8250c35],[0x404ca7068b69e000000000000002280438000000000000000000000000015a1708a2c00000000000000fc04a04e8274cb5],[0x2da7db9c000000000000000021c08100000000000000000000000431aec5dfed8a709bb],[0x15b5a872c413b],[0x15b5a872e413b]]))) ((y - (-21)).toNat % 8) []

private def profileXm1 (y : ℤ) : List ProfileRun :=
  if y < -20 || 21 < y then [] else List.getD (if y < 4 then (if y < -12 then [[0x1860672b013b],[0x18606729013b],[0xbf25a100000000000000209077800000000000000000000180990930d82608bb],[0x2000810563654ad40000000000020903bc00000000000000000000001804c824c80000000000cc23e0ce8240b36],[0x1080851703abcbee24b4000000029605f00620000000000000000000a506fc2db00000002c6cddc4274e821cb36],[0x620623f24d08291c786000032308240ef00000000000000006013209303f2000097430d4ef646dce81f8ab6],[0xe40cd0563654ad4204c5520c8c20903bc0000000000000001804c824c91fc7402804cc23e0ce81d8a37],[0x760dd1703abcbee24b466c0ec429605f0062000000000000a506fc2db166485a2c6cddc4274e81b4a37]] else (if y < -4 then [[0x1f87e3f24d08291c786132a32308240ef0000000006013209303f21acc97430d4ef646dce81909b7],[0x3f0fd0563654ad4204c5520c8c20903bc000000001804c824c91fc7402804cc23e0ce8170938],[0x3f1f800c7c370aea3a800000000000000000000008b80eaf17dc24b433603b1052c05f00310000014a06fc16d859910b42c6c6ee109d000000000000000000000000002d3ee233d3d2f814d2ae],[0x803f3f002d093824ec6ed12792e306ec000000000000000fc91a10291c3c304ca864608240778018026409301f906b312e830d477b11b700000000000000047c39ef35cbef72e69bdca2f81292ae],[0xe07e7e03b1f0dc2ba8eb32fe284bd536b3ab79c00020ac365456a08130aa40c8c10480ef003004c8126447f0e8028046610f8300000000cfbddd2c35b96234b1ed3ee233d3d2f81091af],[0xf87ffc3ebef35f0e806c8578142e3ad89aa97f43927110b611140177c192020901de0060099024e0a181f345470d4f20204fa2be1db9ebef38d53397eb0addcbcb02f80e90b0],[0xfefff3fad88d35b974b0fbde1cb483599a945ceb097dc24b433603b0841203bc00c013205b0166442d0b1b1bb846d2ac7d96aba8b848327de8d6d963c232f80c8fb1],[0xffffffe0120550eb4fd14eb76db98cc2cbcbead529de68e7a7f0e6fa2603650ca415e31f226e81be410e0082403bc006004ca0d941898239c2ea03e024d6e5cda6c467bb28b1e9a8aa9f6b962c8d4d842e9b6fb570cf71e973037080a95ab]] else [[0x3fffffffff92d8d1bed0a4cf8ace70cd56cc3ceb3f0a484951685aa763e66d2576647fa388e29221e181314082803bc006004d00fc81acc25d03532449e540a637672e2824e91baa12cb09ac20ed3aee54ef6ef088f1a2f2bcf3d6f080895ab],[0x1ffffffff1178505e4f444e2a4d104bf64adc49c268c487cdc6d6e5e024e963f2a2fbe205215480a5a03bc006006f811fc1d002c623bce4b3a5aa66a12798488f29a66ac06bda6cf46e0e6f287042715c72767080693ad],[0x3ffffff8efddbc7b3275d7ea95d2f7a1873a3f64a0aa691719b2d26ee2f0431e02580062125850c11c932fe84d547730a572bf08be57fd3cfb93f95bf71ff70fffbef80490b0],[0x3ffffe320d5b4aa4f526aa06d380a5e7499acf3e16c61e1e1e181ab00360b6a3584a8d1cd14b16b96db95bffb9197466ed35e33bd816f8028db3],[0x3fff89c2b1515e3ab3a555aa8814c9a9068114e082000907b91f0a6155092a9f5658aee56232cd35ac0af8010ab6],[0x3fff89e5f197dec7b4bf57de8c7cd27917f1168083802c07cf213e65bd11fab0f67bef2be2bfce4fae3ef800cab6],[0x3ffffe329b5c66a72d2b1a0fb392660ac9e18f5c96e91e661e581d100b00c56371cabf1dd64d4cbdd9c23411693cd4adadc36456da4cf8024db3],[0x7ffffff0f214e074ced4bd34ab9499f4885476b4651a557a460e36a0273417c80cc205b0015c0a201524245833c4433652a4635474f486949834a9d4bb74cd14deb4f05501f5080450b0]])) else (if y < 12 then [[0xffffffff9081cf67ce4dcd33cc19caffc9e5c8cc27d226db65e484edc3f703004209815920ad60438015a07ec12f01df42d283c944c005b6c6ade7a4c8afc9c9cae3cbfdcd17ce31cf4bd065d17fd080652ae],[0x1ffffffc0fae4e944d7a4c604b46aa4ca955e85f07684671857ac484038d429681e62135e08a40438015a05c610bc1bc026c435f8456454d0643c73a883149286a1f4b2a4c444d5e4e784f9250ac5080852ae],[0x7ffffff2f41d6cc9e2d1d81fd537f4607ca221069191c2732385c44a8450043802b41710744198c4920be51f644e34bb41b433e3c8be536a2aaf5d17c99cf80a4fb1],[0xfefff3fad9a537e97911049e2e34a659e094e8ec2180124fe33f43cf8450043802b4170862a175844b8b581c324798ae0999c3aee8549296a90859c6c2f8f80c4fb1],[0xf87efc3ebf395f9a818487a8188e4398ac29a243d871a4b73916517c61a18228021c015a0b8428b8a9220285658d8c209a5068bfa9bd03f568e193b0ab3c5e2ecbc8f80e50b0],[0xe07e7e03b2025c4ea931338a2963d766b80b82800020d1369e57348258ac90d08114010e00ad05c214584bc0efa28f867f8fc000000000d149e0443be96e94caad706296d498f81051af],[0x803f3f002d0d982dac80514a93290778000000000000000fdb9a3529663cc44e9868408a0087005682e10a2a21786f0136231c879991f400000000000000048269fb95e4afa466fedd68f81252ae],[0x3f1f800c809713aa4c000000000000000000000008c14ec1980124fe33f43d0056a066c040800001c707f618c45d6112e2d6070c90da000000000000000000000000002d706296d498f81492ae]] else (if y < 20 then [[0x3f0fd068b69eae6a0965648d082280438000000005685c228b12f077d28f8cff3f00e816c938],[0x1f87e3f6ed1aa96679893a634208a010e0000000015a1708a2a42f1bc09b131c8f3347d0e818c9b7],[0x760dd182bb06c00a4fe67e8f402b5066c081000000000000e387f631897588972d60e194368e81b0a37],[0xe40cd068b69eae6a0965648d0822804380000000000000005685c228b12f077d28f8cff3f00e81d4a37],[0x620623f6ed1aa966798800034208a010e00000000000000015a1708a2a42f00009b131c8f3347d0e81f4ab6],[0x108085182bb06c00a4fe00000002b5066c0810000000000000000000e387f631880000002d60e194368e8218b36],[0x200081068b69eae680000000000228043800000000000000000000005685c228b00000000000cff3f00e823cb36],[0xbf6fa350000000000000228087000000000000000000000568b84a2ad825c8bb]] else [[0x15b5a8728c13b],[0x15b5a872ac13b]]))) ((y - (-20)).toNat % 8) []

private def profileX0 (y : ℤ) : List ProfileRun :=
  if y < -19 || 19 < y then [] else List.getD (if y < -3 then (if y < -11 then [[0x41827727813b],[0x19b30e200000000000000000000000000000000000008271ec8a4c83b],[0x103f27a11a47800000000020c0790000000000000000004113a92a400000000061f3bfcd8228ab6],[0x80081b2bad4c09c00000020c0790000000000000000004113a92a8000000a0a665be30d8208a36],[0x31022eafdf764b6cd900014c85fc0ca00000000000000ad8e3cb8a0008635923794d81e49b7],[0x19066fc9e84691ef0d4d199308301e4000000000004113a92a4fecd7897d61f3bfcd81c09b7],[0xe8366caeb5302755299308301e4000000000004113a92a9220e92a0a665be30d81a0937],[0x3f0fbabf7dd92db364ee053217f03280000000ad8e3cb8ab448635923794d817c8b8]] else [[0x1f1fbf27a11a47bc3534664c20c079000004113a92a4fecd7897d61f3bfcd81588b8],[0x3e3e0018876d338000000000000000000000000000001b2b2b52409c552864c08300790000004104ea12a84880e9228286658f8c000000000000000000000000000000600dcf86f813922e],[0x3f3e0019a16f67d7199ec71eb40000000000000000001d5f2fba496c66c87700a640bf8065815b071e17145a210c62c906f2800000000000000000000009aa75426e5fe475d856f811522e],[0xc03efc03621db4cf4ac657dc345771ecf6400000003cf263dc9ba8df3111214c817f00cb02b60e3c36e0c5e23c05d88e72000000000001cbfc13591d74286c2be00dcf86f80f512f],[0xf07df03d76d6affce498d26fb75b93af714f768014d08948f1e1a262c29902fe0196056c1c807f61af04be8c3e1dfe4b56b585a8bbccd890730e69f7dba5c6b6f80d5030],[0xfcffe3f594da32f2786115ba75657eac251a99b9d2b52409c552853c05fc032c0ad839112203a48a0a19964286a3e5857b86580371f467c3d73dbde6f80b4f31],[0x3ffffff010da6fc06ea66d8c8c8a6b93aa9ca9a5e8af27b866c1a5cae4d423dd62e6a2282177e0caa05fc019602b6095014541f582a5c39b64922588e67fa776686d2963ea5aab51ec490d5eee78ef92f0acf1c6f0809542c],[0x7ffffffff91adf093ef79ee5fed45ec2beb120a0fe9192822272b6634a53de44723506259a19b20eae05fc019602b80b841688218c30e640524fbe5f2a6e967e028d769ce8ae46bfe6d186e326f4c70667180729a70807542c]]) else (if y < 5 then [[0x3fffffff104d6f336e196cff6be56acb69b168978795669ea5a7a4b0e3ba22c361cca10e20610019602ba0db818bc2816378246ee565a65ce7540869e983ea9debb7ecd1edebef05f01ff139f0805522e],[0x3fffffc6e97cb8f73dea13cb57850ee6dd87428d7424265a48d989fd0842032c13a07f61f465d64f89a6cc5ef6e12e08dc9eba5776e2f22ded2bebf6f8034f31],[0x3ffff16b0e8f9c92380a6de0d759a5e33a28540c6a6859601980e3859f92f8374e91dd6a3b6177dcf1ede843d957c44ef8014c34],[0x3ffc43a475a8c81149a20642f283b102fa800109103560b141ef84f90c261cb442389610f8000937],[0x3ffff16f7e987ca3f82dee27d7e7a6ff3c5e55886c585d5021e10105ce13f33986964d731b7338007234e8d1da73c686f8010c34],[0x3fffffc6fb3cdc7784eaa1cc738746eb4d901a93642ba669c8f80a3a08c60438173886920025ee0fb7a7c7612ee59e11bcb07a7af729f2bbee47ee2ef8030f31],[0x1fffffff8f56ee3ced22ec08eaeee9d4e8bae7a146a625af64b883c1c2cb01d4411300698021c03a60e9e19a228d2383e47aa57186686773688d69a76ac16bdb6cf56e0f6f29704370805112f],[0xffffff0741bd69789eecd5d0de920b053dccc31e2545889d8d60130a1a001df81a0810e03a418d45db913931a2821d41eaff36f52fd8238bcf6fb07f843f4eff2aff6fef807112f]] else (if y < 13 then [[0xffffffd548e6b645b67c00d92974a26de3e505dc88b40be60d2e0d0408701d10a362a7480f95a13a7293bd652b45b78230f1e5bed334b5d6f8090e32],[0xfcffe3f598aa3a9287a1343ab265f8ad191c81bda2ba041385660580068204380e8840713063c14a439a094342a55d886b8c380f320be7f2d79bbea2f80b0f31],[0xf07df03d77cab1e4e868da0fc69bb22fae4ff08108d1c14b61e6826c82ba8341021c074420308691bd64db4c779e714c12b6fdababd2b89c3325ea26dc03c772f80d1030],[0xc03efc03625ab5494bba59c43827798d05800000003d4064789ce0e1a119615d41a0810e03a210143a78cd124a65f54eab800000000001ceec193929343fec5ae06bd042f80f112f],[0x3f3e0019b0af8657569f411fa80000000000000000001d8630084a0868007b40aea0d0408701d1080a18ec5db91392d7670f400000000000000000000009b63559ee8ee4d3d912f811122e],[0x3e3e001896ad520000000000000000000000000000001b522ba04138566068f08b6089c00000b705d614804c18f05290e6824fc5800000000000000000000000000000606bd042f813522e],[0x1f1fbf75a38a5b3cd13ca68f22d889c0000b7175947d0d2deb9b6e3bfce2d81548b8],[0x3f0fbb0d8049413400f685751a084340000000e89014c76bb789cdaef87ad81788b8]] else [[0xe8366d4aba104e5661a3c8b622700000000000b71759481306f05a43e827f16d819c937],[0x19066fdd68e296cf344f29a3c8b622700000000000b7175947d0d2deb9b6e3bfce2d81bc9b7],[0x31022ec36012504d0000015d468210d00000000000000e89014c7600089cdaef87ad81e09b7],[0x80081b52ae8413800000022d889c00000000000000000b71759480000000a43e827f16d8204a36],[0x103f75a38a5b000000000022d889c00000000000000000b7175947c00000000063bfce2d8224ab6],[0x1a0113000000000000000000000000000000000000016e80ac8a4883b],[0x16f6e8727413b]]))) ((y - (-19)).toNat % 8) []

private def profileX1 (y : ℤ) : List ProfileRun :=
  if y < -21 || 20 < y then [] else List.getD (if y < 3 then (if y < -13 then [[0x4182772b013a],[0x41827729013a],[0xbf27a11000000000000020c0790000000000000000000002089d4952d82608ba],[0x200081056b656ad48000000000020c03c800000000000000000000002084ea25500000000000ccb3e30e8240b35],[0x108085170babebeea4b6000000029905fc0650000000000000000000ad871e2e280000002c90de54298e821cb35],[0x620623f26d08a91e786800032608300f200000000000000008213a89523fb000097d30f8eff4700e81f8ab5],[0xe40cd056b656ad4a04e5528c9820c03c80000000000000002084ea25512207492828ccb3e30e81d8a36],[0x760dd170babebeea4b666c8ee029905fc065000000000000ad871e2e296888632c90de54298e81b4a36]] else (if y < -5 then [[0x1f87e3f26d08a91e786934632608300f20000000008213a89523fb1af097d30f8eff4700e81909b6],[0x3f0fd056b656ad4a04e5528c9820c03c8000000002084ea25512207492828ccb3e30e8170937],[0x3f1f800c8a3726ea72800000000000000000000008b84eaf97dd24b633643b8053205fc032c000015b071e17145a210c62c906f290a6000000000000000000000000002d45e241d3eef814d2ad],[0x803f3f002cf3f7fa6c19d07d918f0444000000000000000f3c98f726ea37cc444853205fc032c065815b071e1b7062f11e02ec4739113300000000000000046b79cdb588eeece58fda8af812d2ad],[0xe07e7e03b19bdb81a797305622fbca969e6b4f40001f933422523c786898b0a640bf806580cb02b60e403fb0d7825f461f0eff00000000cb8dd4cc24f940b46eecb8e127d1baf810d1ae],[0xf87ffc3ebd9f5c667b1c7ad7feee105845a8d5423e6cacad49027154a14f017f00cb0196056c1c889101d245050ccb1f184d8ab9edb18bde78b3b354ea84dcbfc8eaf80ed0af],[0xfefff3fad33d2b195f70d15dc7b3d9584691b4e5b96c322822efc32a82fe0196032c0ad84a814543eb0a971ab044baa84d8e4b97f826b23ae850d857c01af80ccfb0],[0xffffffe011f470da6fc06ea68da46cadabb6aabfe9c928d267dba6e4e5ee24f76400a309e24b619b20eae05fc0196019602b80b841688218c2c903bea4b565ac26a2e799a89069872a7deb74ac6bed630e78ef92f0acf1c6f2e0f080ad5aa]] else [[0x3fffffffff92c7f1adf093ef79ee5fed45ec2c0b29ea33293c2845674ea657e561246a6373a27ce1be610e206100196019602ba0db818bc23c0331a428651f2615e70ca80368fa29f16ae88bfe6d186e326f4c70667180729a73b470808d5aa],[0x1ffffffff1167704d6f336e196cff6be56acb69b188af67b8a6c1a5cae4d423dd62e6a1efe131608420196019604e80fec1af02a4a39b64922588e67fa776e86e0983ea9debb7ecd1edebef05f01ff139f253f0806d3ac],[0x3ffffff8eecfba5f2e3dcf7a84f2d5e143b9b8634ea7c511c9a83259a2c5c29200cb02820e3848810bd30e680a53f1af9c7097046e4f5d2bbb717916f695f5fbfd96f804d0af],[0x3ffffe31c9dac3a3e7248e029b7835d669790ee9961d1ccc1ac006e825a09503154a079bc848eeb51db0bbee78f6f421ecabe227d5eef802cdb2],[0x3fff89b1712eddf5b31b549685ecc558fdc0ffe059406785c11cde5cfd007a8df635ee9fe1a7cc1fa9def8014ab5],[0x3fff89b1b12f5df6b31d549a85f4c568fe010120288084861e1ce25d05008a8e16362ea061a8cc21a9e2f8014ab5],[0x3ffffe3257dbdfa61f28fe0b7b89f5f9e9bfcf19165b1d4a1bbc08c82da0c6832e4a361cc34b26b98db99c00391a7468ed39e343d826f8028db2],[0x3ffffff8f107becf371de13aa8731ce1d1bad3640ca8b513b9ac026142d502a5810e038210104c1911b31a2822141fb09772cf08de583d3d7b94f95df723f717ffcef80490af]])) else (if y < 11 then [[0xffffffff9070ef56ee3ced22ec08eaeee9d4e8bb47c026c965d284dbc3e502ee41f78136408c6021c021c05ce10d21bd62b063a7249de594a68b8782688d69a76ac16bdb6cf56e0f6f297043715d7080692ad],[0x1ffffffc0f9d6e836d696c4f6b35ca3aa943e84d0756465f8568c472037b428481c3411300698021c021c03a60e9e19a224a633d6434252ae621a718680f290609fceb07ec21ed3bee55ef6ff089f080892ad],[0x7ffffff2ef9d63c9d0d1b41f8d37645f5c9fe1021188c250434003bf0341021c04380e90635176e44e4b5d9e534c12b6fdababd2b89c3325ea26dc04c776f80a8fb0],[0xfefff3fad5252ee96710e09de6341658c092a8e7a16ea22d02f9834b8341021c04380e8851b153a407cad09b234576a9c5913b9dd8327252687fd8b5c0d6f80c8fb0],[0xf87efc3ebe195d5a7d047ea8068e1f9864291242b86d48ae8104e159816001a0810e021c074420389831e0a521cd049f8b4e46bb65b47be458bf736c6ab3dd1dc9a6f80e90af],[0xe07e7e03b1ba5bbea811314a24e3ce66a60b5e80001fba347052d879a09b20aea0d04087010e03a210184348deb26da63bcf3880000000cd05d7bc2ad94c74866ce7e185d276f81091ae],[0x803f3f002cfb9809ac3850ba92090538000000000000000f50191e2738386846585750682043808701d1080a1d3c66892532faa755d16c80000000000000047159d975a06f1be5eddb46f81292ad],[0x3f1f800c91d7362a91000000000000000000000008c20ec31804250434003da05750682043800001d1080a18ec5db91392d7670f50df800000000000000000000000002d74e29fd4aaf81492ad]] else (if y < 19 then [[0x3f0fd06a36a4ae8209c5660d1e22d844e000000005b85d62901306782a90ed04bf16e816c937],[0x1f87e3f74d1c296c79a13ca34788b61138000000016e1758a3e4349bd69b6b1def38c7e6e818c9b6],[0x760dd1843b0cc0225046800f682ba8682086800000000000e8880a31d976e89cad76e1ec37ee81b0a36],[0xe40cd06a36a4ae8209c5660d1e22d844e0000000000000005b85d62901306782a90ed04bf16e81d4a36],[0x620623f74d1c296c79a000034788b611380000000000000016e1758a3e43480009b6b1def38c7e6e81f4ab5],[0x1080851843b0cc02250400000002ba86820868000000000000000000e8880a31d80000002d76e1ec37ee8218b35],[0x20008106a36a4ae80000000000022d844e00000000000000000000005b85d629000000000000d04bf16e823cb35],[0xbf75a38000000000000022d889c000000000000000000005b8baca3ed825c8ba]] else [[0x16f6e8728c13a],[0x16f6e872ac13a]]))) ((y - (-21)).toNat % 8) []

private def profileX2 (y : ℤ) : List ProfileRun :=
  if y < -23 || 21 < y then [] else List.getD (if y < 1 then (if y < -15 then [[0x4182772e8139],[0x4182772c8139],[0x2d95db0c00000000000000001e4065000000000000000000000003fbad15d26d8a749b9],[0x404c5f056b6560000000000000020c03c8000000000000000000000000008213a895400000000000000f8c4934e8278cb3],[0x820101170babebee8000000000029905fc06500000000000000000000002b61c78b8a000000000037950a64d9ce8254c33],[0x1840614a2afc9b422a4780000000c9820c03c800000000000000000008213a89523fb000000030f8eff4700e8230bb4],[0xc40634c5f056b656ad4a04e5528c9820c03c800000000000000000008213a89544881d24a0a332cf8c4934e8210bb4],[0x398199170babebeea4b666c8ee029905fc0650000000000000002b61c78b8a5a2218cb2437950a64d9ce81ecb34]] else (if y < -7 then [[0x7f07f4a2afc9b422a479e1a4d18c9820c03c80000000000008213a89523fb1af097d30f8eff4700e81c8ab5],[0x3f07f4c5f056b656ad4a04e5528c9820c03c80000000000008213a89544881d24a0a332cf8c4934e81a8ab5],[0x3f87e001a74f10e80000000000000000000000000000022e13abe5f7492d8cd90ee014c817f00cb000000000ad838f0b8a2d1086316483794853136700000000000000000000000000000067c3def2f818542b],[0x3f8fe001b4872b5ddb5abff392400000000000000000023fb3cf263dc9ba8df3111214c817f00cb0196032c0ad838f0db831788f0176239c889980000000000000000000000a7df6e971adeb11e58ef816542b],[0xc03f1fc0368b9c20765368cbc9e18456e9d400000004a2a7e4cd08948f1e1a262c29902fe0196032c065815b07201fd86bc12fa30f877f91c000000000000200dc7d19f0f5cf6f79e6a9dcbef814532c],[0xf07fff03d9146e4dd4e59a5f15e5ee1b60d5cae9a850569b2b2b52409c552853c05fc032c06580cb02b60e444880e9228286658f8c249a588ecff5dd9c369963f4b56d45e241d3eef812522d],[0xfcfffe3f5fe9b06741f6463c11172b6c6954f7a239388a5b0c8a08bbf0caa0bf806580cb0196056c2540a2a1f5854b8d5820324fbebe55ba5bf018d6f39b6b11ddd9cb1ef810512e],[0xfffffffd6e069e5cc1588bef2a5a79ad3d4b0e7744bee925b19b21d5c17f00cb0196032c0ae05c216884318b241bca46eeacb5971ba99849f28168ddd971c24ef80e502f]] else [[0x3ffffffc0130e71f470da6fc08ebe6dc7acd0abd9eae329ec68f5a7fee7082611651aa423e32d226ea1be610e2061001960196019602ba0db818bc23c02ec43e1e4d8a5cf66c627bce8b3a9aa6aa12b97ec8ead85ee7d0f92f0acf1c6f2e0f3faf080c5728],[0x1ffffffffff93e1f2c7f1adf093ef79ee5fed460c43eb4d2a56295f6868a771e67b2584648da396e2a021e1a1316084201960196019604e80fec1af025f4354e44ba5426639272fe826a91d6a142b0b6c028d186e326f4c70667180729a73b474ce7080a5728],[0xfffffffff12817167704d6f336e196cff6be56acb89c968d2a7dba6e4e5ee24f76400a309e2132154a0a48019601960282071c12201d242c7e3bea4b565ac26a2e799a890e9880a9debb7ecd1edebef05f01ff139f253f36df0808552a],[0x3fffffff1006eeecedd2ecb8eb9eea84e96ae851074ee6582561246a6373a27ce18640c7c01ba01a204b40950145423ae331a428651f2616670d8823693d6a576b716c8b6da56ebf6fd970f370806522d],[0x3fffffc6b49c4f366a686cc8097e72d9a56cd25893ba6587073306e503e8034012e04ae18aa502cde2a37e585ad3f5ee6c69d9edb60f7086e9dde55af8048f30],[0x3ffff1596e6c5c4bb77d6cc6d525a17b3158433c519039901bc0c083f80e912e7e803d46fb1af74ff0d3e60fd4efbb7ef802cc33],[0x7fffe4ea48ba8f411a1a2b64452867108d309ef050000881b207d11f14616109429f86590ee622344d38ac10f8028b34],[0x3ffff159766c6c4bd77dacc75526a17d316043644b982d502180cf04278eee2e828045470b1b175030d46610d4f1bb82f802cc33]])) else (if y < 9 then [[0x3fffffc6c65c72b6b168fac92580aade1575aa5e83c22596c752873f045c04301f986371b9851bce1124795a92d865f74c7b9a1136567114eaf9e792f8044f30],[0x3fffffff102a6f106df66cdc6bc26aa8698e6874675ac65fa568e472037b4284818e00cca0232022005b40c681540246a33d6434252b0621e72ce846e960ea7aeb94ecaeedc8eee2effcf116f0806122d],[0x7ffffffff918af070ef56ee3ced22ec08eaeee9d548da27e366ec85f5c4ff04084311821ac15980a96021c021c0382080813061e0a2d3a3ca64c125b7e6aea7a5889c69a76ac16bdb6cf56e0f6f297043715d727770808142b],[0xfffffffc10b76f9d6e836d696c4fcb54aa5de967087047798682c58c0495439e82a7c1e68136408c6021c021c021c05ce10d21bd626da360a457654e2644e73ba83269292a200b16ec21ed3bee55ef6ff089f1a3f080a142b],[0x3ffffffc66c3be195d5a7d047ea8068e1f9864291242b866989ce0e1a11300d30087010e021c074c3a78cd124a65f54fb6a7235db2da3df22c5fb9b63559ee8ee4d4d916f80c112e],[0xfffffffd6efaa044c528938f399a982d7a4b887838c0212821a001df81a0810e021c04380e90635176e44e4b5d9c3d47aaae2d9a0baf7855b298e90cd9cfc30af80e102f],[0xfcfffe3f6026b0e142ea482414e7330c789516227638d85ba88b40be60d2e0d04087010e021c074428d8a9d203e5684d91a0a5507abfcdbd4bf5f8e2b3b2eb40de37cbdaf810112e],[0xf07f3f03d923ae6c55229ad916d9f00364a5d289b7906a1b522ba04138566058006820438087010e03a2101c4c18f05290e6824fc5a50d594ad16de08c3c796fb4cced74e29fd4aaf812122d]] else (if y < 17 then [[0xc03f1fc0368f6c281662a8ea4a1e84d0eac800000004a787ee8d1c14b61e6826c82ba8341021c043808701d1080c21a46f5936d31de79c51f980000000000203cc82f9fcb5e6efa8e707dd7af814132c],[0x3f8fe001b57b2d45df2ac793a1800000000000000000024223d4064789ce0e1a119615d41a0810e000004380e884050e9e334492997d53aae8b640000000000000000000000a89b700f1dceb6fe64af816142b],[0x3f87e001a84312d00000000000000000000000000000023083b0c60109410d000f6815d41a0810e000000000e884050c762edc89c96bb387a86fd3a08000000000000000000000000000006821dfaef818142b],[0x3f07f4cad06a36a4ae8209c5660d1e22d844e0000000000016e1758a404c19e0aa43b412fc5ca1ae81a4ab5],[0x7f07f4a78fdd3470a5b1e684f28d1e22d844e0000000000016e1758a3e4349bd69b6b1def38c7e6e81c4ab5],[0x3981991843b0cc0225046800f682ba86820868000000000000003a22028c765dba272b5db87b0dfce82e81e8b34],[0xc40634cad06a36a4ae8209c5660d1e22d844e00000000000000000016e1758a404c19e0aa43b412fc5ca1ae820cbb4],[0x1840614a78fdd3470a5b00000000d1e22d844e00000000000000000016e1758a3e434800000031def38c7e6e822cbb4]] else [[0x8201011843b0cc02000000000002ba868208680000000000000000000003a22028c760000000000387b0dfce82e8250c33],[0x404cad06a36a40000000000000022d844e000000000000000000000000016e1758a4000000000000000fc5ca1ae8274cb3],[0x2da95ba8000000000000000022708680000000000000000000000436aeede12d8a709b9],[0x16f6e872c4139],[0x16f6e872e4139]]))) ((y - (-23)).toNat % 8) []

private def profileX3 (y : ℤ) : List ProfileRun :=
  if y < -25 || 22 < y then [] else List.getD (if y < -1 then (if y < -17 then [[0x418277320138],[0x418277300138],[0x2830790000000000000000000000020a75952b82d06b8],[0x5c45bee800000000000000003c80ca00000000000000000000000000488b17df5cd8a88a38],[0x2040101431c5c2eaf800000000000000a6417f019400000000000000000000000002b61c78b8a000000000000010a64d9ce828cd32],[0x104030554bca2afc9b42200000000000c9820c03c800000000000000000000002084ea2548fec00000000003bfd1c05204e8268d32],[0x6100c24c5f056b656ad480005528c9820c03c800000000000000000000002084ea25512207490000ccb3e3124d5438e8248cb2],[0xe3018d431c5c2eafafba92d99b23b80a6417f01940000000000000000002b61c78b8a5a2218cb2437950a64d9ce8224c33]] else (if y < -9 then [[0x7703dd54bca2afc9b422a479e1a4d18c9820c03c80000000000000002084ea2548fec6bc25f4c3e3bfd1c05204e8200c33],[0x1fc0fe4c5f056b656ad4a04e5528c9820c03c80000000000000002084ea25512207492828ccb3e3124d5438e81e0bb3],[0x3fc1fd431c5c2eafafba92d99b23b80a6417f0196000000000002b61c78b8a5a2218cb2437950a64d9ce81bcb34],[0x3f87f800d5db8cdedc080000000000000000000000a5f51fd9e7931ee4dd46f988890a640bf806580cb0196032c0ad838f0db831788f0176239c889993f4000000000000000000000000003093e8dde126f819d4aa],[0x803f87f002dc779a16f67d7199ec71eb400000000000000128a9f933422523c786898b0a640bf806580cb0196032c0ad83900fec35e097d187c3bfc8e014810000000000000004d53aa1372ff23aec2be7c2f817d4aa],[0xe07fffe03b4e9e21db4cf4ac657dc345771ecf64000262f415a6cacad49027154a14f017f00cb0196032c065815b072224407491414332c7c6124d00000000e5fe09ac8eba143615f006e7c3def2f815d3ab],[0xf87fffc3ecad776d6affce498d26fb75b93af714f76871ce2296c322822efc32a82fe0196032c06580cb02b612a05150fac2a5c6ac101925b45ac2d45de66c48398734fbedd2e35bd622f813d2ac],[0xfeffff3fb081d94da32f2786115ba75657eac251a99d5f2fba496c66c875705fc032c06580cb019605702e10b44218c5920de5214c51f2c2bdc32c01b8fa33e1eb9edef3cd52f811d1ad]] else [[0x7fffffff3228dc9ba9cb34be2bcbdc36c1ab95d3509eeb31ee4dd46f988710610032c06580cb0196057436e0c5e23c05d88e722491588ecff5dd9c369963f4b56d45e241d3eef80fd1ad],[0x1fffffffc01428730e71f470da8fd86ee1adeaacf3ebfd2b066a0fa918e822272b6634a53de44723506291e1e1a13160842019601960196019604e80fec1af025f430f840524fbe5f2a6e967e028d6e9cdaac46bbb2cb1eda8ae9fef9710acf1c6f2e0f3faf514f080dd8a6],[0xfffffffffff94fbf3e1f2c7f1adf093ef79ee600d5dec672b702a796982a88be795269e65a7a4b0e3ba22c36204e154a0a480196019601960282071c12201d242828378246ee565a65c67532849e940aa376b2e2c256d1c8e326f4c70667180729a73b474ce75e87080bd8a6],[0x7fffffffff139b72817167704d6f336e196cff6be58ae369eca8f5a7fee7082611651aa423e32d2236617800c7c01ba01a201a204b4095014541f582eb23e1e4d8a5cf66c627bce8b3a9aaeaa20bb7ecd1edebef05f01ff139f253f36df487f0809d6a8],[0x1ffffffff10fdafe3aec9adafac95ab7baa61a947c845a74ee657e561246a6373a27d018640cb403e801a001a004b8095c145423ae331a428651f2615e70d2804491a2a342b4e2c682d822e9c2fb630d031ea3080813ab],[0x3ffffff8e5ffa8bf0afd88f9f7f1bbdf0fb5505a7e9624ee9161c1d361ff818700dc01a40c082e38c5b28166f051bdab3467c6f2ce2c1ce53ae477fcf461f193f4c6f80650ae],[0x3ffffe2e7bd42796af0a1dcdbb0e7502e7d20bb590ce14640e6406d00ce06041fbc746152d3bb69aad7bdb84b823727ae95ddb8bc8b6f804cdb1],[0x7ffffcaee93a922ea3d046868ad9114a1a76257e2d2c259013c01aa123448610a130b484a14fc32c8773111a269c5608bdb0f8040cb2]])) else (if y < 7 then [[0x7ffffcaee93a922ea3d046868ad9114a1a76257c2c2c1f6813d020a13cc4b110a130b484a14fc32c8773111a269c5608bdb0f8040cb2],[0x3ffffe2f09d54398e70e8dd69b20352668198c47912915140fbc08b822208ac258c80296a43dee9f1d84bb967846f2c1e9ebdca7caeef8048db1],[0x3ffffff8e837ad2f13dd9aba1b7202df9db66b5b3c971cf08965b1dea21581a40117044411583a80dd22b0470951ec2c2f69fef73e34fcf6fb07f843f4eff2aff6fef80610ae],[0x1ffffffff112130072eed2dd32cb92b9f2a85296b28518756665fa568c472037b4284c18e00d30045c0214021607e60c6e176c247633d6434252ae621c718a823a93daa57ab71ac8bada5aebfafd9b0f3b20db0807d3ab],[0x3fffffffff92a4f18af070ef56ee3ced22ec08eaef49f428fd6806870fc6190522442b8334c23e017ce0cca02320220022005b40c681540203e2f6e3eda4e465db26d1e7c8a8bf89b66ac16bdb6cf56e0f6f297043715d727773917080995a9],[0x7fffffffc11d170b76f9d6e836d69cc6eab77ea81098a4893879cc6a605af44b883c1c2cb0209c15980a96021c021c021c0382080813061e0a290e383e47aa5716668275ee855a94c6a432b3a0c30ed3bee55ef6ff089f1a3f2bdf080b95a9],[0x3fffffff8df279f730135870a17524120a7399863c4a8b113b1ac0296c3cd04d90463021c0438087010e05ce21a46f5936d31de821d41eaff36f52fd7e38acecbad0378df2f6eda4eab6f80d92ac],[0x7fffffff32475cd8aa4535b22db3e006c94ba5136f1f28323c4e7070d089806980438087010e021c074c3a78cd124a65f54eaba4ef594ad16de08c3c796fb4cced74e29fd4aaf80f91ad]] else (if y < 15 then [[0xfeffff3fb0a0598aa3a9287a1343ab265f8ad191c81d8630084a08680077e06820438087010e021c074831a8bb722725aece1ea1bf52aec435c61c079905f3f96bcddf51ce0ef81191ad],[0xf87fffc3ecb5177cab1e4e868da0fc69bb22fae4ff087b8e3616ea22d02f9834b8341021c0438087010e03a2146c54e901f2b426c8d052a6275b7ed5d5e95c4e1992f5136e01e3b9d6def81392ac],[0xe07f8fe03b508625ab5494bba59c43827798d058000265641a86d48ae8104e159816001a0810e021c043808701d1080e260c782948734127e2d28680000000e7760c9c949a1ff62d7035e821dfaef81593ab],[0x803f87f002dcf19b0af8657569f411fa800000000000000129e1fba347052d879a09b20aea0d04087010e021c04380e8840610d237ac9b698ef3ce28fcd4ba8000000000000004db1aacf7477269ec89e87ef81794aa],[0x3f87f800d6558dd2ddf00000000000000000000000a6912111ea0323c4e7070d08cb0aea0d040870000000004380e884050e9e334492997d53aae8b6542d8000000000000000000000000030c2e93be1e2f81994aa],[0x3fc1fd4454610ec330089411a003da0aea1a0821c000000000003a22028c765dba272b5db87b0dfce82e81b8b34],[0x1fc0fe4cad06a36a4ae8209c5660d1e22d844e0000000000000005b85d62901306782a90ed04bf17286d51ee81dcbb3],[0x7703dd55f4a78fdd3470a5b1e684f28d1e22d844e0000000000000005b85d628f90d26f5a6dac77bce31f9d2eae81fcc33]] else [[0xe3018d4454610ec330089411a003da0aea1a0821a0000000000000000003a22028c765dba272b5db87b0dfce82e8220c33],[0x6100c24cad06a36a4ae800005660d1e22d844e00000000000000000000005b85d629013067828000d04bf17286d51ee8244cb2],[0x104030555f4a78fdd347000000000000d1e22d844e00000000000000000000005b85d628f90d200000000003ce31f9d2eae8264d32],[0x20401014454610ec3000000000000000aea1a0821a00000000000000000000000003a22028c76000000000000010dfce82e8288d32],[0x5c6cc020000000000000000044e10d000000000000000000000000004c3b356048d8a84a38],[0x28b689c00000000000000000000005baeba3eb82cc6b8],[0x16f6e872fc138],[0x16f6e8731c138]]))) ((y - (-25)).toNat % 8) []

private def profileX4 (y : ℤ) : List ProfileRun :=
  if y < -26 || 22 < y then [] else List.getD (if y < -2 then (if y < -18 then [[0x82783300b8],[0xa0c182773181b7],[0x15b0e6ea0000000000000000000000019400000000000000000000000000000a97e65fc00d928cb37],[0x400805bcb431c5c2000000000000000000a6417f019400000000000000000000000000000ad871e2e280000000000000000136758a0e82c4eb0],[0x810060154bca2afc9800000000000000c9820c03c8000000000000000000000000008213a89523fb0000000000000047014815d08e82a0e30],[0x18200c15763317c15ad958000000154a32608300f2000000000000000000000000002084ea255122074900000003e3124d5438e8280db1],[0xc300c35bcb431c5c2eafafba92d99b23b80a6417f01940000000000000000000000ad871e2e296888632c90de5429936758a0e825cdb1],[0x39c079954bca2afc9b422a479e1a4d18c9820c03c800000000000000000008213a89523fb1af097d30f8eff47014815d08e8238d31]] else (if y < -10 then [[0x7f80ff5763317c15ad95ab52813954a32608300f200000000000000000002084ea25512207492828ccb3e3124d5438e8218cb2],[0x3fc0ff5bcb431c5c2eafafba92d99b23b80a6417f0196000000000000000ad871e2e296888632c90de5429936758a0e81f4cb2],[0x3fc1fe001c1bf45c800000000000000000000000000000297d47f679e4c7b93751be6222429902fe0196032c06580cb0196056c1c786dc18bc4780bb11ce444cc9fa16b50000000000000000000000000000006e5fec2af81d5628],[0x3fc1fe001cef7603e451b93753940000000000000000002a974a2a7e4cd08948f1e1a262c29902fe0196032c06580cb0196056c1c807f61af04be8c3e1dfe4700a4080000000000000000000000b51789074fbf1adf2c6f81b5628],[0xc03ffffc036f55cf3f7fa6c19d07d918f04440000000576298bd0569b2b2b52409c552853c05fc032c06580cb0196032c0ad839112203a48a0a19963e30926950e00000000000235bce6dac4777672c7ed45e9f6f8195529],[0xf07ffff03dabb719bdb81a797305622fbca969e6b4f53a4a1c7388a5b0c8a08bbf0caa0bf806580cb0196032c065815b095028a87d6152e356080c92da2b3665c6ea66127ca05a37765c7093e8dde126f817542a],[0xfcffffe3f6685bd9f5c667b1c7ad7feee105845a8d545c2757cbee925b19b21d5c17f00cb0196032c06580cb02b817085a210c62c906f290a626ce5cf6d8c5ef3c59d9aa75426e5fe475d856f815532b],[0xffffffffd8876d33d2b195f70d15dc7b3d9584691b4f3c98f726ea37cc43883080196032c06580cb0196057436e0c5e23c05d88e7222665426c725cbfc13591d74286c2be00dcf86f813522c]] else [[0x3fffffffc6d21cad776d6affce498d26fb75b93af714f768014d08948f1e1a262c21080cb0196032c06580cb04e81fd86bc12fa30f877f92d5ad616a2ef336241cc39a7df6e971adeb11e58ef811532b],[0x3ffffffff0130e71f490f26ffbaf04ae0ded172c206b29aa32e93c2845674ea657e561246a6373a2b52204e154a0a4801960196019601960282071c12201d242828332c428651f2615e70ca80368fa29f0eae7abde6cd52dcbeec2afb9f0b111c6f2e0f3faf080f5826],[0x3fffffffffffd4fbf3e1f2c7f1adf093ef7a0e77ed812c8a2b936a9ca9a5e8af27b866c1a5cae4d423dd62e6a228217800c7c01ba01a201a201a204b4095014541f582a5c39b64922588e67fa776686d2963ea5aab516c482d3f6e368f4c70667180729a73b474ce75e87080d5925],[0x3ffffffffff14923378325e3144302a2f102df62cdc4bda2ae369ec68f5a7fee7082611651aa423e32d2236817800cb403e801a001a001a004b8095c14541f582eb23e1e4d8a5cf66c627bce8b3a9aa6aa1ab98ccaeadc8aee2affcb116b230b34ab464b57eb080b9826],[0xfffffffff11f470da6fc06ea66d8c6c726b586a3e893c6845a74ea657e561246a6373c27d018ce0ee6061c01b801a001a406040b8e146023ae331a428651f2615e70ca803e8fb0a10eb2aec44ed5eee78ef92f0acf1c6f2e0f0809d529],[0x3fffffff0f56ae3cad22ac08aaeea9d4a8baa7a0c69ea5a7e4b103ba42ca21f681230085003e801a003d008380dc01ae42822378246ee566265d4773288d29a72ac12bdb2cf52e0f2f29304330808122c],[0x3fffffc65c7b9ef509e5abc287736ec39d40c203b333c4c0863305cd061c03781810536144642fcbae1dfd4d56bdedc25c11b93d74aeedc5e45bda56f8064f2f],[0x7fffff97caab2d4d8a8974efa998d2a4a445869d49808c650b98059806080d60a5e288886118574020a3798d73a7e869d307aa775dbecd1cf805ce30]])) else (if y < 14 then (if y < 6 then [[0x7fffff98112bba4ea48ba8f411a1a2b64468c6e389ec0c230968095801081d90b3028108dd19714254a7e19643b9888d134e2b045ed8cf50f8058e30],[0x7fffff97caab2d4d8a8974efa998d2a4a445869d09608ba10a0c04f406101070ad029ec88c18574020a3798d73a7e869d307aa775dbecd1cf805ce30],[0x3fffffc65c9b9f350a65acc2897372c3a540e204531be49005d20509045c043019e057014fa4464bdd9e5a4d5abdf5c26c11d93db4af6dc6e45dda5af8064f2f],[0x3fffffff0f7a2e602d462c2c2b1229f828de27c426aa85afa4b8e3c222d56201812e008c4045c021806780ae010ce1dd62b103a7047b6571c67ca796a8b0a9caaae4abfead18ae32af4cb066b0807d22c],[0xfffffffff1217f0fdefe3eec9edafec95eb7bea61e948484d2756665f8568c472037b8284c19820f5e0690022e0214044408ac0ea01772269c33e2434252ae621a718880f691a6a346b4e6c686d826e9c6fb670d071ea7304708099529],[0xffffffffffd281b167b04daf33ae19acffabe60aeae9f428fd4806870fc6190522442b8334c23e417ce0d30045c02140214021607e60c6e176c20442f6e3eda4e465db26d1e7c8a8bf69b64aad2bb82cd22dec2f063020313a3254336e3080b5628],[0xfffffffff10b76f9d6e83cd88ac91eb9b0aa449ad88b6c7c006c945d284dbc3e502ee422d017ce0cca023202200220022005b40c681540203e2b423a7249de594a68b67822878e96faa666b5d2c540d4aee55ef6ff089f1a3f080d1529],[0x3ffffffff1e18f85668f6c281662a8ea4a1e84d0eac997e2b4647206f68ae8104e1598152c087010e021c04380e0840413063c14a439a094342a55d886b8c380f320be7f2d79bbea39c1f75ef674fc56f80f142a]] else [[0x3fffffffc6d5ecb5177cab1e4e868da0fc69bb22fae4ff08108d1c14b61e6826c8231810e021c0438087010e05ce21a46f5936d31de79c5304adbf6aeaf4ae270cc97a89b700f1dceb6fe64af811132b],[0xffffffffd896ad5252ee96710e09de6341658c092a8f50191e2738386844c034c021c0438087010e021c074c3a78cd124a65f54eaba2d954e2c89dceec193929343fec5ae06bd042f813122c],[0xfcffffe3f66c2be195d5a7d047ea8068e1f9864291246107618c0212821a001df81a0810e021c0438087010e03a418d45db91392d7670f50dfa7415db2da3df22c5fb9b63559ee8ee4d3d912f815132b],[0xf07ffff03dacab1ba5bbea811314a24e3ce66a60b5e93b821ee38d85ba88b40be60d2e0d04087010e021c043808701d10a362a7480f95a136468295313aba96682ebde156ca63a433673f0c2e93be1e2f817142a],[0xc03fc3fc036f92cfb9809ac3850ba92090538000000057b0995906a1b522ba04138566058006820438087010e021c04380e8840713063c14a439a093f16943554780000000000238acecbad0378df2f6eda3eab2f8191529],[0x3fc1fe001cfeb622648eb9b154880000000000000000002abe4a787ee8d1c14b61e6826c82ba8341021c0438087010e021c074420308691bd64db4c779e7147e6a5d40000000000000000000000b5d38a7f52af20bf382f81b1628],[0x3fc1fe001c2b347b00000000000000000000000000000029a448447a80c8f139c1c34232c2ba8341021c00000000000021c0744202874f19a2494cbea9d5745b2a16d6ee8000000000000000000000000000006ebdece6f81d1628],[0x3fc0ff5c194454610ec330089411a003da0aea1a0821c000000000000000e8880a31d976e89cad76e1ec37f3a0d986e81f0cb2]]) else (if y < 22 then [[0x7f80ff57b132b41a8da92ba0827159834788b611380000000000000000005b85d62901306782a90ed04bf17286d51ee8214cb2],[0x39c079955f4a78fdd3470a5b1e684f28d1e22d844e00000000000000000016e1758a3e4349bd69b6b1def38c7e74baddeee8234d31],[0xc300c35c194454610ec330089411a003da0aea1a0821a0000000000000000000000e8880a31d976e89cad76e1ec37f3a0d986e8258db1],[0x18200c157b132b41a8da90000000159834788b6113800000000000000000000000005b85d6290130678280000003f17286d51ee827cdb1],[0x810060155f4a78fdd000000000000000d1e22d844e000000000000000000000000016e1758a3e4348000000000000047e74baddeee829ce30],[0x400805c194454610000000000000000000aea1a0821a00000000000000000000000000000e8880a31d8000000000000000013a0d986e82c0eb0],[0x15baa7380000000000000000000000021a00000000000000000000000000000ad2e837cecd9288b37],[0x56f6f6e873141b7]] else [[0x16e8832c0b8]]))) ((y - (-26)).toNat % 8) []

private def profileX5 (y : ℤ) : List ProfileRun :=
  if y < -26 || 21 < y then [] else List.getD (if y < -2 then (if y < -18 then [[0x418277328137],[0x409176000000000000000000000000000000000000000000000000038ffeeb92ecb37],[0x2000000177fd2fb1fd80000000000000000000005fc065000000000000000000000000000000000ad871e0000000000000000000013f45ad4e82dcf2f],[0x10000005899d763317c15a0000000000000000008300f20000000000000000000000000000008213a89544881d240000000000493550e5f3ce82b8f2f],[0x600000259973a4c38ee2280008a0977e32b08300f20000000000000000000000000000008213a89565151f58a9700010194b6959b6170e8298eaf],[0xe20018d77fd2fb1fdbcf2c7ba6ea6f9911229905fc06500000000000000000000000000ad871e36e18bc8f02ec4e7244cd3f45ad4e8274e30],[0x76001dd899d763317c15ad95ab52813954a32608300f2000000000000000000000008213a89544881d24a0a332cf8c493550e5f3ce8250e30],[0x1fc007e59973a4c38ee22ad868a0977e32b08300f2000000000000000000000008213a89565151f58a9735610194b6959b6170e8230db0]] else (if y < -10 then [[0x3f801fd77fd2fb1fdbcf2c7ba6ea6f9911229905fc0658196065819606581960ad871e36e18bc8f02ec4e7244cd3f45ad4e820cd31],[0x3f003f800e313a74f10e80000000000000000000000c06554ba5153f266844a478f0d131614c817f00cb0196032c06580cb0196056c1c807f61af04be8c3e1dfe4700a4097420000000000000000000000000033e1ef79ee5ef81ed6a7],[0x803f9f3f002e9afb4872b5ddb5abff39240000000000000015d8a62f415a6cacad49027154a14f017f00cb0196032c06580cb0196056c1c889101d245050ccb1f184934a8717cf00000000000000053efb74b8d6f588f2c7f4faf81cd6a7],[0xe07f3efe03b837e8b9c20765368cbc9e18456e9d40002ccb4e92871ce2296c322822efc32a82fe0196032c06580cb0196032c0ad84a814543eb0a971ab0406496d159b00000001006e3e8cf87ae7b7bcf354ee5fec2af81ad5a8],[0xf87e7dfc3ed80f9146e4dd4e59a5f15e5ee1b60d5caea18d1709d5f2fba496c66c875705fc032c06580cb0196032c065815c0b842d108631648379485313672c5067faeece1b4cb1fa5ab6a2f120e9f7e35af818d4a9],[0xfefefbf3fb3cfdfe9b06741f6463c11172b6c6954f7a3fb3cf263dc9ba8df310e20c2006580cb0196032c06580cb02ba1b7062f11e02ec4739113327e85f2add2df80c6b79cdb588eeece58fda8af816d3aa],[0x7ffefffff3576e337b7034f2e60ac45f7952d3cd69ea5873f266844a478f0d1316108406580cb0196032c06580cb04e81fd86bc12fa30f877f91c02b2d65c6ea66127ca05a37765c7093e8dde126f814d3aa],[0x3fff7ffff8ebe3b8ef342decfae333d8e3d6bff77082c22d46aa11f365656a48138aa50a48032c06580cb0196032c0a0838e12203a48a0a19963e309b1573db6317bcf16766a9d509b97f91d7615f3e1f72ef812d4a9]] else [[0x7ffffffffcf27fc6274e9e21db4cf4ac657dc345771ecf65611a46d396e5b0c8a08bc00c7c037406880d101a2034412d04a814543eb0a971ab044baa84d8e4b97f826b23ae850d857c01b9f0f7bcf72ffdcaf810d4a9],[0x1fffffffffc13beb2a4b18ab070cf6eae77ed80ec8a2b936a9ca9a5e8af27b866c1a5cae4d423dd62e6a228417800cb403e801a001a001a001a004b8095c14541f582a5c39b64922588e67fa776686d2963ea5aab516c482d3eee362f2d5043315d3277339134ab3080f18a5],[0x3fffffffe0146ef354f23af120f006eeecedd30cd0ebda2ae329ec68f5a7fee7082611651aa423e32d4236817b80ee6061c01b801a001a001a406040b8e14601f582eb23e1e4d8a5cf66c627bce8b3a9aa6aa12b986c8f8da56ebf6fd970f3720d73277441755b7080d58a5],[0xffffffe011d130b72f9d2e832d692c4f2b354a33293c6845674ea657e561246a8373c283a1b00111a085003e801a001a003d008380dc0169223ba331a428651f2615e70ca80368faa9f1cb07ac21ad3bae55af6fb089b1a3b2bdb080b95a8],[0x3ffffe00f336e196cff6be56acb69b168978795669ea5a7c4b103c0e2ed4219c14640a84061c01b801a406040a6c0ff41d162a50378e46ee565a65ce7540869e983ea9debb7ecd1edebef05f01ff0809d2ab],[0x7ffffff31c9dac3a3e7248e029b7835d689b5d01d199e260431982e6830e01b403381810536144642fcbad9df84932b51db0bbee78f6f421ecabe227d5eef8084fae],[0x7ffffff33705e10aa8131c21d03ad06400a7891159ab7283635fc373027e018203540f3864916784760c3c200d4f8cc251cb2423496094f52e526574dc88f8078fae],[0x7ffffff348a6044aee93a922ea3d046868b05922f1ca829e635fc37303700276030017e06c116804b50d45224153f4cb21dcc44689a715822f6c67a8e0f0f8070fae]])) else (if y < 6 then [[0x7ffffff348a6044aee93a922ea3d046868b05922f1ca829e434fc3108371027603081998727172c4b50d45224153f4cb21dcc44689a715822f6c67a8e0f0f8070fae],[0x7ffffff33705e10aa8131c21d03ad06400a7891151a7726ae32ec31001b9018604141100682172a48c4c67200d4f8cc251cb2423496094f52e526574dc88f8078fae],[0x1fffc03257dbdfa61f28fe0b7b89f5fa49fed04a99f626b432f83118348022e088822b068a172e48ccc679f714c20b98db99c00391a7468ed39e343d826f8080fae],[0x3ffffe00f56ee3ced22ec08eaeee9d4e8bae7a146a665afa4b8e3cc22f84224c15140af80690022e044408ac0d1413021ffe2d423a7c49dc57226688773688d69a76ac16bdb6cf56e0f6f2970437080992ab],[0xffffffe011f4b0daafc0aea6ad8cac72ab58aa3f0943e84d2756465f8568c472437b828ee1bb0119208c4045c0214021606780ae010ce19a426a83608434e52ae621a718680f49062a112b2b2c452d5f2e792f9330ad31c732e13080b55a8],[0x7fffffffc1144702a6f106df66cdccbe1aaeae9f408fd4806870fc6190522442b8335023e418340f5e0690022e02140214044408ac0ea0177222702f7a3eda4e465db26d1e7c8a8bf69b62aad0ba3ecaeedc8eee2effcf116f230f080d15a8],[0x1fffffffffcf7a8e7f6d88ac91cb9b0aa449ad88b6c7c006c945d284dbc3e502ee422d217ce0d30045c021402140214021607e60c6e176c20442b423a7249de594a68b67822878e96faa666b5d2c53ed4ace41af4cb066b080ed4a9],[0x7ffffffffcf2f9c71b508625ab5494bba59c43827798d05963024aa39e85ba88b40be70cca046408801100220044016d06341540407cad09b234576a9c5913b9dd8327252687fd8b5c0d7a0877ebf78dfe88f81094a9]] else (if y < 14 then [[0x3fff7ffff8ec5db9e33615f0caead3e823f5403470fcc321489215c36a457408270acc0a960438087010e021c04380e0840413063c14a439a093f169c8d76cb68f7c8b17ee6d8d567ba3b934f644f43ff7eaf81294a9],[0x7ffefffff35956374b77d5022629449c79ccd4c16bd25c43f7468e0a5b0f341364118c087010e021c0438087010e05ce21a46f5936d31de79c51f9ab8b6682ebde156ca63a433673f0c2e93be1e2f81493aa],[0xfefefbf3fb3ee6026b0e142ea482414e7330c78951624223d4064789ce0e1a11300d30087010e021c0438087010e03a61d3c66892532faa755d16ca85b5fe6dea5fafc7159d975a06f1be5eddb46f81693aa],[0xf87e7dfc3ed889923ae6c55229ad916d9f00364a5d28a2291841d8630084a08680077e06820438087010e021c043808701d20c6a2edc89c96bb387a86fd3a0acc368b6f0461e3cb7da6676ba714fea55e416f81894a9],[0xe07f3efe03b85668f6c281662a8ea4a1e84d0eac80002cf24ee087b8e3616ea22d02f9834b8341021c0438087010e021c04380e8851b153a407cad09b23414a989d5d48000000101e6417cfe5af377d47383eebdece6f81a95a8],[0x803f803f002ea29b57b2d45df2ac793a180000000000000015ec265641a86d48ae8104e159816001a0810e021c0438087010e021c074420389831e0a521cd049f8b4a1aaa3d808800000000000000544db8078ee75b7f325f5b6f81c96a7],[0x3f003f800e38da84312d00000000000000000000000c10155f253c3f7468e0a5b0f34136415d41a0810e021c0438087010e021c074420308691bd64db4c779e7147e6a5d577b800000000000000000000000003410efd7ef1af81e96a7],[0x3f801fd79353492113d40c8f273870d11962ba86820870000000000000000000e8880a3a799a2929afaaeabc5b342ddbbae8208d31]] else [[0x1fc007e59e53b843dce362dd48b417cc34d08b6113800000000000000000000016e1758a4254ea03ead0b647052cc4f5d4e256e822cdb0],[0x76001dd8ad57b132b41a8da92ba0827159834788b6113800000000000000000000016e1758a404c19e0aa43b412fc5ca1b547e022e824ce30],[0xe20018d79353492113d40c8f273870d11962ba868208680000000000000000000000000e8880a3a799a2929afaaeabc5b342ddbbae8270e30],[0x600000259e53b843dce3600008b417cc34d08b61138000000000000000000000000000016e1758a4254ea03ead08001052cc4f5d4e256e8294eaf],[0x100000058ad57b132b41a80000000000000000008b61138000000000000000000000000000016e1758a404c19e0a00000000004a1b547e022e82b4f2f],[0x2000000179353492110000000000000000000000682086800000000000000000000000000000000e8880a00000000000000000000142ddbbae82d8f2f],[0x8601c400000000000000000000000000000000000000000000000000000080b0dac92e8b37],[0x16f6e87324137]]))) ((y - (-26)).toNat % 8) []

private def profileX6 (y : ℤ) : List ProfileRun :=
  if y < -27 || 21 < y then [] else List.getD (if y < -3 then (if y < -19 then [[0x177768abd814c],[0x177ec7a176000000000000000000000000000000000000000000000000000000000000000000000000000000000000951454c83a90ad],[0x8000000177ec7a176000000000000000000000000000000000000000000000000000000000000000000000000000000951455f58c837902d],[0x1800000150c7170babebee80000000eae0ea800000000000000000000000000000000000000000000000000000200b845a2000000037950a64d9ce82f4fae],[0xc0000435bcb431c5c2eafafba92d99b23ab83da00000000000000000000000000000000000000000000000802e116888632c90de5429936758a0e82c4fae],[0x39800199665ce930e3b88ab61a2825df8c7a0f200000000000000000000000000000000000000002109505151f58a9735610194b6959b6170e8298f2e],[0x7f0007f5bcb431c5c2eafafba92d99b23ab83dc0000000000000000000000000000000000000000862e116888632c90de5429936758a0e8278eaf],[0x3f0007f690377fd2fb1fdbcf2c7ba6ea6f99112299000000000000658196065819600000000000db862f23c0bb139c91334fd16b565d8e8244eaf]] else (if y < -11 then [[0x3f8007e001dc2f7aa8000000000000000000000000000003019552e9454fc99a11291e3c344c585320000000000000cb0196032c065800000000e403fb0d7825f461f0eff23805204ba11a0300000000000000000000000000000074fbf962f8225825],[0x3f878fe001e967951eaedc66f6e040000000000000000003133576298bd0569b2b2b52409c552853c0000000006580cb0196032c06580cb00000e444880e9228286658f8c249a5438be780000000000000000000000c24fa377849f849fffef8205825],[0xc03f0f1fc0375f1dc779a16f67d7199ec71eb40000000649ab32d3a4a1c7388a5b0c8a08bbf0caa0bf800000cb0196032c06580cb019600002540a2a1f5854b8d5820324b68acd985c0000000000026a9d509b97f91d7615f3e1f72ef81e5726],[0xf07f1e3f03dc6274e9e21db4cf4ac657dc345771ecf656f2a86345c2757cbee925b19b21d5c17f00000196032c06580cb0196032c0ae05c216884318b241bca42989b3962831d272ff04d6475d0a1b0af80373e1ef79ee5ef81c5627],[0xfcfe3cfe3f6d21cad776d6affce498d26fb75b93af7152fa8fecf3c98f726ea37cc43883080000032c06580cb0196032c065815d0db831788f0176239c889993f42d6a6a2ef336241cc39a7df6e971adeb11e58ef81a5528],[0xfffc79fffda2e7081d94da32f2786115ba75657eac2528a9f933422523c786898b0842032c06580cb0196032c06580cb04e81fd86bc12fa30f877f91c02902615ee19600dc7d19f0f5cf6f79e6a9dcbef8185429],[0x3fff3cfffc73bdd80f9146e4dd4e59a5f15e5ee1b60d5cae9a850569b2b2b52409c55285240196032c06580cb0196032c0a0838e12203a48a0a19963e309269623b3fd77670da658fd2d5b51789074fbf1adf2c6f8165528],[0x3fff9effff0fd82ee16deaacf3ebfd2b066a0fa918e822272b6634a53de4472388a2d86228217800c7c01ba01a201a201a201a201a204b4095014541f582a5c356040644fbe5f2a6e967e028d6e9cdaac46bbb2cb1eda8ae9f6f96308cf08145627]] else [[0x7fffffffff901eaf27ee312d3a6c43ab4cea56295f6868a771e67b2584648da396e2d86228417800cb403e801a001a001a001a001a004b8095c14541f582a5c356044ba5426639272fe826a91d6a142b0aec01acf86def2ee5efdcb0d3708129627],[0xfffffffffdcef7603e451b9375396697c5797b86d83572ba6a13dd65cd88a10bdc0ee60c3806e00d001a0034006903020b8e28c07d6152e39b69245623b3fd77670da658fd2d5b51789074fbf1adf2cef810d429],[0x1fffffffe1d93b71ee687bd9f5c667b1c7ad7feee105845a8d5424065a88f48cf5111a10a00fa00d001a003400f4041c0dc02d247d917593e1e9b1573db6317bcf16766a9d509b97f91e761974e1fb62f80f1429],[0x1ffffff86160b29f46664f0c22b74eacafd585235437a654d874d09a70a840c3806e00d001a40c0829b07fa18c44bd0cc9a14351f2c2bdc32c01b8fa33e2eba25ff3d186f80d512c],[0x1ffffe131ca230bcab69e8b4f92de9f20310847a05a6065c085007d006801e80838194048a0fa52c8273791beab2d65c6ea7612b4b05a7aaf80b8e2f],[0x3fffc05ac3a3e7248e029b7845f4ea4291371bd22a6c3a684008542061c037818105360ed4315c979998f40569b216b4b6177dcf1ede843d957c44ef809cf2e],[0x7ffffffe6e96cb8d73daa134b56850ce6d98cc29e144da6f44a9a8e9910000e6006d80c101ac0c043b18c5625e4663901727c35ef8e12a08d49eaa5756e2b22d6d2aebf4f809512c],[0x7ffffffe70cacff57caab2d4d8a8974efa99e62c1448bc72a4a9a8e9910000e6809e00c001800bf43b18c5625ec6a2912029f76360e9fa1a74c1ea9dd76fb3476f5ef05cf808d12c]])) else (if y < 13 then (if y < 5 then [[0x7ffffffe71e4d2298112bba4ea48ba8f411a732d2e4af07708b060e570dd0122812a802103b210343e60c3827dc6e911ad2b116594ee622344d38ac117b633d47078f290f808912c],[0x7ffffffe70cacff57caab2d4d8a8974efa99e62c1448bc72a0a7a8dd50e740dc409d80c201840cd43ce0caf26986a2912029f76360e9fa1a74c1ea9dd76fb3476f5ef05cf808d12c],[0x7fffe05cf6a84d2d5a14339b66330a7811169b0d28e2375439d02d201860308083833a0f3832bc9a599e741089f0d7be384a823527aa95d5b8ac8b4f8094f2e],[0xffff1bc45f63425c358d8828e86ec0e7a231045c08606782b80f48658a69acf4c10b393db8db0cfdd2e809cb32],[0x1ffffe136362603ce96a66b5f530b9f7831b849005d2069608c408b8086033c0ae01e9054d91192f6a795d27a2ca4668eebea1a8cc21a9e2f80b4e2f],[0x1ffffff8627bb35d475650fc2687564cbf15a42392385a563877909e30af80d2008b810a0444115834509811bd251b4d8522ba52bac435c61c07990613f9ec1fe10fd3bef80d112c],[0x1fffffffe1dda774e66c3be1b5d5a7d047ea8068e1f9864291242bc66a09218d3111921188117010a0214042c19e057010ce334889d98d03ee69c8d76cb68f7c8b17ee6d8d567ba3d9357696f5fdfd9af80ed429],[0xfffffffffdcfef622648eb9b1548a6b645b67c00d92974a26de3e505dd08b48c1a0f5e0d2008b810a0214042811104560ea02ee489c15a43a7293bd652b45b78230f1e5bed333b5d38a7f52af20cf386f8109429]] else [[0x7ffffeffff90264f2f8e38cd420c4b4b548a5dc967087047798682c58c0495439e82dd422d217ce0d30045c0214021402140214021607e60c6e176c20442b423646457654e2644e73ba83269292a1feb16ac0d6d042dfaeef1afe870df508125627],[0x3fff9effff0fdfcee90df24cfb8c04cb0e0a1749208829c733063c4545844ec38d82dd422d017ce0cca02320220022002200220022005b40c681540203e2b423646414a507a5fe66f527ebe8e2a9d96ad02bc6ecbdadb46eab2fa1f098b08141627],[0x3fff3cfffc73fad889923ae6c55229ad916d9f00364a5d289b7906a1b522ba04138566054b021c0438087010e021c04380e0840413063c14a439a093f169435652b45b78230f1e5bed333b5d38a7f52af20bf382f8161528],[0xfffc79fffda3db0a0598aa3a9287a1343ab265f8ad1929e1fba347052d879a09b208c60438087010e021c0438087010e05ce21a46f5936d31de79c51f9a975621ae30e03cc82f9fcb5e6efa8e707dd7af8181429],[0xfcfe3cfe3f6d5ecb5177cab1e4e868da0fc69bb22fae53489088f50191e2738386844c034c00000438087010e021c043808701d30e9e334492997d53aae8b6542daddd6aeaf4ae270cc97a89b700f1dceb6fe64af81a1528],[0xf07f1e3f03dc71b508625ab5494bba59c43827798d059706288a46107618c0212821a001df81a08000021c0438087010e021c04380e90635176e44e4b5d9c3d437e9d05661b24573bb064e4a4d0ffb16b81af410efd7ef1af81c1627],[0xc03f0f1fc03762edcf19b0af8657569f411fa8000000064e8b3c93b821ee38d85ba88b40be60d2e0d04000010e021c0438087010e021c000028d8a9d203e5684d91a0a54c4eaea58958000000000026d8d567ba3b934f644f43ff7eaf81e1726],[0x3f800fe000f52ce5c0d654c6e8b77c0000000000000000000062b457b04cac41a836a42ba0209c15980b00000000000000021c021c021c021c00000000080e13061e0a290e34123f164a1a551e6022000000000000000000000000c30ad276e1e2f14f00bb08201825]]) else (if y < 21 then [[0x3f8007e001dd237c90000000000000000000000000000003040557c94f0fdd1a38296c3cd04d9057500000000000010e021c04380870000000010184348deb26da63bcf38a3f352eabbdda3c8000000000000000000000000000007559fa1ef8221825],[0x3f0007f608155f4a78fdd3470a5b1e684d908c60868000000000000000000000000000000000005ce4349bd69b6b1def38c7e74baddeee8250eaf],[0x7f0007f5c194454610ec330089411a003bf046400000000000000000000000000000000000000017231a976e89cad76e1ec37f3a0d986e8274eaf],[0x398001996794ee10f738d8b7522d05f30cc811380000000000000000000000000000000000000005c0a3654ea03ead0b647052cc4f5d4e256e8294f2e],[0xc0000435c194454610ec330089411a003bf045e000000000000000000000000000000000000000000000016631a976e89cad76e1ec37f3a0d986e82c0fae],[0x1800000151151843b0cc0200000000efc0fe000000000000000000000000000000000000000000000000000000598c6a5db8000000387b0dfce82e82f0fae],[0x80000000be6332038800000000000000000000000000000000000000000000000000000000000000000000000000000000000028daa7603ed837502d],[0x17cccc81c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3753ac83a50ad]] else [[0x1c5c48abd414c]]))) ((y - (-27)).toNat % 8) []

private def profileX7 (y : ℤ) : List ProfileRun :=
  if y < -28 || 21 < y then [] else List.getD (if y < -4 then (if y < -20 then [[0x176883f40cc],[0x10000000177ec7a176000000000000000000000000000000000000000000000000000000000000000000000000000000000000000950c83c50ad],[0x4000000145c2eafafba000000000000000000000000000000000000000000000000000000000000000000000000000000200b84000000000037950a64d9ce83410ac],[0xc0000005431c5c2eafafba00019b23ab83aa000000000000000000000000000000000000000000000000000000000200b845a2218c00037950a64d9ce831102d],[0xe200018d6f2d0c7170babebeea4b666c8eae0ea800000000000000000000000000000000000000000000000000802e116888632c90de5429936758a0e82e102d],[0x1d80007759973a4c38ee22ad868a0977e31e81a800000000000000000000000000000000000000000000009505151f58a9735610194b6959b6170e82b4fad],[0x3f8000fda40ddff4bec7f6f3cb1ee9ba9be64448000000000000000000658196065800000000000000db862f23c0bb139c91334fd16b565d8e827cf2e],[0x3f8001fdacde03354bca2afc9b422a479e1a4c58000000000000000000658196065800000000000000fec6bc25f4c3e3bfd1c05205742680ce825cf2e]] else (if y < -12 then [[0x7e0707f0038378000000000000000000000000000003133576298bd0569b2b2b52409c552853c0000000000000cb0196032c06580cb0000000000009101d245050ccb1f184934a8717cf3520000000000000000000000000000000ec2af823d7a5],[0x1007f0707e004f6e6e77ad80ec8a2b93600000000000000000000649a59964e92438e388a2d862282177e0caa0000000000000196019601960196019600000000095014541f582a5c356040644b68566c6170000000000000000000000000c482d3eee35af2c702330821d8a4],[0xe07f070fe03bb85ef55cf3f7fa6c19d07d918e000000033675bcaa18d1709d5f2fba496c66c87570000000000000cb0196032c06580cb000000002e10b44218c5920de5214c4d9cb1418e9000000000002736d623bbb3963f6a2f4fbf962f81fd7a5],[0xf87e0e1fc3ee547abb719bdb81a797305622fbca969e6bbfd4bea3fb3cf263dc9ba8df310e20c2000000000196032c06580cb0196000000006dc18bc4780bb11ce444cc9fa16b532ec7533093e502d1bbb2e3849f46ef093f092f81dd6a6],[0xfefe1c3f3fb71de685bd9f5c667b1c7ad7feee105845aa974a2a7e4cd08948f1e1a262c21080000000032c06580cb0196032c00002740fec35e097d187c3bfc8e014812e846c62f79e2cecd53aa1372ff23aec2be7c2f81bd5a7],[0x7ffe1c7fff38c4e9d3c43b699e958cafb868aee3d9ecac234c5e82b4d9595a9204e2a9429200000000032c06580cb0196032c000038e12203a48a0a19963e30926950e31c972ff04d6475d0a1b0af80373e1ef79ee5ef819d5a7],[0x7ffe1c7fff0f91ae9aeda42cad6bb6aabfe9c928d267dba6e4e5ee24f76438e388a2d86228217800c7c01ba000001a201a201a201a201a20000095014541f582a5c356040644b685ac26a2e799a89069872a7deb74ac6b6d622e58ef4fb04670817d6a6],[0xffff3c7fff8fd82ee16deaacf3ebfd2b066a0fa918e822272b6634a53de4472388a2d86228417800cb403e801a001a001a001a001a001a004b8095c14541f582a5c356040644fbe5f2a6e967e028d6e9cdaac46bbb2cb1eda8ae9f6f96308cf081616a6]] else [[0x1ffffffffffd01eaf27ee312d3a6c43ab4cea56295f6868a771e67b2584648da396e2d88228417b80ee6061c01b801a001a001a001a001a406040b8e14601f582a5c356044ba5426639272fe826a91d6a142b0aec01acf86def2ee5efdcb0d37081456a6],[0x1fffffffff0f6e6e77ad80ec8a2b936a9ca9a5e8af27b866c1a5cae4d423dd82e6c22bc19ea111a085003e801a001a001a001a003d008380dc016921f642a5c39b64922588e67fa776686d2963ea5aab516c482d3eee35af2c7023b081295a7],[0x1fffffffc371ee685bd9f5c667b1c7ad7feee105845a8d64240667c9810e0f134e150818700dc01a0034006903020a6c1fe863110cb2ebe7c3d362ae7b6c62f79e2cecd53aa1372ff23aec2fe7d0f810d3a9],[0x1ffffff0b29f465e4f0c22b74eacb01585238939d859407da0ac10cb810a00fa00d001a007a020e0650122835f0a069aaa4292a3e5857b86580371f467c3d741bdf4f80f10ac],[0x1ffffc2230bcaa69e8b5cd36b203a333c4c0863307760a840c3806e00d2060414d83b50a2e217e5d6cefba4945666cb8dd4cc2539418f80d4daf],[0x3df9e5f4d48544dcde92a6c74d10022a1061c06d019c1810a6c3b518ae979b31f015cd8f6b2680ae80bcab2],[0x1ffff00c9596f729864a3c82d8e5398cbaa23470e73acb278fb3123412c80f980c101aa079c20d887d1ae05030d5421444fc8bde5b99400091a14682d386340d820f80b10ac],[0x7fffffffcf101bec33705e10aa8131c21d03b826794b05122f9ceb2c9e3ecc48d04b20278030006000d5082a21f46b8140c355889014fb31ad72cd08d258253d4b94995d37227714ffc8f80a92aa]])) else (if y < 12 then (if y < 4 then [[0xffffffff8f568e3c8d228c088aee89d488ba87b6c6bfc5c904d243db82e4e1f6612340b4806de0276018005e60a6011ea1ae82a10397c48e8585467c2773488d09a70ac10bdb0cf50e0f0f2910431080a12aa],[0xffffffff8f568e3c8d228c088aee89d488ba87b6c6bfc5c904d243db82e4c1ee610aa0b4a06de0276018405e60ace12b61b942a10397c48e8585467c2773488d09a70ac10bdb0cf50e0f0f2910431080a12aa],[0x7ffffc0cdc17842aa04c708740ee099e52c1448bc72acac58eef10a80fb409e80c20184041422708b61b925194d81224053ecc6b5cb3423496094f52e526574dc88f80a90ac],[0x3fffe632d4f1c586e13ab1677790a81f60224061820a11008a845b1b92a32b6030ced0757bcee64e80b0ab2],[0x3df9e60034b1458ce152b1c77910ae2be069008b844422b0d1445f1b96a33b6070cfd07776eeaf8e80b8ab2],[0x1ffffc224fbce96a66b735397209233ec4d6865f07b00af80d2008b822208ac1a2845f0bb52466633cfb5a60d5954d169d7ec2b0960ef80d0daf],[0x1ffffff0b317475650f42687564cbf95a423e33a885aa08060afd0d2c1188117010a02160cf02b807a415363c0cac09c234580a9c1889b8c380f320be7f3579dbfeaf80ed0ac],[0x1fffffffc373ce6c3be195d5a7d047ea8068e1f9864291442bc67e49ad0e4b13c615f01a401170214042811104560d1426046f4925431ac8219394aed96d1ef9162fdcdb1aacf747726a6c8be9c6f81093a9]] else [[0x1fffffffff0f762e7f4d888c91cb9b0aa449ad88b6c7c006c945d284dbc3e542ee823381a62119208c4045c021402140214021606780ae010ce19a422762d743a7e49de594a68b67822878e96faa666b5d2c53ed4aae416f38502f3081255a7],[0x1ffffbeffffd0264f2f8e38cd420c4b4b548a5dc967087047798682c58c0495439e82dd622d218340f5e0690022e0214021402140214044408ac0ea0177222702b483646457654e2644e73ba83269292a1feb16ac0d6d042dfaeef1afe870df3081416a6],[0xffff3c7fff8fdfcee90df24cfb8c04cb0e0a1749208829c733063c4545844ec38d82dd422d217ce0d30045c02140214021402140214021607e60c6e176c20442b423646414a507a5fe66f527ebe8e2a9d96ad02bc6ecbdadb46eab2fa1f098b0815d6a6],[0x7ffe1c7fff0f994ea28dabccb50bbe4ac789d0c8da07e346ec85f5c4ff043dc38d82dd422d017ce0cca023200000220022002200220022000000c681540203e2b423646414a4c4e5b7e6aea7a5689c2992ea89ab806c772d6dee64af5b70523081796a6],[0x7ffe1c7fff38e36a10c4b56a929774b388704ef31a0b2c604cac8350da915d0209c2b302a5800000000438087010e021c0438000040413063c14a439a093f169435547b22773bb064e4a4d0ffb16b81af410efd7ef1af81995a7],[0xfefe1c3f3fb73c66c2be195d5a7d047ea8068e1f98642abe4a787ee8d1c14b61e6826c8231800000000438087010e021c043800002e710d237ac9b698ef3ce28fcd4baaef76d1ef9162fdcdb1aacf7477269ec89e87ef81b95a7],[0xf87e0e1fc3ee5c1acab1ba5bbea811314a24e3ce66a60bc994d224223d4064789ce0e1a11300d300000000021c0438087010e021c0000000074f19a2494cbea9d5745b2a16d6eeb35f75ef0ab6531d219b39f861749df0f1f14ef81d96a6],[0xe07f070fe03bba46f92cfb9809ac3850ba92080000000338e5c18a2291841d8630084a08680077e00000000000010e021c0438087010e0000000031a8bb722725aece1ea1bf4e82b30d922800000000002765d681bc6f97b76d1f559fa1ef81f97a5]]) else (if y < 20 then [[0x1007f0707e004f760e7f4d888c91cb9b00000000000000000000064e859e44ee043dc38d82dd422d017cc0d2e000000000000021c021c021c021c021c000000000a36153a203e2b423646414a4c4e57526256000000000000000000000000c53ed4aae416f38302ef082198a4],[0x7e0007f003856000000000000000000000000000000315a57b0995906a1b522ba041385660580000000000000000021c043808700000000000000009831e0a521cd049f8b4a1aaa3d808b593000000000000000000000000000000ece6f82397a5],[0x3f8001fdae1608155f4a78fdd3470a5b1e684d9000000000000000000087021c0870000000000000010d26f5a6dac77bce31f9d2eb77be8f2e8258f2e],[0x3f8000fd70651151843b0cc0225046800efc117800000000000000000000000000000000000000000016631a976e89cad76e1ec37f3a0d986e8290f2e],[0x1d80007759e53b843dce362dd48b417cc33202300000000000000000000000000000000000000000000000a3654ea03ead0b647052cc4f5d4e256e82b0fad],[0xe200018d70651151843b0cc0225046800efc0fe0000000000000000000000000000000000000000000000000016631a976e89cad76e1ec37f3a0d986e82dd02d],[0xc00000054454610ec330080001a003bf03f8000000000000000000000000000000000000000000000000000000000598c6a5dba272000387b0dfce82e830d02d],[0x400000014610ec33008000000000000000000000000000000000000000000000000000000000000000000000000000000598c6a0000000000387b0dfce82e833d0ac]] else [[0x1000000017cccc81c4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a36c83c10ad],[0x1c4883f00cc]]))) ((y - (-28)).toNat % 8) []

private def profileX8 (y : ℤ) : List ProfileRun :=
  if y < -28 || 20 < y then [] else List.getD (if y < -4 then (if y < -20 then [[0x177768abe014b],[0x45c2eafafba00000003ab83aa00000000000000000000000000000000000000000000000000000000000000000000802e116880000000de54298e835d0ac],[0x81170babebeea4b666c8eae0ea8000000000000000000000000000000000000000000000000000000000000200b845a2218cb2437950a64d9ce832d02c],[0x180001850c7170babebeea4b666c8eae0ea800000000000000000000000000000000000000000000000000000200b845a2218cb2437950a64d9ce82fcfad],[0x380003c690377fd2fb1fdbcf2c7ba6ea6f98000000000000000000000000065819600000000000000000000062f23c0bb139c91334fd16b565d8e82b4fad],[0xe0000e180cd52f28abf26d08a91e786931600000000000000000000006581960000000000000000000006bc25f4c3e3bfd1c05205742680ce8294f2d],[0x1e0301c62675d8cc5f056b656ad4a04e55280000000000000000006581960658196000000000000004881d24a0a332cf8c493550e5f3ce8274eae],[0xe0303c649b665ce930e3b88ab61a2825df80000000000000000006581960658196000000000000005151f58a9735610194b6959b6170e8254eae]] else (if y < -12 then [[0xe03038001d35f6908000000000000000000000000000002de550c68b84eaf97dd24b633643ab80000000000000000cb0196032c0658000000000000000b44218c5920de5214c4d9cb1418e900000000000000000000000000000072c7f4faf8235824],[0xf03038001e097837e8b9c20765340000000000000000002eff52fa8fecf3c98f726ea37cc43880000000000000000cb0196032c06580000000000036e0c5e23c05d88e7222664fd0b5a80000000000000000000000bde79aa772ff615fb96f8215824],[0xe060f00073bdd80f9146e4dd4e59a5f15e400000006032aa5d28a9f933422523c786898b0000000000000000196032c06580cb0000000000007f61af04be8c3e1dfe4700a40974200000000000258fd2d5b51789074fbf1adf2c6f81f5725],[0x1c0c1c001bd573cfdfe9b06741f6463c11172b6c6955d8a62f415a6cacad49027154a149000000000000032c06580cb01960000000000012203a48a0a19963e30926950e2f9e6e96fc0635bce6dac4777672c7ed45e9f6f81d5626],[0xf060e0007a59e547abb719bdb81a797305622fbca969e6b4f53a4a1c7388a5b0c8a08bc00c7c0000000000001a2034406880d1000000002540a2a1f5854b8d5820324b68acd9971ba99849f28168ddd971c24fa377849f849fffef81b5725],[0x3c03870f00f10886f91ae9aeda42cad6bb6aabfe9c928d267dba6e4e5ee24f76438e388a2d86228417800cb40000000001a001a001a001a001a000000000095c14541f582a5c356040644b685ac26a2e799a89069872a7deb74ac6b6d622e58ef4fb046713d308199824],[0x7f83c78e07f90ceefd82ee16deaacf3ebfd2b066a0fa918e822272b6634a53de4472388a2d88228417b80ee6061c01b801a001a001a001a001a001a406040b8e14601f582a5c356040644fbe5f2a6e967e028d6e9cdaac46bbb2cb1eda8ae9f6f96308cf183b0817d824],[0xffcffff8ffde4ff8c4e9d3c43b699e958cafb868aee3d9ecac2348da72e0b62115e19ea223421401f401a0034006800d001a007a020e06e016923ec8a971ab044baa84d8e4b97f826b23ae850d857c01b9f0f7bcf72ffdcaf8161626]] else [[0x1ffffffffe0f6e6e77ad80ec8a2b936a9ca9a5e8af27b866c1a5cae4d443dd82ed624ee1c1e134e0a84061c01b801a001a001a001a406040a6c0ff418c421962a6839b64922588e67fa776686d2963ea5aab516c482d3eee35af2c7023308145626],[0x1fffffff86685bd9f5c667b1c7ad7feee10584628d642aa6ae0a0e0f291582197021401f401a0034006801e80838194048a0d7c23c861d8f8aa6c55cf6d8c5ef3c59d9aa75426e5fe475d856f8129329],[0x1fffffe1465e4f0c22b74eccb0159fa4a23c0c5da88670bdb0eec150818700dc01a0034818105360ed428b874b15273786898147fb0af70cb006e3e8cf87ae7af810d02c],[0x3efe7c3caa6a52ba313f82154357050706c008900cb810a00fa00d003d01070328088416904764c3a9f114b5ab129974ba99849ef80f0d2f],[0xe3f1d59f4944f032ed4867146a3bb0a8418701bc1810a6c3b5133c745aa4ede1c4bf47ddf2ee80d4a32],[0xffffd59ec942f02aed286694682e6061a06d818206b060229a932e7452a4cde144bd47d5f34e80cca32],[0x1ffffe01ba5b2e35cf6a84d2d5a19c3b806794b0552509e052ed2433451a05cc02cc030406000c001ac14bc4cb8e8a2a4c6f0913129f66358e58e08e49eaa5756e2b22d6d2aebf4f80c522a],[0x7ffffffff904d4f334e194cff4be54acb49b148ad87b686bfc5c904d243dba2ed2219a14680b9c06e002760180018005e60a62132e1d142a54397c48e8585467c0772e86a0983ca9dcbb7ccd1cdebcf05d01fd139d080bd428]])) else (if y < 12 then (if y < 4 then [[0x7ffffffff90708f568e3c8d228c088aee89d488d0c7d9c6e305ec44f583fec3080211612380d7c091204aa004203b2081a0c8214001cd82c443bb04b1c5a8869f4796288d49a70ac10bdb0cf50e0f0f291043115d1080b9428],[0x7fffff81c32b3fd5f2aacb5362a2b63db46bfcb9213491edc2e5240244b705a506de04ec06100c205e615a44e80ee32b0072f923a2c2a67c0ee5e1a84c1ea9dd76fb3476f5ef05cf80bd22a],[0x7ffff8ee019e52c1448c27504b52900912dc141809e80c201840308083856813a03b8cabf9c1b4570a7d98d639638238f80c4c30],[0xffffd53cc7baea0ad4a80492dc2830456061818408386742b713a0771aafee0dc56f4a9dfe0e80cca32],[0xe3f1d53e47c0ea22d5080612e234b08c4117021819e0ae03d213b0772ab02e0ec5734aadfe2e80d4a32],[0x3efe7c3ce96b06bb9142421ac362051d06ec08ca0d2c1188117010c067815c03d209d8199e4d34cf4a0854e42b70da303c108566f80ecd2f],[0x1fffffe1475250f42687568cbf95cca4fa3cbc5f088930c170f6015f01a401170214088822b068a117c2ed480e969b3a6e8f6553b3226719301e6417cfe5af38f810902c],[0x1fffffff866c2be195d5a7d047ea8068e1f98652914435e6c40a3a0f6515fa1a58231022e02140428085833c0ae01e9054d8f0326d667bd046283c5dbeda3df22c5fb9b63559ee8ee4d3d914f8125329]] else [[0x1ffffffffe0f760e7f4d888c91cb9b0aa449ad88b6c7c006c945d284dc03e542f8a25661c9613c60af80690022e021402140214044408ac0d1413021bd224a82d7a3ca449ea594a68b67822878e96faa666b5d2c53ed4aae416f38302f108141626],[0xffcfbe78ffde5f38e36a10c4b56a929774b388704ef31a0b2c60495473d8b75919c1a622324231022e02140428085010a02160cf02b8086719a444ecb5d1b264576a9c5913b9dd8327252687fd8b5c0d7a0877ebf78dfe86f815d626],[0x7f83c78e07f90d68fdfcee90df24cfb8c04cb0e0a1749208829c733063c4545844ec38d82dd622d218340f5e0690000002140214021402140214044400000ea0177222702b483646414a507a5fe66f527ebe8e2a9d96ad02bc6ecbdadb46eab2fa1f098b18f708179824],[0x3c03870f00f10900f994ea28dabccb50bbe4ac789d0c8da07e346ec85f5c4ff043dc38d82dd422d217ce0d300000000002140214021402140214000000000c6e176c20442b423646414a4c4e5b7e6aea7a5689c2992ea89ab806c772d6dee64af5b70523148f08195824],[0x3c1838000f52ce5c0d654c6e8b77ca81098a4893879cc6a605af44ee043dc38d82dd422d017ce0cca0000000000000220022002200220000000000c681540203e2b423646414a4c4e5752668275ee855a94c6a432b39ec30ad276e1e2f14f00bb081b1725],[0x1c0c1c001be4b3ee6026b0e142ea482414e7330c7895ec265641a86d48ae8104e1598152c000000000000438087010e021c0000000000013063c14a439a093f169435547b0116f52fd7e38acecbad0378df2f6eda3eab2f81d1626],[0xe060f00073fad889923ae6c55229ad916d800000006080aaf929e1fba347052d879a09b2000000000000000021c0438087010e0000000000008691bd64db4c779e7147e6a5d577b8000000000025bed333b5d38a7f52af20bf382f81f1725],[0xf03038001e18b85668f6c28166280000000000000000002f2653489088f50191e2738386844c000000000000000010e021c04380870000000000003a78cd124a65f54eaba2d950b6b7740000000000000000000000bea39c1f75ef673fc52f8211824]]) else (if y < 20 then [[0xe03038001d4536af0000000000000000000000000000002e0c51148c20ec31804250434003bf000000000000000010e021c04380870000000000000000bb722725aece1ea1bf4e82b30d9228000000000000000000000000000007325f5b6f8231824],[0xe0303c64e96794ee10f738d8b7522d05f3000000000000000000087021c087021c0000000000000054ea03ead0b647052cc4f5d4e256e8250eae],[0x1e0001c62b55ec4cad06a36a4ae8209c566000000000000000000000021c0870000000000000000004c19e0aa43b412fc5ca1b547e022e8270eae],[0xe0000e1820557d29e3f74d1c296c79a1364000000000000000000000087021c0000000000000000000006f5a6dac77bce31f9d2eb77be8f2e8290f2d],[0x380003c51151843b0cc0225046800efc0fe000000000000000000000000000000000000000000000000000000598c6a5dba272b5db87b0dfce82e82dcfad],[0x180001851151843b0cc0225046800efc0fe000000000000000000000000000000000000000000000000000000598c6a5dba272b5db87b0dfce82e82f8fad],[0x811843b0cc0225046800efc0fe0000000000000000000000000000000000000000000000000000000000000598c6a5dba272b5db87b0dfce82e832902c],[0x4610ec3300800000003bf03f8000000000000000000000000000000000000000000000000000000000000000000016631a976e0000000e1ec37ee83590ac]] else [[0x1c5c48abdc14b]]))) ((y - (-28)).toNat % 8) []

private def profileX9 (y : ℤ) : List ProfileRun :=
  if y < -29 || 20 < y then [] else List.getD (if y < -5 then (if y < -21 then [[0x408075bbc12f],[0x66c9d5c3aa000000000000000000000000000000000000000000000000000000000000000000402e12d1218cd8378dae],[0x100000c92db364eae1d5000000000000000000000000000000000000000000000000000000000000805c25a2431ac90d8348dae],[0x300000eb61c50577e63d05d80000000000000000000000000000000000000000000000000000000950a2a7d654bb560d831cdae],[0x380000d28abf26d08a91e786800000000000000000000000000001960000000000000000000000001af097d30f8eff4700e82ccd2f],[0x380201d317c15ad95ab52813800000000000000000000000006581960658000000000000000000001d24a0a332cf8c4934e82acd2f],[0x600807438ee22ad868a0977e00000000000000000000006581960658000000000000000000001f58a9735610194b68e828ccaf],[0xe0100d170babebeea4b666c800000000000000000000019606581960000000000000000016888632c90de54298e826cc30]] else (if y < -13 then [[0xe0101d1fdbcf2c7ba6ea6f9800000000000000000000019606581960000000000000000018bc8f02ec4e7244cce824cc30],[0x1804073f26d08a91e78693160000000000000000001960658196000000000000000001af097d30f8eff4700e822cbb0],[0x38080d056b656ad4a04e55280000000000000000006581960658000000000000012207492828ccb3e30e820cb31],[0x38081d0e3b88ab61a2825e000000000000000000006881a20688000000000000014547d62a5cd584064e81ecb31],[0x606070001041ef4b2e546d5dac66eb70200000000000000000000000000000000388a2d86228417800cb400000000000001a001a001a001a0000000000000000014541f582a5c3560406400000000000000000000000000000000c24ed1bae126f092ffff0f6b081d18a3],[0xf007070600790886f91ae9aeda42cad6bb6aabfe9c928d2600000000000000000000388a2d88228417b80ee600000000000001a001a001a001a001a0000000000b8e14601f582a5c35600000000000000000000000009872a7deb74ac6b6d622e58ef4fb046713d3081b58a3],[0x1fe078f0e03fd0ceefd82ee16deaacf3ebfd2b066a0fa918e822272b6634a00000000388c2d8822bc19ea111a085003e801a001a001a001a001a001a003d008380dc016921f642a5c35600000000000006e967e028d6e9cdaac46bbb2cb1eda8ae9f6f96308cf183b081998a3],[0x1fe1ffff0ff101eaf27ee312d3a6c43ab4cea56295f6868a771e67b2584648dc39702dc024ee1c1e134e0a84061c01b801a001a001a001a001a406040a6c0ff418c421962a68356044ba5426639272fe826a91d6a142b0aec01acf86def2ee5efdcb0d370817d7a4]] else [[0x1ffffffffc39deec07c8a3726ea72cd2f8af2f70db06ae584d447c84c4213911e522b0432e042803e8034006800d001a007a020e0650122835f08f2164d39c29245623b3fd77670da658fd2d5b51789074fbf1adf2c6f81615a6],[0x1fffffff0bd9f5c667b1c7ad7feee109846290b44dc6f48a9b104317b61dd82a1030e01b8034006800d2060414d83b50a2e1d2c4bf8cc7a02c4d96b9edb18bde78b3b354ea84dcbfc8eaf81452a9],[0x1fbfcfc24f0c22c74eccbd562c25bc3e4062108f40cf51120197021401f401a003400f4041c0ca022105a40fb02c8273751bcaa16616ae19600dc7d19f0ef8128fac],[0x3c7f1e6c857d3521513737a4a9b1d344d50eec2a1061c06e01a41810a6c3b5133c63125e6cc7c057363dac7a00753ee810ccaf],[0x61f83567d2513c0cbb5219c51a8eec2a1061c06d019c1810a6c3b5133c745aa4ede1c4bf47ddf2ee80f4ab1],[0x7bfcf58af2ddbe3ec41a3ce5a70dcc21383e606081aa0f3883632795627d22c80e6e46f150a6160e80e8ab1],[0xffffe679762bcb76f8fb1068f3969c37304fc060818006001aa0f38c925589f48b2039b91bc54318d672c4e80e0bb0],[0x1fffffc03c406fb0cdc17842aa04d228ad4f6d1aff2e484d267c7cc4191e7169c1b981b8013b0180030006002fc0c922ac47d2164039c091d161533e0772d0d3658353d4b94995d37227714ffc8f80d93a8]])) else (if y < 11 then (if y < 3 then [[0x1fffffffffd0708f568e3c8d228c088aee89eac8f3c7fd0706460f8518c422032b623ce169c0fb00b4606de0276018005e60a4e0ec816521f502e783de44d505cbc6c287b948b029a74ac10bdb0cf50e0f0f291043115d1080d14a7],[0x3ffffff80f568e3c8d228c088aee89eac8f3c7fd0706460f8518c422032b4234e15120fb20b4606de0276018405e60a4e0f36171e1ffc2e783de44d505cbc6c287b948b029a74ac10bdb0cf50e0f0f2910431080d13a8],[0x7fffff22b53db46bfcb9213491edf2f7e448c544062106e204ec06100c201840ccc3410aea1ffa5a64e9b24745854cf81dcb434d960cf80d8dae],[0xffffe679560bc9eef2daf7e891951031003720618184061020a1100d045751ffab4cba6b1e8d4dd8d672c4e80e0bb0],[0x7bfcf572727bbcb6bdfa2465440c401a28224061820a11008a834415d47fead32e9ac7a3536e212e80e8ab1],[0x61f83572d27d3cbcbe1224c5458f602be069008b844422b0d1445f15e47ffad36e9bc7a7537e216e80f0ab1],[0x3c7f1e6d357ff52c51633854ac71de44f20f602be069008b844422b0d1445f15e46f4a8ced81c33f41dddafabcf82ce8108caf],[0x1fbfcfc250f426a7568cd3d65826143ef063709200d3111941a58231022e0214042c19e05700f48276066791372f6a7945276ab8f6458e77203fc82f9fcaf8124fac]] else [[0x1fffffff0be195d5a7d047ea8068e2018652965458c70a8ac7107f182e1ec02be0348022e0428085022208ac1a2845f0bb5203a5214d81a1a55084bfc9b4abe458bf736c6ab3dd1dc9a6f81412a9],[0x1feffffbfc39fd6c44c91d7362a914d6c8b6cf801b252e964dc07decc6e13cd1eca2bf434b0462045c0428085010a02160cf02b807a415363c0c9b597d63cb09821655b45b78230f1e5bed333b5d38a7f52af20bf382f815d5a6],[0x1fe1e7cf0ff10264f2f8e38cd420c4b4b548a5dc967087047798682c58c0495839ec2e3c25661c9613c60af80690022e0214021402140214044408ac0d1413021bd224a82d7a3878458254e2644e73ba83269292a1feb16ac0d6d042dfaeef1afe870df3081797a4],[0x1fe078f0e03fd0d68fdfcee90df24cfb8c04cb0e0a1749208829c733063c40000000038da2dd623381a62119208c400000214021402140214021402160000000010ce19a422762d74364c0000000000006f527ebe8e2a9d96ad02bc6ecbdadb46eab2fa1f098b18f7081958a3],[0xf007070600790900f994ea28dabccb50bbe4ac789d0c8da00000000000000000000038d82dd622d218340f5e00000000000002140214021402140214000000000ea0177222702b483646000000000000000000000000992ea89ab806c772d6dee64af5b70523148f081b18a3],[0x6060700010498f52ce5c0d654c6e8b77c0000000000000000000000000000000038d82dd422d217ce0d3000000000000002140214021402140000000000000000176c20442b423646414a00000000000000000000000000000000c30ad276e1e2f14f00bb1027081cd8a3],[0x38081d0f738d8b7522d05f3800000000000000000088022008800000000000000154080fab42d91c14ae81e8b31],[0x38080d06a36a4ae8209c566000000000000000000087021c087000000000000001306782a90ed04bf16e8208b31]]) else (if y < 19 then [[0x1804073f74d1c296c79a136400000000000000000021c087021c000000000000000001bd69b6b1def38c7e6e8228bb0],[0xe0101d2113d40c8f273870d000000000000000000000021c087021c0000000000000000019a2929afaaeabc5b2e8248c30],[0xe0100d1843b0cc022504680000000000000000000000021c087021c00000000000000000176e89cad76e1ec37ee8268c30],[0x60080743dce362dd48b417cc000000000000000000000087021c087000000000000000000000203ead0b647052cc4ee8288caf],[0x380001d32b41a8da92ba08270000000000000000000000000000021c0000000000000000000000001e0aa43b412fc5ca1ae82a8d2f],[0xe000036012504d003bf07f000000000000000000000000000000000000000000000000000001666355dbc4e6d76d82f8d2f],[0x300000eb7545a17cc66407100000000000000000000000000000000000000000000000000000000a36a9d80fd687646d8318dae],[0x100000c9413400efc1fc000000000000000000000000000000000000000000000000000000000001666355dbc4e6d76d8344dae]] else [[0x6801df83f8000000000000000000000000000000000000000000000000000000000000000000b331aaede272d8374dae],[0x1676685bb812f]]))) ((y - (-29)).toNat % 8) []

private def profileX10 (y : ℤ) : List ProfileRun :=
  if y < -30 || 20 < y then [] else List.getD (if y < -6 then (if y < -22 then [[0xeae3aa000000000000000000000000000000000000000000000000000000000000000000000080b85688c83c4e2d],[0x8cd93ab8754000000000000000000000000000000000000000000000000000000000000000000000402e12d1218cd8394e2d],[0xc00000d25b66c9d5c3aa000000000000000000000000000000000000000000000000000000000000000805c25a2431ac90d8364e2d],[0x300000692db364eae1d5000000000000000000000000000000000000000000000000000000000000000402e12d1218cd8348dae],[0x3000006b61c50577e63d05d800000000000000000000000000000000000000000000000000000000004a85153eb2a5cd831cdae],[0x300000d0e3b88ab61a282000000000000000000000000000006581960000000000000000000000001f58a9735610194b68e82c4d2e],[0x60000345c2eafafba92d8000000000000000000000000000019606580000000000000000000000008632c90de54298e82a4caf],[0x60000347f6f3cb1ee9ba9be6000000000000000000000000019606580000000000000000000000008f02ec4e7244cce8284caf]] else (if y < -14 then [[0xc0000cfc9b422a479e1a00000000000000000000000001960658000000000000000000001af097d30f8eff4700e8264c2f],[0x180003415ad95ab52813800000000000000000000000006581960000000000000000000007492828ccb3e30e8244bb0],[0x180003438ee22ad868a0978000000000000000000000006881a20000000000000000000007d62a5cd584064e8224bb0],[0x30100ce22ad868a117800000000000000000001a006801a00000000000000000014547d62a5cd584064e8208b30],[0x180c0c0001138b041ef4b2e546d5dac66e000000000000000000000000000000000000388a2d88228417b80000000000000000000001a001a001a001a0000000000000000014601f582a5c35600000000000000000000000000000000000000000d1bae126f092ffff0f6b1ed7081eda21],[0x7801c1c0c007917f30886f91ae9aeda42cad6bb6aabfe9c92000000000000000000000000388c2d8822bc19ea111a00000000000001a001a001a001a001a0000000000000000016921f642a5c35600000000000000000000000000000a7deb74ac6b6d622e58ef4fb046713d3233f081d1a21],[0xfc03878700fcfd82ee16deaacf3ebfd2b066a0fa918e822272b600000000000000002dc024ee1c1e134e0a84061c01b801a001a001a001a001a001a406040a6c0ff418c421962a68356000000000000000007e028d6e9cdaac46bbb2cb1eda8ae9f6f96308cf081b5823],[0x1f83ffff07e101eaf27ee312d3a6c43ab4cea56295f6868a771e67b2584848dc39da2ff227221e5215820cb8085003e801a001a001a001a001a003d008380ca012281af823c82c9a356c44ba5426639272fe826a91d6a142b0aec01acf86def2ee5efdcb0d3708199823]] else [[0x1ffffffff86c07c8a3726ea72cd2f8af2f70db072e584dae80e8ccf14ab20862f6c3bb0542061c037006800d001a0034818105360ed428b874b12fe2ecc77e124bac4767faeece1b4cb1fa5ab6a2f120e9f7e35af817d526],[0x1feff9fe15c667b1c7ad7ff0e109860aa24471073b0b28115d19ea224032e042803e8034006800d003d01070328088416903ec0a0c1aa9428a9f89740b6317bcf16766a9d509b97ef8161229],[0x3e3fc7c422c7556d0396b926d6407466789810e0f13541dd82a1030e01b8034006903020a6c1da84cf0c6221945d6cefba493565ec731c35c01b8fa2f8144f2c],[0xe1fc1d86054491c439d8b281f68562112032e08500fa01a00f4083832811080001af8a06b5530a2cfc373eea32e8128c2f],[0x207e056b94dad01d333c98100004d50eec2a1061c06f060429b0ed44cf00000002eb6efbc927597e396e810cb30],[0x38ff1d6b8cdab01cb33a98098d04000a8218681b606081ac1808a6a3b4979685f2eb4efb49255976394e8104b30],[0x3ffffd6b8cdab01cb33a98098d0400073006d8182060018006b06023b1979685f2eb4efb4925597639ce80fcb30],[0x7ffffe3db46bfcb92536aa039333a4c046340800073404f006000c00180030017e8763179642f8bad1df6492cb0a99f03b968698f80f4d2e]])) else (if y < 10 then (if y < 2 then [[0x3ffffff00f334e194cff4be54ae189ea88f3c7fd0706460f8518c4222333a260218d010040b4806de02760180018005e60a4e0eca1796217c2ebc3de44d505cbc6c287b948b009a6ea9e0bb7ccd1cdebcf05d01fd080ed427],[0xfffffffc0f568e3c8d228c088b04ca0dc917082047298632c53c0445434e8257e16a011e40d7a091204aa004203b2081a0c8210ea1868214030ac40184f845ef06e5c7dc88d349ca2ac14bdb0cf50e0f0f2910431080e9427],[0x7fffffe4f548f3cffa1c19307c518c8440cae923d17441f642d1836f0276030806102f30a4e1e7460211172f687bc93542e5e6c28f72a2c04d37a9e0f80ecf2c],[0x7ffffe3db46bfcb92134a9f7531b248f45d1073a06e204ec06100c20184030819a879c1808445cbd99e4f49d8b0a99f03b968698f80f4d2e],[0x3ffffd656cc22fbab1b291e974439d05a40618184061018408386743ce180888baf66f27c9d75c3e448e80fcb30],[0x38ff1d656cc22fbab1b291e974439d08be1158186061020e19d0adc3d1180888baf66f27c9d75c3e446e8104b30],[0x207e056584c28fbc31b892000004650d2c231045c08606782b80f484ec00000002f6af28c9db5c4e44ae810cb30],[0xe1fc1d88c54f91f03a88b54201857f119434b08c4117021819e0ae03d213b00001e06ac0b83b15cd2ab7f8ed1ae8124c2f]] else [[0x3e3fc7c426a760ad1996e5272e412467d89ad0e4b13c81ec02be0348022e042811104560d1422f85790de924a2633cfb5a6075946cd15cf14192906af8140f2c],[0x1feff9fe15d5a7d047ea806ce20188daa7c47c07510b5411991a62232834b0462045c0428085010b067815c03d209d8199e44dcacf9c1d4572a56d7fc37a87c9717ee6d8d567ba3af815d229],[0x1f9ffff9f86c44c91d7362a914d6c8b6cf801b262e964e628248cfb14e720fe305c3d8057c0690045c085010a0214088822b068a117c2ed480e948531da7dc53072dbe68c2f0461e3cb7da6676ba714fea55e416f8179526],[0x1f83cf8f07e10264f2f8e38cd420c4b4b548a5dc967087047798682c58c449580000306a279a1eca15fa0d2c08c4045c0214021402140214021606780ae00f4815361e0626d62fac387e000054ee644e73ba83269292a1feb16ac0d6d042dfaeef1afe870df308195823],[0xfc03878700fcfdfcee90df24cfb8c04cb0e0a1749208829c733000000000000000002e3c25661c9613c60af8000000000214021402140214021404440000000013021bd224a82d7a387800000000000000007ebe8e2a9d96ad02bc6ecbdadb46eab2fa1f098b081b1823],[0x7801c1c0c0079186d0900f994ea28dabccb50bbe4ac789d0c00000000000000000000000038da2dd623381a62119200000000000002140214021402140214000000000000000019a422762d74364c0000000000000000000000000000a89ab806c772d6dee64af5b70523148f23fb081cda21],[0x180c0c000114050498f52ce5c0d654c6e800000000000000000000000000000000000038d82dd622d218340000000000000000000002140214021402140000000000000000177222702b4836460000000000000000000000000000000000000000d276e1e2f14f00bb10271f93081e9a21],[0x30100ce362dd48b497ce000000000000000000214085021400000000000000000176c8112b42d91c14ae8204b30]]) else (if y < 18 then [[0x18000343dce362dd48b417ce000000000000000000000088022000000000000000000000080fab42d91c14ae8220bb0],[0x18000341a8da92ba08270000000000000000000000000087021c000000000000000000000782a90ed04bf16e8240bb0],[0xc0000cfdd3470a5b1e68000000000000000000000000021c0870000000000000000000001bd69b6b1def38c7e6e8260c2f],[0x6000034844f50323c9ce1c34000000000000000000000000021c0870000000000000000000000000929afaaeabc5b2e8280caf],[0x6000034610ec330089410000000000000000000000000000021c087000000000000000000000000089cad76e1ec37ee82a0caf],[0xc000034a09a0077e0fe000000000000000000000000000000000000000000000000000000001666355dbc4e6d76d82f8d2e],[0x3000006b7545a17cc6640710000000000000000000000000000000000000000000000000000000000051b54ec07eb42d8318dae],[0x30000069413400efc1fc000000000000000000000000000000000000000000000000000000000000000b331aaede272d8344dae]] else [[0xc00000d2826801df83f8000000000000000000000000000000000000000000000000000000000000001666355dbc4e6d76d8360e2d],[0x8d003bf07f0000000000000000000000000000000000000000000000000000000000000000000000b331aaede272d8390e2d],[0xefc3f8000000000000000000000000000000000000000000000000000000000000000000000166c6b76ec83c0e2d]]))) ((y - (-30)).toNat % 8) []

private def profileX11 (y : ℤ) : List ProfileRun :=
  if y < -32 || 21 < y then [] else List.getD (if y < -8 then (if y < -24 then [[0x408075c2412c],[0xeae3aa000000000000000000000000000000000000000000000000000000000000000000000000080b85688c83e0eac],[0x200000199b27570ea8000000000000000000000000000000000000000000000000000000000000000000000000402e12d1218cd83b0eac],[0x80000051415df98f41760000000000000000000000000000000000000000000000000000000000000000000025428a9f58d8384e2d],[0xc00000525b66c9d5c3aa000000000000000000000000000000000000000000000000000000000000000000402e12d1218cd8364e2d],[0x200000666c9d5c3aa000000000000000000000000000000000000000000000000000000000000000000402e12d1218cd8348dad],[0x800001450577e63d05d8000000000000000000000000000000000000000000000000000000000000025428a9f58d831cd2e],[0xc00001496d9b27570ea800000000000000000000000000000000000000000000000000000000000402e12d1218cd82fcd2e]] else (if y < -16 then [[0x20000199b27570ea800000000000000000000000000000000000000000000000000000000000402e12d1218cd82e0cae],[0x8000051415df98f4176000000000000000000000000000000000000000000000000000000025428a9f58d82b4c2f],[0xc0000525b66c9d5c3aa00000000000000000000000000000000000000000000000000000402e12d1218cd8294c2f],[0x100003388ab61a28400000000000000000000000001a006800000000000000000000000007d62a5cd584064e8240baf],[0x802017116d891425ee000000000000000000000d0068034000000000000000000007d654bb560d8224b30],[0x180c020001041ef4b2e546d5da0000000000000000000000000000000000000000388c2d8822bc19ea0000000000000000000001a001a001a001a00000000000000000000016921f642a5c356000000000000000000000000000000000000000000000e126f092ffff0f6b082099a1],[0x1e00181c0c003d17f30886f91ae9aeda42cad6bb6aabfe000000000000000000000000000000002dc024ee1c1e134e000000000000000001a001a001a001a001a0000000000000000018c421962a68356000000000000000000000000000000000b74ac6b6d622e58ef4fb046713d3233f081edaa0],[0x1e00e1e0e00f10ceefd82ee16deaacf3ebfd2b066a0fa918e8222000000000000000000002ff227221e5215820cb8085003e801a001a001a001a001a001a003d008380ca012281af823c82c9a356c000000000000000000008d6e9cdaac46bbb2cb1eda8ae9f6f96308cf183b081d19a1]] else [[0x1e07ffff03c3c9ff189d3a78876d33d2b195f70d15dc7b3da5848928cf0319132956410c5ed87760a840c3806e00d001a0034006800d2060414d83b50a2e1d2c4bf8bb31bcf44c6a84d8e4b97f826b23ae850d857c01b9f0f7bcf72ffdcaf81b57a3],[0x1ffbff3ff0c8a3726ea72cd2f8af2f711b072e8d4fe08550d5c15c522ba33d4448065c085007d006800d001a003400f4041c0ca022105a40fb028306200f88a5ae589acff5dd9c369963f4b56d45e241d3eef81994a6],[0x1f8ff8fc27b1c7ae7ff0e1dd8ed2b3e49447818bb512771c1e26a83bb0542061c037006800d001a40c0829b076a133c318886515323786897d47daf986c6ef79e2cecd53aa12f817d1a9],[0x787f83c7788d4a174627f042a86ae0a0e0f291588224032e042803e8034006801e80838194044200001af84790c3a9f114b5ab125972b9828042f8160eac],[0x60770363b559f4944f032ed486700000000eec2a1061c06e01a41810a6c3b5133c0000000a93b78712fd1f77cbec66e8144cae],[0x3b005ae536b4074ccf000000000003bb0a8418701b4067060429b0ed44cf00000000000efbc927597e396e812cbaf],[0x187f835d173f7c2a6d5ba836000123432d884e0f9818206a83ce20d8c9e44199ca00030e8f884b5962465c8e8120baf],[0x1effcf5d173f7c2a6d5ba8366c1123425903e6060818006001aa0f3883643e99ca8ec30e8f884b5962465c8e8118baf]])) else (if y < 8 then (if y < 0 then [[0x3ffffe6bff745cfdf0a9b56ea0d9b0448d096409e0180060018006001aa20a90fa672a3b0c3a3e212d658999f0772ce8110cae],[0x7fffffc8f3cffa1c19307c518e854cd5b941b1b0424682d2036f0276030006000c005e614c043e8ce523b061d0f8a26a85cbcd851ee545809a6cf8108eac],[0x7fbffbfcb27d46224e9421c74cccac157d2344371e506c6c10a0c0fae168c1b7813b01800bcc293875b133035748ee1970424ca37184938487ffd1ed27b55721bdb4f81010aa],[0x7ffffffcb27d46224e9421c74cccac157d2344371c4f6c65e8a0d0fae168c1b7813b01840bcc293875b139e370c9191970424ca37184938487ffd1ed27b55721bdb4f81010aa],[0x7fffffc8f3cffa1c19307c518c844ccf99357197821542d2836f0276030806100c205e6159c45b0d1e24626334fb526a85cbcd851ee545809a6cf8108eac],[0x3ffffe6bfd725ce57047b3e69ab997842a07da09e81840610184061020a227116c68f2462c66bed3302d9459f0772ce8110cae],[0x1effcf5b8f395c11ecf9a6ae65e10a81f602240618184061020a11008a845b1a3c918b19afb4cc0b650e67ae8118baf],[0x187f835b8f395c11ecf9a6ae00010a82bc868a0890186082844022a0d1045e1a3c000319afb4cc0b650e67ae8120baf]] else [[0x3b005b953974124cfb000000000003d80af81a4022e11108ac345117c57900000000000fb5cc0f651e67ee8128baf],[0x607f0364655cb49f4f2f2f8489300000000f602be069008b844422b0d1445f15e40000000b4dba6f1e9d4df885ef4ee8140cae],[0x787f83c7838d601772284843586c40a3a0f6515fc232834b0462045c0428085833c0ae01e904ec00001e064daccf4a0854e42b6f5a2cbafb8330f815ceac],[0x1f8ff8fc27d047ec806ce3459192b9649f47978be112b31c9627903d8057c0690045c085010a0444115834508be15e437a492896b93a6e8f4d537b1116f5cfd7a300cdb1aacef81791a9],[0x1e3bff38f0c91d7362a914d6c8b6cf809b262ee7509086b0d881601233234c4465069608c408b8085010a0214042c19e05700f48276066791372b3e681d042a7275b88d5d1e0bc3c796fb4cced74e29fd4aaf81954a6],[0x1e078f8f03c3cbe71c6d421896ad5252ee96710e09de6341858c40000000194f29ce41fc60b87b00af80d2008b810a02140428085022208ac1a2845f0bb5203a5214c769d5800000001916b9dd8327252687fd8b5c0d7a0877ebf78dfe86f81b17a3],[0x1e00e1e0e00f10d68fdfcee90df24cfb8c04cb0e0a1749208829c00000000000000000000306a279a1eca15fa0d2c0000000002140214021402140214021600000000000015361e0626d62fac387e000000000000000000008e2a9d96ad02bc6ecbdadb46eab2fa1f098b18f7081cd9a1],[0x1e00181c0c003d186d0900f994ea28dabccb50bbe4ac78000000000000000000000000000000002e3c25661c9613c600000000000000000214021402140214021400000000000000001bd224a82d7a387800000000000000000000000000000000b806c772d6dee64af5b70523148f23fb081e9aa0]]) else (if y < 16 then [[0x180c0200010498f52ce5c0d654000000000000000000000000000000000000000038da2dd623381a620000000000000000000002140214021402140000000000000000000019a422762d74364c00000000000000000000000000000000000000000000e1e2f14f00bb1027082059a1],[0x8020171b2dd716960d0000000000000000000010a0850428000000000000000000089c5693646d8220b30],[0x10000338d8b7522d2000000000000000000000000021408500000000000000000000000008112b42d91c14ae823cbaf],[0xc000052826801df83f800000000000000000000000000000000000000000000000000000b331aaede272d8290c2f],[0x8000051685f319901c4000000000000000000000000000000000000000000000000000000028daa7603ed82b0c2f],[0x2000019a0077e0fe000000000000000000000000000000000000000000000000000000000000b331aaede272d82dccae],[0xc000014a09a0077e0fe000000000000000000000000000000000000000000000000000000000000b331aaede272d82f8d2e],[0x80000145a17cc6640710000000000000000000000000000000000000000000000000000000000000028daa7603ed8318d2e]] else [[0x20000066801df83f8000000000000000000000000000000000000000000000000000000000000000000b331aaede272d8344dad],[0xc0000052826801df83f8000000000000000000000000000000000000000000000000000000000000000000b331aaede272d8360e2d],[0x80000051685f319901c40000000000000000000000000000000000000000000000000000000000000000000028daa7603ed8380e2d],[0x20000019a0077e0fe0000000000000000000000000000000000000000000000000000000000000000000000000b331aaede272d83aceac],[0xefc3f8000000000000000000000000000000000000000000000000000000000000000000000000166c6b76ec83dceac],[0x1676685c2012c]]))) ((y - (-32)).toNat % 8) []

private def profileX12 (y : ℤ) : List ProfileRun :=
  if y < -33 || 21 < y then [] else List.getD (if y < -9 then (if y < -25 then [[0x807842c0ac],[0x43aa000000000000000000000000000000000000000000000000000000000000000000000000000080b85688c83fceab],[0x100000019b2eae3aa000000000000000000000000000000000000000000000000000000000000000000000080b85688c83cceac],[0x100000059b2eae3aa000000000000000000000000000000000000000000000000000000000000000000000080b85688c83b0eac],[0x577ec7a176000000000000000000000000000000000000000000000000000000000000000000951455f58c8384e2c],[0x40000019b2eae3aa000000000000000000000000000000000000000000000000000000000000000080b85688c8364dad],[0x40000059b2eae3aa000000000000000000000000000000000000000000000000000000000000000080b85688c8348dad],[0x577ec7a176000000000000000000000000000000000000000000000000000000000000951455f58c831cd2d]] else (if y < -17 then [[0x10000019b2eae3aa000000000000000000000000000000000000000000000000000000000080b85688c82fccae],[0x10000059b2eae3aa000000000000000000000000000000000000000000000000000000000080b85688c82e0cae],[0x577ec7a178000000000000000000000000000000000000000000000000000000951455f58c82b4c2e],[0x200000e22db12284000000000000000000000000000d0068000000000000000000000007d654bb560d825cbaf],[0x200802e235b122bc000000000000000000000001a00d0068000000000000000000000007d954bb560d8240baf],[0x2018040007a59e5460000000000000000000000000000000000000000000005b8093b8e0f0000000000000000000000006800d001a003400000000000000000000000219654d0d580000000000000000000000000000000000000000000007849fffef8225921],[0xc00181c06000d0886f91ae9aeda42cad6bb6a0000000000000000000000000000000000002ff227221e521582000000000000000001a001a001a001a001a0000000000000000000001af823c82c9a356c000000000000000000000000000000000000c6b6d622e58ef4fb046713d308209a20],[0x1801c1e0e00610ceefd82ee16deaacf3ebfd2b066a0fa918e00000000000000000000000032262956208617b60eec0a84061c01b801a001a001a001a001a001a406040a6c0ed4145c1d2c25fc2ecc379e0000000000000000000000009cdaac46bbb2cb1eda8ae9f6f96308cf183b081eda20]] else [[0x180effe70187189d3a78876d33d2b195f70d15dc833da58b296f0f901a2d2b8a457467a88900cb810a00fa00d001a0034006800d003d01070328088416903ec0a0c188039d08de950cb1c972ff04d6475d0a1b0af80373e1ef79ee5ef81d1723],[0x1fe3ff1fe1726ea72cd2f8af4f711b21afa6521489b8de916df24ee383c4d507760a840c3806e00d001a0034006903020a6c1da84cf0c62219454c8ccd202b4d8eb591a01bbb386d32c7e96ada8bc482f81b5426],[0x3e1ff07c47ae805ae64197a2c584b787c80c4213911e522b10448065c085007d006800d001a007a020e0650110800006be11e42c9873751bcaa156162dd39ef6c59d9aa6f8199129],[0xe07381db215f4d48544dcde92a6c82180000000eec2a1061c06e01a0069060429b0ed44cf000000025fccc7c057363dac79fff536e817ce2c],[0x203980597a58b12de3e40c42000000000004480cb821403e806803d020e0ca04420000000000000039bb1bcd42b858ee9ae8160d2d],[0xcc017d352151370000000000000013543bb0a8418701bc1810a6c3b5133c000000000000000004d8f6b1e7fee8144c2e],[0x81fe057d2d213136b7a2000000051a0eea2a0861a06d818206b060229a8ed24ce800000000010154d8d6b167fce813cc2e],[0xe3ff1d7d2d213136b7a2a9a9d3851a0b9818681b6060818006001ac1808a6a4cb9bfe979331d0154d8d6b167fce8134c2e]])) else (if y < 7 then (if y < -1 then [[0xfffffd7d2d213136b7a2a9a9d3851a0b980b301820600180060018006b0a5e4cb9bfe979331d0154d8d6b16804e812cc2e],[0x7fffff8ffa1c19307d521289b4de895351d3828d02e703700276030006000c001800bcc29889971bfe4bc8cc7202a4d94b979b0a3dca8b00f8124e2c],[0x7e7ff9f946224e9421c74cccac157d234537a254d474e0a360fb0168c1b7813b0180030017985270eb626646ff92f23324849946e30927090fffa3da4f6aae40f811d02a],[0xff3ef8ff5a58a5452bb219b3b806794b05122f1ca829e6361059308f10d7a122412a802103b210343208875155239a096a1a8a4480a7d98d639628231233a842583abfe2f8119129],[0x7ffffff946224e9421c74cccac157d2344372251c46eb0a0d0fae168c1b7813b0184030817985270eb6274471c134b33d0849946e30927090fffa3da4f6aae40f811d02a],[0x7fffff8ffa1c19307c519286a4d8694711bac25b82d2836f0276030806100c201840bcc2b489d01c704d2ccf3a0834e40b979b0a3dca8b00f8124e2c],[0xfffffd770d08b0d4b61aa389bac4b70a0c09e8184061018406101840838ad04e81c709a5b3cf041ce3f6dde8b0e812cc2e],[0xe3ff1d770d08b0d4b61aa389bac4b70a0c11581860610184061020e19d0adc4e81c709a5b3cf041ce3f6dde8aee8134c2e]] else [[0x81fe05770d08b0d4b61a00000004b70d2622f8456061818408386742b70f444eb00000000001041ce3f6dde8aee813cc2e],[0xcc0177250910d600000000000000119434b08c4117021819e0ae03d213b0000000000000000004e436dee8b2e8144c2e],[0x20398059a6596130a3ef0c6e000000000004650d2c231045c08606782b80f484ec000000000000003ca3276d713912f182e815cd2d],[0xe07f81db4d5ffd4b1458ce152b1c83f80000000f602be069008b821411108ac345117c5790000000290ad81c33f41dddafab9f81ee8178e2c],[0x3e1ff07c47ec810ee7a19a62cb04c287de0c6e13cd1eca2bf8465069608c408b8085010a02160cf02b807a413b00000781936b2fa67945276ab89644ae31dfb247149b6ef8195129],[0x1863ff18617362a914d6c8b70f809b4eaffe52c48b18e15171b2566392c4f207b00af80d2008b810a0214042811104560d1422f85790de924a25ae4d90a19f5076bb75abd3d2a879b2df6999dae9c53ef81b1426],[0x180e1f0701871c6d421896ad5252ee96710e09de73418000000000001a692c02466469888ca0d2c1188117010a02140428085010b067815c03d209d8199e44dcacf9a073cde0000000000073c7064e4a4d0ffb16b81af410efd7ef1af81cd723],[0x1801c1e0e00610d68fdfcee90df24cfb8c04cb0e0a1749208000000000000000000000000329e29ce20fe182e0f60000000000000021402140214021402140444000000000000176a203a290a31da3ab00000000000000000000000009d96ad02bc6ecbdadb46eab2fa1f098b18f7081e9a20]]) else (if y < 15 then [[0xc00181c06000d0900f994ea28dabccb50bbe4000000000000000000000000000000000000306a279a1eca15fa000000000000000002140214021402140214000000000000000000001e0626d62fac387e000000000000000000000000000000000000c772d6dee64af5b70523148f08205a20],[0x806010000f52ce5c00000000000000000000000000000000000000000000000002e3c25661c96000000000000000000000000021402140214021400000000000000000000000024a82d7a3878000000000000000000000000000000000000000000000000f14f00bb08221921],[0x200802e36dbae3380000000000000000000000021410a0850000000000000000000000089ddaeb64cd823cbaf],[0x200000e365bae2d20000000000000000000000000010a0850000000000000000000000089c5693646d8258baf],[0x4be6332038c000000000000000000000000000000000000000000000000000000000028daa7603ed82b0c2e],[0x1000005a00efc3f8000000000000000000000000000000000000000000000000000000000166c6b76ec82dccae],[0x1000001a00efc3f8000000000000000000000000000000000000000000000000000000000166c6b76ec82f8cae],[0x12f98cc80e20000000000000000000000000000000000000000000000000000000000000000028daa7603ed8318d2d]] else [[0x4000005a00efc3f8000000000000000000000000000000000000000000000000000000000000000166c6b76ec8344dad],[0x4000001a00efc3f8000000000000000000000000000000000000000000000000000000000000000166c6b76ec8360dad],[0x4be633203880000000000000000000000000000000000000000000000000000000000000000000000028daa7603ed8380e2c],[0x10000005a00efc3f8000000000000000000000000000000000000000000000000000000000000000000000166c6b76ec83aceac],[0x10000001a00efc3f8000000000000000000000000000000000000000000000000000000000000000000000166c6b76ec83c8eac],[0x43f8000000000000000000000000000000000000000000000000000000000000000000000000000166c6b76ec83f8eab],[0x166884280ac]]))) ((y - (-33)).toNat % 8) []

private def profileX13 (y : ℤ) : List ProfileRun :=
  if y < -33 || 20 < y then [] else List.getD (if y < -9 then (if y < -25 then [[0x408075c2c12b],[0xc7a176000000000000000000000000000000000000000000000000000000000000000000000000000951454c83eceab],[0x1d5cea800000000000000000000000000000000000000000000000000000000000000000040b84b83cce2c],[0x1d5cea800000000000000000000000000000000000000000000000000000000000000000040b84b83b0e2c],[0xc7a176000000000000000000000000000000000000000000000000000000000000000000000951454c8384dac],[0x7573aa000000000000000000000000000000000000000000000000000000000000040b84b8364d2d],[0x7573aa000000000000000000000000000000000000000000000000000000000000040b84b8348d2d],[0xc7a176000000000000000000000000000000000000000000000000000000000000000951454c831ccad]] else (if y < -17 then [[0x1d5cea8000000000000000000000000000000000000000000000000000000040b84b82fcc2e],[0x1d5ceb0000000000000000000000000000000000000000000000000000000040b84b82e0c2e],[0xb624578000000000000000000000000001a00d00000000000000000000000000000054bb560d8278bae],[0x800b7049dc000000000000000000000000001a00d006800000000000000000000000865d4d3560d825cbae],[0x201802bfcce45e52000000000000000000003401a00d0068000000000000000000000008f2593756cd8240bae],[0x180e030000f91ae9aeda420000000000000000000000000000000000000000000032262956208617b60000000000000000000001a001a001a001a001a0000000000000000000001d2c25fc2ecc379e00000000000000000000000000000000000000000000e58ef4fb0467082259a0],[0x1c1e070000fd82ee16deaacf3ebfd2b06600000000000000000000000000000000345a2b8a22ba19ea11200cb8085003e801a001a001a001a001a001a003d008380ca0000016901f602830310039d000000000000000000000000000000000bbb2cb1eda8ae9f6f96308cf082099a0],[0x18ffe3000d3a78876d33d2b195f70d19dc8340f5ae49b5901d1b472dbe49dc70789aa0eec150818700dc01a0034006800d001a40c0829b076a133c3188865153233347809249ab30639ee5fe09ac8eba143615f006e7c3def2f81ed6a3]] else [[0x1f87fe0fc2a72cd308af4f7e5bae30c054488e20e7617f927223ca456208900cb810a00fa00d001a0034006801e80838194044200001af84790b261ab4428a9f8573eb51a77730da658fd2d5b516f81d13a6],[0x781c703c828ceaa9a072d724dac80e8ccf14ab2086000000007760a840c3806e00d001a0034818105360ed42678000000025fc5d98efba493565ec72dc33bf048b46f81b50a9],[0x6038c036eb986054491c439d8b28000000000004480cb821403e806801a00f40838328110800000000000000d54c28b3f0dcfba8cf76ae8198eab],[0xc600681d6b94dad01d0000000000000000003bb0a8418701b8000060429b0ed44cf000000000000000001249d65f8e5f0cee817cdac],[0x62005f4d4850000000000000000000000eec2a1061c06d019c1810a6c3b5133c0000000000000000000016b1e7fee8164cad],[0xff00617f511c70e000000000000004478cb621383e606081aa0f38836327910655b800000000000004fc173e6a30e8158cad],[0x61ff83617f511c70ee75ac9e000169c373084e0f98182060018006a83ce20d8c9e5589e3200035510a24fc173e6a30e8150cad],[0x7bffcf617f511c70ee75ac9e7db169c37304fc0608180060018006001aa0f38c925589e32a0635510a24fc173e6a30e8148cad]])) else (if y < 7 then (if y < -1 then [[0xfffffe706785fd4471c3b9d6b279f6c5a70dcc1b802760600180060018006005f8324956278ca818d5442893f05d01b0a7b94e8140dac],[0x78fff8f24e9421c74cccac157da38739d6593c7db0b4e0fb0168c1b7813b0180030006002f30a4e1d905588f1928186aa10a428dc6124e121fff47b49ed4f8138faa],[0x7e3e7c3f2db953bc980d1141e4d34e45a5c95e0ee1964f1f6c310050587d70b460dbc09d80c005e6149c3ad898f17983e440001ba446b4ac419633a7c846527a28cf5954c214f81311a8],[0x7e3e7c3f2db953bc980d1141e4d34e45a5c95e0ee1160f1de2310450587d70b460dbc09d80c205e6149c3ad898f18063fdca331ba446b4ac419633a7c846527a28cf5954c214f81311a8],[0x7ffffff24e9421c74cccac157d2347384e562c7780a890fb2168c1b7813b0184030806102f30a4e1e6c5750f5228ca6c050cf28dc6124e121fff47b49ed4f8138faa],[0xfffffe706583fd2bf161b84eac59de05440c421b8827606101840610184061066634115d47a928cad80c33b41cddadb0a7b94e8140dac],[0x7bffcf5ff74afc586e13ab167781510310037206181840610184061020a1100d045751ea4a32b6030ced07376aeae2e8148cad],[0x61ff835ff74afc586e13ab160001510310068a08901860610184082844022a0d105751ea400036030ced07376aeae2e8150cad]] else [[0xff005ff74afc586000000000000003d68af21a28224061820a11008a8344117857800000000000000507376aeae2e8158cad],[0x62005ffd4b10000000000000000000000f602be069008b844422b0d1445f15e400000000000000000000176beae6e8160cad],[0xc60068cd6e54e5d0490000000000000000003d80af81a4022e11108ac345117c579000000000000000001303d94799ff3b6e8178dac],[0x6038c036f6988c54f91f03a88b54000000000004650d2c231045c085021619e0ae03d213b000000000000000e0ec5734aadfe3b46fa52e8194eab],[0x781ff03c833cec09a332dca4e5c8248cfb14e720fe000000007b00af80d2008b810a0214088822b068a117c2bc80000000290a63b4fb5a6075946ccfdcedc07d8e34f81b10a9],[0x87fe0802a914d6e8b70f94dbda311854f88f80ea21835279a3d9457f08ca0d2c1188117010a02140428085833c0ae01e904ec00001e064dacbe99c3b4572a5557f8b6937a6113825c1d333b5d2f81cd3a6],[0x181f03000d421896ad5252ee96710e100000000000000000001b832e364acc72589e4000015f01a4011702140428085010a0444115834508be000037a492896b936427e240000000000000000004949a1ff62d7035e821dfaef81e96a3],[0x1c1e070000fdfcee90df24cfb8c04cb0e00000000000000000000000000000000034d22c0223321a6211940000000000000214021402140214021402160000000000000000199e226e2b3e340e3cde00000000000000000000000000000000bc6ecbdadb46eab2fa1f098b082059a0]]) else (if y < 15 then [[0x180e030000f994ea28dabc00000000000000000000000000000000000000000000329e29ce20fe182e000000000000000000000214021402140214021400000000000000000000203a290a31da3ab000000000000000000000000000000000000000000000e64af5b70523082219a0],[0x201802c1acf35eca0000000000000000000042821410a085000000000000000000000009b5df5b87ed823cbae],[0x800b8f4acc0000000000000000000000000021410a0850000000000000000000000092a5af7878d8258bae],[0xb75c6700000000000000000000000000021410a000000000000000000000000000005aeb64cd8274bae],[0x1df8fe80000000000000000000000000000000000000000000000000000000b6c6ab82dcc2e],[0x1df8fe00000000000000000000000000000000000000000000000000000000b3c6ab82f8c2e],[0xcc81c4000000000000000000000000000000000000000000000000000000000000000a3753ac8318cad],[0x77e3f80000000000000000000000000000000000000000000000000000000000000b3c6ab8344d2d]] else [[0x77e3f80000000000000000000000000000000000000000000000000000000000000b3c6ab8360d2d],[0xcc81c4000000000000000000000000000000000000000000000000000000000000000000000a3753ac8380dac],[0x1df8fe0000000000000000000000000000000000000000000000000000000000000000000b3c6ab83ace2c],[0x1df8fe0000000000000000000000000000000000000000000000000000000000000000000b3c6ab83c8e2c],[0xcc81c4000000000000000000000000000000000000000000000000000000000000000000000000000a3753ac83e8eab],[0x1676685c2812b]]))) ((y - (-33)).toNat % 8) []

private def profileX14 (y : ℤ) : List ProfileRun :=
  if y < -24 || 10 < y then [] else List.getD (if y < -8 then (if y < -16 then [[0x1a1a088294138],[0x20017f99c88000000000000000000000000003401a00d000000000000000000000000000000593756cd8278c2d],[0x803005913a55c10c000000000000000000000003401a00d00680000000000000000000000097f5d9b79ed825cc2d],[0xc0700da2dae2c5759ea000000000000000006803401a00d006800000000000000000000fb0a0c62039d0d8240c2d],[0xc0780db47b6fc9ddc1e9aa000150861c0dc06803401a00d006803486045363b500018c50caa99666bc04d8224c2d],[0x43ff8203bc56a50ba313f8215438c25fe49c88f291588224032e042803e8034006800d001a003400f4041c0ca022100000d7c23c85930d5a1f1c4b5ab1259733985826af8209128],[0xf81c381f3f1270ecc76959f24a23c0c644ca559043000000003bb0542061c037006800d001a0034818105360ed42678000000025fc5d98de7225f51f6be5db19bcd086def81ed128],[0xe038601cef11a942e8c4fe08550d5c15c50000000000008900cb810a00fa00d001a003400f4041c0ca02210000000000000000c401f114b5ab125972b981803af81d1029]] else [[0x200c3005c3b63b559f4944f030000000000000000003bb0a8418701b800000001810a6c3b5133c0000000000000000044bf47ddf2fb19f99ee81b4f2a],[0x61001a075ae536b0000000000000000000000eec2a1061c06d0000000060429b0ed4000000000000000000000000565f8e5f0cee819ce2b],[0x85354eeca8461c1bc604a6ced533cc817c4b5],[0x1fe0159e8000000000000000004d48eea2a0861a06d818206b060229a8ed24ce8000000000000000000005f2ce8174c2d],[0x207fe058ecd67b250bc0a000000063410002a0861a06d8182060018006b060229a8ed25e58000000000112f51f57cb6c64e816cd2c],[0x38fff1d8ecd67b250bc0abb4a1a063410001cc01b60608180060018006001ac1808ec65e5a066a93378512f51f57cb6c64e8164d2c],[0x3fffffd8ecd67b250bc0abb4a1a063410001cd027806001800600180060018017e8ec65e5a066a93378512f51f57cb6c6ce815cd2c],[0x61fff86421c74cccac559ea4a13c0a5da48680c68100416901b7813b0180030006000c005e6149c3b28bcb20665498de1225e51fcc249c243ffe8f68f8154f2a]]) else (if y < 0 then [[0x783e7c1e53bc980d1141e4d34e45a5c95e4f028000000031a850607d70b460dbc09d80c001800bcc293875b131e2f34819800000008d6958832c674f908ca4f4519eb2a8f814d128],[0xfc1f3e0fd7232a6b4d208ad4f6d1aff2e484d247b7000000001ab42c9447886bd0912095401081d9081a190443a8aa919ba4270000000048e8b0a99f03b9686992c0a95c5a6ec448f8149227],[0x783ffc1e53bc980d1141e4d34e45a5c95e0ee296a52014310450587d70b460dbc09d80c201840bcc293875b131e3014836157f38388d6958832c674f908ca4f4519eb2a8f814d128],[0x7fffffe421c74cccac157ea3dd3a825a948050ba20fb2168c1b7813b0184030806100c205e6149c3ce8c0420d855fce0da2b752a8c249c243ffe8f68f8154f2a],[0x3fffffd88ad4f31eeba82b52a0145d10e741b8827606101840610184061018419a8f3860220d8abfb83715bd2a77f7ed18e815cd2c],[0x38fff1d88ad4f31eeba82b52a0145d10e74169018606101840610184061020e19d0f3860220d8abfb83715bd2a77f7ed16e8164d2c],[0x207fe0588ad4f31eeba8200000005d10e7422f84560618184061018408386742b70f446020000000000115bd2a77f7ed16e816cd2c],[0x1ce0153c8000000000000000004638d2622f8456061818408386742b70f444eb0000000000000000000005fdee8174c2d]] else (if y < 8 then [[0x84f60af86902280000008acd1517cc81804b5],[0x61001a335b953970000000000000000000000f602be069008a000000008ac345117c000000000000000000000000594799ff3b6e8198e2b],[0x200c3005c6764655cb49f4f2f0000000000000000003d80af81a4022e085044422b0d1445f15e40000000000000000047a7537e217bd3fc86e81b0f2a],[0xe038601cf071ac02ee4509086b0d8816010000000000008ca0d2c1188117010a0214042c19e05700f482760000000000000000d03a0854e42b6f5a2cbaf58322f81cd029],[0x3ff001c6764655cb49f4000329ea73a0fe00000003d80af81a4022e0850214085044422b0d1445f15e40000000a42b1daeaa8001537e217bd3fc92e81e9029],[0x80f804e4eb06a9e69eca57f000034b08c411702140850214085021619e0ae03d200000001e069b5afa6e1dc146e8204c2d],[0xc0780db83b8dcacdc969e40000000000000085042821410a08508880000000000001bd3251b5cec87f12d8220c2d],[0xc0700da69b00c665a620000000000000000085042821410a08500000000000000000001137acfe81fcded823cc2d]] else [[0x80300594fa73c1fc0000000000000000000000042821410a08500000000000000000000000a42e3b7ab0d8258c2d],[0x20018359e680000000000000000000000000042821410a000000000000000000000000000005f5b87ed8274c2d],[0x42a1498290138]]))) ((y - (-24)).toNat % 8) []

private def profileX15 (y : ℤ) : List ProfileRun :=
  if y < -25 || 10 < y then [] else List.getD (if y < -9 then (if y < -17 then [[0x1a1a0882b0138],[0x40032274ab0000000000000000000000000000003401a00d0000000000000000000000000000005d9b79ed8294cac],[0x200c00b45b5c58ae8000000000000000000000006803401a00d000000000000000000000000000a0c62039d0d8278cac],[0x300e01b68f6df93bb83c000000000000000000006803401a00d0068000000000000000000010caa99666bc04d825ccac],[0x201e00b8c37f99c8bca400000032e10a03e80d006803401a00d006807a083865000000000011e4b266ad3e38d8240cac],[0x1c1c001e6f36425f4ca4291370000322652ac821800000001dd82a1030e01b8034006800d001a0034818105360ed42678000000025fc5d98de700004d8eb58d9ffba9c8276f82251a7],[0xf01c1807a016399065e8b1612de1f20345a571400000000000224032e042803e8034006800d001a007a020e065011080000000000000006200e742379542ac2c5ba6bde9890cf82091a7],[0xc018300679bcd9097d3290a44dc6f4800000000000000000007760a840c3806e00000000000018105360ed42678000000000000000000202b4d8eb58d9ffba9b826ef81ed0a8]] else [[0x6080070ed8ed567d2510000000000000000000000eec2a1061c06d000000000001810a6c3b5000000000000000000000000147ddf2fb19f99ee81d4fa9],[0x10400681d6b900000000000000000000000000000a8418701b40000000000060429b0ed400000000000000000000000000018e5f0cee81bceaa],[0x80a84c386d00000000181536ed4b81a44b4],[0x71911ecb684e3e61821aa3ce836c9f10756ec81905b3],[0x3ff0065e762bcb760000000000000048d0cb621383e6060818006001aa0f3883632791066728000000000000054298586e98e8188dab],[0x187ff8365e762bcb76f8fb1060001b0448d09640f981820600180060018006a83ce20d90fa672a29a00039b91bc54298586e98e8180dab],[0x1efffcf65e762bcb76f8fb1068f51b0448d096409e01800600180060018006001aa20a90fa672a29ab2039b91bc54298586e98e8178dab],[0x1fffc074cf979d8af2ddbe3ec41a3d46c112342d206de09d8180060018006001801798a6043e99ca8a6ac80e6e46f150a6169c247ffce8170eaa]]) else (if y < -1 then [[0x607ffc0c980d1141e4d34e45a5e96ec00000000000360850607d70b460dbc09d80c00180030017985270eb62660672914d000000000002b10658ce9f211949e8a33cf81690a8],[0x781f3e03cbb4d57c271d46847d9cdc617b127ac000000000000e74187e282c3eb85a306de04ec06002f30a4e1d6c4c78bc31c00000000000000000b511a7d3cb088cd30729e95b88c67cf81612a6],[0x781f3e03cbb4d57c271d46847d9cdc617b127ac000000000000e75187e282c3eb85a306de04ec06102f30a4e1d6c4c78bc31c6e000000000000000b511a7d3cb088cd30729e95b88c67cf81612a6],[0x607ffc0c980d1141e4d34e45a5c95ecf2d97bf224832f450687d70b460dbc09d80c20184030817985270eb6273c68f11862d3274d51e92b10658ce9f211949e8a33cf81690a8],[0x3fffffe74cd959d72727bbcb6bdfa24865e10aa2d286de09d8184061018406101841798ace45b1a3c8c32d32e9ac7a3536e215c247ffce8170eaa],[0x1efffcf645f5c9c9eef2daf7e892197842a07da09e818406101840610184061020a227116c68f230cb4cba6b1e8d4db884ef4ae8178dab],[0x187ff83645f5c9c9eef2daf7e000197842a07d8089018606101840610184082844022a116c68f230c0003a6b1e8d4db884ef4ae8180dab],[0x3ff00645f5c9c9ee0000000000000042a0af21a282240618184061020a11008a8344117868f0000000000000054db884ef4ae8188dab]] else (if y < 7 then [[0x718f5aaf268a22418620a4408a8d111795e0c81905b3],[0x100af86902280000000008acd1517cc81a04b4],[0x1040068cd6e500000000000000000000000000000af81a40228000000000008ac345117c000000000000000000000000000199ff3b6e81b8eaa],[0x60800719d919572d27d0000000000000000000000f602be069008a0000000000022b0d1445f0000000000000000000000001537e217bd3fc86e81d0fa9],[0xc01830067a6cda697ff2962458c000000000000000000000007b00af80d2008b810a0214088822b068a117c2bc800000000000000000000005076bb5dab9bc0f8556f81e90a8],[0x1c180073d19a659600000000d34ac020000000000119434b08c41170214085021408586782b80f484ec00000000000000340ef378000000644bc60febae82050a8],[0x3e00ca7d39e0fe0000000000af834808b842821410a08508888ac68a45f0000000000a42e3b7aaad8220bad],[0x403c01393ac1aa79a7b28000000000000000000850214085021408502160000000000000000000009b5afa6e1dc146e823ccac]] else [[0x300e01b70771b959b92c0000000000000000000085042821410a08500000000000000000001251b5cec87f12d8258cac],[0x200c00b4d36018cc80000000000000000000000085042821410a00000000000000000000000000acfe81fcded8274cac],[0x400329f4e700000000000000000000000000000042821410a0000000000000000000000000000063b7ab0d8290cac],[0x42a14982ac138]]))) ((y - (-25)).toNat % 8) []

private def profileX16 (y : ℤ) : List ProfileRun :=
  if y < -26 || 10 < y then [] else List.getD (if y < -10 then (if y < -18 then [[0x1a1a0882cc137],[0x100068b6b8a0000000000000000000000000000006803401a00000000000000000000000000000000062039d0d82b0d2b],[0x8018016d1edbf2770000000000000000000000000006803401a00d000000000000000000000000000a99666bc04d8294d2b],[0x8038017186ff3391794800000000000000000000d006803401a00d0000000000000000000000011e4b266ad3e38d8278d2b],[0x1913a55c10c000000000150861c0dc06803401a00d006800006045363b5000000000097f5d9b79cd825cc2c],[0x1c0c000f7e1bae30c0544800000001a2d2b8a000000000001120197021401f401a0034006800d001a007a020e065011080000000000000006200e7400000000b9f5a8cbbb584a4f8241226],[0xe00c0c01d0519d55340e5ae49b5901d000000000000000000000001dd82a1030e01b80000000000000000c0829b076a133c00000000000000000000002493565ec72dc33bf038b3ef8225226],[0x801810013cde6c84be99485226e000000000000000000000003bb0542061c036800000000000000018105360ed4000000000000000000000000004d8eb58d9ffba9b826ef820d127]] else [[0x102001c3b63b559f00000000000000000000000000000a8418701b4000000000000001810a6c3b500000000000000000000000000005f2fb19f99ee81f5028],[0x80a84c386d00000000000302a6cb81dc4b4],[0xa84c386d00000000000302a6cb81c44b4],[0x30d352eeaa8261a1b61821ac602a6aed333ac81ac5b3],[0x7fe016b880000000000000000051a0eea2a0861a06d8182060018006b060229a8ed24ce8000000000000000000006394e81a4d2b],[0x81ffe05a06dae336ac072000000074e14682e6061a06d81820600180060018006b060229a932e6ff80000000001249565d8e570cce819ce2a],[0xe3fff1da06dae336ac072ccea60874e14682e602cc06081800600180060018006001ac297932e6ffa4cebad3bed249565d8e570cce8194e2a],[0x3fffc16b8cdab01cb33a9821d3851a0b9c1b802760600180060018006001801798a624cb9bfe933aeb4efb49255976394e818cd2b]]) else (if y < -2 then [[0xfffc011141e4d34e55ae20000000000000003a7051b07d80b460dbc09d80c00180030006002f30a4e1d6c4cc8dff24ce000000000000000cb19d3e423293d0f8185028],[0x603e3e01957c271d46847d9cdc617b10000000000000000e9e1880282c3eb85a306de04ec06000c005e6149c3ad898f1786380400000000000000000034fa7961119a60e53d2b710f817d226],[0xf01f1f00f5da6abe138ea3423ece6e30bd8800000000000000073a0c3f14161f5c2d1836f0276000005f82f30a4e1d6c4c78bc31bee0000000000000000001a7d3cb088cd30729e95b88c67cf817d325],[0x603e3e01957c271d46847d9cdc617b10000000000000000e75187e282c3eb85a306de04ec06100c205e6149c3ad898f178638e400000000000000000034fa7961119a60e53d2b710f817d226],[0xfffc011141e4d34e45a629844fba98d9247c375850687d70b460dbc09d80c20184030806102f30a4e1d6c4e88e3825405eccf27a4eb5710cb19d3e423293d0f8185028],[0xffffffd9a4d95b308beeac6ca47c6eb12dc2d286de09d81840610184061018406105e62b493a071c2540bd9bc9f275d70f911f180e818ce2a],[0xe3fff1d9a4d95b308beeac6ca47c6eb12dc283027a061018406101840610184061020e2b413a071c2540bd9bc9f275d70f911f17ee8194e2a],[0x81ffe059a4d95b308beea00000006eb12dc283045606181840610184061018408386742b713a071c00000000001275d70f911f17ee819ce2a]] else (if y < 6 then [[0x7fe016568000000000000000004b70d2622f84560618184061018408386742b70f444eb0000000000000000000006446e81a4d2b],[0x30d18ed268be45618618420e674adcf453acc81ac5b3],[0xaf8d208a00000000000456d14b81c04b4],[0x80af8d208a00000000000456d14b81d84b4],[0x102001c6764655cb00000000000000000000000000000af81a402280000000000000022b0d1445f00000000000000000000000000006217bd3fc86e81f1028],[0x801810013d366d34bff94b10000000000000000000000000003d8057c0690045000000000000000022b068a117c000000000000000000000000000000bb5dab9bc0f8556f8209127],[0x303001a33000000000000000000000000000000003d80af81a4022e0850214085044422b0d1445f15e4000000000000000000000000000000073b6e8221028],[0x1a69b0080000000000001a588c422e085042821410a0858cf0ae07a40000000000000000681fcded823cc2c]] else [[0x780194fa73c1fc0000000000000000000085042821410a08508880000000000000000000a42e3b7aaad8258c2c],[0x200e004e4eb06a9e69eca0000000000000000000000850214085021408500000000000000000000000009b5afa6e1dc146e8274d2b],[0x8018016e0ee372b300000000000000000000000000085042821410a00000000000000000000000000b5cec87f12d8290d2b],[0x100069a6c0200000000000000000000000000000085042821400000000000000000000000000000000681fcded82acd2b],[0x42a14982c8137]]))) ((y - (-26)).toNat % 8) []

private def profileX17 (y : ℤ) : List ProfileRun :=
  if y < -27 || 10 < y then [] else List.getD (if y < -11 then (if y < -19 then [[0x1a1a0882e8137],[0x4002dbe0000000000000000000000000000000003401a00d0000000000000000000000000000000003334d82cccab],[0x2006002e30dfe6722000000000000000000000000000d006803401a000000000000000000000000000000b266ad3e38d82b0daa],[0x32274ab0000000000000000000000000006803401a00d0000000000000000000000000000005d9b79cd8294cab],[0x345b5c5000000000000032e10a03e800006803401a00d00000000838650000000000000000062039d0d8278cab],[0xc060007e24e1d98ed00000000000000000000000000000000000eec150818700dc00000000000000000000c0829b076a133c0000000000000000000000000000000001b19bccf86d6f825d2a5],[0xc00c04006828ceaa9a072d724dac000000000000000000000000000eec150818700da00000000000000000000c0829b076a000000000000000000000000000000565ec72dc33bf038b3ef82452a5],[0x808001e6f36425f4ca4280000000000000000000000000000002a1030e01b4000000000000000000018105360ed4000000000000000000000000000000b58d9ffba9b826ef822d1a6]] else [[0x8000070ed8ed000000000000000000000000000000002a1061c06d0000000000000000001810a6c00000000000000000000000000000000001b19f99ee82150a7],[0x61c3680000000000000302a6cb81fc4b3],[0x61c3680000000000000302a6cb81e44b3],[0x60911ecb684e3e61821aa3ce836c9f10756ec81c85b2],[0x1ff911ecb684e3e61821801801aa3ce836c9f10756ec81c06b1],[0xfff006a4f745cfde000000000000005a70dcc21383e60608180060018006001aa0f38836327956278c8000000000000058919727300e81b8ea9],[0x61ffd836a4f745cfdf0a9b56e0001f6c5a70dcc13f018206001800600180060018006a83ce324956278ca7020003e212d658919727300e81b0ea9],[0x1fffe05d173f7c2a6d5ba83c7db169c37306e009d818006001800600180060018017e0c925589e329c08000f884b5962465c8e81a8daa]]) else (if y < -3 then [[0x3fff9f6cb4e3ec168c6de13b06003001800c00600bcca4e764558bc66702d81a08af],[0x7c3e00271d46847d9cdc600000000000000000000fb61880282c3eb85a306de04ec06000c001800bcc293875b131e2f3078c80000000000000000000000f2c22334c1ca7a4f81991a6],[0x601f0f8032ed355f09c751a11f673718000000000000000000039d061f8a0b0fae168c1b7813b0000000005f82f30a4e1d6c4c78bc31c0000000000000000000000003cb088cd30729e95b88c67cf81993a4],[0x601f0f8032ed355f09c751a11f673718000000000000000000039d461f8a0b0fae168c1b7813b0000000005f82f30a4e1d6c4c78bc31c6e00000000000000000000003cb088cd30729e95b88c67cf81993a4],[0x7c3e00271d46847d9cdc600000000000000000000ef11882282c3eb85a306de04ec06100c201840bcc293875b131e300c7a900000000000000000000000f2c22334c1ca7a4f81991a6],[0xfffe05b8f395c11ecf9a6b077815123ec8b461b782760610184061018406105e62938f365751ea49dd319afb4cc0b650e67ce81a0daa],[0x7bfffcf68c76e3ce57047b3e69ac1de05440c421b88276061018406101840610184061066634115d47a92774c66bed3302d94399ef3b2e81a8ea9],[0x61fff8368c76e3ce57047b3e60001de05440c400dc8186061018406101840610184082844034115d47a927740003ed3302d94399ef3b2e81b0ea9]] else (if y < 5 then [[0xfff0068c76e3ce56000000000000005440c401a2822406181840610184061020a11008a834415d47a900000000000000594399ef3b2e81b8ea9],[0x1ff8f5aaf268a22418618418420a4408a8d111795e0c81c06b1],[0x608f5aaf268a22418620a4408a8d111795e0c81c85b2],[0x6904500000000000000456d14b81e04b3],[0x6904500000000000000456d14b81f84b3],[0x80000719d919000000000000000000000000000000002be069008a00000000000000000022b0d1400000000000000000000000000000000001bd3fc86e82110a7],[0x808006d357ff000000000000000000000000000000002be069008a00000000000000000022b0d1445f00000000000000000000000000000001ab9f81ee82290a7],[0xc04f60af86902280000000000000008acd1517cc8240632]] else [[0xaf8690000214214214214444000d1517cc82585b2],[0x34d360100000000000000000000000000085042821410a08580000000000000000000000000681fcded8274cab],[0xe00329f4e700000000000000000000000000085042821410a0850000000000000000000000000063b7aaad8290cab],[0x1003001393ac1aa79a00000000000000000000000000000850214085021400000000000000000000000000000002fa6e1dc146e82acdaa],[0x4002e3600000000000000000000000000000000042821410a000000000000000000000000000000003642d82c8cab],[0x42a14982e4137]]))) ((y - (-27)).toNat % 8) []

private def profileX18 (y : ℤ) : List ProfileRun :=
  if y < -28 || 10 < y then [] else List.getD (if y < -12 then (if y < -20 then [[0x1a0883040b7],[0x5a1a1a0882e81b6],[0x644e9560000000000000000000000000000006803401a0000000000000000000000000000000005d9b79cd82ccd2a],[0x68b6b8a0000000000000000000000000000006803401a00000000000000000000000000000000062039d0d82b0d2a],[0xc386d0000000000000000000000302a6cb829c631],[0x1804001c3b000000000000000000000000000000000000eec2a1061c06d000000000000000000000060429b0ed400000000000000000000000000000000000000799ee827d225],[0x80040200141467554d0396b900000000000000000000000000000000000a840c3806d000000000000000000000000c0829b076a0000000000000000000000000000000000c72dc33bf038b3ef8265324],[0x800000f379b212fa60000000000000000000000000000000000150818700da000000000000000000000001810536000000000000000000000000000000000000019ffba9b826ef824d225]] else [[0x30e1b40000000000000000302a6cb8234532],[0x1b5b48921c13a],[0x61c6d000000000000000604a82044b3],[0x205352eeaa8261a1b61821ac602a6aed333ac81e45b2],[0xffd352eeaa8261a1b61821801801ac602a6aed333ac81dc6b1],[0x1ffe017d280000000000000000063410002a0861a06d81820600180060018006b060229a8ed25e580000000000000000000067fce81d4e29],[0x206ff605b20df4b484c4da000000086818d0400073006d818206001800600180060018006b06023b19796819800000000013635ac59ff7534e81ccf28],[0x77fb817d2d213136800000021a063410001cd0278060018006001800600180060018017e8ec65e5a066a4d80000004d8d6b167fce81c4e29]]) else (if y < -4 then [[0xffff43418d08022d20dbc2760c006003001800c00600bcca4e7655e5c0ce936d81bc92e],[0xf87cc6a5061f5cb4636f09d83001800c00600bcca4e75b4c7af36066d81b482f],[0x1f0f800570a9ea91e79ff40000000000000000000000000006ad0b2511e21af424482550042000000001d9081a190443a8aa919ba3c6c00000000000000000000000001160269b54ecb944f81b1324],[0xc00f87c00d7b02b854f548f3cffa000000000000000000000000000356459288f10d7a122412a8021000000000ec840d0c8221d45548cdd1e22000000000000000000000000008b0134daa765ca2c8b0f81b1423],[0x1f0f8005824a0dd22e20810000000000000000000000000007398c3f14161f5c2d1836f0276030806102f30a4e1d6c4c78bc31bee41b4000000000000000000000000011a6a7285606bb78f81ad324],[0xfffcc415059f5cb4636f09d83081840c20610bcca4e75b4c7b0160d8d81b482f],[0x7fff81770d08b0d4b61aa3920145d10fb22d186de09d81840610184061018406105e62938f3a60220d8a6a33cf041ce3f6dde8aee81bce29],[0x38eff71dabeddc3422c352d86a8e4805174439d06e209d8184061018406101840610184061066a3ce180883629a8cf3c10738fdb77a2bf5e6e81c4f28]] else (if y < 4 then [[0x207ffe05abeddc3422c3520000000805174439d05a4061818406101840610184061018408386743ce18088360000000000138fdb77a2bf5e6e81ccf28],[0x1ffe017708000000000000000005d10e7422f845606181840610184061018408386742b70f4460200000000000000000000068aee81d4e29],[0xe1d18ed268be45618618418418420e674adcf453acc81dc6b1],[0x204f5aaf268a2220000000000008a8d11178c81e85b2],[0x69045000000000000000008acb82004b3],[0x452289921813a],[0x3482280000000000000000456d14b8230532],[0x802be3482280000000000000000456d14b82485b2]] else [[0x804af86902280000000000000000008acd1517cc8260631],[0x1a411400000000000000000000008acb82805b2],[0x10a8542a1498290235],[0x69a6c0200000000000000000000000000000085042821410a00000000000000000000000000000681fcded82acd2a],[0x1800653e9ce00000000000000000000000000000085042821410a0000000000000000000000000000063b7aaad82c8d2a],[0x28542a14982e41b6],[0x42a1498300136]]))) ((y - (-28)).toNat % 8) []

private def profileX19 (y : ℤ) : List ProfileRun :=
  if y < -28 || 10 < y then [] else List.getD (if y < -12 then (if y < -20 then [[0x1a1a088304136],[0x1a1a0882e8136],[],[0x1871b40000000000000000000000604a82bc631],[0x802a84c386d0000000000000000000181536ed4b829c6b0],[0x4000007555a07000000000000000000000000000000000000a8418701b4000000000000000000000000060429b000000000000000000000000000000000000001c33fe06e82852a4],[0x79bcd908000000000000000000000000000000000000000000c3806d0000000000000000000000000001810536000000000000000000000000000000000000000003a9b826ef826d2a4],[0x1b5b48925413a]] else [[],[0x1b4882240ba],[0x802a0b0d1b20000000000000180d35ed2b820c5b1],[0x1c1911ecb684e3e61821801801aa3ce836c9f10756ec81f86b0],[0x7ff9234cb684e3e61821801801801801aa3ce836c9f1079cac81f07af],[0x1bfc80617f511800000000000001b0448d09640f9818206001800600180060018006a83ce20d90fa672a29a0000000000000173e6a30e81e8ea8],[0x39fcc0617f511800000000008f51b0448d096409e018006001800600180060018006001aa20a90fa672a29aada8000000000173e6a30e81e0ea8],[0x3bffe8f536092345a41b784ec1800c006003001800c00600bcca6087d672c536b6ad81d89ad]]) else (if y < -4 then [[0x3fff9b04a0c3eb968c6de13b06003001800c00600bcca4e75b4cc339629ad81d08ae],[0xf87dce987f416faeb466de2761801801805e6a4eeb731f787c00c81c882f],[0x1f0f8002c12506e917000000000000000000000000000000039cc61f8a0b0fae168c1b7813b0000000005f82f30a4e1d6c4c78bc31bee00000000000000000000000000000000027285606bb78f81c93a3],[0x1f0f8002c12506e917000000000000000000000000000000039cc61f8a0b0fae168c1b7813b0000000005f82f30a4e1d6c4c78bc31bee00000000000000000000000000000000027285606bb78f81c93a3],[0xf87dceb87f416faeb466de2761841841845e6a4eeb731f787c6ec81c882f],[0x3fff997aa0d3eb968c6de13b06103081840c20610bcca4e75b4e7b47a30cd81d08ae],[0x3bffe05ff74afc586e138000892197842a8b4a1b7827606101840610184061018406105e62b3916c68f230caf700010ced07376aeae2e81d8ea8],[0x1873f9836d2f7fdd2bf161b84e000224865e10a81f6827a0610184061018406101840610184082889c45b1a3c8c32bdc000433b41cddabab8f81ae81e0fa7]] else (if y < 4 then [[0x3fff006d2f7fdd2be0000000000000065e10a81f60224061818406101840610184061020a11008a845b1a3c8c3000000000000005dabab8f81ae81e8fa7],[0x7ff90a8af268a22418618418418418420a4408a8d11179a3cc81f07af],[0x1c18f5aaf268a22418618418420a4408a8d111795e0c81f86b0],[0x400af268a2220000000000000008a8d11178c82085b1],[0x228982200ba],[],[0x452289925013a],[0x1a41140000000000000000000456d14b82685b1]] else [[0x8015f1a41140000000000000000000456d14b8280631],[0x228982a00bb],[],[0x8542a14982c81b5],[0x8542a14982e41b5],[0x28542a14983001b5],[0x2149831c0b6]]))) ((y - (-28)).toNat % 8) []

private def profileX20 (y : ℤ) : List ProfileRun :=
  if y < -26 || 9 < y then [] else List.getD (if y < -10 then (if y < -18 then [[0x1b4882dc0bb],[0x800a84c386d0000000000000000000000302a6cb82bc6b0],[0xc386d0000000000000000000000302a6cb82a4630],[0x1b5b48928c13a],[],[],[],[0x2a0b0d1b20000000000000000301a6ab822c5b1]] else [[0xc0d352eeaa8261a1b61821801801ac602a6aed333ac82146b0],[0x3ffd468eeaa8261a1b61821801801801801ac602a6aed333ac820c7af],[0x9fe5d39468b9861a1b61821801801801801801801ac602a6b32fbfec82048ae],[0x18fc69823a714685cc0b303041800c006003001800c0060030000052f4cbb7fe4ced81fc9ad],[0xe7f9d30474e28d0b9c37009d83001800c006003001800c00600bcca629976ffc99ed9ed81f4a2c],[0xffff3a7146c7d82d18dbc2760c006003001800c00600bcca4e75b4ccb7fe4ced81ec92d],[0x1f07dd3d881416faeb466de2761801801801805e6a4eeb731f787c02c81e48ae],[0x1f07dce987f416faeb466de27600000000017e5e6a4eeb731f787beec81e48ae]]) else (if y < -2 then [[0x1f07dce787f416faeb466de27600000000017e5e6a4eeb731f787beec81e48ae],[0x1f07dce787f416faeb466de27600000000017e5e6a4eeb731f787beec81e48ae],[0x1f07dceb87f416faeb466de2761841841841845e6a4eeb731f787c72c81e48ae],[0xffff375941a7d72d18dbc2760c206103081840c20610bcca4e75b4e8b8e2540d81ec92d],[0x1cff38188ad4f31ee8000000247c6eb12dc2d286de09d818406101840610184061018406105e62b493a071c2540b84000000052a77f7ed16e81f4f27],[0x818fc605bd8e22b53cc7ba000000091f1bac4b70a0c09e818406101840610184061018406101840838ad04e81c70950000000000014a9dfdfb45fa4ee81fd026],[0x7ffe0188a8000000000000000006eb12dc2830456061818406101840610184061018408386742b713a071c0000000000000000000006d16e8204f27],[0x3ffd2dcd268be45618618418418418418420e674adcf453acc820c7af]] else (if y < 6 then [[0xc0d18ed268be45618618418418420e674adcf453acc82146b0],[0x2bcb452220000000000000000454d10b82285b1],[],[],[],[0x452289928813a],[0x45228992a013a],[]] else [[],[],[0x42a1498300135],[0x42a149831c135]]))) ((y - (-26)).toNat % 8) []

private def profileX21 (y : ℤ) : List ProfileRun :=
  if y < -26 || -1 < y then [] else List.getD (if y < -10 then (if y < -18 then [[0x1b5b4892dc13a],[0x1b5b4892c413a],[],[],[],[],[0x1868d90000000000000000000301a6ab824c5b0],[0x180911ecb684e3e61821801801aa3ce836c9f10756ec82306af]] else [[0x3ffd11ecb684e3e61821801801801801aa3ce836c9f106c822872f],[0x13fc169cdcc84e3e61821801801801801801801aa3ce836c9f563e32c82208ad],[0x31f847db2d38dcc27e00003001800c006003001800c00600354000649558bc66702d82189ac],[0xe3f8d41e7db2d38dcc37000003001800c006003001800c00600300000649558bc66702d8210a2c],[0x33fee7db2d38fb05a31b784ec1800c006003001800c00600bcca4e764558bc66702d82089ac],[0x3e07df6d881416faeb466de2761801801801801805e6a4eeb731f799e32c820092d],[0x3e07dce987f416faeb466de27600000000000017e5e6a4eeb731f787c00c820092d],[0x3e07dce787f416faeb466de27600000000000017e5e6a4eeb731f787beec820092d]]) else (if y < -2 then [[0x3e07dce787f416faeb466de27600000000000017e5e6a4eeb731f787beec820092d],[0x3e07dceb87f416faeb466de27600000000000017e5e6a4eeb731f787c6ec820092d],[0x3e07dde3883416faeb466de2761841841841841845e6a4eeb731f807ea4c820092d],[0x33fee7782a24fb25a31b784ec1840c206103081840c20610bcca4e79b5753d4a774d82089ac],[0xe3f8c0645f5c9800000000009ac1de05440c421b880000610184061018406101840610184061000034115d47a9277400000000000001884ef4ae8210fa6],[0x63f080645f5c9800000000000001de05440c400dc81860610184061018406101840610184082844034115d47a9277400000000000001884ef4ae8218fa6],[0x1fff9510c4068a22418618418418418418418420a4408a8d115d5ea4c82208ad],[0x7ff8f5aaf268a22418618418418418420a4408a8d111795e0c82287ae]] else [[0x1808f5aaf268a22418618418420a4408a8d111795e0c82306af],[0x1a29110000000000000000000454d10b82485b0]])) ((y - (-26)).toNat % 8) []

private def profileX22 (y : ℤ) : List ProfileRun :=
  if y < -21 || -1 < y then [] else List.getD (if y < -13 then [[0x61a6c80000000000000000000602a826c5b0],[0x805352eeaa8261a1b61821801801ac602a6aed333ac824c6af],[0x3ffceeaa8261a1b61821801801801801ac602a6aed333ac824472e],[0x1fe18d1000a8261a1b61821801801801801801801ac602a6a001796c823c8ad],[0x10fc286831a100039800003041800c006003001800c006003000000003b1af2e066d82349ac],[0xc3f0d0d0634200073400000003001800c006003001800c006000000007635e5c0ce936d822ca2b],[0xc7f8d0d06342008b4800009d83001800c006003001800c00600bcca4e7655e5c0ce936d8224a2b],[0xd81b31a94187d72d18dbc2760c006003001800c00600bcca4e75b4c7af36066d821c92c]] else (if y < -5 then [[0x3e07dab564b1e2d7a9124aa0420000000000003b281ac830eb5539bbe36c821892c],[0x3e07dab364b1e2d7a9124aa0420000000000003b281ac830eb5539bbe22c821892c],[0x3e07dab364b1e2d7a9124aa0420000000000003b281ac830eb5539bbe22c821892c],[0x3e07dab364b1e2d7a9124aa0420000000000003b281ac830eb5539bbe22c821892c],[0xf81f39cd87ea0b3eb968c6de13b06103081840c2179949ceb698f5e1b7de0dad821492c],[0xdffb31054167d72d18dbc2760c206103081840c20610bcca4e75b4c7b0160d8d821c92c],[0xc7f8d00a5d11f64b4600009d83081840c206103081840c20610bcca4e79d60241b29a8d8224a2b],[0xc3f0d00a5d11ce86e200000003081840c206103081840c2061000000079c60241b29a8d822ca2b]] else [[0x10fc28052e88e742d206183081840c206103081840c2061030820e33a3ce30120d8d82349ac],[0xfffd744e748be45618618418418418418418418420e674adcf45808c823c8ad],[0x381d18ed268be45618618418418418418420e674adcf453acc82447ae],[0x804f5aaf268a2220000000000000000008a8d11178c82506af],[0x1a291100000000000000000000008a8b82685b0]])) ((y - (-21)).toNat % 8) []

private def profileX23 (y : ℤ) : List ProfileRun :=
  if y < -22 || -1 < y then [] else List.getD (if y < -14 then [[0x1b28828c0b9],[0x800a82c346c8000000000000000000180d35ed2b82746ae],[0x380d11ecb684e3e61821801801801801aa3ce836c9f106c826072e],[0xff123400084e3e61821801801801801801801aa3ce836c9ec82587ae],[0x21f806c1246896400000003001800c006003001800c0060035400000043eb39629ad82509ab],[0x307c123d4d8248d12c800000000003001800c006003001800c0000000000087d672c536b6ad8248aaa],[0x30fe1a3d4d8248d169000000006003001800c006003001800c0060000000087d672c536b6ad8240aaa],[0x23fe66c12830fae5a31b784ec1800c006003001800c00600bcca4e75b4cc339629ad82389ab]] else (if y < -6 then [[0x3607dce987f416faeb466de2761801801801801805e6a4eeb731f787c00c823092c],[0x3e07dce787f416faeb466de27600000000000017e5e6a4eeb731f787beec823092c],[0x3e07dce787f416faeb466de27600000000000017e5e6a4eeb731f787beec823092c],[0x3e07dce787f416faeb466de27600000000000017e5e6a4eeb731f787beec823092c],[0x3e07dce787f416faeb466de27600000000000017e5e6a4eeb731f787beec823092c],[0x3607dceb87f416faeb466de2761841841841841845e6a4eeb731f787c6ec823092c],[0x23fe665ea834fae5a31b784ec1840c206103081840c20610bcca4e75b4e7b47a30cd82389ab],[0x30fe1a248cbc42a969400000006103081840c206103081840c206100000008b668f461abdcd8240aaa]] else [[0x307c12248cbc42a0fb400000000003081840c206103081840c200000000008b668f461abdcd8248aaa],[0x21f8065e21507d811206183081840c206103081840c2061041444045445b347a30cd82509ab],[0xfffd0a8af268a22418618418418418418418420a4408a8d11178c825882d],[0x7018f5aaf268a22418618418418418420a4408a8d111795e0c82607ad],[0x1000af268a2220000000000000000000008a8d11178c82706ae],[0x222982880b9]])) ((y - (-22)).toNat % 8) []

private def profileX24 (y : ℤ) : List ProfileRun :=
  if y < -22 || -2 < y then [] else List.getD (if y < -14 then [[0xa82c346c8000000000000000000000301a6ab82946ae],[0x300ceeaa8261a1b61821801801801801ac602a6aed333ac827c72d],[0x3fca82c346d8c1180300600c01803006b301a6ab82746ae],[0x1f81d39468b98000000182180180180180180180180180000000000001bfec826c9ab],[0x103c0a608e9c51a173000000000003001800c006003001800c000000000000004cbb7fe4ced8264aaa],[0xc1f834c11d38a342e7000000000006003001800c006003001800c000000000009976ffc99ed9ed825cb29],[0x87f84e9c51b1f6000000009d83001800c006003001800c00600bcc00075b4ccb7fe4ced8254a2a],[0x64065d3d881416faeb466de2761801801801801801805e6a4eeb731f787c02c824c9ab]] else (if y < -6 then [[0x7c07dce987f416faeb466de27600000000000000017e5e6a4eeb731f787beec824c9ab],[0x7c07dce787f416faeb466de27600000000000000017e5e6a4eeb731f787beec824c9ab],[0x7c07dce787f416faeb466de27600000000000000017e5e6a4eeb731f787beec824c9ab],[0x7c07dce787f416faeb466de27600000000000000017e5e6a4eeb731f787beec824c9ab],[0x7c07dce787f416faeb466de27600000000000000017e5e6a4eeb731f787beec824c9ab],[0x64065ceb87f416faeb466de2761841841841841841845e6a4eeb731f787c72c824c9ab],[0x87f84dd65069f5c00000009d83081840c206103081840c20610bcc00075b4e8b8e2540d8254a2a],[0xc1f8348f9bac96e2d2800000000006103081840c206103081840c200000000009d071c4a82e10d825cb29]] else [[0x103c0a47cdd64b7141800000000003081840c206103081840c200000000000004e838e2540d8264aaa],[0x1f81bad2dca0c45618618418418418418418418418418420e674adc001c70c826c9ab],[0xfffcd268be45618618418418418418418418420e674adcf453acc827482c],[0x300d18ed268be45618618418418418418420e674adcf453acc827c7ad],[0xaf2d14888000000000000000000000454d10b82906ae]])) ((y - (-22)).toNat % 8) []

private def profileX25 (y : ℤ) : List ProfileRun :=
  if y < -23 || -2 < y then [] else List.getD (if y < -15 then [[0x61a364000000000000000000000000301a6ab82b46ad],[0x300511ecb684e3e61821801801801801aa3ce836c9f106c829872d],[0x7f884e7cc608c0180300600c0180354f3c1bc9eb82906ad],[0x1f969c0000000000001801801801801801801801801aac828872f],[0x207801f6cb4e373000000000000003001800c006003001800c00000000000000558bc66702d8280aa9],[0xc0f815079f6cb4e373000000000000003001800c006003001800c00000000000000558bc66702d8278b29],[0x20fe09f6cb4e3ec000000000006003001800c006003001800c00600000000000558bc66702d8270aa9],[0x80045f6d881416fae0006de2761801801801801801801805e6a4e00131f799e32c8268a2a]] else (if y < -7 then [[0xc806dce987f416faeb466de27600000000000000000017e5e6a4eeb731f787c00c8268a2a],[0xf807dce787f416faeb466de27600000000000000000017e5e6a4eeb731f787beec8268a2a],[0xf807dce787f416faeb466de27600000000000000000017e5e6a4eeb731f787beec8268a2a],[0xf807dce787f416faeb466de27600000000000000000017e5e6a4eeb731f787beec8268a2a],[0xf807dce787f416faeb466de27600000000000000000017e5e6a4eeb731f787beec8268a2a],[0xc806dceb87f416faeb466de27600000000000000000017e5e6a4eeb731f787c6ec8268a2a],[0x80045de3883416fae0006de2761841841841841841841845e6a4e00131f807ea4c8268a2a],[0x20fe09de0a893ec800000000006103081840c206103081840c206100000000005753d4a774d8270aa9]] else [[0xc0f814d61de0a88310800000000000003081840c206103081840c200000000000005753d4a774d8278b29],[0x207801de0a88310000000000000003081840c206103081840c200000000000005753d4a774d8280aa9],[0xfc151000068a22418618418418418418418418418420a4408a8d10c82888ac],[0xfffcf5aaf268a22418618418418418418418420a4408a8d11178c829082c],[0x6008f5aaf268a22418618418418418420a4408a8d111795e0c82987ac],[0x68a444000000000000000000000000454d10b82b06ad]])) ((y - (-23)).toNat % 8) []

private def profileX26 (y : ℤ) : List ProfileRun :=
  if y < -24 || -2 < y then [] else List.getD (if y < -16 then [[0x61a6c8000000000000000000000000602a82d46ad],[0x2004eeaa8261a1b61821801801801801ac602a6aed333ac82b472c],[0x3fca82c346d8c1180300600c01803006b301a6ab82ac6ad],[0xfd838181818181818180882a44af],[0x3c021a0c68400000000000000003001800c006003001800c000000000000000000002066d829caa9],[0x80f0143418d0800000000000000000003001800c0060030018000000000000000005e5c0ce936d8294b28],[0x81f8143418d0802000000000000006003001800c006003001800c000000000000005e5c0ce936d828cb28],[0xc6a506000000000009d83001800c006003001800c00600bcc0000004c7af36066d8284a29]] else (if y < -8 then [[0x88045ab564b1e20009124aa0420000000000000000003b281ac830eb5539bbe36c8280a29],[0xd806dab364b1e2d7a9124aa0420000000000000000003b281ac830eb5539bbe22c8280a29],[0xf807dab364b1e2d7a9124aa0420000000000000000003b281ac830eb5539bbe22c8280a29],[0xf807dab364b1e2d7a9124aa0420000000000000000003b281ac830eb5539bbe22c8280a29],[0xf807dab364b1e2d7a9124aa0420000000000000000003b281ac830eb5539bbe22c8280a29],[0xd806dab364b1e2d7a9124aa0420000000000000000003b281ac830eb5539bbe22c8280a29],[0x88044e7361fa82c0005a31b784ec1840c206103081840c2179949ceb698f5e1b7de0dad827ca29],[0x7f80c41505800000000009d83081840c206103081840c20610bcc0000004c7b0160d8d8284a29]] else [[0x81f8140297447d9000000000000006103081840c206103081840c2000000000000060241b29a8d828cb28],[0x80f01402974473a000000000000000003081840c20610308184000000000000000060241b29a8d8294b28],[0x3c02014ba239d000000000000003081840c206103081840c2000000000000000000020d8d829caa9],[0xfc22fa2b186308610c2184308610c218430883b3aadcb82a47ac],[0xe01cd268be45618618418418418418418418420e674adcf453acc82ac82b],[0x2004f5aaf268a2220000000000000000000000008a8d11178c82b87ac],[0x68a4440000000000000000000000000008a8b82d06ad]])) ((y - (-24)).toNat % 8) []

private def profileX27 (y : ℤ) : List ProfileRun :=
  if y < -25 || -2 < y then [] else List.getD (if y < -17 then [[0x1b2882f40b8],[0x80054161a364000000000000000000000000301a6ab82dc72c],[0x84e7cc608c0180300600c0180354f3c1bc9eb82c86ac],[0x1f98181818181818181aa882c04ae],[0x1e5cc00000000000000000601da5e903a94642eb8b8aa072f],[0x201c008f53609234000000000000000000003001800c006003000000000000000000000672c536b6ad82b0ba7],[0x203e028f53609234000000000000000006003001800c006003001800000000000000000672c536b6ad82a8ba7],[0xfe01b04a0c000000000000006003001800c006003001800c00600000000000000339629ad82a0aa8]] else (if y < -9 then [[0x41ce987f4160000006de2761801801801801801801805e6a4e000001787c00c8298a29],[0x88065ce787f416faeb466de27600000000000000000017e5e6a4eeb731f787beec8298a29],[0xd807dce787f416faeb466de27600000000000000000017e5e6a4eeb731f787beec8298a29],[0xf807dce787f416faeb466de27600000000000000000017e5e6a4eeb731f787beec8298a29],[0xf807dce787f416faeb466de27600000000000000000017e5e6a4eeb731f787beec8298a29],[0xd807dce787f416faeb466de27600000000000000000017e5e6a4eeb731f787beec8298a29],[0x88065ce787f416faeb466de27600000000000000000017e5e6a4eeb731f787beec8298a29],[0x41ceb87f4160000006de2761841841841841841841845e6a4e000001787c6ec8298a29]] else [[0xfe0197aa0d000000000000006103081840c206103081840c20610000000000000347a30cd82a0aa8],[0x203e0289232f10aa000000000000000006103081840c20610308184000000000000000068f461abdcd82a8ba7],[0x201c0089232f10a8000000000000000000003081840c20610308000000000000000000068f461abdcd82b0ba7],[0x1e50600000000000000000611dc5ed04295644ebcb8aa072f],[0x1f81a2912186308610c2184308610c218441510454d10b82c07ab],[0xe00cf5aaf268a22418618418418418418418420a4408a8d11178c82c882b],[0x4000af268a2220000000000000000000000000008a8d11178c82d87ab],[0x222982f00b8]])) ((y - (-25)).toNat % 8) []

private def profileX28 (y : ℤ) : List ProfileRun :=
  if y < -25 || -3 < y then [] else List.getD (if y < -17 then [[0x1b3b2892fc137],[0x54161a000608c0180300600c0180b82e452f],[0xfd8181818181818180882dc42e],[0x3d81818181818180882d43af],[0xc009823a71468000000000000000000003001800c00600300000000000000000000000000024ced82ccba7],[0x80780530474e28d0000000000000000000006003001800c0060030000000000000000000006ffc99ed9ed82c4c26],[0x1f803a7146c000000000000000006003001800c006003001800c0000000000000000037fe4ced82bcb27],[0x18800000000000000001801801801801801801801805e6c82b47ad]] else (if y < -9 then [[0x100041ce987f4160000006de27600000000000000000000017e5e6a4e00131f787beec82b4aa8],[0x190065ce787f416faeb466de27600000000000000000000017e5e6a4eeb731f787beec82b4aa8],[0x1f007dce787f416faeb466de27600000000000000000000017e5e6a4eeb731f787beec82b4aa8],[0x1f007dce787f416faeb466de27600000000000000000000017e5e6a4eeb731f787beec82b4aa8],[0x1f007dce787f416faeb466de27600000000000000000000017e5e6a4eeb731f787beec82b4aa8],[0x190065ce787f416faeb466de27600000000000000000000017e5e6a4eeb731f787beec82b4aa8],[0x100041ce787f4160000006de27600000000000000000000017e5e6a4e00131f787beec82b4aa8],[0x187e0000000000000001841841841841841841841845e6c82b47ad]] else [[0x1f80375941a000000000000000006103081840c206103081840c2000000000000000038e2540d82bcb27],[0x80780523e6eb25b8000000000000000000006103081840c20610308000000000000000000071c4a82e10d82c4c26],[0xc0091f37592dc000000000000000000003081840c2061030800000000000000000000000002540d82ccba7],[0x3d85858585858584882d43af],[0xfc22fa2b186308610c2184308610c218430883b3aadcb82dc7ab],[0xc00cd268be456186184184184184184184184000674adcf453acc82e482a],[0x2bcb45222000000000000000000000000000454d10b82f87ab]])) ((y - (-25)).toNat % 8) []

private def profileX29 (y : ℤ) : List ProfileRun :=
  if y < -25 || -3 < y then [] else List.getD (if y < -17 then [[0x1818181818181aa883003ae],[0xfd8181818181818180882f842e],[0x7981818181818180882f03ae],[0x65cc00000000000000000000001807697a40ea50b8ad872f],[0x80380141e7db2d38000000000000000000000003001800c0060030000000000000000000000003c66702d82e0c26],[0x3e007db2d38000000000000000000006003001800c0060030018000000000000000000003c66702d82d8ba6],[0x181818181818180882d03ae],[0x187f41600000000000000000000000000000000000017e5e6000000001786c82d0a28]] else (if y < -9 then [[0x200045ce787f416fae0006de27600000000000000000000000017e5e6a4e00131f787beec82d0b27],[0x32006dce787f416faeb466de27600000000000000000000000017e5e6a4eeb731f787beec82d0b27],[0x3e007dce787f416faeb466de27600000000000000000000000017e5e6a4eeb731f787beec82d0b27],[0x3e007dce787f416faeb466de27600000000000000000000000017e5e6a4eeb731f787beec82d0b27],[0x32006dce787f416faeb466de27600000000000000000000000017e5e6a4eeb731f787beec82d0b27],[0x200045ce787f416fae0006de27600000000000000000000000017e5e6a4e00131f787beec82d0b27],[0x187f41600000000000000000000000000000000000017e5e6000000001786c82d0a28],[0x185858585858584882d03ae]] else [[0x3e007782a24000000000000000000006103081840c2061030818400000000000000000003d4a774d82d8ba6],[0x8038013587782a20000000000000000000000003081840c2061030800000000000000000000003d4a774d82e0c26],[0x650600000000000000000000001847717b410a54b8ad872f],[0x7985858585858584882f03ae],[0x1f81a2912186308610c2184308610c218400110454d10b82f87aa],[0xc004f5aaf268a2240001841841841841841840000008a8d11178c830082a],[0x1a2911000000000000000000000000000000454d10b83187aa]])) ((y - (-25)).toNat % 8) []

private def profileX30 (y : ℤ) : List ProfileRun :=
  if y < -26 || -3 < y then [] else List.getD (if y < -18 then [[0x18181818181808831c32e],[0xfd81818181818181808831442d],[0x3d818181818181808830c3ae],[0xd8181818180883042af],[0x35cc4fc0000000000000000000000300ed2f481cb8af072f],[0x7b7339800000000000000000000c03b4bd207528c84b8ae07ae],[0x1818181818180882ec32e],[]] else (if y < -10 then [[0x187f41600000000027600000000000000000000000000017e5e600000131f786c82ecaa7],[0x220045ab364b1e20009124aa0420000000000000000000000003b281ac830eb5539bbe22c82e8b26],[0x36006dab364b1e2d7a9124aa0420000000000000000000000003b281ac830eb5539bbe22c82e8b26],[0x3e007dab364b1e2d7a9124aa0420000000000000000000000003b281ac830eb5539bbe22c82e8b26],[0x36006dab364b1e2d7a9124aa0420000000000000000000000003b281ac830eb5539bbe22c82e8b26],[0x220045ab364b1e20009124aa0420000000000000000000000003b281ac830eb5539bbe22c82e8b26],[0x187f41600000000027600000000000000000000000000017e5e600000131f786c82ecaa7],[0x1858585858584882e432e]] else [[0xfd8585858585858584882ec42d],[0x7b102d200000000000000000000c23b8bda0852ac88b8ae07ae],[0x35063700000000000000000000000308ee2f6820b8af072f],[0xd8585858584883042af],[0x3d858585858585848830c3ae],[0x22fa2b186000610c2184308610c21840000033aadcb83147aa],[0x8004af268a2220000000000000000000000000000008a8d11178c8320829],[0x1a29110000000000000000000000000000000008a8b83387aa]])) ((y - (-26)).toNat % 8) []

private def profileX31 (y : ℤ) : List ProfileRun :=
  if y < -26 || -3 < y then [] else List.getD (if y < -18 then [[0x181818181818180883303ad],[0x7981818181818180883283ad],[0x198181818180883202ae],[0x5818180883181af],[0x1d8181818180883102ae],[0x7d81818181818180883083ad],[0x18181818180883002ae],[0x17e883080ab]] else (if y < -10 then [[0x41ce787f4160000006de27600000000000000000000000017e5e6a4e000001787beec8300b26],[0x220065ce787f416faeb466de27600000000000000000000000017e5e6a4eeb731f787beec8300b26],[0x36007dce787f416faeb466de27600000000000000000000000017e5e6a4eeb731f787beec8300b26],[0x36007dce787f416faeb466de27600000000000000000000000017e5e6a4eeb731f787beec8300b26],[0x220065ce787f416faeb466de27600000000000000000000000017e5e6a4eeb731f787beec8300b26],[0x41ce787f4160000006de27600000000000000000000000017e5e6a4e000001787beec8300b26],[0x17e883080ab],[0x185858585858584883003ad]] else [[0x7d85858585858584883083ad],[0x1d8585858584883102ae],[0x5858584883181af],[0x198585858584883202ae],[0x3d8585858585848832832e],[0x1a2912000000000c2184308610c200000000454d10b83307a9],[0x80015e5a2911000000000000000000000000000000454d10b8340829],[0x222983580b7]])) ((y - (-26)).toNat % 8) []

private def profileX32 (y : ℤ) : List ProfileRun :=
  if y < -27 || -4 < y then [] else List.getD (if y < -19 then [[0x181818181808834c2ae],[0x3d8181818181808834432d],[0xd81818181808833c2ae],[0x1818180883341af],[0xd818181808832c22e],[0x3d8181818181808832432d],[0x18181818181808831c32d],[]] else (if y < -11 then [[0x187e00000000000000000000000000000000000000000017e5e6c831c8aa],[0x400041ce787f4160000006de27600000000000000000000000000017e5e6a4e00131f787beec831cba5],[0x640065ce787f416faeb466de27600000000000000000000000000017e5e6a4eeb731f787beec831cba5],[0x7c007dce787f416faeb466de27600000000000000000000000000017e5e6a4eeb731f787beec831cba5],[0x640065ce787f416faeb466de27600000000000000000000000000017e5e6a4eeb731f787beec831cba5],[0x400041ce787f4160000006de27600000000000000000000000000017e5e6a4e00131f787beec831cba5],[0x187e00000000000000000000000000000000000000000017e5e6c831c8aa],[]] else [[0x18585858585848831c32d],[0x3d8585858585848832432d],[0xd858585848832c22e],[0x1858584883341af],[0xd85858585848833c2ae],[0x3d8585858585848834432d],[0x45f45600000000184308610c2184b834c52e],[0x4462299360136]])) ((y - (-27)).toNat % 8) []

private def profileX33 (y : ℤ) : List ProfileRun :=
  if y < -28 || -5 < y then [] else List.getD (if y < -20 then [[0x18181818180883682ad],[0x3d8181818181808836032d],[0x198181818180883582ad],[0x1818180883501ae],[0x5818180883481ae],[0x1d8181818180883402ad],[0x18181818180883382ad],[]] else (if y < -12 then [[],[0x187f41600000000000000000000000000000000000000000017e5e6000000001786c8338b25],[0x800045ce787f416fae0006de27600000000000000000000000000000017e5e6a4e00131f787beec8338c24],[0xc8006dce787f416faeb466de27600000000000000000000000000000017e5e6a4eeb731f787beec8338c24],[0xc8006dce787f416faeb466de27600000000000000000000000000000017e5e6a4eeb731f787beec8338c24],[0x800045ce787f416fae0006de27600000000000000000000000000000017e5e6a4e00131f787beec8338c24],[0x187f41600000000000000000000000000000000000000000017e5e6000000001786c8338b25],[]] else [[],[0x18585858584883382ad],[0x1d8585858584883402ad],[0x5858584883481ae],[0x1858584883501ae],[0x198585858584883582ad],[0x3d8585858585848836032d],[0x1858585848836822e]])) ((y - (-28)).toNat % 8) []

private def profileX34 (y : ℤ) : List ProfileRun :=
  if y < -29 || -6 < y then [] else List.getD (if y < -21 then [[0x1818181808838422d],[0x3d8181818181808837c32c],[0xd8181818180883742ad],[0x18181808836c1ae],[0x181808836412e],[0xd818181808835c22d],[0x1818181808835422d],[]] else (if y < -13 then [[],[],[0x187f41600000000027600000000000000000000000000000000017e5e600000131f786c8354ba4],[0x880045ab364b1e20009124aa0420000000000000000000000000000003b281ac830eb5539bbe22c8350c23],[0xd8006dab364b1e2d7a9124aa0420000000000000000000000000000003b281ac830eb5539bbe22c8350c23],[0x880045ab364b1e20009124aa0420000000000000000000000000000003b281ac830eb5539bbe22c8350c23],[0x187f41600000000027600000000000000000000000000000000017e5e600000131f786c8354ba4],[]] else [[],[0x1858585848834c22d],[0x3d8585858585848835432c],[0xd858585848835c22d],[0x185848836412e],[0x18585848836c1ae],[0xd8585858584883742ad],[0x185858585848837c2ad]])) ((y - (-29)).toNat % 8) []

private def profileX35 (y : ℤ) : List ProfileRun :=
  if y < -29 || -6 < y then [] else List.getD (if y < -21 then [[0x18181818180883982ac],[0x198181818180883902ac],[0x1818180883881ad],[0x180883800ae],[0x5818180883781ad],[0x1d8181818180883702ac],[0x1818180883681ad],[]] else (if y < -13 then [[],[0x17e883700a8],[0x41ce787f4160000006de27600000000000000000000000000000017e5e6a4e000001787beec8368c23],[0x880065ce787f416faeb466de27600000000000000000000000000000017e5e6a4eeb731f787beec8368c23],[0x880065ce787f416faeb466de27600000000000000000000000000000017e5e6a4eeb731f787beec8368c23],[0x41ce787f4160000006de27600000000000000000000000000000017e5e6a4e000001787beec8368c23],[0x17e883700a8],[]] else [[],[0x18585858584883682ac],[0x1d8585858584883702ac],[0x5858584883781ad],[0x184883800ae],[0x1858584883881ad],[0xd858585848839022d],[0x1858584883981ad]])) ((y - (-29)).toNat % 8) []

private def profileX36 (y : ℤ) : List ProfileRun :=
  if y < -30 || -6 < y then [] else List.getD (if y < -14 then (if y < -22 then [[0x1818180883b41ad],[0xd81818180883ac22c],[0x1818180883a41ad],[],[0x181808839412d],[0xd818181808838c22c],[0x1818181808838422c],[]] else [[],[],[0x187e00000000000000000000000000000000000000000000000017e5e6c83849a7],[0x1000041ce787f4160000006de27600000000000000000000000000000000017e5e6a4e00131f787beec8384ca2],[0x1900065ce787f416faeb466de27600000000000000000000000000000000017e5e6a4eeb731f787beec8384ca2],[0x1000041ce787f4160000006de27600000000000000000000000000000000017e5e6a4e00131f787beec8384ca2],[0x187e00000000000000000000000000000000000000000000000017e5e6c83849a7],[]]) else (if y < -6 then [[],[],[0x1858585848838422c],[0xd858585848838c22c],[0x185848839412d],[],[0x1858584883a41ad],[0xd85858584883ac22c]] else [[0x1858584883b41ad]])) ((y - (-30)).toNat % 8) []

private def profileX37 (y : ℤ) : List ProfileRun :=
  if y < -31 || -6 < y then [] else List.getD (if y < -15 then (if y < -23 then [[0x1818180883d01ac],[0xd81818180883c822c],[0x1818180883c01ac],[],[0x180883b00ad],[0x5818180883a81ac],[0x1818180883a01ac],[]] else [[],[],[],[0x187f41600000000000000000000000000000000000000000000000017e5e6000000001786c83a0c22],[0x2000045ce787f416fae0006de27600000000000000000000000000000000000017e5e6a4e00131f787beec83a0d21],[0x2000045ce787f416fae0006de27600000000000000000000000000000000000017e5e6a4e00131f787beec83a0d21],[0x187f41600000000000000000000000000000000000000000000000017e5e6000000001786c83a0c22],[]]) else (if y < -7 then [[],[],[],[0x1858584883a01ac],[0x5858584883a81ac],[0x184883b00ad],[],[0x1858584883c01ac]] else [[0xd85858584883c822c],[0x18584883d012d]])) ((y - (-31)).toNat % 8) []

private def profileX38 (y : ℤ) : List ProfileRun :=
  if y < -32 || -7 < y then [] else List.getD (if y < -16 then (if y < -24 then [[0x18180883ec12c],[0xd81818180883e422b],[0x1818180883dc1ac],[],[],[0x18180883c412c],[0x18180883bc12c],[]] else [[],[],[],[],[0x187f41600000000027600000000000000000000000000000000000000017e5e600000131f786c83bcca1],[0x2200045ab364b1e20009124aa0420000000000000000000000000000000000003b281ac820015539bbe22c83b8d20],[0x187f41600000000027600000000000000000000000000000000000000017e5e600000131f786c83bcca1],[]]) else (if y < -8 then [[],[],[],[0x18584883b412c],[0xd85858584883bc22b],[0x18584883c412c],[],[]] else [[0x1858584883dc1ac],[0x1858584883e41ac]])) ((y - (-32)).toNat % 8) []

private def profileX39 (y : ℤ) : List ProfileRun :=
  if y < -32 || -11 < y then [] else List.getD (if y < -24 then [[0x1818180884001ab],[0x1818180883f81ab],[],[],[0x180883e00ac],[0x5818180883d81ab],[0x180883d00ac],[]] else (if y < -16 then [[],[],[],[0x17e883d80a5],[0x41ce787f4160000006de27600000000000000000000000000000000000017e5e6a4e000001787beec83d0d20],[0x41ce787f4160000006de27600000000000000000000000000000000000017e5e6a4e000001787beec83d0d20],[0x17e883d80a5],[]] else [[],[],[],[0x1858584883d01ab],[0x5858584883d81ab],[0x184883e00ac]])) ((y - (-32)).toNat % 8) []

private def profileX40 (y : ℤ) : List ProfileRun :=
  if y < -28 || -12 < y then [] else List.getD (if y < -20 then [[0x18180883f412b],[0x18180883ec12b],[],[],[],[],[],[0x187e00000000000000000000000000000000000000000000000000000017e5e6c83ecaa4]] else (if y < -12 then [[0x400005ce787f41600000000000000000000000000000000000000000000000000017e5e6a4ec83ecba3],[0x187e00000000000000000000000000000000000000000000000000000017e5e6c83ecaa4],[],[],[],[],[],[0x18584883ec12b]] else [[0x18584883f412b]])) ((y - (-28)).toNat % 8) []

private def profileX41 (y : ℤ) : List ProfileRun :=
  if y < -21 || -20 < y then [] else List.getD [[0x187f41600000000000000000000000000000000000000000000000000000017e5e6c8408b23],[0x187f41600000000000000000000000000000000000000000000000000000017e5e6c8408b23]] ((y - (-21)).toNat % 8) []

private def rawProfileRuns (x y : ℤ) : List ProfileRun :=
  (if x < 0 then (if x < -21 then (if x < -32 then (if x < -37 then (if x < -40 then (if x < -41 then [] else profileXm41 y) else (if x < -39 then profileXm40 y else (if x < -38 then profileXm39 y else profileXm38 y))) else (if x < -35 then (if x < -36 then profileXm37 y else profileXm36 y) else (if x < -34 then profileXm35 y else (if x < -33 then profileXm34 y else profileXm33 y)))) else (if x < -27 then (if x < -30 then (if x < -31 then profileXm32 y else profileXm31 y) else (if x < -29 then profileXm30 y else (if x < -28 then profileXm29 y else profileXm28 y))) else (if x < -24 then (if x < -26 then profileXm27 y else (if x < -25 then profileXm26 y else profileXm25 y)) else (if x < -23 then profileXm24 y else (if x < -22 then profileXm23 y else profileXm22 y))))) else (if x < -11 then (if x < -16 then (if x < -19 then (if x < -20 then profileXm21 y else profileXm20 y) else (if x < -18 then profileXm19 y else (if x < -17 then profileXm18 y else profileXm17 y))) else (if x < -14 then (if x < -15 then profileXm16 y else profileXm15 y) else (if x < -13 then profileXm14 y else (if x < -12 then profileXm13 y else profileXm12 y)))) else (if x < -6 then (if x < -9 then (if x < -10 then profileXm11 y else profileXm10 y) else (if x < -8 then profileXm9 y else (if x < -7 then profileXm8 y else profileXm7 y))) else (if x < -3 then (if x < -5 then profileXm6 y else (if x < -4 then profileXm5 y else profileXm4 y)) else (if x < -2 then profileXm3 y else (if x < -1 then profileXm2 y else profileXm1 y)))))) else (if x < 21 then (if x < 10 then (if x < 5 then (if x < 2 then (if x < 1 then profileX0 y else profileX1 y) else (if x < 3 then profileX2 y else (if x < 4 then profileX3 y else profileX4 y))) else (if x < 7 then (if x < 6 then profileX5 y else profileX6 y) else (if x < 8 then profileX7 y else (if x < 9 then profileX8 y else profileX9 y)))) else (if x < 15 then (if x < 12 then (if x < 11 then profileX10 y else profileX11 y) else (if x < 13 then profileX12 y else (if x < 14 then profileX13 y else profileX14 y))) else (if x < 18 then (if x < 16 then profileX15 y else (if x < 17 then profileX16 y else profileX17 y)) else (if x < 19 then profileX18 y else (if x < 20 then profileX19 y else profileX20 y))))) else (if x < 32 then (if x < 26 then (if x < 23 then (if x < 22 then profileX21 y else profileX22 y) else (if x < 24 then profileX23 y else (if x < 25 then profileX24 y else profileX25 y))) else (if x < 29 then (if x < 27 then profileX26 y else (if x < 28 then profileX27 y else profileX28 y)) else (if x < 30 then profileX29 y else (if x < 31 then profileX30 y else profileX31 y)))) else (if x < 37 then (if x < 34 then (if x < 33 then profileX32 y else profileX33 y) else (if x < 35 then profileX34 y else (if x < 36 then profileX35 y else profileX36 y))) else (if x < 40 then (if x < 38 then profileX37 y else (if x < 39 then profileX38 y else profileX39 y)) else (if x < 41 then profileX40 y else (if x < 42 then profileX41 y else [])))))))

private def runDigit (r : ProfileRun) (i : ℕ) : ℕ :=
  Nat.shiftRight r (33 + r.bits * i) % 2 ^ r.bits

private def runWord (r : ProfileRun) (i : ℕ) : ℕ :=
  let t := runDigit r i
  if t = 0 then 0 else t + 282 * (r.base + r.slope * (i : ℤ)).toNat

private def ProfileRun.lookup (r : ProfileRun) (z : ℤ) : ℕ :=
  if r.start ≤ z ∧ z < r.start + (r.size : ℤ) then
    runWord r (z - r.start).toNat
  else 0

private def lookupRuns (rs : List ProfileRun) (z : ℤ) : ℕ :=
  match rs with
  | [] => 0
  | r :: rs =>
    let t := r.lookup z
    if t = 0 then lookupRuns rs z else t

private def profileRuns (x y : ℤ) : List ProfileRun :=
  if -41 ≤ x ∧ x ≤ 41 ∧ -33 ≤ y ∧ y ≤ 33 then rawProfileRuns x y else []

private def anchorWord (p : V3 ℤ) : ℕ :=
  lookupRuns (profileRuns (p 0) (p 1)) (p 2)

private def patternCode (i : ℕ) : ℕ :=
  (if i < 144 then (if i < 72 then (if i < 32 then (if i < 16 then (if i < 8 then 0xe3ebe7ffffff111000246460106624400124646135515531355242424333ebe3ebffffff111010246460006624401024646135515531355242424333e7f3e3ffffff111001246461006624400024646135515531355242424333e3e3e3ffffff111000246460006624400024646135515531355242424333ff5cff5fffff555666420316661043266642020531252135311424242333ff5cff5fffff555666420206660042266642020531151135311424242333ffffffffffef443333555553335555522244444244424441333131302221ffffffffffef443333555553335555522244444244424441333131302221 else 0xfffedf9fffff833777764646643021046621300665552115121554242433ff5edf9fffff833777753536643021046621300664452115121554242433fffe5d9fffff822766764645533011035511300665542114121554242433fff6599fffff822766764645433011035411300665542114121554242433ff5cff5fffff655777531316661043266643120642252135321534242433ff5cdf5fffff635777531316641021066643120642252115321534242433ff5cff1fffff6537775313166610432466211006422521351215342424339ff6db9fffff600533764642113011012111300465522112121453232433) else (if i < 24 then 0xff5cfe5fffff563666420317771153346620011531262245112425342343567ff67fffff060112100133354476611210013211245562112324532343fff3cbffffff511422677771006524301024646366615431355352424433fff3ebbfffff511422677771006624401024635366615531354352424433fff3cbbfffff511422677771006524301024635366615431354352424433ff5effdfffff855777753536663043266643320664452135321554242433ff5edfdfffff835777753536643021066643320664452115321554242433ff5eff9fffff853777753536663043246621300664452135121554242433 else 0xfe7cff7fffff385466200137773375566642033511264465312425542343fe7ffe7fffff383466200137774476646620013511265565112425542343ff7cfe7fffff583666420337773375546620013531264465112425542343fe7cfe7fffff383466200137773375546620013511264465112425542343fc7ffc7fffff282355100136674476635510013411265564112425542343f47ff47fffff282345100136674476634510013411265564112425542343ff5cff5fffff565666420317771153366642031531262245312425342343fe5cff5fffff365466200117771153366642031511262245312425342343)) else (if i < 48 then (if i < 40 then 0xdffff3bfffff660534764774356376512211302465645462121454532443dffff2bfffff6605347536643563765122102024645454621114545324435efff67fffff1602232112443554776112100133223465621124345324439fffdb9fffff610534764753224122112111300465633222121454332443e6ffe7ffffff151001235462247767700124646134536661355243524343e7ffe6ffffff151001246462247767700123546135536661345243524343e6ffe6ffffff151001235462247767700123546134536661345243524343ff7cff7fffff585666420337773375566642033531264465312425542343 else 0xffff599fffff831756764755444122124301300665653223121555342443ffdffc9fffff862767753647674154335510200664563244111555342443ffdcfe5fffff663777531427772154346620011642363245112535342443ffdcfc5fffff662767531427672154335510011642363244112535342443ff5dff1fffff663777531427772154346621100642363245121535342443ff5dfd1fffff662767531427672154335511100642363244121535342443ffddfc1fffff662767531427672154335510000642363244111535342443dffff2ffffff660534753664357477612210213464546562112454532443) else (if i < 56 then 0xfffdfc3fffff682767531447674376535510002642365464111535542443ffffff9fffff863777764757774154346621300665663245121555342443ff5fff9fffff863777753647774154346621300664563245121555342443fffffd9fffff862767764757674154335511300665663244121555342443ff5ffd9fffff862767753647674154335511300664563244121555342443fff7599fffff832766764755444122135411300665653224121555342443fffffd9fffff861756764756574154324401300665663243121555342443ffff799fffff851756764755464144324301300665653243121555342443 else (if i < 64 then 0xfffffe7fffff683777531447775477646620013642366565112535542443fffcfe7fffff683777531447774376546620013642365465112535542443fffffc7fffff682767531447675477635510013642366564112535542443f4fff47fffff382445211246675477634510013522366564112535542443fffcfc7fffff682767531447674376535510013642365464112535542443fffffc7fffff681756531446575477624400013642366563112535542443fdfff47fffff581645431446575477623400013542366563112535542443fcfff47fffff381445211246575477623400013522366563112535542443 else 0xeffbe3ffffff221112357572117735500024646246626641355353524443fffffcffffff882767753667677477635510213664566564112555542443fffffcffffff881756753666577477624400213664566563112555542443fdfff4ffffff781645653666577477623400213564566563112555542443fffffdbfffff882767764777676376535511302665665464121555542443fffffdbfffff881756764776576376524401302665665463121555542443ffff79bfffff871756764775466366524301302665655463121555542443fffffcbfffff882767753667676376535510202664565464111555542443)))) else (if i < 104 then (if i < 88 then (if i < 80 then 0xff5cff5fffff556666431206660142377753131532151236422424253334ff1cff5fffff356466211006660142377753131512151236422424253334ff5cbf5fffff536666431206640120177753131532151216422424253334efffe7ffffff251112357573247767700124646246636661355353524443ffffe3ffffff441312577772137757700024646266626661355353524443efffe3ffffff241112357572137757700024646246626661355353524443fffbebffffff521423677772117735501024646366626641355353524443fffbe3ffffff421312577772117735500024646266626641355353524443 else 0xff9dff5fffff358466213006660342377775353512151236644424255334ffddbf5fffff538666433206640320177775353532151216644424255334ff9dbf5fffff3384662130066403201777753535121512166444242553343b8dbfffffff006121113001210310153376464212121214655323245334ebebffffffff115010246460106624442267777135515533666242435334ebabffffffff115010246350106624442267777135415533666242435334ebebbfffffff115010246460105623442267777135514533666242435334ebabbfffffff115010246350105623442267777135414533666242435334) else (if i < 96 then 0xff5cdf7fffff636777542316641021077754231643252116432534253434ff5c5f7fffff626776542315531011077654231643242116432534253434ff7c1f7fffff6267765423155300100776542316432411164325342534349ff6dfbfffff601543775642113011023222411466522113232453243434ff9dbfffffff338466213006640320177776464512151216655424255334fd9d3fffffff228355113005530310176676464412141216655424255334f98d3fffffff228354113004530310176676464412141216655424255334ffddff5fffff558666433206660342377775353532151236644424255334 else 0xfffe5fffffff816765775644423001076554431666532116432554253434ff7e1fffffff826776764535532010077654431665441116432554253434ff7e1fffffff816765764534422000076554431665431116432554253434fff65dffffff815765775644323001065444431666532115432554253434fff659bfffff823766775645433011045422411666542115232554253434fff65dbfffff813765775644323001045422411666532115232554253434ff7cbf5fffff636777542316640120177754231643251216432534253434ff7c3f5fffff626776542315530110177654231643241216432534253434)) else (if i < 120 then (if i < 112 then 0xffe3efffffff412321577770006624412135757266615532466352435434efe3efffffff212121357570006624412135757246615532466352435434fffedfffffff836777775646643021077754431666552116432554253434ff7edfffffff836777764646643021077754431665552116432554253434ff5edfffffff836777764536643021077754431665452116432554253434fffe5fffffff826776775645533011077654431666542116432554253434fff65fffffff826776775645433011076554431666542116432554253434ff5e5fffffff826776764535533011077654431665442116432554253434 else 0xbff7dfffffff706654777643213211054376653566522114654453245434bfe75fffffff6065437776422132010543766534665221146544532454343fadbfffffff106232224111210310154377564323221214665433245434efebffffffff215121357570106624443267777246615533666352435434fff3ffffffff514432677771006624432157777366615532666352435434ffe3ffffffff414321577770006624432157777266615532666352435434efe3ffffffff214121357570006624432157777246615532666352435434fff3efffffff512432677771006624412135757366615532466352435434) else (if i < 128 then 0xf9ad3fffffff328454224114530310176677564523241216665534255434fffd3fffffff618765544314420300176577564643231216665534255434fded3fffffff518654444313420300176577564543231216665534255434fdad3fffffff318454224113420300176577564523231216665534255434fffdbf5fffff638777544316640320177776453643251216654534255434fffd3f5fffff628776544315530310177676453643241216654534255434fffd1f7fffff628776544315530210077676453643241116654534255434bfe7bfffffff606543766532212310154377764465421214665453245434 else (if i < 136 then 0xffff5fffffff828776777645533211077676653666542116654554255434fff75fffffff828776777645433211076576653666542116654554255434ffff5fffffff818765777644423201076576653666532116654554255434ffff1fffffff828776766535532210077676653665441116654554255434ffff1fffffff818765766534422200076576653665431116654554255434fff75dffffff817765777644323201065466653666532115654554255434fffdbfffffff638777544316640320177777564643251216665534255434fffd3fffffff628776544315530310177677564643241216665534255434 else 0xfc5cffdfffff266355100116771253476753142411262346423425353344ff1eff5fffff366466211007771253477753142512162346423425353344fd1eff5fffff266355111006771253476753142412162346423425353344fc1effdfffff266355100006771253476753142411162346423425353344567ffeffffff061112100133454576722321124211245663223324543344ffff3fffffff828776766535532310177677764665441216665554255434ffff3fffffff818765766534422300176577764665431216665554255434fdef3fffffff718654666533422300176577764565431216665554255434))))) else (if i < 216 then (if i < 176 then (if i < 160 then (if i < 152 then 0xfe7cffffffff386466200137773475677753144511264566423425553344fc7cffffffff286355100136773475676753144411264566423425553344fc3effffffff286355100026773475676753144411164566423425553344fc3effffffff186244000025673475675653144311164566423425553344f47ffdffffff185234000135674576764543144311265665423425553344f47ff4ffffff283345100136674576744521124411265665223425553344f47ffcffffff183234000135674576744521124311265665223425553344fe5cffdfffff366466200117771253477753142511262346423425353344 else 0xe7ffefffffff152001246462347767711235757135536662466243535344e3ffefffffff142000246461237757711235757135526662466243535344e3fbefffffff122000246461217735511235757135526642466243535344fe7fffffffff386466200137774576777753144511265666423425553344fc7fffffffff286355100136774576776753144411265666423425553344f47fffffffff286345100136774576775653144411265666423425553344fc7fffffffff186244000135674576775653144311265666423425553344fe7effffffff386466200137774476677753144511265566423425553344) else (if i < 168 then 0x73bfffffffff06612211302345367565347647721214456465632454534476ffffffffff07612310213456477675347536621125566464532454534470ffffffffff0661220021334547767534753662112456646453245453443b9fbfffffff016121113002321421253476475212132324656324345344ebfbffffffff125010246461217735542367777135526643666243535344e7ffffffffff154001246462347767731257777135536662666243535344e3ffffffffff144000246461237757731257777135526662666243535344e3fbffffffff124000246461217735531257777135526642666243535344 else 0xfd9fffffffff268355113006771453476776475412162346656425355344fd9fffffffff168244013005671453475676475312162346656425355344f99f7fffffff158243013004561443475676475312152346656425355344f98f3fffffff238354113004541421276676475412152326656425355344f99f3fffffff138243013004541421275676475312152326656425355344ff9fff5fffff368466213007771453477775364512162346645425355344fd9fff5fffff268355113006771453476775364412162346645425355344fc9fffdfffff268355102006771453476775364411162346645425355344)) else (if i < 192 then (if i < 184 then 0xf9bf7fffffff178243013024563665675676477312154566656425555344fcffffffffff288355102136774776776775366411265666645425555344f4ffffffffff288345102136774776775675366411265666645425555344fcffffffffff188244002135674776775675366311265666645425555344fcbfffffffff288355102026773675676775366411164566645425555344fcbfffffffff188244002025673675675675366311164566645425555344f4fffdffffff187234002135674776764565366311265665645425555344ff9fffffffff368466213007771453477776475512162346656425355344 else 0x567ff67fffff060112122353356678811212235223447772234334633454bff7cbffffff602533788862115413212135755477724322466463335544bff7cb9fffff602533788862115413212135744477724322465463335544dff3fbbfffff620533786882117535512113524477726642243463533544dff2dbbfffff6205337868821174354121135244777265422434635335449ff6db9fffff600533786862115213212113522477724322243463333544fdbfffffffff288355113026773675676776477412164566656425555344fdbfffffffff188244013025673675675676477312164566656425555344) else (if i < 200 then 0x5efff67fffff2703343223554665887123111244334576722234446335549ffedb9fffff7206458868643352332132135225777443322434644335549ffedb9fffff6105347868632252232121135224777343322434644335549fffdb9fffff72064587586433523321321241157674433223246443355476ffe7ffffff06211212435335687881123555722344777246633463545476ffe67fffff062112124353356878811234457223447772456334635454c7fff6ffffff260112355573358678811212435246647772234354633454c67ff6ffffff260112344573358678811212435245647772234354633454 else (if i < 208 then 0xdffffeffffff770645864775468588713311324575657672223464633554dffff6ffffff670534764775468588712311324475657672223464633554cefff6ffffff470334544575468588712311324455657672223464633554dfffffbfffff770645875885467487613312413576756572232464633554dffffbbfffff760645875884357477613212413576746572232464633554dffbdbbfffff7406458758843374554132124135767465522324646335545e7ff67fffff2703343223554666888123122354334577722344446335545e7ff67fffff160223222354356678811212235333447772234444633554 else 0xdffbf3ffffff530423686883228646611113535377737752244464633554ce7ff6ffffff470334544575468688812312435455657772234464633554ce7ff6ffffff360223444574358678811212435355647772234464633554dffadbbfffff740645886884337455413213524577746552243464633554dffadbbfffff630534786883227445412113524477736552243464633554dffff6bfffff670534775885468588712312424476757672233464633554dffffabfffff760645875884358578713212424576747672233464633554dffff2bfffff660534775884358578712212424476747672233464633554)))) else (if i < 248 then (if i < 232 then (if i < 224 then 0x3b8dbfffffff006121135221212512353378686224323424777333346445dffff7ffffff670534786885468688812313535477757772244464633554dffffbffffff760645886884358678813213535577747772244464633554dffff3ffffff660534786884358678812213535477747772244464633554cffff7ffffff360223466684358678811213535357747772244464633554dffff3ffffff550423686883248668811113535377737772244464633554cffff3ffffff350223466683248668811113535357737772244464633554dffbfbffffff630534786883228646612113535477737752244464633554 else 0x3fadbfffffff2073433352223114112654886754343223257764433465459ff6df9fffff7026548868632152132343335225777243243434633445459ff6dfbfffff7026548867532141121343335225776232243434633445459ff6df9fffff6015437868621152132232235224777243233434633445457babffffffff0261211352412157355533786882243266447773335464457ba9bfffffff026121135241214734553378688224325644777333546445abefbfffffff206121357551214512353378886246623424777353346445ab8fbfffffff206121357441214512353378886246523424777353346445) else (if i < 240 then 0xbfe79fffffff606543788752214412254378875477623324776463346545bfffdfffffff707654888753314312165487764577623225765463346545bff7dfffffff706654888753214312154377764577623224765463346545bff7cf9fffff704654888863215413234355744577724324565463346545bff7cfbfffff704654888753214312134355744577623224565463346545bff7cf9fffff6035437888621154132232457444777243235654633465453f8dbfffffff2073433352223125123654886864343234257774433465453f8dbfffffff106232235221212512354378686334323424777443346545 else 0xbff7efffffff603543788862115513323246866477724423577463346545bfe7efffffff503432688861115513323246866377724423577463346545bfef9fffffff607543788752314412265488875477623325776463346545bfffbfffffff707654877643313411265488875576522325776463346545bfefbfffffff607543777642313411265488875476522325776463346545afafbfffffff407343557442313411265488875456522325776463346545bff7dfffffff706654888863215413254378875577724324776463346545bff79fffffff706654888753214412254378875577623324776463346545)) else (if i < 264 then (if i < 256 then 0x567ffe7fffff061112122353456678822322235223447773334334644455bfefffffffff607543788862315513365488886477724425777463346545af8fbfffffff407343557442314512365488886456523425777463346545bfe7ffffffff606543788862215513354378886477724424777463346545afefffffffff306232468661215513354378886357724424777463346545af8fbfffffff306232457441214512354378886356523424777463346545bfe7ffffffff505432688861115513343268886377724423777463346545afe7ffffffff305232468661115513343268886357724423777463346545 else 0x76ffee7fffff07412312435456688883345445722345777455633464645576ffeeffffff07412311324456588783345445722235677455633464645576ffee7fffff0631121243534568788223444572234477735563346464553b9dbfffffff0271321352234325323645886862243434357773344464553b9dbfffffff0161211352223225223534786862243334347773344464553b9fbfffffff027132124113432532364587586223243435767334446455567ffe7fffff072123122354566688833432235223457774334334644455567ffeffffff072123111244565687833432235222356774334334644455) else (if i < 272 then 0x7fbfffffffff0771331241345647867645875882232556757673346464557bbfffffffff0671321241334547767645875882232456757673346464557bbbbfffffff04713212413343475456458758822324565576733464645576ffffffffff07612312435456688885347758822345777476733464645576bfffffffff07612312424456588785347758822335677476733464645572bfffffffff0661221242434558778534775882233467747673346464557effffffffff07713311324456588786458647722235677575633464645576ffffffffff076123113244565887853476477222356774756334646455 else (if i < 280 then 0x73ffffffffff0661221353534568788534786882244477747773346464557bfbffffffff0361211353523268466534786882244377547773346464557bb9bfffffff03612113524232474455347868822433565477733464645573ffffffffff05511113535234686884236868822443777377733464645573fbffffffff03511113535232684664236868822443775377733464645577ffefffffff06311213535345687882234666822444777357733464645573ffefffffff0531111353523468688223466682244377735773346464557abfffffffff067132124243455877864587588223346775767334646455 else 0x7bffffffffff0671321353534568788645886882244477757773346464557bb9bfffffff047132135243434754564588688224345655777334646455))))))

private def patternRow (k : Fin 282) : ℕ × ℕ :=
  let t := patternCode k.val / 2 ^ (240 * (k.val % 8))
  (t % 2 ^ 192, t / 2 ^ 192 % 2 ^ 48)

set_option maxRecDepth 4096 in
private def oriented : List (ℕ × ℕ × Cell) :=
  edgeOrbits ++ edgeOrbits.map (fun a => (a.2.1, a.1, -a.2.2))

set_option maxRecDepth 4096 in
private theorem oriented_spec (u v : ℕ) (p : Cell) :
    (u, v, p) ∈ oriented ↔ (u, v, p) ∈ edgeOrbits ∨ (v, u, -p) ∈ edgeOrbits := by
  rw [oriented, List.mem_append]
  apply or_congr_right
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨a,b,q⟩, h, he⟩
    obtain ⟨rfl, rfl, rfl⟩ : b = u ∧ a = v ∧ -q = p := by simpa only [Prod.mk.injEq] using he
    simpa only [neg_neg] using h
  · intro h
    exact ⟨_, h, by simp only [neg_neg]⟩

set_option maxRecDepth 4096 in
private def neighborList (v : Vertex) : List Vertex :=
  oriented.filterMap fun a =>
    if h : a.1 = v.1.val + 1 ∧ 1 ≤ a.2.1 ∧ a.2.1 ≤ 48 then
      let w : Vertex := (⟨a.2.1 - 1, by have := h.2.2; omega⟩, v.2 + a.2.2)
      if w ≠ v then some w else none
    else none

set_option maxRecDepth 4096 in
private theorem neighborList_spec (v w : Vertex) :
    w ∈ neighborList v ↔ bar.Adj v w := by
  simp only [neighborList, List.mem_filterMap, bar, SimpleGraph.fromRel_adj]
  have hn : -(w.2 - v.2) = v.2 - w.2 := by abel
  constructor
  · rintro ⟨⟨a, b, p⟩, ha, he⟩
    dsimp only at he
    split at he
    · rename_i h
      split at he
      · rename_i hy
        injection he with hh
        subst w
        refine ⟨Ne.symm hy, ?_⟩
        rw [← hn, ← oriented_spec]
        have hb : b - 1 + 1 = b := by omega
        simpa only [h.1, hb, add_sub_cancel_left] using ha
      · contradiction
    · contradiction
  · rintro ⟨hvw, he⟩
    rw [← hn, ← oriented_spec] at he
    refine ⟨(v.1.val + 1, w.1.val + 1, w.2 - v.2), he, ?_⟩
    have hb : w.1.val + 1 ≤ 48 := by omega
    have hp : (⟨w.1.val + 1 - 1, by omega⟩ : Fin 48) = w.1 := Fin.ext (by simp)
    have hq : v.2 + (w.2 - v.2) = w.2 := by abel
    simp [hb, hp, hq, Ne.symm hvw]

set_option maxRecDepth 4096 in
private def patternId (t : ℕ) : Fin 282 := ⟨t % 282, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 4096 in
private def patternDist (r : ℕ × ℕ) (u : Fin 48) : ℕ := (r.1 / 16 ^ u.val) % 16

set_option maxRecDepth 4096 in
private def internalDown (r : ℕ × ℕ) (u : Fin 48) : Bool := (r.2 / 2 ^ u.val) % 2 == 1

set_option maxRecDepth 4096 in
private def tableValue (u : Fin 48) (p : V3 ℤ) : ℕ :=
  let t := anchorWord p
  patternDist (patternRow (patternId t)) u + t / 282

set_option maxRecDepth 4096 in
private def fastTile (c : Fin 128) (p : V3 ℤ) : Bool :=
  allFin 3 (fun i =>
    decide ((if dot (indexedRows c i) dir < 0 then 1 else 0) ≤ dot (indexedRows c i) p))

set_option maxRecDepth 4096 in
private theorem fastTile_spec (hc : ∀ c, checkCone c) (c : Fin 128) (p : V3 ℤ) :
    fastTile c p = true ↔ (concreteFan hc).inTile dir c p := by
  simp only [fastTile, allFin_eq, decide_eq_true_eq, Fan.inTile]
  constructor <;> intro h i
  · have hi := h i
    have hs := concreteShort hc c i
    change -1000000 < dot (indexedRows c i) dir ∧
      dot (indexedRows c i) dir < 1000000 ∧ dot (indexedRows c i) dir ≠ 0 at hs
    change 0 ≤ dot (indexedRows c i) (perturb dir p)
    rw [perturb, add_comm ((1000000 : ℤ) • p), dot_smul_add]
    split_ifs at hi <;> omega
  · have hi := h i
    have hs := concreteShort hc c i
    change -1000000 < dot (indexedRows c i) dir ∧
      dot (indexedRows c i) dir < 1000000 ∧ dot (indexedRows c i) dir ≠ 0 at hs
    change 0 ≤ dot (indexedRows c i) (perturb dir p) at hi
    rw [perturb, add_comm ((1000000 : ℤ) • p), dot_smul_add] at hi
    split_ifs <;> omega

set_option maxRecDepth 4096 in
private def fastLocate (p : V3 ℤ) : Fin 128 :=
  let c := guessCone p
  if fastTile c p then c
  else ((List.finRange 128).find? (fun d => fastTile d p)).getD 0

set_option maxRecDepth 4096 in
private theorem fastGood (hc : ∀ c, checkCone c) (p : V3 ℤ) :
    (concreteFan hc).inTile dir (fastLocate p) p := by
  dsimp only [fastLocate]
  split
  · exact (fastTile_spec hc _ p).mp (by assumption)
  · obtain ⟨c, hc'⟩ := (concreteFan hc).exists_tile dir p
    generalize hfind : (List.finRange 128).find? (fun d => fastTile d p) = y
    cases y with
    | none => exact False.elim ((List.find?_eq_none.mp hfind c (List.mem_finRange c))
        ((fastTile_spec hc c p).mpr hc'))
    | some d =>
      have hx := List.find?_some hfind
      exact (fastTile_spec hc d p).mp hx

set_option maxRecDepth 4096 in
private def fastQ (c : Fin 128) (p : V3 ℤ) (i : Fin 3) : ℤ :=
  let r := indexedRows c i
  (dot r p - (if dot r dir < 0 then 1 else 0)) / 4

set_option maxRecDepth 4096 in
private theorem fastQ_spec (hc : ∀ c, checkCone c) (c : Fin 128) (p : V3 ℤ) (i : Fin 3) :
    (concreteFan hc).q dir c p i = fastQ c p i :=
  (concreteFan hc).q_eq_div dir c p i ⟨(concreteShort hc c i).1, (concreteShort hc c i).2.1⟩

set_option maxRecDepth 4096 in
private def fastData (c : Fin 128) (p : V3 ℤ) : ℕ × ℕ :=
  let e (i : Fin 3) := (fastQ c p i - 2).toNat
  let r (i : Fin 3) := indexedKeys c i
  let b := p - ((e 0 : ℤ) • rayCell (r 0) + (e 1 : ℤ) • rayCell (r 1) +
                 (e 2 : ℤ) • rayCell (r 2))
  (anchorWord b, e 0 * rayLength (r 0) + e 1 * rayLength (r 1) + e 2 * rayLength (r 2))

set_option maxRecDepth 4096 in
private def readData (d : ℕ × ℕ) (u : Fin 48) : ℕ :=
  patternDist (patternRow (patternId d.1)) u + d.1 / 282 + d.2

set_option maxRecDepth 4096 in
private theorem readData_spec (hc : ∀ c, checkCone c) (c : Fin 128) (p : V3 ℤ)
    (u : Fin 48) :
    readData (fastData c p) u = (concreteFan hc).tileValue dir rayLength tableValue c u p := by
  simp only [readData, fastData, Fan.tileValue, Fan.trim, Fan.excess, fastQ_spec hc,
    Fin.sum_univ_three, tableValue, add_assoc]
  rfl

set_option maxRecDepth 4096 in
private def neighborIndices (u : Fin 48) : List (Fin 48 × Fin 13) :=
  if u.val < 24 then
    if u.val < 12 then
      if u.val < 6 then
        if u.val < 3 then
          if u.val < 1 then
            [(1, 6), (2, 6), (3, 6), (4, 6)]
          else
            if u.val < 2 then
              [(2, 6), (5, 6), (6, 6), (0, 6)]
            else
              [(7, 6), (8, 6), (0, 6), (1, 6)]
        else
          if u.val < 4 then
            [(9, 6), (10, 6), (11, 6), (0, 6)]
          else
            if u.val < 5 then
              [(6, 6), (8, 6), (12, 6), (0, 6)]
            else
              [(13, 6), (14, 6), (15, 6), (1, 6)]
      else
        if u.val < 9 then
          if u.val < 7 then
            [(8, 6), (16, 6), (1, 6), (4, 6)]
          else
            if u.val < 8 then
              [(17, 6), (18, 6), (19, 6), (2, 6)]
            else
              [(20, 6), (2, 6), (4, 6), (6, 6)]
        else
          if u.val < 10 then
            [(10, 6), (21, 6), (22, 6), (3, 6)]
          else
            if u.val < 11 then
              [(23, 6), (24, 6), (3, 6), (9, 6)]
            else
              [(22, 6), (24, 6), (25, 6), (3, 6)]
    else
      if u.val < 18 then
        if u.val < 15 then
          if u.val < 13 then
            [(26, 6), (27, 6), (28, 6), (4, 6)]
          else
            if u.val < 14 then
              [(29, 6), (30, 6), (31, 6), (5, 6)]
            else
              [(15, 6), (29, 6), (32, 6), (5, 6)]
        else
          if u.val < 16 then
            [(30, 6), (33, 6), (5, 6), (14, 6)]
          else
            if u.val < 17 then
              [(34, 6), (35, 6), (36, 6), (6, 6)]
            else
              [(18, 6), (37, 6), (38, 6), (7, 6)]
      else
        if u.val < 21 then
          if u.val < 19 then
            [(39, 6), (40, 6), (7, 6), (17, 6)]
          else
            if u.val < 20 then
              [(38, 6), (40, 6), (41, 6), (7, 6)]
            else
              [(42, 6), (43, 6), (44, 6), (8, 6)]
        else
          if u.val < 22 then
            [(32, 6), (43, 12), (44, 12), (9, 6)]
          else
            if u.val < 23 then
              [(24, 6), (38, 8), (9, 6), (11, 6)]
            else
              [(34, 7), (35, 7), (39, 6), (10, 6)]
  else
    if u.val < 36 then
      if u.val < 30 then
        if u.val < 27 then
          if u.val < 25 then
            [(30, 3), (10, 6), (11, 6), (22, 6)]
          else
            if u.val < 26 then
              [(31, 3), (41, 8), (45, 6), (11, 6)]
            else
              [(27, 6), (33, 2), (35, 6), (12, 6)]
        else
          if u.val < 28 then
            [(37, 2), (43, 6), (12, 6), (26, 6)]
          else
            if u.val < 29 then
              [(33, 2), (37, 2), (45, 6), (12, 6)]
            else
              [(30, 6), (40, 11), (13, 6), (14, 6)]
      else
        if u.val < 33 then
          if u.val < 31 then
            [(13, 6), (15, 6), (24, 9), (29, 6)]
          else
            if u.val < 32 then
              [(41, 11), (46, 6), (13, 6), (25, 9)]
            else
              [(42, 12), (44, 12), (14, 6), (21, 6)]
        else
          if u.val < 34 then
            [(37, 6), (15, 6), (26, 10), (28, 10)]
          else
            if u.val < 35 then
              [(39, 5), (46, 6), (16, 6), (23, 5)]
            else
              [(36, 6), (16, 6), (23, 5), (26, 6)]
    else
      if u.val < 42 then
        if u.val < 39 then
          if u.val < 37 then
            [(39, 5), (42, 6), (16, 6), (35, 6)]
          else
            if u.val < 38 then
              [(17, 6), (27, 10), (28, 10), (33, 6)]
            else
              [(40, 6), (17, 6), (19, 6), (22, 4)]
        else
          if u.val < 40 then
            [(18, 6), (23, 6), (34, 7), (36, 7)]
          else
            if u.val < 41 then
              [(18, 6), (19, 6), (29, 1), (38, 6)]
            else
              [(47, 6), (19, 6), (25, 4), (31, 1)]
      else
        if u.val < 45 then
          if u.val < 43 then
            [(43, 6), (20, 6), (32, 0), (36, 6)]
          else
            if u.val < 44 then
              [(20, 6), (21, 0), (27, 6), (42, 6)]
            else
              [(47, 6), (20, 6), (21, 0), (32, 0)]
        else
          if u.val < 46 then
            [(46, 3), (47, 8), (25, 6), (28, 6)]
          else
            if u.val < 47 then
              [(47, 11), (31, 6), (34, 6), (45, 9)]
            else
              [(41, 6), (44, 6), (45, 4), (46, 1)]

set_option maxRecDepth 4096 in
private def checkPoint (p : V3 ℤ) : Bool :=
  let curr := fastData (fastLocate p) p
  let near := (List.finRange 13).map (fun i =>
    let w := p + offsets.getD i.val 0
    fastData (fastLocate w) w)
  allFin 48 (fun u =>
    let h := readData curr u
    let values := (neighborIndices u).map fun a => readData (near.getD a.2.val (0, 0)) a.1 + 1
    values.all (fun v => decide (h ≤ v)) &&
      ((decide (u = 4) && allFin 3 (fun i => decide (p i = 0))) ||
        values.any (fun v => decide (h = v))))


set_option maxRecDepth 4096 in
private def atOffset (p : V3 ℤ) (a : Fin 48 × Fin 13) : Vertex :=
  (a.1, vecCell (p + offsets.getD a.2.val 0))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option maxRecDepth 4096 in
private theorem neighborIndices_zero (u : Fin 48) :
    (neighborIndices u).map (atOffset 0) = neighborList (u, 0) := by
  have H : allFin 48 (fun i =>
      decide ((neighborIndices i).map (atOffset 0) = neighborList (i, 0))) = true := by
    decide +kernel
  exact of_decide_eq_true (allFin_eq.mp H u)

set_option maxRecDepth 4096 in
private theorem vecCell_add (p d : V3 ℤ) : vecCell (p + d) = vecCell p + vecCell d := rfl

set_option maxRecDepth 4096 in
private theorem neighborIndices_spec (u : Fin 48) (p : V3 ℤ) (w : Vertex) :
    w ∈ (neighborIndices u).map (atOffset p) ↔ bar.Adj (u, vecCell p) w := by
  have he : (neighborIndices u).map (atOffset p) =
      ((neighborIndices u).map (atOffset 0)).map (moveForward p) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a _
    simp [atOffset, Function.comp_apply, moveForward, vecCell_add, add_comm]
  rw [he, neighborIndices_zero, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    apply (moveBack_adj p _ _).mp
    rw [moveBack_forward]
    simpa [moveBack, sub_self] using (neighborList_spec _ _).mp hv
  · intro h
    refine ⟨moveBack p w, (neighborList_spec _ _).mpr ?_, ?_⟩
    · simpa [moveBack, sub_self] using (moveBack_adj p _ _).mpr h
    · cases w
      simp [moveForward, moveBack]

set_option maxRecDepth 4096 in
private theorem readNear (hc : ∀ c, checkCone c) (p : V3 ℤ) (a : Fin 48 × Fin 13) :
    readData (((List.finRange 13).map (fun i =>
      let w := p + offsets.getD i.val 0
      fastData (fastLocate w) w)).getD a.2.val (0, 0)) a.1 =
    (concreteFan hc).globalValue dir rayLength tableValue fastLocate (atOffset p a) := by
  have h : a.2.val < (List.finRange 13).length := by simp
  have h' : a.2.val < ((List.finRange 13).map (fun i =>
      let w := p + offsets.getD i.val 0
      fastData (fastLocate w) w)).length := by simpa using h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h', Option.getD_some,
    List.getElem_map, List.getElem_finRange, readData_spec hc]
  simp [Fan.globalValue, atOffset, cellVec_vecCell]

set_option maxRecDepth 4096 in
private theorem checkPoint_spec (hc : ∀ c, checkCone c) (v : Vertex)
    (h : checkPoint (cellVec v.2) = true) :
    BellmanAt bar origin ((concreteFan hc).globalValue dir rayLength tableValue fastLocate) v := by
  let p := cellVec v.2
  let f := (concreteFan hc).globalValue dir rayLength tableValue fastLocate
  let curr := fastData (fastLocate p) p
  let near := (List.finRange 13).map (fun i =>
    let w := p + offsets.getD i.val 0
    fastData (fastLocate w) w)
  let vals := (neighborIndices v.1).map fun a => readData (near.getD a.2.val (0, 0)) a.1 + 1
  have H := allFin_eq.mp h v.1
  change (vals.all (fun w => decide (readData curr v.1 ≤ w)) &&
    ((decide (v.1 = 4) && allFin 3 (fun i => decide (p i = 0))) ||
       vals.any (fun w => decide (readData curr v.1 = w)))) = true at H
  have hc' : readData curr v.1 = f v := readData_spec hc _ _ _
  have hv (w : Vertex) : w ∈ (neighborIndices v.1).map (atOffset p) ↔ bar.Adj v w := by
    simpa [p, vecCell_cellVec] using neighborIndices_spec v.1 p w
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, allFin_eq] at H
  refine ⟨?_, ?_⟩
  · intro w hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ((hv w).mpr hw)
    have hmem : f (atOffset p a) + 1 ∈ vals := by
      exact List.mem_map.mpr ⟨a, ha, congrArg (· + 1) (readNear hc p a)⟩
    have hle := of_decide_eq_true (List.all_eq_true.mp H.1 _ hmem)
    change f v ≤ f (atOffset p a) + 1
    rw [← hc']
    exact hle
  · intro hn
    rcases H.2 with ⟨hl, hp⟩ | hs
    · exfalso
      apply hn
      have he : p = 0 := funext (fun i => of_decide_eq_true (hp i))
      exact Prod.ext (of_decide_eq_true hl)
        (by
          change v.2 = (0 : Cell)
          rw [← vecCell_cellVec v.2]
          exact congrArg vecCell he)
    · obtain ⟨n, hmem, he⟩ := List.any_eq_true.mp hs
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hmem
      refine ⟨atOffset p a, (hv _).mp (List.mem_map_of_mem ha), ?_⟩
      change f v = f (atOffset p a) + 1
      have hn' : readData (near.getD a.2.val (0, 0)) a.1 = f (atOffset p a) := readNear hc p a
      rw [← hc', ← hn']
      exact of_decide_eq_true he



set_option maxRecDepth 4096 in
private theorem list_all_of_blocks {A : Type*} (p : A → Bool) (l : List A) (m k : ℕ)
    (cap : l.length ≤ m * k)
    (checks : ∀ i < m, ((l.drop (i * k)).take k).all p = true) :
    l.all p = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp ha
  have hk : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    have hn : l.length ≤ 0 := by simpa only [hz, Nat.mul_zero] using cap
    omega
  have hq : i / k < m := (Nat.div_lt_iff_lt_mul hk).mpr (lt_of_lt_of_le hi cap)
  have hd : i / k * k ≤ i := Nat.div_mul_le_self _ _
  have hrem : i - i / k * k = i % k := by
    have h := Nat.mod_add_div i k
    rw [Nat.mul_comm k] at h
    omega
  have hm : a ∈ ((l.drop (i / k * k)).take k) := by
    apply List.mem_iff_getElem.mpr
    have hb : i % k < min k (l.length - i / k * k) :=
      lt_min (Nat.mod_lt _ hk) (by omega)
    refine ⟨i % k, by simpa using hb, ?_⟩
    rw [List.getElem_take, List.getElem_drop]
    have hh : i / k * k + i % k = i := by omega
    simpa only [hh] using he
  exact List.all_eq_true.mp (checks (i / k) hq) a hm

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem concreteRayBounds : (∀ r, 0 < rayLength r) ∧ ∀ r, 0 ≤ rayBound r := by
  have h : allFin 66 (fun r => decide (0 < rayLength r) && decide (0 ≤ rayBound r)) = true := by
    decide +kernel
  simpa only [allFin_eq, Bool.and_eq_true, decide_eq_true_eq, forall_and] using h

set_option maxRecDepth 4096 in
private theorem window_bellman_of_checks
    (checks : ∀ c, ((concreteFan allConeChecks).tileWindow dir rayBound c).all checkPoint = true) :
    ∀ v, BellmanAt bar origin ((concreteFan allConeChecks).globalValue dir rayLength tableValue fastLocate) v := by
  let F := concreteFan allConeChecks
  apply F.bar_bellman_of_window dir rayLength rayBound tableValue fastLocate
    (fastGood allConeChecks) (concreteShort allConeChecks) (concreteUnique allConeChecks)
    concreteRayBounds.1 concreteRayBounds.2 (concreteSlopes allConeChecks concreteRayBounds.2)
  intro v hv
  let p := cellVec v.2
  let c := fastLocate p
  have hp : p ∈ F.tileWindow dir rayBound c := F.mem_tileWindow dir rayBound c p
    (fastGood allConeChecks p)
    (fun i => ⟨(concreteShort allConeChecks c i).1, (concreteShort allConeChecks c i).2.1⟩) hv
  exact checkPoint_spec allConeChecks v (List.all_eq_true.mp (checks c) p hp)

set_option maxRecDepth 4096 in
private theorem anchorRoot :
    (concreteFan allConeChecks).globalValue dir rayLength tableValue fastLocate origin = 0 := by
  unfold Fan.globalValue
  rw [← readData_spec]
  decide +kernel


namespace Fan

variable {C R : Type*} [DecidableEq R] (F : Fan C R)

set_option maxRecDepth 4096 in
private theorem dot_translate (c : C) (p : V3 ℤ) (e : Fin 3 → ℤ) (i : Fin 3) :
    dot (F.row c i) (F.translate c e p) = dot (F.row c i) p + 4 * e i := by
  have add (x y : V3 ℤ) (a : V3 ℤ) : dot a (x + y) = dot a x + dot a y := by
    simp only [dot, Pi.add_apply, mul_add]
    ring
  simp only [translate, add, Fin.sum_univ_three, dot_smul_right, F.rightInv]
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl <;>
    simp [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] <;> ring

set_option maxRecDepth 4096 in
private theorem dot_scaledResidue (dir : V3 ℤ) (c : C) (s : Fin 3 → Fin 4) (i : Fin 3) :
    dot (F.row c i) (F.scaledResidue dir c s) = 4 * (F.offset dir c i + (s i).val) := by
  have h : F.scaledResidue dir c s =
      F.translate c (fun j => F.offset dir c j + (s j).val) 0 := by simp [scaledResidue, translate]
  rw [h, F.dot_translate]
  simp [dot]

set_option maxRecDepth 4096 in
private theorem dot_residue (dir : V3 ℤ) (c : C) (s : Fin 3 → Fin 4)
    (hs : ∀ x, F.scaledResidue dir c s x % 4 = 0) (i : Fin 3) :
    dot (F.row c i) (F.residue dir c s) = F.offset dir c i + (s i).val := by
  have h (x : Fin 3) : F.scaledResidue dir c s x = 4 * F.residue dir c s x := by
    have hm := hs x
    unfold residue
    omega
  have he : dot (F.row c i) (F.scaledResidue dir c s) =
      4 * dot (F.row c i) (F.residue dir c s) := by
    unfold dot
    rw [h 0, h 1, h 2]
    ring
  rw [F.dot_scaledResidue] at he
  omega

set_option maxRecDepth 4096 in
private theorem q_translate_residue (dir : V3 ℤ) (c : C) (s : Fin 3 → Fin 4)
    (hs : ∀ x, F.scaledResidue dir c s x % 4 = 0)
    (short : ∀ i, -1000000 < dot (F.row c i) dir ∧ dot (F.row c i) dir < 1000000)
    (e : Fin 3 → ℤ) (i : Fin 3) :
    F.q dir c (F.translate c e (F.residue dir c s)) i = e i := by
  rw [F.q_eq_div dir c _ i (short i), F.dot_translate, F.dot_residue dir c s hs i]
  have := (s i).isLt
  omega

set_option maxRecDepth 4096 in
private theorem inTile_iff_q (dir : V3 ℤ) (c : C) (p : V3 ℤ) :
    F.inTile dir c p ↔ ∀ i, 0 ≤ F.q dir c p i := by
  simp only [inTile, q]
  constructor <;> intro h i <;> have := h i <;> omega

set_option maxRecDepth 4096 in
private theorem q_add (dir p : V3 ℤ) (c : C) (i j : Fin 3) :
    F.q dir c (p + F.ray (F.key c i)) j = F.q dir c p j + if j = i then 1 else 0 := by
  have h := F.q_sub dir (p + F.ray (F.key c i)) c i j
  rw [add_sub_cancel_right] at h
  omega

set_option maxRecDepth 4096 in
private def region (dir : V3 ℤ) (c : C) (upper : Fin 3 → WithTop ℤ) : Set Vertex :=
  {v | F.inTile dir c (cellVec v.2) ∧ ∀ j, (F.q dir c (cellVec v.2) j : WithTop ℤ) ≤ upper j}

set_option maxRecDepth 4096 in
private theorem region_step [Fintype C] [Nonempty C]
    (dir : V3 ℤ) (L : R → ℕ) (table : Fin 48 → V3 ℤ → ℕ)
    (locate : V3 ℤ → C) (good : ∀ p, F.inTile dir (locate p) p)
    (short : ∀ c i, -1000000 < dot (F.row c i) dir ∧
      dot (F.row c i) dir < 1000000 ∧ dot (F.row c i) dir ≠ 0)
    (uniq : ∀ c d, (∀ i, F.key c i ∈ Set.range (F.key d)) → c = d)
    (finite : ∀ n, {v | F.globalValue dir L table locate v = n}.Finite)
    (c : C) (i : Fin 3) (upper : Fin 3 → WithTop ℤ) (hi : upper i = ⊤) :
    let f := F.globalValue dir L table locate
    (1 - PowerSeries.X ^ L (F.key c i)) * weightSeries f (F.region dir c upper) =
      weightSeries f (F.region dir c (Function.update upper i (2 : ℤ))) -
        PowerSeries.X ^ L (F.key c i) *
          weightSeries f (F.region dir c (Function.update upper i (1 : ℤ))) := by
  let f := F.globalValue dir L table locate
  let A := F.region dir c upper
  let p (v : Vertex) := cellVec v.2
  let ray := F.ray (F.key c i)
  let m := moveForward ray
  let A₁ := F.region dir c (Function.update upper i (1 : ℤ))
  let A₂ := F.region dir c (Function.update upper i (2 : ℤ))
  let B : Set Vertex := {v ∈ A | 2 ≤ F.q dir c (p v) i}
  have hregion (k : ℤ) (v : Vertex) :
      v ∈ F.region dir c (Function.update upper i (k : WithTop ℤ)) ↔
      v ∈ A ∧ F.q dir c (p v) i ≤ k := by
    simp only [Fan.region, Set.mem_setOf_eq, A, p]
    constructor
    · rintro ⟨ht, hq⟩
      refine ⟨⟨ht, fun j => ?_⟩, ?_⟩
      · by_cases hj : j = i
        · subst j
          simp [hi]
        · simpa only [Function.update_of_ne hj] using hq j
      · simpa using hq i
    · rintro ⟨⟨ht, hq⟩, hk⟩
      refine ⟨ht, fun j => ?_⟩
      by_cases hj : j = i
      · subst j
        simpa using hk
      · simpa only [Function.update_of_ne hj] using hq j
  have hcell (v : Vertex) : p (m v) = p v + ray := by
    change cellVec (v.2 + vecCell ray) = cellVec v.2 + ray
    rw [show v.2 + vecCell ray = v.2 - (-vecCell ray) by abel, cellVec_sub]
    have he : cellVec (-vecCell ray) = -ray := by
      funext j
      fin_cases j <;> rfl
    rw [he, sub_neg_eq_add]
  have hq (v : Vertex) (j : Fin 3) :
      F.q dir c (p (m v)) j = F.q dir c (p v) j + if j = i then 1 else 0 := by
    rw [hcell, F.q_add dir _ c i j]
  have hmem (v : Vertex) (hv : v ∈ A) : m v ∈ A := by
    refine ⟨(F.inTile_iff_q dir c _).mpr (fun j => ?_), fun j => ?_⟩
    · have hn : 0 ≤ F.q dir c (p v) j := F.q_nonneg hv.1 j
      change 0 ≤ F.q dir c (p (m v)) j
      rw [hq]
      split_ifs <;> omega
    · change (F.q dir c (p (m v)) j : WithTop ℤ) ≤ upper j
      by_cases hj : j = i
      · subst j
        simp [hi]
      · simpa [hq, hj] using hv.2 j
  have hinv (v : Vertex) : m (moveBack ray v) = v := by
    cases v
    simp [m, moveForward, moveBack]
  have hB : m '' B = A \ A₂ := by
    ext v
    constructor
    · rintro ⟨w, ⟨hw, hwi⟩, rfl⟩
      refine ⟨hmem w hw, fun h => ?_⟩
      have h₂ := ((hregion 2 _).mp h).2
      rw [hq, if_pos rfl] at h₂
      omega
    · rintro ⟨hv, hn⟩
      have hvi : 2 < F.q dir c (p v) i := by
        by_contra! he
        exact hn ((hregion 2 v).mpr ⟨hv, he⟩)
      let w := moveBack ray v
      have he : m w = v := hinv v
      have hqw (j : Fin 3) :
          F.q dir c (p v) j = F.q dir c (p w) j + if j = i then 1 else 0 :=
        he ▸ hq w j
      refine ⟨w, ⟨⟨(F.inTile_iff_q dir c _).mpr (fun j => ?_), fun j => ?_⟩, ?_⟩, he⟩
      · have hnon := F.q_nonneg hv.1 j
        have hval := hqw j
        by_cases hj : j = i
        · subst j
          simp only [if_pos rfl] at hval
          exact (by omega : 0 ≤ F.q dir c (p w) i)
        · simp only [if_neg hj, add_zero] at hval
          exact hval ▸ hnon
      · by_cases hj : j = i
        · subst j
          simp [hi]
        · have hval := hqw j
          simp only [if_neg hj, add_zero] at hval
          exact hval ▸ hv.2 j
      · have hval := hqw i
        simp only [if_pos rfl] at hval
        omega
  have hA₁ : A \ A₁ = B := by
    ext v
    simp only [Set.mem_sdiff, B, Set.mem_setOf_eq, A₁, hregion]
    by_cases hv : v ∈ A <;> simp [hv] <;> omega
  have hshift (v : Vertex) (hv : v ∈ B) : f (m v) = f v + L (F.key c i) := by
    have hc₁ := F.tile_unique short uniq (good (p v)) hv.1.1
    have hc₂ := F.tile_unique short uniq (good (p (m v))) (hmem v hv.1).1
    have hqi := hq v i
    have hi' : 2 < F.q dir c (p (m v)) i := by
      rw [if_pos (rfl : i = i)] at hqi
      have hs : 2 ≤ F.q dir c (p v) i := hv.2
      omega
    have h := F.tileValue_sub dir L table c v.1 (p (m v)) i hi'
    rw [hcell, add_sub_cancel_right] at h
    unfold f Fan.globalValue
    change F.tileValue dir L table (locate (p (m v))) v.1 (p (m v)) =
      F.tileValue dir L table (locate (p v)) v.1 (p v) + L (F.key c i)
    rw [hc₁, hc₂, hcell]
    exact h
  have hinj : Function.Injective m := Function.LeftInverse.injective (moveBack_forward ray)
  have hfin (n : ℕ) : (A ∩ {v | f v = n}).Finite := (finite n).subset Set.inter_subset_right
  have hs₁ : A₁ ⊆ A := fun _ hv => ((hregion 1 _).mp hv).1
  have hs₂ : A₂ ⊆ A := fun _ hv => ((hregion 2 _).mp hv).1
  have h₁ := weightSeries_sdiff f A A₁ hs₁ hfin
  have h₂ := weightSeries_sdiff f A A₂ hs₂ hfin
  have h₃ := weightSeries_shift f B (L (F.key c i)) m hinj hshift
  rw [hA₁] at h₁
  rw [hB, h₂, h₁] at h₃
  change (1 - PowerSeries.X ^ L (F.key c i)) * weightSeries f A =
    weightSeries f A₂ - PowerSeries.X ^ L (F.key c i) * weightSeries f A₁
  linear_combination h₃

end Fan


set_option maxRecDepth 4096 in
private theorem weightSeries_iUnion {ι V : Type*} [Fintype ι] (f : V → ℕ)
    (A : ι → Set V) (h : Pairwise fun c d => Disjoint (A c) (A d)) (fin : ∀ n, {v | f v = n}.Finite) :
    weightSeries f (⋃ c, A c) = ∑ c, weightSeries f (A c) := by
  ext n
  simp only [weightSeries, map_sum, PowerSeries.coeff_mk, Set.iUnion_inter]
  rw [Set.ncard_iUnion_of_finite]
  · rw [finsum_eq_sum_of_fintype]
    norm_cast
  · intro c
    exact (fin n).subset Set.inter_subset_right
  · intro c d hcd
    exact (h hcd).mono Set.inter_subset_left Set.inter_subset_left

set_option maxRecDepth 4096 in
private theorem weightSeries_list {V : Type*} (f : V → ℕ) (vs : List V)
    (hs : vs.Nodup) :
    weightSeries f {v | v ∈ vs} = (vs.map (fun v => (PowerSeries.X : PowerSeries ℤ) ^ f v)).sum := by
  classical
  induction vs with
  | nil => ext n; simp [weightSeries]
  | cons a vs ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hs
    have he : {v | v ∈ vs} = {v | v ∈ a :: vs} \ {a} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, List.mem_cons]
      exact ⟨fun hv => ⟨Or.inr hv, fun h => ha (h ▸ hv)⟩,
        fun ⟨h, hne⟩ => h.resolve_left hne⟩
    have hsub : ({a} : Set V) ⊆ {v | v ∈ a :: vs} := by simp
    have hfin (n : ℕ) : ({v | v ∈ a :: vs} ∩ {v | f v = n}).Finite :=
      (show {v | v ∈ a :: vs}.Finite by
        rw [show {v | v ∈ a :: vs} = (↑(a :: vs).toFinset : Set V) by ext v; simp]
        exact Finset.finite_toSet _).subset Set.inter_subset_left
    have hsingle : weightSeries f {a} = PowerSeries.X ^ f a := by
      ext n
      rw [PowerSeries.coeff_X_pow]
      simp only [weightSeries, PowerSeries.coeff_mk]
      by_cases hn : n = f a
      · subst n
        rw [show ({a} ∩ {v | f v = f a} : Set V) = {a} by simp]
        simp
      · rw [show ({a} ∩ {v | f v = n} : Set V) = ∅ by simpa [hn, Ne.symm hn]]
        simp [hn, Ne.symm hn]
    have hd := weightSeries_sdiff f _ _ hsub hfin
    rw [← he, ih hn, hsingle] at hd
    simp only [List.map_cons, List.sum_cons]
    linear_combination -hd

namespace Fan

variable {C R : Type*} [DecidableEq R] (F : Fan C R)

set_option maxRecDepth 4096 in
private def boxPoints (dir : V3 ℤ) (c : C) (u : Fin 3 → ℕ) : List (V3 ℤ) :=
  (F.residues dir c).flatMap (fun a =>
    (triples (List.range (u 0 + 1)) (List.range (u 1 + 1)) (List.range (u 2 + 1))).map fun e =>
      F.translate c (fun i => e i) a)

set_option maxRecDepth 4096 in
private theorem mem_residues (dir : V3 ℤ) (c : C) (p : V3 ℤ) :
    p ∈ F.residues dir c ↔ ∃ s, (∀ x, F.scaledResidue dir c s x % 4 = 0) ∧ F.residue dir c s = p := by
  simp only [residues, List.mem_map, List.mem_filter, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq]
  exact ⟨fun ⟨s, hs, hp⟩ => ⟨s, hs.2, hp⟩,
    fun ⟨s, hs, hp⟩ => ⟨s, ⟨triples_mem s (List.mem_finRange _) (List.mem_finRange _) (List.mem_finRange _),
      hs⟩, hp⟩⟩

set_option maxRecDepth 4096 in
private theorem mem_triples_iff {A : Type*} (a b c : List A) (e : Fin 3 → A) :
    e ∈ triples a b c ↔ e 0 ∈ a ∧ e 1 ∈ b ∧ e 2 ∈ c := by
  constructor
  · simp only [triples, List.mem_flatMap, List.mem_map]
    rintro ⟨x, hx, y, hy, z, hz, rfl⟩
    exact ⟨hx, hy, hz⟩
  · rintro ⟨h0, h1, h2⟩
    exact triples_mem _ h0 h1 h2

set_option maxRecDepth 4096 in
private theorem mem_boxPoints (dir : V3 ℤ) (c : C) (u : Fin 3 → ℕ) (p : V3 ℤ)
    (short : ∀ i, -1000000 < dot (F.row c i) dir ∧ dot (F.row c i) dir < 1000000) :
    p ∈ F.boxPoints dir c u ↔ F.inTile dir c p ∧ ∀ i, F.q dir c p i ≤ (u i : ℤ) := by
  simp only [boxPoints, List.mem_flatMap, List.mem_map, F.mem_residues]
  constructor
  · rintro ⟨a, ⟨s, hs, rfl⟩, e, he, rfl⟩
    have hq := F.q_translate_residue dir c s hs short (fun i => (e i : ℤ))
    have hb (i : Fin 3) : e i < u i + 1 := by
      have h := (mem_triples_iff _ _ _ _).mp he
      simp only [List.mem_range] at h
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    exact ⟨(F.inTile_iff_q dir c _).mpr (fun i => by rw [hq]; omega),
      fun i => by rw [hq]; have := hb i; omega⟩
  · rintro ⟨ht, hp⟩
    obtain ⟨s, hs, hq⟩ := F.exists_residue dir c p short
    let e (i : Fin 3) := (F.q dir c p i).toNat
    have he (i : Fin 3) : (e i : ℤ) = F.q dir c p i := Int.toNat_of_nonneg (F.q_nonneg ht i)
    have hb (i : Fin 3) : e i ∈ List.range (u i + 1) := by
      rw [List.mem_range]
      have := he i
      have := hp i
      omega
    exact ⟨_, ⟨s, hs, rfl⟩, e, triples_mem e (hb 0) (hb 1) (hb 2), by simpa only [he] using hq⟩

set_option maxRecDepth 4096 in
private theorem triples_nodup {A : Type*} {a b c : List A}
    (ha : a.Nodup) (hb : b.Nodup) (hc : c.Nodup) : (triples a b c).Nodup := by
  rw [triples, List.nodup_flatMap]
  refine ⟨fun x _ => ?_, ha.imp ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun y _ => hc.map (fun z w h => congrFun h 2), hb.imp ?_⟩
    intro y z hy
    apply List.disjoint_left.mpr
    rintro f hf hg
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf
    obtain ⟨v, _, he⟩ := List.mem_map.mp hg
    exact hy (congrFun he.symm 1)
  · intro x y hxy
    apply List.disjoint_left.mpr
    rintro f hf hg
    obtain ⟨u, _, hf⟩ := List.mem_flatMap.mp hf
    obtain ⟨v, _, hg⟩ := List.mem_flatMap.mp hg
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hf
    obtain ⟨b, _, he⟩ := List.mem_map.mp hg
    exact hxy (congrFun he.symm 0)

set_option maxRecDepth 4096 in
private theorem residues_nodup (dir : V3 ℤ) (c : C) : (F.residues dir c).Nodup := by
  unfold residues
  apply List.Nodup.map_on
  · intro s hs t ht h
    have hvalid (u : Fin 3 → Fin 4)
        (hu : u ∈ (triples (List.finRange 4) (List.finRange 4) (List.finRange 4)).filter
          (fun v => (List.finRange 3).all (fun x => decide (F.scaledResidue dir c v x % 4 = 0)))) :
        ∀ x, F.scaledResidue dir c u x % 4 = 0 :=
      fun x => of_decide_eq_true (List.all_eq_true.mp (List.mem_filter.mp hu).2 x (List.mem_finRange x))
    funext i
    apply Fin.ext
    have h₁ := F.dot_residue dir c s (hvalid s hs) i
    have h₂ := F.dot_residue dir c t (hvalid t ht) i
    rw [h] at h₁
    omega

  · exact (triples_nodup (List.nodup_finRange _) (List.nodup_finRange _) (List.nodup_finRange _)).filter _

set_option maxRecDepth 4096 in
private theorem boxPoints_nodup (dir : V3 ℤ) (c : C) (u : Fin 3 → ℕ)
    (short : ∀ i, -1000000 < dot (F.row c i) dir ∧ dot (F.row c i) dir < 1000000) :
    (F.boxPoints dir c u).Nodup := by
  let T := triples (List.range (u 0 + 1)) (List.range (u 1 + 1)) (List.range (u 2 + 1))
  change ((F.residues dir c).flatMap (fun a => T.map (fun e =>
    F.translate c (fun i => (e i : ℤ)) a))).Nodup
  rw [List.nodup_flatMap]
  change (∀ a ∈ F.residues dir c, (T.map fun e => F.translate c (fun i => (e i : ℤ)) a).Nodup) ∧
    List.Pairwise (fun a b => List.Disjoint
      (T.map fun e => F.translate c (fun i => (e i : ℤ)) a)
      (T.map fun e => F.translate c (fun i => (e i : ℤ)) b)) (F.residues dir c)
  rw [List.pairwise_iff_forall_sublist]
  have hcoeff (a : V3 ℤ) (ha : a ∈ F.residues dir c) (e : Fin 3 → ℕ) (i : Fin 3) :
      F.q dir c (F.translate c (fun j => (e j : ℤ)) a) i = e i := by
    obtain ⟨s, hs, rfl⟩ := (F.mem_residues dir c a).mp ha
    exact F.q_translate_residue dir c s hs short _ _
  have hEq (a b : V3 ℤ) (ha : a ∈ F.residues dir c) (hb : b ∈ F.residues dir c)
      (e g : Fin 3 → ℕ)
      (h : F.translate c (fun i => (e i : ℤ)) a = F.translate c (fun i => (g i : ℤ)) b) :
      e = g ∧ a = b := by
    have he : e = g := by
      funext i
      have h₁ := hcoeff a ha e i
      have h₂ := hcoeff b hb g i
      rw [h] at h₁
      omega
    subst g
    exact ⟨rfl, add_right_cancel h⟩
  refine ⟨fun a ha => ?_, ?_⟩
  · apply List.Nodup.map
    · intro e g he
      exact (hEq a a ha ha e g he).1
    · exact triples_nodup List.nodup_range List.nodup_range List.nodup_range
  · intro a b hs
    apply List.disjoint_left.mpr
    intro p hp hq
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨g, _, h⟩ := List.mem_map.mp hq
    have ha : a ∈ F.residues dir c := hs.subset (by simp)
    have hb : b ∈ F.residues dir c := hs.subset (by simp)
    have hne := (List.pairwise_iff_forall_sublist.mp (F.residues_nodup dir c)) hs
    exact hne (hEq a b ha hb e g h.symm).2

end Fan


set_option maxRecDepth 4096 in
private def factors {A : Type*} [Ring A] (x : A) (l : List ℕ) : A :=
  (l.map (fun k => 1 - x ^ k)).prod

set_option maxRecDepth 4096 in
private theorem factors_append {A : Type*} [Ring A] (x : A) (a b : List ℕ) :
    factors x (a ++ b) = factors x a * factors x b := by
  simp [factors]

set_option maxRecDepth 4096 in
private theorem factors_perm {A : Type*} [CommRing A] (x : A) {a b : List ℕ}
    (h : a.Perm b) : factors x a = factors x b :=
  (h.map _).prod_eq

namespace Fan

variable {C R : Type*} [DecidableEq R] (F : Fan C R)

set_option maxRecDepth 4096 in
private def boxVertices (dir : V3 ℤ) (c : C) (u : Fin 3 → ℕ) : List Vertex :=
  (F.boxPoints dir c u).flatMap (fun p => (List.finRange 48).map (fun i => (i, vecCell p)))

set_option maxRecDepth 4096 in
private theorem boxVertices_nodup (dir : V3 ℤ) (c : C) (u : Fin 3 → ℕ)
    (short : ∀ i, -1000000 < dot (F.row c i) dir ∧ dot (F.row c i) dir < 1000000) :
    (F.boxVertices dir c u).Nodup := by
  rw [boxVertices, List.nodup_flatMap]
  refine ⟨fun p _ => (List.nodup_finRange _).map (fun i j h => congrArg Prod.fst h),
    (F.boxPoints_nodup dir c u short).imp ?_⟩
  intro p p' hn
  apply List.disjoint_left.mpr
  intro v hv hv'
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
  obtain ⟨j, _, he⟩ := List.mem_map.mp hv'
  have hp := congrArg (fun v : Vertex => cellVec v.2) he.symm
  exact hn (by simpa only [cellVec_vecCell] using hp)

set_option maxRecDepth 4096 in
private theorem boxVertices_region (dir : V3 ℤ) (c : C) (u : Fin 3 → ℕ)
    (short : ∀ i, -1000000 < dot (F.row c i) dir ∧ dot (F.row c i) dir < 1000000) :
    {v | v ∈ F.boxVertices dir c u} = F.region dir c (fun i => (u i : ℤ)) := by
  ext v
  simp only [Set.mem_ofPred_eq, boxVertices, List.mem_flatMap, List.mem_map, region,
    List.mem_finRange, true_and, WithTop.coe_le_coe]
  constructor
  · rintro ⟨p, hp, i, rfl⟩
    rw [cellVec_vecCell]
    exact (F.mem_boxPoints dir c u p short).mp hp
  · intro hv
    exact ⟨cellVec v.2, (F.mem_boxPoints dir c u _ short).mpr hv,
      v.1, Prod.ext rfl (vecCell_cellVec v.2)⟩

set_option maxRecDepth 4096 in
private def boxEval {A : Type*} [Semiring A] (x : A)
    (dir : V3 ℤ) (table : Fin 48 → V3 ℤ → ℕ) (c : C) (u : Fin 3 → ℕ) : A :=
  ((F.boxPoints dir c u).map (fun p =>
    ((List.finRange 48).map (fun i => x ^ table i p)).sum)).sum

set_option maxRecDepth 4096 in
private theorem boxEval_eq [Fintype C] [Nonempty C]
    (dir : V3 ℤ) (L : R → ℕ) (table : Fin 48 → V3 ℤ → ℕ)
    (locate : V3 ℤ → C) (good : ∀ p, F.inTile dir (locate p) p)
    (short : ∀ c i, -1000000 < dot (F.row c i) dir ∧
      dot (F.row c i) dir < 1000000 ∧ dot (F.row c i) dir ≠ 0)
    (uniq : ∀ c d, (∀ i, F.key c i ∈ Set.range (F.key d)) → c = d)
    (c : C) (u : Fin 3 → ℕ) (hu : ∀ i, u i ≤ 2) :
    weightSeries (F.globalValue dir L table locate) (F.region dir c (fun i => (u i : ℤ))) =
      F.boxEval PowerSeries.X dir table c u := by
  let f := F.globalValue dir L table locate
  let W := F.boxPoints dir c u
  have hshort (i : Fin 3) : -1000000 < dot (F.row c i) dir ∧ dot (F.row c i) dir < 1000000 := ⟨(short c i).1, (short c i).2.1⟩
  rw [← F.boxVertices_region dir c u hshort, weightSeries_list _ _ (F.boxVertices_nodup dir c u hshort)]
  have hv (p : V3 ℤ) (hp : p ∈ W) (i : Fin 48) : f (i, vecCell p) = table i p := by
    have h := (F.mem_boxPoints dir c u p hshort).mp hp
    have hc := F.tile_unique short uniq (good p) h.1
    have hz (j : Fin 3) : F.excess dir c p j = 0 := by
      have hj := h.2 j
      have hj' := hu j
      unfold excess
      omega
    simp [f, globalValue, cellVec_vecCell, hc, tileValue, trim, hz]
  unfold boxVertices boxEval
  rw [List.map_flatMap]
  change (List.flatten _).sum = _
  rw [List.sum_flatten, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  change (List.map (fun v : Vertex => PowerSeries.X ^ f v) _).sum = _
  apply congrArg List.sum
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, hv p hp]

set_option maxRecDepth 4096 in
private def coneEval {A : Type*} [Ring A] (x : A)
    (dir : V3 ℤ) (L : R → ℕ) (table : Fin 48 → V3 ℤ → ℕ) (c : C) : A :=
  let x0 := x ^ L (F.key c 0)
  let x1 := x ^ L (F.key c 1)
  let x2 := x ^ L (F.key c 2)
  let region (a b d : ℕ) := F.boxEval x dir table c ![a,b,d]
  let step (a b : ℕ) := region a b 2 - x2 * region a b 1
  let step' (a : ℕ) := step a 2 - x1 * step a 1
  step' 2 - x0 * step' 1

set_option maxRecDepth 4096 in
private theorem coneEval_eq [Fintype C] [Nonempty C]
    (dir : V3 ℤ) (L : R → ℕ) (table : Fin 48 → V3 ℤ → ℕ)
    (locate : V3 ℤ → C) (good : ∀ p, F.inTile dir (locate p) p)
    (short : ∀ c i, -1000000 < dot (F.row c i) dir ∧
      dot (F.row c i) dir < 1000000 ∧ dot (F.row c i) dir ≠ 0)
    (uniq : ∀ c d, (∀ i, F.key c i ∈ Set.range (F.key d)) → c = d)
    (finite : ∀ n, {v | F.globalValue dir L table locate v = n}.Finite)
    (c : C) :
    factors PowerSeries.X [L (F.key c 0), L (F.key c 1), L (F.key c 2)] *
      weightSeries (F.globalValue dir L table locate) (F.region dir c (fun _ => ⊤)) =
      F.coneEval PowerSeries.X dir L table c := by
  let f := F.globalValue dir L table locate
  let P := PowerSeries ℤ
  let x (i : Fin 3) : P := PowerSeries.X ^ L (F.key c i)
  let w (a b d : WithTop ℤ) := weightSeries f (F.region dir c ![a,b,d])
  have update (a b d k : WithTop ℤ) (i : Fin 3) :
      Function.update (![a,b,d] : Fin 3 → WithTop ℤ) i k =
        ![if i = 0 then k else a, if i = 1 then k else b, if i = 2 then k else d] := by
    funext j
    fin_cases i <;> fin_cases j <;> rfl
  have h0 : (1 - x 0) * w ⊤ ⊤ ⊤ = w (↑(2 : ℤ)) ⊤ ⊤ - x 0 * w (↑(1 : ℤ)) ⊤ ⊤ := by
    simpa only [w, x, update, ite_true, if_neg (show (0 : Fin 3) ≠ 1 by decide),
      if_neg (show (0 : Fin 3) ≠ 2 by decide)] using
      F.region_step dir L table locate good short uniq finite c 0 ![⊤,⊤,⊤] rfl
  have h1 (a : WithTop ℤ) :
      (1 - x 1) * w a ⊤ ⊤ = w a (↑(2 : ℤ)) ⊤ - x 1 * w a (↑(1 : ℤ)) ⊤ := by
    simpa only [w, x, update, ite_true,
      if_neg (show (1 : Fin 3) ≠ 0 by decide), if_neg (show (1 : Fin 3) ≠ 2 by decide)] using
      F.region_step dir L table locate good short uniq finite c 1 ![a,⊤,⊤] rfl
  have h2 (a b : WithTop ℤ) :
      (1 - x 2) * w a b ⊤ = w a b (↑(2 : ℤ)) - x 2 * w a b (↑(1 : ℤ)) := by
    simpa only [w, x, update, ite_true,
      if_neg (show (2 : Fin 3) ≠ 0 by decide), if_neg (show (2 : Fin 3) ≠ 1 by decide)] using
      F.region_step dir L table locate good short uniq finite c 2 ![a,b,⊤] rfl
  have finish (a b d : ℕ) (ha : a ≤ 2) (hb : b ≤ 2) (hd : d ≤ 2) :
      w (a : ℤ) (b : ℤ) (d : ℤ) = F.boxEval PowerSeries.X dir table c ![a,b,d] := by
    have he : (![((a : ℤ) : WithTop ℤ), ((b : ℤ) : WithTop ℤ), ((d : ℤ) : WithTop ℤ)] :
        Fin 3 → WithTop ℤ) = fun i => (((![a,b,d] : Fin 3 → ℕ) i : ℤ) : WithTop ℤ) := by
      funext i
      fin_cases i <;> rfl
    unfold w
    rw [he]
    exact F.boxEval_eq dir L table locate good short uniq c _ (fun i => by
      fin_cases i
      · exact ha
      · exact hb
      · exact hd)
  have htop : (![⊤,⊤,⊤] : Fin 3 → WithTop ℤ) = fun _ => ⊤ := by
    funext i
    fin_cases i <;> rfl
  rw [← htop]
  change factors PowerSeries.X _ * w ⊤ ⊤ ⊤ = _
  have hr :
      ((1 - x 0) * ((1 - x 1) * (1 - x 2))) * w ⊤ ⊤ ⊤ =
        ((w (↑(2 : ℤ)) (↑(2 : ℤ)) (↑(2 : ℤ)) - x 2 * w (↑(2 : ℤ)) (↑(2 : ℤ)) (↑(1 : ℤ))) - x 1 * (w (↑(2 : ℤ)) (↑(1 : ℤ)) (↑(2 : ℤ)) - x 2 * w (↑(2 : ℤ)) (↑(1 : ℤ)) (↑(1 : ℤ)))) -
          x 0 * ((w (↑(1 : ℤ)) (↑(2 : ℤ)) (↑(2 : ℤ)) - x 2 * w (↑(1 : ℤ)) (↑(2 : ℤ)) (↑(1 : ℤ))) - x 1 * (w (↑(1 : ℤ)) (↑(1 : ℤ)) (↑(2 : ℤ)) - x 2 * w (↑(1 : ℤ)) (↑(1 : ℤ)) (↑(1 : ℤ)))) := by
    calc
      _ = (1 - x 2) * ((1 - x 1) * ((1 - x 0) * w ⊤ ⊤ ⊤)) := by ring
      _ = _ := by
        rw [h0, mul_sub, ← mul_assoc (1 - x 1) (x 0), mul_comm (1 - x 1) (x 0), mul_assoc,
          h1, h1, mul_sub, ← mul_assoc (1 - x 2) (x 0), mul_comm (1 - x 2) (x 0), mul_assoc]
        simp only [mul_sub]
        rw [← mul_assoc (1 - x 2) (x 1), mul_comm (1 - x 2) (x 1), mul_assoc,
          ← mul_assoc (1 - x 2) (x 1), mul_comm (1 - x 2) (x 1), mul_assoc]
        rw [h2, h2, h2, h2]
        ring
  simp only [factors, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  unfold coneEval
  rw [hr]
  have h111 := finish 1 1 1 (by decide) (by decide) (by decide)
  change w (↑(1 : ℤ)) (↑(1 : ℤ)) (↑(1 : ℤ)) = _ at h111
  have h112 := finish 1 1 2 (by decide) (by decide) (by decide)
  change w (↑(1 : ℤ)) (↑(1 : ℤ)) (↑(2 : ℤ)) = _ at h112
  have h121 := finish 1 2 1 (by decide) (by decide) (by decide)
  change w (↑(1 : ℤ)) (↑(2 : ℤ)) (↑(1 : ℤ)) = _ at h121
  have h122 := finish 1 2 2 (by decide) (by decide) (by decide)
  change w (↑(1 : ℤ)) (↑(2 : ℤ)) (↑(2 : ℤ)) = _ at h122
  have h211 := finish 2 1 1 (by decide) (by decide) (by decide)
  change w (↑(2 : ℤ)) (↑(1 : ℤ)) (↑(1 : ℤ)) = _ at h211
  have h212 := finish 2 1 2 (by decide) (by decide) (by decide)
  change w (↑(2 : ℤ)) (↑(1 : ℤ)) (↑(2 : ℤ)) = _ at h212
  have h221 := finish 2 2 1 (by decide) (by decide) (by decide)
  change w (↑(2 : ℤ)) (↑(2 : ℤ)) (↑(1 : ℤ)) = _ at h221
  have h222 := finish 2 2 2 (by decide) (by decide) (by decide)
  change w (↑(2 : ℤ)) (↑(2 : ℤ)) (↑(2 : ℤ)) = _ at h222
  rw [h111, h112, h121, h122, h211, h212, h221, h222]

end Fan


set_option maxRecDepth 4096 in
private theorem levels_finite (f : Vertex → ℕ) (h : ∀ v, BellmanAt bar origin f v) :
    ∀ n, {v | f v = n}.Finite := by
  have walks (n : ℕ) (v : Vertex) (hv : f v = n) : v ∈ walkBall bar origin n := by
    induction n generalizing v with
    | zero =>
      by_cases he : v = origin
      · subst v; exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · obtain ⟨w, _, hw⟩ := (h v).2 he
        omega
    | succ n ih =>
      by_cases he : v = origin
      · subst v; exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · obtain ⟨w, ha, hw⟩ := (h v).2 he
        obtain ⟨p, hp⟩ := ih w (by omega)
        exact ⟨p.concat ha.symm, by simp [hp]⟩
  intro n
  apply (walkBall_finite bar (fun v => ?_) origin n).subset (fun v hv => walks n v hv)
  classical
  have he : bar.neighborSet v = ↑(neighborList v).toFinset := by
    ext w
    simp [neighborList_spec]
  rw [he]
  exact Finset.finite_toSet _

namespace Fan

variable {C R : Type*} [DecidableEq R] (F : Fan C R)

set_option maxRecDepth 4096 in
private theorem allRegions [Fintype C] [Nonempty C]
    (dir : V3 ℤ) (L : R → ℕ) (table : Fin 48 → V3 ℤ → ℕ)
    (locate : V3 ℤ → C) (good : ∀ p, F.inTile dir (locate p) p)
    (short : ∀ c i, -1000000 < dot (F.row c i) dir ∧
      dot (F.row c i) dir < 1000000 ∧ dot (F.row c i) dir ≠ 0)
    (uniq : ∀ c d, (∀ i, F.key c i ∈ Set.range (F.key d)) → c = d)
    (finite : ∀ n, {v | F.globalValue dir L table locate v = n}.Finite) :
    weightSeries (F.globalValue dir L table locate) Set.univ =
      ∑ c, weightSeries (F.globalValue dir L table locate) (F.region dir c (fun _ => ⊤)) := by
  have hc : (⋃ c, F.region dir c (fun _ => ⊤)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    exact Set.mem_iUnion.mpr ⟨locate (cellVec v.2), good _, fun _ => le_top⟩
  rw [← hc]
  apply weightSeries_iUnion _ _ _ finite
  intro c d hcd
  apply Set.disjoint_left.mpr
  intro v ha hb
  exact hcd (F.tile_unique short uniq ha.1 hb.1)

set_option maxRecDepth 4096 in
private theorem allConeEval [Fintype C] [Nonempty C]
    (dir : V3 ℤ) (L : R → ℕ) (table : Fin 48 → V3 ℤ → ℕ)
    (locate : V3 ℤ → C) (good : ∀ p, F.inTile dir (locate p) p)
    (short : ∀ c i, -1000000 < dot (F.row c i) dir ∧
      dot (F.row c i) dir < 1000000 ∧ dot (F.row c i) dir ≠ 0)
    (uniq : ∀ c d, (∀ i, F.key c i ∈ Set.range (F.key d)) → c = d)
    (finite : ∀ n, {v | F.globalValue dir L table locate v = n}.Finite)
    (master : List ℕ) (cofactor : C → List ℕ)
    (split : ∀ c, master.Perm (cofactor c ++ [L (F.key c 0), L (F.key c 1), L (F.key c 2)])) :
    weightSeries (F.globalValue dir L table locate) Set.univ * factors PowerSeries.X master =
      ∑ c, factors PowerSeries.X (cofactor c) * F.coneEval PowerSeries.X dir L table c := by
  rw [F.allRegions dir L table locate good short uniq finite, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  rw [factors_perm PowerSeries.X (split c), factors_append, mul_comm _ (factors _ _ * factors _ _),
    mul_assoc, F.coneEval_eq dir L table locate good short uniq finite]

end Fan

set_option maxRecDepth 4096 in
private theorem factors_nonzero {l : List ℕ} (h : ∀ k ∈ l, 0 < k) :
    factors (PowerSeries.X : PowerSeries ℤ) l ≠ 0 := by
  have hh (k : ℕ) (hk : 0 < k) :
      PowerSeries.constantCoeff (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [Nat.ne_of_gt hk]
  induction l with
  | nil => simp [factors]
  | cons k ks ih =>
    change (1 - (PowerSeries.X : PowerSeries ℤ) ^ k) * factors PowerSeries.X ks ≠ 0
    refine mul_ne_zero (fun e => ?_) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))
    have he := hh k (h k (List.mem_cons_self ..))
    rw [e, map_zero] at he
    exact zero_ne_one he


set_option maxRecDepth 4096 in
private def evalList {A : Type*} [Ring A] (C : ℤ → A) (x : A) : List ℤ → A
  | [] => 0
  | a :: as => C a + x * evalList C x as

set_option maxRecDepth 4096 in
private theorem coeff_evalList (l : List ℤ) (n : ℕ) :
    (evalList Polynomial.C (Polynomial.X : Polynomial ℤ) l).coeff n = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp [evalList]
  | cons a l ih =>
    cases n with
    | zero => simp [evalList]
    | succ n =>
      simp only [evalList, Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C,
        if_neg (Nat.succ_ne_zero n), zero_add, ih, List.getD_cons_succ]

set_option maxRecDepth 4096 in
private theorem series_evalList (l : List ℤ) :
    ((evalList Polynomial.C (Polynomial.X : Polynomial ℤ) l : Polynomial ℤ) : PowerSeries ℤ) = listSeries l := by
  ext n
  simp [coeff_evalList, listSeries]

set_option maxRecDepth 4096 in
private theorem map_evalList {A B : Type*} [Ring A] [Ring B]
    (m : A →+* B) (C : ℤ → A) (x : A) (l : List ℤ) :
    m (evalList C x l) = evalList (m ∘ C) (m x) l := by
  induction l with
  | nil => simp [evalList]
  | cons a l ih => simp [evalList, ih]

set_option maxRecDepth 4096 in
private theorem map_factors {A B : Type*} [Ring A] [Ring B]
    (m : A →+* B) (x : A) (l : List ℕ) :
    m (factors x l) = factors (m x) l := by
  simp [factors, List.map_map, map_list_prod, Function.comp_def]

namespace Fan

variable {C R : Type*} [DecidableEq R] (F : Fan C R)

set_option maxRecDepth 4096 in
private theorem map_boxEval {A B : Type*} [Semiring A] [Semiring B]
    (m : A →+* B) (x : A) (dir : V3 ℤ) (table : Fin 48 → V3 ℤ → ℕ) (c : C)
    (u : Fin 3 → ℕ) :
    m (F.boxEval x dir table c u) = F.boxEval (m x) dir table c u := by
  simp only [boxEval, map_list_sum, List.map_map, Function.comp_def, map_pow]

set_option maxRecDepth 4096 in
private theorem map_coneEval {A B : Type*} [Ring A] [Ring B]
    (m : A →+* B) (x : A) (dir : V3 ℤ) (L : R → ℕ) (table : Fin 48 → V3 ℤ → ℕ) (c : C) :
    m (F.coneEval x dir L table c) = F.coneEval (m x) dir L table c := by
  simp only [coneEval, map_sub, map_mul, map_pow, F.map_boxEval]

end Fan

set_option maxRecDepth 4096 in
private theorem poly_eq_of_eval_eq {B : ℤ} (hB : 0 < B) (p q : Polynomial ℤ)
    (hb : ∀ n, -B < p.coeff n - q.coeff n ∧ p.coeff n - q.coeff n < B)
    (he : p.eval B = q.eval B) : p = q := by
  have aux (r : Polynomial ℤ) (h : r.eval B = 0)
      (hr : ∀ n, -B < r.coeff n ∧ r.coeff n < B) (n : ℕ) : r.coeff n = 0 := by
    induction n generalizing r with
    | zero =>
      have hz := congrArg (Polynomial.eval B) (Polynomial.X_mul_divX_add r)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, h] at hz
      have hd : B ∣ r.coeff 0 := ⟨-(r.divX.eval B), by linear_combination hz⟩
      exact Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr (hr 0))
    | succ n ih =>
      have hz := congrArg (Polynomial.eval B) (Polynomial.X_mul_divX_add r)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, h] at hz
      have hd : B ∣ r.coeff 0 := ⟨-(r.divX.eval B), by linear_combination hz⟩
      have hc : r.coeff 0 = 0 := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.mpr (hr 0))
      rw [hc, add_zero, mul_eq_zero] at hz
      simpa only [Polynomial.coeff_divX, Nat.succ_eq_add_one] using
        ih r.divX (hz.resolve_left (ne_of_gt hB)) (by simpa only [Polynomial.coeff_divX] using fun j => hr (j + 1))
  ext n
  have hx := aux (p - q) (by simp [he]) (by simpa using hb) n
  simpa [sub_eq_zero] using hx


private def innerIndices (u : Fin 48) := (neighborIndices u).filter (fun a => a.2 == 6)

private def outerIndices (u : Fin 48) := (neighborIndices u).filter (fun a => a.2 != 6)

private def checkLabel (r : ℕ × ℕ) (u : Fin 48) : Bool :=
  let ds := (innerIndices u).map (fun a => patternDist r a.1 + 1)
  ds.all (fun v => decide (patternDist r u ≤ v)) &&
    (internalDown r u == ds.any (fun v => decide (patternDist r u = v))) &&
    (decide (21 ≤ u.val) || decide (u = 4) || internalDown r u)

private theorem checkLabel_spec (k : Fin 282) (u : Fin 48)
    (h : checkLabel (patternRow k) u = true) :
    (∀ a ∈ innerIndices u, patternDist (patternRow k) u ≤ patternDist (patternRow k) a.1 + 1) ∧
      (internalDown (patternRow k) u = true ↔
        ∃ a ∈ innerIndices u, patternDist (patternRow k) u = patternDist (patternRow k) a.1 + 1) ∧
      (u.val < 21 → u ≠ 4 → internalDown (patternRow k) u = true) := by
  simp only [checkLabel, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨fun a ha => of_decide_eq_true (h.1.1 _ (List.mem_map_of_mem ha)), ?_, ?_⟩
  · rw [h.1.2, List.any_eq_true]
    simp only [List.mem_map, decide_eq_true_eq]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, he⟩ => ⟨a, ha, he⟩, fun ⟨a, ha, he⟩ => ⟨_, ⟨a, ha, rfl⟩, he⟩⟩
  · intro hl hn
    rcases h.2 with (hle | he) | hs
    · exact (Nat.not_le_of_lt hl (of_decide_eq_true hle)).elim
    · exact (hn (of_decide_eq_true he)).elim
    · exact hs

private def checkPattern (k : Fin 282) : Bool := allFin 48 (checkLabel (patternRow k))

set_option maxHeartbeats 0 in
private theorem earlyOuter (u : Fin 48) (h : u.val < 21) : outerIndices u = [] := by
  have H : allFin 48 (fun u => !decide (u.val < 21) || decide (outerIndices u = [])) = true := by
    decide +kernel
  simpa [h] using allFin_eq.mp H u

private def lateLabels : List (Fin 48) := (List.finRange 48).drop 21

private theorem mem_lateLabels (u : Fin 48) (hu : 21 ≤ u.val) : u ∈ lateLabels := by
  apply List.mem_iff_getElem.mpr
  have hi : u.val - 21 < lateLabels.length := by simp [lateLabels]; omega
  refine ⟨u.val - 21, hi, ?_⟩
  simp only [lateLabels, List.getElem_drop, List.getElem_finRange]
  apply Fin.ext
  change 21 + (u.val - 21) = u.val
  omega

private def dataRow (d : ℕ × ℕ) : (ℕ × ℕ) × ℕ :=
  (patternRow (patternId d.1), d.1 / 282 + d.2)

private def rowDistance (r : (ℕ × ℕ) × ℕ) (u : Fin 48) :=
  patternDist r.1 u + r.2

private theorem rowDistance_eq (d : ℕ × ℕ) (u : Fin 48) :
    rowDistance (dataRow d) u = readData d u := by simp only [rowDistance, dataRow, readData, add_assoc]

private def checkRows (p : V3 ℤ) (curr : (ℕ × ℕ) × ℕ)
    (near : List ((ℕ × ℕ) × ℕ)) : Bool :=
  (internalDown curr.1 4 || allFin 3 (fun i => decide (p i = 0))) &&
  lateLabels.all (fun u =>
    let h := rowDistance curr u
    let values := (outerIndices u).map fun a => rowDistance (near.getD a.2.val ((0, 0), 0)) a.1 + 1
    values.all (fun v => decide (h ≤ v)) &&
      (internalDown curr.1 u || values.any (fun v => decide (h = v))))

private def checkReduced (p : V3 ℤ) : Bool :=
  let curr := dataRow (fastData (fastLocate p) p)
  let near := (List.finRange 13).map (fun i =>
    let w := p + offsets.getD i.val 0
    dataRow (fastData (fastLocate w) w))
  checkRows p curr near

private theorem offsets_center : offsets.getD 6 0 = 0 := by
  funext i
  fin_cases i <;> rfl

private theorem checkReduced_spec
    (patterns : ∀ k, checkPattern k = true)
    (p : V3 ℤ) (h : checkReduced p = true) : checkPoint p = true := by
  let curr := dataRow (fastData (fastLocate p) p)
  let near := (List.finRange 13).map (fun i =>
    let w := p + offsets.getD i.val 0
    dataRow (fastData (fastLocate w) w))
  let values (u : Fin 48) := (outerIndices u).map fun a =>
    rowDistance (near.getD a.2.val ((0, 0), 0)) a.1 + 1
  change ((internalDown curr.1 4 || allFin 3 (fun i => decide (p i = 0))) &&
     lateLabels.all (fun u => (values u).all (fun v => decide (rowDistance curr u ≤ v)) &&
        (internalDown curr.1 u || (values u).any (fun v => decide (rowDistance curr u = v))))) =
      true at h
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  have hc : rowDistance curr = readData (fastData (fastLocate p) p) := by
    funext i
    exact rowDistance_eq _ _
  let actual (a : Fin 48 × Fin 13) := readData (((List.finRange 13).map (fun i =>
    let w := p + offsets.getD i.val 0
    fastData (fastLocate w) w)).getD a.2.val (0, 0)) a.1 + 1
  have he (a : Fin 48 × Fin 13) :
      rowDistance (near.getD a.2.val ((0, 0), 0)) a.1 + 1 = actual a := by
    have ha := a.2.isLt
    have hlen : a.2.val < near.length := by simpa [near] using ha
    have hlen' : a.2.val < ((List.finRange 13).map (fun i =>
        let w := p + offsets.getD i.val 0
        fastData (fastLocate w) w)).length := by simpa using ha
    unfold actual
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen', Option.getD_some]
    dsimp only [near]
    rw [List.getElem_map, List.getElem_finRange, List.getElem_map,
      List.getElem_finRange, rowDistance_eq]
  have hi (a : Fin 48 × Fin 13) (ha : a.2 = 6) :
      actual a = rowDistance curr a.1 + 1 := by
    unfold actual
    rw [ha]
    rw [hc]
    have hlen' : (6 : Fin 13).val < ((List.finRange 13).map (fun i =>
        let w := p + offsets.getD i.val 0
        fastData (fastLocate w) w)).length := by simp
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen', Option.getD_some, List.getElem_map,
      List.getElem_finRange]
    change readData (fastData (fastLocate (p + offsets.getD 6 0))
      (p + offsets.getD 6 0)) a.1 + 1 = readData (fastData (fastLocate p) p) a.1 + 1
    rw [offsets_center, add_zero]
  apply allFin_eq.mpr
  intro u
  have H := checkLabel_spec (patternId (fastData (fastLocate p) p).1) u
    (allFin_eq.mp (patterns _) u)
  change (∀ a ∈ innerIndices u, patternDist curr.1 u ≤ patternDist curr.1 a.1 + 1) ∧
      (internalDown curr.1 u = true ↔
        ∃ a ∈ innerIndices u, patternDist curr.1 u = patternDist curr.1 a.1 + 1) ∧
      (u.val < 21 → u ≠ 4 → internalDown curr.1 u = true) at H
  change ((List.map actual (neighborIndices u)).all (fun v => decide (readData _ u ≤ v)) &&
    ((decide (u = 4) && allFin 3 (fun i => decide (p i = 0))) ||
      (List.map actual (neighborIndices u)).any (fun v => decide (readData _ u = v)))) = true
  rw [← hc, Bool.and_eq_true, Bool.or_eq_true]
  have hlate (hu : 21 ≤ u.val) :
      (values u).all (fun v => decide (rowDistance curr u ≤ v)) = true ∧
      (internalDown curr.1 u || (values u).any (fun v => decide (rowDistance curr u = v))) = true := by
    have hh := List.all_eq_true.mp h.2 u (mem_lateLabels u hu)
    rwa [Bool.and_eq_true] at hh
  constructor
  · apply List.all_eq_true.mpr
    intro v hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
    apply decide_eq_true
    by_cases hs : a.2 = 6
    · rw [hi a hs]
      have hh := H.1 a (List.mem_filter.mpr ⟨ha, beq_iff_eq.mpr hs⟩)
      unfold rowDistance
      omega
    · have ho : a ∈ outerIndices u := List.mem_filter.mpr ⟨ha, by simpa using hs⟩
      have hu : 21 ≤ u.val := by
        by_contra! hu
        rw [earlyOuter u hu] at ho
        exact List.not_mem_nil ho
      rw [← he]
      exact of_decide_eq_true (List.all_eq_true.mp (hlate hu).1 _ (List.mem_map_of_mem ho))
  · have desc (hh : internalDown curr.1 u = true) :
        (List.map actual (neighborIndices u)).any (fun v => decide (rowDistance curr u = v)) = true := by
      obtain ⟨a, ha, heq⟩ := H.2.1.mp hh
      refine List.any_eq_true.mpr ⟨actual a, List.mem_map_of_mem (List.mem_filter.mp ha).1, ?_⟩
      apply decide_eq_true
      rw [hi a (beq_iff_eq.mp (List.mem_filter.mp ha).2)]
      unfold rowDistance
      omega
    by_cases hl : 21 ≤ u.val
    · right
      have hd := (hlate hl).2
      rw [Bool.or_eq_true] at hd
      rcases hd with hd | hd
      · exact desc hd
      · obtain ⟨_, hv, heq⟩ := List.any_eq_true.mp hd
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
        refine List.any_eq_true.mpr ⟨actual a, List.mem_map_of_mem (List.mem_filter.mp ha).1, ?_⟩
        rw [← he]
        exact heq
    · by_cases hu : u = 4
      · subst u
        rcases h.1 with hd | hp
        · exact Or.inr (desc hd)
        · exact Or.inl (by simpa using hp)
      · exact Or.inr (desc (H.2.2 (Nat.lt_of_not_ge hl) hu))


private def combineData (d : ℕ × ℕ) := d.1 + 282 * d.2

private theorem dataRow_combine (d : ℕ × ℕ) :
    dataRow (combineData d, 0) = dataRow d := by
  simp [dataRow, patternId, combineData, Nat.add_mul_div_left _ _ (by decide : 0 < 282)]

private def withNat {A : Type*} (n : ℕ) (f : ℕ → A) : A :=
  match n with
  | 0 => f 0
  | n + 1 => f (n + 1)

private theorem withNat_eq {A : Type*} (n : ℕ) (f : ℕ → A) : withNat n f = f n := by cases n <;> rfl

private def withInt {A : Type*} (n : ℤ) (f : ℤ → A) : A :=
  match n with
  | .ofNat n => withNat n (fun m => f (.ofNat m))
  | .negSucc n => withNat n (fun m => f (.negSucc m))

private theorem withInt_eq {A : Type*} (n : ℤ) (f : ℤ → A) : withInt n f = f n := by
  cases n <;> simp [withInt, withNat_eq]

private def withPoint (p : V3 ℤ) (f : V3 ℤ → Bool) : Bool :=
  withInt (p 0) fun x => withInt (p 1) fun y => withInt (p 2) fun z => f (v3 x y z)

private theorem withPoint_eq (p : V3 ℤ) (f : V3 ℤ → Bool) : withPoint p f = f p := by
  have h : v3 (p 0) (p 1) (p 2) = p := by funext i; fin_cases i <;> rfl
  simp [withPoint, withInt_eq, h]

private theorem fastTile_iff_fastQ (c : Fin 128) (p : V3 ℤ) :
    fastTile c p = true ↔ ∀ i, 0 ≤ fastQ c p i := by
  simp only [fastTile, allFin_eq, decide_eq_true_eq, fastQ]
  constructor <;> intro h i <;> specialize h i <;> omega

private def fastDataExcess (c : Fin 128) (p : V3 ℤ) (e0 e1 e2 : ℕ) : ℕ × ℕ :=
  let r (i : Fin 3) := indexedKeys c i
  let b := p - ((e0 : ℤ) • rayCell (r 0) + (e1 : ℤ) • rayCell (r 1) + (e2 : ℤ) • rayCell (r 2))
  (anchorWord b, e0 * rayLength (r 0) + e1 * rayLength (r 1) + e2 * rayLength (r 2))

private def testProfile (p : V3 ℤ) (t : ℕ) (c : Fin 128) : Bool :=
  t == 0 || withPoint p fun p =>
    withInt (fastQ c p 0) fun q0 =>
    withInt (fastQ c p 1) fun q1 =>
    withInt (fastQ c p 2) fun q2 =>
      decide (0 ≤ q0) && decide (0 ≤ q1) && decide (0 ≤ q2) &&
      withNat (q0 - 2).toNat (fun e0 => withNat (q1 - 2).toNat (fun e1 =>
        withNat (q2 - 2).toNat (fun e2 => t == combineData (fastDataExcess c p e0 e1 e2))))

private theorem testProfile_spec (p : V3 ℤ) (t : ℕ) (c : Fin 128) (hn : t ≠ 0)
    (h : testProfile p t c = true) :
    dataRow (t, 0) = dataRow (fastData (fastLocate p) p) := by
  simp only [testProfile, Bool.or_eq_true, beq_iff_eq, withPoint_eq, withInt_eq,
    withNat_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, ht⟩ := h.resolve_left hn
  have hq : ∀ i, 0 ≤ fastQ c p i := by intro i; fin_cases i <;> assumption
  have htile := (fastTile_spec allConeChecks c p).mp ((fastTile_iff_fastQ c p).mpr hq)
  have he := (concreteFan allConeChecks).tile_unique
    (concreteShort allConeChecks) (concreteUnique allConeChecks) htile (fastGood allConeChecks p)
  rw [← he, ht, dataRow_combine]
  rfl

private def testRun (x y : ℤ) (r : ProfileRun) : Bool :=
  (List.range r.size).all fun i =>
    withNat (runWord r i) fun t =>
      withInt (r.start + (i : ℤ)) fun z =>
        testProfile (v3 x y z) t (guessCone (v3 x y z))

private def testSlice (x : ℤ) : Bool :=
  allFin 67 fun y =>
    let y' := (y.val : ℤ) - 33
    (profileRuns x y').all (testRun x y')

private theorem lookupRuns_mem (rs : List ProfileRun) (z : ℤ) (h : lookupRuns rs z ≠ 0) :
    ∃ r ∈ rs, r.lookup z = lookupRuns rs z := by
  induction rs with
  | nil => exact (h rfl).elim
  | cons r rs ih =>
    simp only [lookupRuns] at h ⊢
    split
    · rename_i he
      rw [if_pos he] at h
      obtain ⟨s, hs, hf⟩ := ih h
      exact ⟨s, List.mem_cons_of_mem _ hs, hf⟩
    · exact ⟨r, List.mem_cons_self .., rfl⟩

private theorem profile_verified (slices : ∀ x : Fin 83, testSlice ((x.val : ℤ) - 41) = true)
    (p : V3 ℤ) (hp : anchorWord p ≠ 0) :
    dataRow (anchorWord p, 0) = dataRow (fastData (fastLocate p) p) := by
  have h := hp
  unfold anchorWord profileRuns at h
  split at h
  next hxy =>
    obtain ⟨hx, hx', hy, hy'⟩ := hxy
    let x : Fin 83 := ⟨(p 0 + 41).toNat, by omega⟩
    let y : Fin 67 := ⟨(p 1 + 33).toNat, by omega⟩
    have ex : (x.val : ℤ) - 41 = p 0 := by dsimp [x]; omega
    have ey : (y.val : ℤ) - 33 = p 1 := by dsimp [y]; omega
    have hh := slices x
    rw [ex] at hh
    have hr := allFin_eq.mp hh y
    rw [ey] at hr
    unfold anchorWord at hp ⊢
    obtain ⟨r, hmem, ht⟩ := lookupRuns_mem _ _ hp
    have hh := List.all_eq_true.mp hr r hmem
    by_cases hz : r.start ≤ p 2 ∧ p 2 < r.start + (r.size : ℤ)
    ·
      let j : ℕ := (p 2 - r.start).toNat
      have hj : j < r.size := by dsimp [j]; omega
      have eq : r.start + (j : ℤ) = p 2 := by dsimp [j]; omega
      have ep : v3 (p 0) (p 1) (p 2) = p := by funext i; fin_cases i <;> rfl
      have hv := List.all_eq_true.mp hh j (List.mem_range.mpr hj)
      simp only [withNat_eq, withInt_eq, eq, ep] at hv
      rw [← ht]
      have hh0 : r.lookup (p 2) ≠ 0 := by rw [ht]; exact hp
      apply testProfile_spec _ _ (guessCone p) hh0
      unfold ProfileRun.lookup
      rw [if_pos hz]
      exact hv
    · simp [ProfileRun.lookup, hz] at ht
      exact (hp ht.symm).elim
  next => exact (h rfl).elim

private def checkCachedPoint (p : V3 ℤ) : Bool :=
  let t := anchorWord p
  let near := (List.finRange 13).map (fun i => anchorWord (p + offsets.getD i.val 0))
  (t != 0) && near.all (fun w => w != 0) && checkRows p (dataRow (t, 0)) (near.map fun w => dataRow (w, 0))

private theorem checkCachedPoint_spec
    (cert : ∀ p, anchorWord p ≠ 0 → dataRow (anchorWord p, 0) = dataRow (fastData (fastLocate p) p))
    (p : V3 ℤ) (h : checkCachedPoint p = true) : checkReduced p = true := by
  let near := (List.finRange 13).map (fun i => anchorWord (p + offsets.getD i.val 0))
  change ((anchorWord p != 0) && near.all (fun w => w != 0) &&
    checkRows p (dataRow (anchorWord p, 0)) (near.map fun w => dataRow (w, 0))) = true at h
  simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at h
  rw [cert _ h.1.1, List.map_map] at h
  unfold checkReduced
  convert h.2 using 2
  apply List.map_congr_left
  intro i hi
  exact (cert _ (h.1.2 _ (List.mem_map_of_mem hi))).symm

private def withRow (t : ℕ) (k : ((ℕ × ℕ) × ℕ) → Bool) : Bool :=
  withNat t fun w =>
    if w = 0 then false else
      let d := dataRow (w, 0)
      withNat d.1.1 fun a => withNat d.1.2 fun b => withNat d.2 fun c => k ((a, b), c)

private theorem withRow_eq (t : ℕ) (k : ((ℕ × ℕ) × ℕ) → Bool) :
    withRow t k = ((t != 0) && k (dataRow (t, 0))) := by
  by_cases h : t = 0 <;> simp [withRow, withNat_eq, h]

private def withRows (words : List ℕ) (k : List ((ℕ × ℕ) × ℕ) → Bool) : Bool :=
  match words with
  | [] => k []
  | w :: ws => withRow w (fun row => withRows ws (fun rs => k (row :: rs)))

private theorem withRows_eq (words : List ℕ) (k : List ((ℕ × ℕ) × ℕ) → Bool) :
    withRows words k = (words.all (fun w => w != 0) && k (words.map fun w => dataRow (w, 0))) := by
  induction words generalizing k with
  | nil => simp [withRows]
  | cons w ws ih => simp [withRows, withRow_eq, ih, Bool.and_assoc]

private abbrev NearLine := List ProfileRun × ℤ

private def nearLine (x y : ℤ) (i : Fin 13) : NearLine :=
  let d := offsets.getD i.val 0
  (profileRuns (x + d 0) (y + d 1), d 2)

private def withProfileRuns (runs : List ProfileRun) (k : List ProfileRun → Bool) : Bool :=
  match runs with
  | [] => k []
  | r :: rs => k (r :: rs)

private theorem withProfileRuns_eq (runs : List ProfileRun) (k : List ProfileRun → Bool) :
    withProfileRuns runs k = k runs := by cases runs <;> rfl

private def withNearLines (x y : ℤ) (is : List (Fin 13)) (k : List NearLine → Bool) : Bool :=
  match is with
  | [] => k []
  | i :: is =>
    withProfileRuns (nearLine x y i).1 fun runs =>
      withInt (nearLine x y i).2 fun dz =>
        withNearLines x y is (fun rest => k ((runs, dz) :: rest))

private theorem withNearLines_eq (x y : ℤ) (is : List (Fin 13)) (k : List NearLine → Bool) :
    withNearLines x y is k = k (is.map (nearLine x y)) := by
  induction is generalizing k with
  | nil => rfl
  | cons i is ih => simp [withNearLines, withProfileRuns_eq, withInt_eq, ih]

private def checkLinePoint (r : ProfileRun) (x y z : ℤ) (ns : List NearLine) : Bool :=
  withRow (r.lookup z) fun current =>
    withRows (ns.map (fun (rs, dz) => lookupRuns rs (z + dz))) (checkRows (v3 x y z) current)

private theorem checkLinePoint_eq (r : ProfileRun) (x y z : ℤ) (hr : profileRuns x y = [r]) :
    checkLinePoint r x y z ((List.finRange 13).map (nearLine x y)) =
      checkCachedPoint (v3 x y z) := by
  have hc : anchorWord (v3 x y z) = r.lookup z := by
    change lookupRuns (profileRuns x y) z = r.lookup z
    rw [hr]
    simp only [lookupRuns]
    split
    · simp [*]
    · rfl
  have hn : ((List.finRange 13).map (nearLine x y)).map
      (fun (rs, dz) => lookupRuns rs (z + dz)) =
      (List.finRange 13).map (fun i => anchorWord (v3 x y z + offsets.getD i.val 0)) := by
    rw [List.map_map]
    rfl
  simp only [checkLinePoint, checkCachedPoint, withRow_eq, withRows_eq, hc, hn, Bool.and_assoc]

private def inRun (r : ProfileRun) (z : ℤ) : Prop :=
  r.start ≤ z ∧ z < r.start + (r.size : ℤ)

private instance (r : ProfileRun) (z : ℤ) : Decidable (inRun r z) := by
  unfold inRun
  infer_instance

private def runMarked (r : ProfileRun) (i : ℕ) : Bool :=
  Nat.testBit r (33 + r.bits * r.size + i)

private def markedPoint (p : V3 ℤ) : Bool :=
  match profileRuns (p 0) (p 1) with
  | [r] => decide (inRun r (p 2)) && runMarked r (p 2 - r.start).toNat
  | _ => false

private def fastMarkedPoint (p : V3 ℤ) : Bool := withPoint p markedPoint

private def checkLine (x y : ℤ) : Bool :=
  match profileRuns x y with
  | [r] =>
    withNearLines x y (List.finRange 13) fun ns =>
      (List.range r.size).all fun i =>
        !(runMarked r i) || withInt (r.start + (i : ℤ)) (fun z => checkLinePoint r x y z ns)
  | _ => true

private def lineSlice (x : ℤ) : Bool :=
  withInt x fun x =>
    allFin 67 fun y => withInt ((y.val : ℤ) - 33) (checkLine x)

private theorem checkLinePoint_of_marked
    (cert : ∀ x : Fin 83, lineSlice ((x.val : ℤ) - 41) = true)
    (p : V3 ℤ) (hp : fastMarkedPoint p = true) : checkCachedPoint p = true := by
  rw [fastMarkedPoint, withPoint_eq] at hp
  unfold markedPoint at hp
  split at hp
  next r hr =>
    simp only [Bool.and_eq_true] at hp
    have hInside : inRun r (p 2) := of_decide_eq_true hp.1
    unfold inRun at hInside
    have hxy : -41 ≤ p 0 ∧ p 0 ≤ 41 ∧ -33 ≤ p 1 ∧ p 1 ≤ 33 := by
      by_contra hn
      simp [profileRuns, hn] at hr
    obtain ⟨hx, hx', hy, hy'⟩ := hxy
    let x : Fin 83 := ⟨(p 0 + 41).toNat, by omega⟩
    let y : Fin 67 := ⟨(p 1 + 33).toNat, by omega⟩
    have ex : (x.val : ℤ) - 41 = p 0 := by dsimp [x]; omega
    have ey : (y.val : ℤ) - 33 = p 1 := by dsimp [y]; omega
    have h := cert x
    rw [ex] at h
    simp only [lineSlice, withInt_eq] at h
    have h := allFin_eq.mp h y
    rw [ey] at h
    simp only [checkLine, hr, withNearLines_eq] at h
    let j : ℕ := (p 2 - r.start).toNat
    have hj : j < r.size := by dsimp [j]; obtain ⟨_, _⟩ := hInside; omega
    have ez : r.start + (j : ℤ) = p 2 := by dsimp [j]; obtain ⟨_, _⟩ := hInside; omega
    have hv := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    change (!(runMarked r j) || withInt (r.start + (j : ℤ)) _) = true at hv
    have hm : runMarked r j = true := hp.2
    simp only [hm, Bool.not_true, Bool.false_or, withInt_eq, ez, checkLinePoint_eq _ _ _ _ hr] at hv
    have ep : v3 (p 0) (p 1) (p 2) = p := by funext i; fin_cases i <;> rfl
    rwa [ep] at hv
  next => simp at hp

private def masterLengths : List ℕ := [8,8,8,12,12,12,14,14,14,26,26,26]

private def cLength (c : Fin 128) (i : Fin 3) : ℕ := rayLength (indexedKeys c i)

private def cofactor (c : Fin 128) : List ℕ :=
  ((masterLengths.erase (cLength c 0)).erase (cLength c 1)).erase (cLength c 2)

set_option maxHeartbeats 0 in
private theorem cofactor_spec (c : Fin 128) :
    masterLengths.Perm (cofactor c ++ [cLength c 0, cLength c 1, cLength c 2]) := by
  have h : allFin 128 (fun c => decide (cLength c 0 ∈ masterLengths) &&
      decide (cLength c 1 ∈ masterLengths.erase (cLength c 0)) &&
      decide (cLength c 2 ∈ (masterLengths.erase (cLength c 0)).erase (cLength c 1))) = true := by
    decide +kernel
  have hc := allFin_eq.mp h c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have h0 := List.perm_cons_erase hc.1.1
  have h1 := List.perm_cons_erase hc.1.2
  have h2 := List.perm_cons_erase hc.2
  have hs := h0.trans ((h1.trans (h2.cons _)).cons _)
  exact hs.trans (show ([cLength c 0, cLength c 1, cLength c 2] ++ cofactor c).Perm
    (cofactor c ++ [cLength c 0, cLength c 1, cLength c 2]) from List.perm_append_comm)

private theorem cofactor_length (c : Fin 128) : (cofactor c).length = 9 := by
  have h := (cofactor_spec c).length_eq
  simp [masterLengths] at h
  omega

private def coneSum {A : Type*} [Ring A] (x : A) : A :=
  ((List.finRange 128).map fun c => factors x (cofactor c) *
    (concreteFan allConeChecks).coneEval x dir rayLength tableValue c).sum

private theorem map_coneSum {A B : Type*} [Ring A] [Ring B] (m : A →+* B) (x : A) :
    m (coneSum x) = coneSum (m x) := by
  simp only [coneSum, map_list_sum, List.map_map, Function.comp_def, map_mul, map_factors, Fan.map_coneEval]

private theorem series_coneSum
    (finite : ∀ n, {v | (concreteFan allConeChecks).globalValue dir rayLength tableValue fastLocate v = n}.Finite) :
    weightSeries ((concreteFan allConeChecks).globalValue dir rayLength tableValue fastLocate) Set.univ *
        factors PowerSeries.X masterLengths = coneSum PowerSeries.X := by
  rw [(concreteFan allConeChecks).allConeEval dir rayLength tableValue fastLocate
    (fastGood allConeChecks) (concreteShort allConeChecks) (concreteUnique allConeChecks)
    finite masterLengths cofactor cofactor_spec]
  unfold coneSum
  simp only [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

private def packedPattern (x : ℤ) (k : Fin 282) : ℤ :=
  ((List.finRange 48).map fun u => x ^ patternDist (patternRow k) u).sum

private def fastBoxEval (x : ℤ) (packed : Fin 282 → ℤ) (c : Fin 128) (u : Fin 3 → ℕ) : ℤ :=
  (((concreteFan allConeChecks).boxPoints dir c u).map fun p =>
    let t := anchorWord p
    x ^ (t / 282) * packed (patternId t)).sum

private theorem fastBoxEval_eq (x : ℤ) (c : Fin 128) (u : Fin 3 → ℕ) :
    fastBoxEval x (packedPattern x) c u = (concreteFan allConeChecks).boxEval x dir tableValue c u := by
  unfold fastBoxEval Fan.boxEval
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  simp only [packedPattern, tableValue, pow_add]
  generalize (List.finRange 48) = labels
  induction labels with
  | nil => simp
  | cons i labels ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, ih]
    rw [mul_comm (x ^ (anchorWord p / 282)) (x ^ patternDist (patternRow (patternId (anchorWord p))) i)]

private def fastConeEval (x : ℤ) (packed : Fin 282 → ℤ) (c : Fin 128) : ℤ :=
  let x0 := x ^ cLength c 0
  let x1 := x ^ cLength c 1
  let x2 := x ^ cLength c 2
  let region (a b d : ℕ) := fastBoxEval x packed c ![a,b,d]
  let step (a b : ℕ) := region a b 2 - x2 * region a b 1
  let step' (a : ℕ) := step a 2 - x1 * step a 1
  step' 2 - x0 * step' 1

private theorem fastConeEval_eq (x : ℤ) (c : Fin 128) :
    fastConeEval x (packedPattern x) c = (concreteFan allConeChecks).coneEval x dir rayLength tableValue c := by
  simp only [fastConeEval, Fan.coneEval, fastBoxEval_eq]
  rfl

private def seriesBase : ℤ := 18446744073709551616

private theorem series_of_eval
    (eval : evalList id seriesBase denominator *
        ((List.finRange 128).map fun c => factors seriesBase (cofactor c) * fastConeEval seriesBase (packedPattern seriesBase) c).sum =
        evalList id seriesBase numerator * factors seriesBase masterLengths)
    (bound : ∀ n,
        -seriesBase < (evalList Polynomial.C Polynomial.X denominator * coneSum Polynomial.X).coeff n -
          (evalList Polynomial.C Polynomial.X numerator * factors Polynomial.X masterLengths).coeff n ∧
        (evalList Polynomial.C Polynomial.X denominator * coneSum Polynomial.X).coeff n -
          (evalList Polynomial.C Polynomial.X numerator * factors Polynomial.X masterLengths).coeff n < seriesBase) :
    listSeries denominator * coneSum PowerSeries.X =
      listSeries numerator * factors PowerSeries.X masterLengths := by
  have hp : evalList Polynomial.C Polynomial.X denominator * coneSum Polynomial.X =
      evalList Polynomial.C Polynomial.X numerator * factors Polynomial.X masterLengths := by
    apply poly_eq_of_eval_eq (by decide : 0 < seriesBase) _ _ bound
    let e := Polynomial.evalRingHom seriesBase
    change e _ = e _
    simp only [map_mul, map_evalList, map_coneSum, map_factors]
    change evalList (fun a => (Polynomial.C a).eval seriesBase) ((Polynomial.X : Polynomial ℤ).eval seriesBase) denominator *
        coneSum ((Polynomial.X : Polynomial ℤ).eval seriesBase) =
      evalList (fun a => (Polynomial.C a).eval seriesBase) ((Polynomial.X : Polynomial ℤ).eval seriesBase) numerator *
        factors ((Polynomial.X : Polynomial ℤ).eval seriesBase) masterLengths
    simp only [Polynomial.eval_C, Polynomial.eval_X, coneSum]
    rw [show (fun a : ℤ => a) = id from rfl]
    simpa only [fastConeEval_eq] using eval
  have hs := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ)) hp
  simp only [map_mul, map_coneSum, map_factors, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X, series_evalList] at hs
  exact hs


namespace PolyBound

private def Within (p : Polynomial ℤ) (b : ℤ) : Prop := ∀ n, |p.coeff n| ≤ b

private theorem nonneg {p : Polynomial ℤ} {b : ℤ} (h : Within p b) : 0 ≤ b :=
  (abs_nonneg _).trans (h 0)

private theorem mono {p : Polynomial ℤ} {b d : ℤ} (h : Within p b) (hd : b ≤ d) :
    Within p d := fun n => (h n).trans hd

private theorem Xpow (k : ℕ) : Within ((Polynomial.X : Polynomial ℤ) ^ k) 1 := by
  intro n
  rw [Polynomial.coeff_X_pow]
  split <;> simp

private theorem shift {p : Polynomial ℤ} {b : ℤ} (h : Within p b) (k : ℕ) :
    Within (Polynomial.X ^ k * p) b := by
  intro n
  rw [Polynomial.coeff_X_pow_mul']
  split
  · exact h _
  · simpa using nonneg h

private theorem add {p q : Polynomial ℤ} {b d : ℤ} (hp : Within p b) (hq : Within q d) :
    Within (p + q) (b + d) := by
  intro n
  rw [Polynomial.coeff_add]
  exact (abs_add_le _ _).trans (add_le_add (hp n) (hq n))

private theorem sub {p q : Polynomial ℤ} {b d : ℤ} (hp : Within p b) (hq : Within q d) :
    Within (p - q) (b + d) := by
  intro n
  rw [Polynomial.coeff_sub, sub_eq_add_neg]
  exact (abs_add_le _ _).trans (by simpa only [abs_neg] using add_le_add (hp n) (hq n))

private theorem sum_list {T : Type*} (l : List T) (f : T → Polynomial ℤ) (B : ℤ)
    (h : ∀ x ∈ l, Within (f x) B) : Within (l.map f).sum (l.length * B) := by
  induction l with
  | nil => intro n; simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hh := add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))
    convert hh using 1 <;> ring

private theorem const_mul (a : ℤ) {p : Polynomial ℤ} {b : ℤ} (h : Within p b) :
    Within (Polynomial.C a * p) (|a| * b) := by
  intro n
  rw [Polynomial.coeff_C_mul, abs_mul]
  gcongr
  exact h n

private theorem evalList_mul (l : List ℤ) {p : Polynomial ℤ} {b : ℤ} (h : Within p b) :
    Within (evalList Polynomial.C Polynomial.X l * p) ((l.map abs).sum * b) := by
  induction l with
  | nil => intro n; simp [evalList]
  | cons a l ih =>
    simp only [evalList, add_mul, mul_assoc, List.map_cons, List.sum_cons, add_mul]
    exact add (const_mul a h) (by simpa using shift ih 1)

private theorem factors_mul (l : List ℕ) {p : Polynomial ℤ} {b : ℤ} (h : Within p b) :
    Within (factors Polynomial.X l * p) (2 ^ l.length * b) := by
  induction l with
  | nil => simpa [factors] using h
  | cons a l ih =>
    simp only [factors, List.map_cons, List.prod_cons, mul_assoc, sub_mul, one_mul,
      List.length_cons, pow_succ, mul_comm _ (2 : ℤ), mul_assoc, two_mul]
    rw [add_mul]
    exact sub ih (shift ih a)

end PolyBound

namespace Fan

variable {C R : Type*} [DecidableEq R] (F : Fan C R)

private theorem bound_boxEval (dir : V3 ℤ) (table : Fin 48 → V3 ℤ → ℕ) (c : C)
    (u : Fin 3 → ℕ) (b : ℤ) (h : ((F.boxPoints dir c u).length : ℤ) * 48 ≤ b) :
    PolyBound.Within (F.boxEval Polynomial.X dir table c u) b := by
  apply PolyBound.mono (PolyBound.sum_list _ _ 48 ?_) h
  intro p _
  simpa using PolyBound.sum_list (List.finRange 48) (fun i => Polynomial.X ^ table i p) 1
    (fun i _ => PolyBound.Xpow (table i p))

private theorem bound_coneEval (dir : V3 ℤ) (L : R → ℕ) (table : Fin 48 → V3 ℤ → ℕ)
    (c : C) (b : ℤ)
    (h : ∀ a d e : Fin 2, ((F.boxPoints dir c ![a.val + 1, d.val + 1, e.val + 1]).length : ℤ) * 48 ≤ b) :
    PolyBound.Within (F.coneEval Polynomial.X dir L table c) (8 * b) := by
  have hb (a d e : Fin 2) := F.bound_boxEval dir table c _ b (h a d e)
  unfold coneEval
  dsimp only
  have hstep (a d : Fin 2) := PolyBound.sub (hb a d 1)
    (PolyBound.shift (hb a d 0) (L (F.key c 2)))
  have hstep' (a : Fin 2) := PolyBound.sub (hstep a 1)
    (PolyBound.shift (hstep a 0) (L (F.key c 1)))
  have hc := PolyBound.sub (hstep' 1) (PolyBound.shift (hstep' 0) (L (F.key c 0)))
  rw [show 8 * b = (b + b + (b + b)) + (b + b + (b + b)) by ring]
  exact hc

end Fan

private theorem length_flatMap_const {A B : Type*} (l : List A) (f : A → List B) (k : ℕ)
    (h : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul,
      h a (by simp), ih (fun x hx => h x (by simp [hx])), Nat.add_comm]

private theorem triples_length {A : Type*} (a b c : List A) :
    (Fan.triples a b c).length = a.length * b.length * c.length := by
  unfold Fan.triples
  rw [length_flatMap_const _ _ (b.length * c.length)]
  · exact (Nat.mul_assoc _ _ _).symm
  · intro x _
    exact length_flatMap_const _ _ _ (fun y _ => by simp)

private theorem boxPoints_length_le {C R : Type*} [DecidableEq R] (F : Fan C R)
    (dir : V3 ℤ) (c : C) (u : Fin 3 → ℕ) (h : ∀ i, u i ≤ 2) :
    (F.boxPoints dir c u).length ≤ 1728 := by
  have hres : (F.residues dir c).length ≤ 64 := by
    simp only [Fan.residues, List.length_map]
    exact (List.length_filter_le _ _).trans (by simp [triples_length])
  unfold Fan.boxPoints
  rw [length_flatMap_const _ _ ((u 0 + 1) * (u 1 + 1) * (u 2 + 1))]
  · have ha : u 0 + 1 ≤ 3 := by have := h 0; omega
    have hb : u 1 + 1 ≤ 3 := by have := h 1; omega
    have hc : u 2 + 1 ≤ 3 := by have := h 2; omega
    exact Nat.mul_le_mul hres (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc)
  · intro a _
    simp [triples_length]


private theorem coneSum_within : PolyBound.Within (coneSum Polynomial.X) (128 * (2 ^ 9 * (8 * 82944))) := by
  apply PolyBound.sum_list (List.finRange 128) _ (2 ^ 9 * (8 * 82944)) ?_
  intro c _
  have hbox (a d e : Fin 2) :
      (((concreteFan allConeChecks).boxPoints dir c ![a.val + 1, d.val + 1, e.val + 1]).length : ℤ) * 48 ≤ 82944 := by
    have h := boxPoints_length_le (concreteFan allConeChecks) dir c ![a.val + 1, d.val + 1, e.val + 1]
      (fun i => by
        have ha := a.isLt
        have hd := d.isLt
        have he := e.isLt
        fin_cases i
        · change a.val + 1 ≤ 2; omega
        · change d.val + 1 ≤ 2; omega
        · change e.val + 1 ≤ 2; omega)
    exact_mod_cast (show _ * 48 ≤ 82944 from Nat.mul_le_mul_right 48 h)
  have h := PolyBound.factors_mul (cofactor c)
    ((concreteFan allConeChecks).bound_coneEval dir rayLength tableValue c 82944 hbox)
  simpa [cofactor_length] using h

set_option maxHeartbeats 0 in
private theorem seriesBound (n : ℕ) :
    -seriesBase < (evalList Polynomial.C Polynomial.X denominator * coneSum Polynomial.X).coeff n -
      (evalList Polynomial.C Polynomial.X numerator * factors Polynomial.X masterLengths).coeff n ∧
    (evalList Polynomial.C Polynomial.X denominator * coneSum Polynomial.X).coeff n -
      (evalList Polynomial.C Polynomial.X numerator * factors Polynomial.X masterLengths).coeff n < seriesBase := by
  have hl := PolyBound.evalList_mul denominator coneSum_within
  have hr : PolyBound.Within (factors Polynomial.X masterLengths) (2 ^ masterLengths.length * 1) := by
    have h1 : PolyBound.Within (1 : Polynomial ℤ) 1 := by simpa using PolyBound.Xpow 0
    simpa only [mul_one] using PolyBound.factors_mul masterLengths h1
  have h := PolyBound.sub hl (PolyBound.evalList_mul numerator hr) n
  rw [Polynomial.coeff_sub] at h
  refine abs_lt.mp (h.trans_lt (show _ < seriesBase from ?_))
  decide +kernel

private def histogramWords (i : ℕ) : ℕ :=
  (if i < 144 then (if i < 64 then (if i < 32 then (if i < 16 then 0x11081871861840000000000011061872061840000000000010862071862040000000000010861891862040000000000000c81862481820000000000000c71462082030000000000000c714620820300000000000004410520830600000000000000618918620700000000000000618918620700000000000000618918620700000000000000618918618900000000000000918620918400000000000000918618918600000000000000028d30810100000000000000028d308101 else 0x11071c72461030000000000011081871861840000000000011071c72461030000000000011061872061840000000000010862071862040000000000010861891862040000000000000c81862481820000000000000c71462082030000000000000c71462082030000000000000441052083060000000000001071881c61840000000000001071881c61840000000000001061882061840000000000011082072860820000000000011071c72461030000000000011071c7246103) else (if i < 48 then 0x10c52081c71830000000000011472091841430000000000001861482071820000000000001061882071c20000000000001861482071820000000000001061882071c20000000000001061882061840000000000001081ca1861420000000000001081ca18614200000000000008820a18614300000000000008410820a24300000000000008410820a2430000000000001071881c61840000000000001071881c6184000000000000106188206184000000000001108207286082 else 0x12081c81841020000000000011c71c91c41020000000000011882081841420000000000010c62091871820000000000011472091c41420000000000011082091841430000000000010c624a1c41430000000000010c52081c71830000000000011472091841430000000000012081c81841020000000000011c71c91c41020000000000011882081841420000000000011472091c41420000000000010c62091871820000000000011082091841430000000000010c624a1c4143)) else (if i < 96 then (if i < 80 then 0xc81862481820000000000000c71462082030000000000000c71462082030000000000001881c71c61420000000000002081871861030000000000001871c71871430000000000001881c71c61420000000000001871c718714300000000000010620718818300000000000220a24610410100000000000218a24710410200000000000114a28714410200000000000220a24610410100000000000218a24710410200000000000114a28714410200000000000218a286104102 else 0x1861482071820000000000001061882071c200000000000010618820618400000000000008410820a2430000000000011081871861840000000000010862071862040000000000010861891862040000000000011082072860820000000000011071c72461030000000000011071c72461030000000000011061872061840000000000000441052083060000000000001081881861840000000000001071881c61840000000000001071881c6184000000000000106188206184) else (if i < 112 then 0x1871c71871430000000000001062071881830000000000012081c81841020000000000011c81c91841020000000000011c71c91c41020000000000011882081841420000000000011482091841420000000000011472091c41420000000000011082091841430000000000011472091841430000000000010c720a1841440000000000010c624a1c41430000000000010c62091871820000000000010c52081c71830000000000001861482071820000000000001061882071c2 else (if i < 128 then 0x10c62091871820000000000011082091841430000000000010c624a1c41430000000000010c52081c71830000000000011c71c91c41020000000000011472091c41420000000000011472091841430000000000001081ca1861420000000000001482091851420000000000001081ca18610300000000000008410820a2430000000000001881c71c61420000000000002091871c51020000000000002081871861030000000000001871c71871430000000000001881c71c6142 else 0x1061882071c20000000000001861482071820000000000001061882071c200000000000010618820618400000000000008410820a24300000000000220a24610410100000000000218a24710410200000000000114a28714410200000000000220a2461041010000000000021ca24710410100000000000218a24710410200000000000218a28610410200000000000210a28710410300000000000114a2871441020000000000012081c8184102000000000001188208184142)))) else (if i < 208 then (if i < 176 then (if i < 160 then 0x1881c71c61420000000000001871c71871430000000000001062071881830000000000012081c81841020000000000011882081841420000000000011482091841420000000000011082091841430000000000011c81c91841020000000000011c71c91c41020000000000011472091c41420000000000011472091841430000000000010c720a1841440000000000010c624a1c41430000000000010c62091871820000000000010c52081c7183000000000000186148207182 else 0x11882081841420000000000011082091841430000000000010c624a1c41430000000000010c62091871820000000000010c52081c71830000000000011c71c91c41020000000000011472091c41420000000000011472091841430000000000001081ca1861420000000000001482091851420000000000001081ca18610300000000000008410820a2430000000000001881c71c61420000000000002091871c51020000000000002081871861030000000000001871c7187143) else (if i < 192 then 0x210410628a1820000000000031451c72071410000000000031441892071410000000000031451c720714100000000000314418920714100000000000210410628a18200000000000220a24610410100000000000218a24710410200000000000114a28714410200000000000220a2461041010000000000021ca24710410100000000000218a24710410200000000000218a28610410200000000000210a28710410300000000000114a2871441020000000000012081c8184102 else 0x42072071840c10000000000032071c81850c100000000000314524a1c50c10000000000042072071840c10000000000032071c81850c100000000000314524a1c50c10000000000031041892c808100000000000210414828a1010000000000021041892881010000000000031041892c808100000000000210414828a1010000000000021041892881010000000000031451c72071410000000000031441892071410000000000031451c7207141000000000003144189207141)) else (if i < 240 then (if i < 224 then 0x210410628a1820000000000072061c81830810000000000072061c81830810000000000062061891840810000000000041871882050c10000000000061861872041010000000000041471872451010000000000041871882050c100000000000414718724510100000000000414524b1c40810000000000031451ca2060c100000000000414524b1c40810000000000031451ca2060c10000000000052061c81850810000000000052061c8185081000000000004206189186081 else 0x42061891860810000000000042072071840c10000000000032071c81850c100000000000414524b1c408100000000000314524a1c50c10000000000031451ca2060c10000000000031041892c808100000000000210414828a1010000000000021041892881010000000000031041892c808100000000000210418928810100000000000210414828a1010000000000031451c72071410000000000031441892071410000000000031451c7207141000000000003144189207141) else (if i < 256 then 0x210414828a1010000000000072061c818308100000000000414524b1c40810000000000062061891840810000000000041871882050c10000000000031451ca2060c10000000000061861872041010000000000041471872451010000000000041871882050c10000000000041471872451010000000000052061c81850810000000000042072071840c10000000000032071c81850c100000000000314524a1c50c10000000000062061c81840810000000000052061c8185081 else (if i < 272 then 0x42072071840c10000000000032071c81850c100000000000314524a1c50c10000000000062061c81840810000000000052061c81850810000000000042061891860810000000000042072071840c10000000000032071c81850c100000000000414524b1c408100000000000314524a1c50c10000000000031451ca2060c10000000000031041892c808100000000000210414828a1010000000000021041892881010000000000031041892c8081000000000002104189288101 else 0x72061c818308100000000000414524b1c40810000000000062061891840810000000000041871882050c10000000000031451ca2060c10000000000061861872041010000000000041471872451010000000000041871882050c10000000000041471872451010000000000052061c8185081)))))

private def patternHistogram (k : Fin 282) : ℕ :=
  histogramWords k.val / 2 ^ (96 * (k.val % 16)) % 2 ^ 96

private def seriesWord (i : ℕ) : ℕ × ℕ × ℕ :=
  (if i < 16 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then ⟨10,190,0x80200c01000000200601c05030060040904c0f0400a08c1b024080080508c070e03c088120b83e1300c00c090041204c2d1040d0f45504c13064140e00e1403812c7f0bc472a46931c6d000261344d1c89a46102388f05c9241f82f1d43d1dc6131c6d0e41c110590d850160462204c10c4541d9d655578f58b2f4350e0722c8686b17e3c8de47136368861acb520c4b2a4790048a438e6428742507e040331dc5337cdd40d39504eb384a3050581a86e320801f86402c110683809c2d04c170081001404168741783c1182a030020a4370d4210d43307c1f07c1301c05020100400e0500c010040000000000⟩ else ⟨11,184,0xa000010020000000200402c0080080b01c008058210660740e80609a09c0b84a0681202a03c1642a04f0090c40140c86b16245c9288926a28442818014340950fe378548a309e1dc0ec7697f48a81d459c953e44c438d82d0679742ce858c31aa1562f41607fa3366abb602a0957658c4691a2dc749c327a610870d501f0c671e04c319a700636a8f51a26caf24c6b8cd2664209f0e7174190178064cea1b63e95d5d98d27e1f4110ac29c3a0d211a1941481108526259d21a333d659cc58d906a1108613e2b44c8e219e2d44886407a08c0683589516628c5187d0fa1bc2182d02201c040080340901001a028030040080040000000000000000000⟩) else (if i < 3 then ⟨11,190,0x8010080000000000a00c0300401a0080500e018040078000480280581b00806c080250b217c198370a2074198280a02a0320ba19c350881061f41f0410210de35cb5a0b442724df9592ca46c4185e1a42709813e470850ca08e01a0344b8953363ec3e8e62006a0d41ea5d0af15f1da3b81a80d9315eb0c683d61a82f5dafacf2aa03c911f050c6d96037464c960970640ea0c8939912fa0dc581a83bc5f92024e4b45a07800a02a214c1a215aec7d85a8748a69c648690cc410980e621c3b86e12c1680f00605a000020158650321a83a0280a00d8260440301342181b05a0ec2684d07e05c0e8210260180a01802c04009010018010000000000000000000000000000⟩ else ⟨10,191,0x20100100401000000000001406008000240001c0902c13034110101b00005050100a84610870148600e05803009094451648d1fcd31fc931ec73094240908c118781306006c3f0ec7f124990fc7f0d83e298f6509dc6ca0c599822c06e18511555c76fe496c5e5524fb2442f1591a2890a2789202c413a55b33d1b344d1070464817464a0e97a92791e4458c80189b4fda1615bb5d581404b716c230605617898118340080f1cc9524cb31944f094071d08c260b02e0ba308b0140440b0060ec511a4691345716c4306c1302c050100e06014038120400c010000000000000000000000000000000000000000000⟩)) else (if i < 6 then (if i < 5 then ⟨11,184,0x14004008040000000180504601c0181505201c0f80903c000050240fc0d0450680b81803b01c05a0644087918a314b28c722232c2f841060340bd1343bc750ae15e30c0282986f37ea252ab237f6b1cf6a6b05a4a8a52ee949212185ec92cea1d227c13e30d1ac75a23416d0de36dae6d438ed06c278f42a051ca11401d41c000c8897544685c939330de538f72686f9291cb488984c690d20a0428851abcfabb42e31dc18b6c3d8ca170321404c29a5e4a49a438c4888f91910c0d0240068d71162fc9d9011763ac5f85509a10c040160020701501c03c0900d010024028000000000000000000000000000000000000000000000000000000000000⟩ else ⟨11,191,0xc01000002000010000020300100000c0200580801800c0980102609c0282706e07c0a01f00a010070120ec0c00f09011c2303107e0262483d0150be0082685d056574b18fd17a774a89813ba1b44e92d1ca3f85a194544811694528988f9e82763e06005e1b949a52e37be98cf0de49a3352286c220b62686a17617a5c4750410880723350598f56e52c298d71087217132a9c0ba1c13f25dc2d0060cd6ba8360cd71a72cedeaad51f63bc5d2fe684962003be5d4b40f502e0960bceea91482b1d3c9d32ea5941987a144450b316e2d06387e0ea12c198068430c62143e8a71121c42083103a084018180340580901a02806006000000000000000000000000000000000000⟩) else (if i < 7 then ⟨11,177,0x200400c01807016044098250520741081100a030000380b0228580c01743588d0be10805c2689912659d11a414aa84d19a0f4a23341f11e2e48915a366874d096724a4bc5a0550db44691557ae968aa350a8b7074230b11a444c7291e1622280f0939cf542bfe2cbaf7ee954858000945e9913408c4ee1cd33c7b0918650453428c559af3772a7cf293b1060486415a4647e92725c4245f04503920e4f51da7552e894e39712a6474058601d0408aa16e3e87689d0de154208210260d622c3685b11224c478870860640b8190080380c01a024028070140200300300200000000000000000000000000000000000000000000⟩ else ⟨10,184,0x4408010030000a000010c01b074030a8450180d0e409088032348200036040a00005a2e00609006288b31283b0289716c0b4540d2ac4d4d420081270b445099195388710cd844876246924bd520d9742dcf67807175054820ef950482383d0fc04b1447bce21ed5a77b75501185090bfa480222a223013809e388bd042544230c506300cc2156d3962b89bc580a21444b90d3796e5bc65fd6660b154c90e8405809c1b8ee0b0541d40236c2d274250741820872390b4570c6338a82802400c33244751bc8b2dc6115c4109c1303c100a81c0682007814040040000000000000000000000000⟩))) else (if i < 12 then (if i < 10 then (if i < 9 then ⟨10,192,0x4030080000003000020381200c00028160040708c1503c090f44706c11020210500c19054190501b88c110360043a12c25174430dc570dca90d800010570a4300fc1244c894143f3e4fd25c673383d4d8266a1166f18a392102596e06cf815435094ad190b12e10f1606708c9378c4f80c2f9b51f99d9d2d5c925d7751837680c64e9564fa04049cc22196209024a0204a8214900347058054380d40c6b4a96bcef52d0153d67094df154c3080211188608076110940003e0d83c10848238401e842160341504600c18008060dc2b144510e4391043904c13014050040103814038100380c02006008000000000000⟩ else ⟨10,193,0x100001024060080200808000000800700c040601b0380509c170000f1c42210c0508c3a084071e0061302e350112985e1d00b0704a34c3621c2b4ac0d074f902871028c14504918c26090535ccac854353e4783e4047604d8a100d1080bb9fe5891e288c0924687a4f9a148b30dcf449151b9156586b3942c5fcf3aac71e65756ec633341690866cf1ace8158af21c3c952118ae5941339c7131c030902d450342008f15869404c360527704d15fd1d2fc2f0642a358923c8ae42050220580c0180484008c0e0502e038440c8240a0380302b03c310fc430d4490dc1305c1901c04008100501003814030040100000000⟩) else (if i < 11 then ⟨11,183,0x8000000020080400000a014000020100140b81501003c0f81702a0040d0300120882b0580501501201808c0702f89b06a3345088f1062143d0aa0d0480bc14627c7803b06606838538a8b66f2d5f3b9f7529840f83637909a81594e1dd7b1666ea509105013b74b6d70af5de9377e99c294c61745d2b865cfd2003e452840850a895cb1765cc2f60e8740c1b45012ab436a8dc5e7b0a49e7c0470e2ae38c7a4f4de1ddc3665f5b6148a08867160640e319a36e6a46e0c813a0142743a8cf236224648eb0de0500b8280bc1283b0860840540101104e0c42184704e0440f81d0260000501001803009010018010000000000000000000000000000⟩ else ⟨11,193,0x20000000080000000c01003000000030050000180080100c0380581600a0140580a04a0c40301f02a06c048450540a0048041042203e0e60d81e86c0ec0100500d08f1522e4f8a5b39a8cd569dd34a6f4198d016c729c030a83d382453567989c0370622e6d1e13bcdabf2a62dc4763e2fc230d05e8c0a0d4907888c8c30da20259581c0b71eccd8ca110aa001583b68d9282c74005b8c400c1014dedb6d3c7da3776629acb3be0ad3c2047a94528241889ccf8cd1e20a453ce89ff63ac1541af34524845e89f1042303a0f41a82f05a0e60781883503401c030028020b40980d01205c0100301d08a0ac0f8270720941281701a024058040200380800e0180200300200000000000⟩)) else (if i < 14 then (if i < 13 then ⟨10,186,0x400000010000800000008000080c0281b00c070141b0443b0b40003c1508c1a01c7a1607e180a8310b42e8200f02f040952f56b4f5455f54360cf73045a0f0ac4c90c559625e8882e8480cc0516cb5594081ace43e17868a5cca1b47b81c188db366afd67d9fdf47fd70bb74c50759e8aa1cc82e0ac1d4740701240d3ace54cce56f424351406c206a6252ca1081b07d1fd5b77683c665f8cdb77b51f2647e4192e5d9365591c300340242324c451145d1c425094242786a1486c308721a80812c310142f1f45f144290541d0f4150581805010048100600c000000000000000000000000000000⟩ else ⟨11,191,0xc010000020080100000c048028000080000680402a0b4058130460b4028390040980b01e0ac2083b0be0f81803507e0380b42a8ab10635c8b96522e35c5b8450ce2886d1382004b8780a81541ec398e1196884b2991286174018ee36cf919a3a2710cd93f170020764e1ae172b29e3ec25696734dc8b2300dd1cd3a4600888e90ad23eb5578be1652f3d7c945112461144849358facd4887d8a987b1493eed2db6ba37c2f1d5f97523e0804c1ea4a49f0f91401f00e4519db3ee7f4d79bb2762641b8801a8528b921c3a0658b3100104038218b91722f4688cb12a1fc2f83904a0240b0300580c81801e02c0280000000000000000000000000000000000000000000000000⟩) else (if i < 15 then ⟨10,192,0x400000010080000c010100d024020340b01c03054140480d030380e82e1982e1385a1701b0a40115c49304bb42c992f4dd334591884a310a0551266b12c210f42b8643044b49d433d557594cf1e873248d64a8ca478e410d021147b69ccf5e5a3505a31bc17608b4689c8ae2345b9b21f8f80603789de55ce9f98e596b5c50e02316cbc5a138321fe2e956520ea0343e1b8c311c65034551580e078842286a0347e1302210c5f2bcfd2c5255b52f274cb24c190a4262d8e4200f0470e8378ce1902816008134551246d15c531b45309417074050180c058160300e0400c02004008000000000000000000000000000⟩ else ⟨10,190,0xc020000100800004030300301006020000300606c0b06c090b40509c050480c090081583e1f83c180400780214c633245f36ca524c4b0841f278324a0f04d0dc430e4014104b4cb70523875714dcfb0006f420808b9648b9d25c18a190803f44d68d0b53d1323c9f2a03f6c8ce6b9404c11a00ca4684eb9a5c5b1e4b9ce734457306883588e68fa1e7ea7c712504c99c1d88c05851174cb20d190d49d03c2f01c2604c681a406254572dccf40d33405372e4c50ec2d1d8903811a4092245130338b41c83a020231a495214831f475154490a40f034030301c0781e070120300a0100000000000000000000000⟩)))) else (if i < 24 then (if i < 20 then (if i < 18 then (if i < 17 then ⟨10,194,0x8000000200400004000140000005000000000303805028060400003010054050ac110ac0009c130041e0b8100c0242105c1e8260801c064512f49b3349b204831340d12020300cc408fc460e61d09c30cd9625176cd6b59557124052502a5595e98a147f97e4811e07c9d7359169d9148d191ac2f2e8a64d99a601624a1520bc437ee39b0e51b2f2979d9104c2a3d0aa87abcc0aa89da52711c217851424f944d4743d1d27c5105034100781c07a1406214c8d3e5054f54d52d7b2f45d028021b89c4314c4d0f43e91a3209e0c8070fc331949522c7b1ac530dc3b09c0f018080601c058180581002006008000000000000⟩ else ⟨10,186,0x14030040100804008020501002002030010380605c250941d16c4518c430c41605038218b6378d4490b8410b42781516cd563dab8c6599fda764cc10e4843f1f6a3242bcacea520c520024c56faa743c8ee593d2715427569deb1aa4e82bcc5ad64683a525dbdd6edf4f419ed4755c47180465412e6794c7f90c1a00e3ad6b6a60168ca300850399265e9e27d13c7c224759de4185e0ec1a4b5775956d62d0364e276458d68d8d2bce5030aa260a050952491805a1364e13e1e8540a03b2248b284b71f47d224670cc3507c05028180a82a0681a0500c01804008000000000000000000000000000⟩) else (if i < 19 then ⟨11,194,0x80000001402000000008040000080480380000c0300d80a026044038010420fc0f02901c05c1300d0980e80801602c180138300aa0901d82e02a13c1a0521200a07c09c1b03f85404d0ba12d009f94eac1db5a91536cdc5d8a30e47220d3daaddadad25bea3cf484614435eb3e1acdbc736862ad6f6ba7c412158764be9cf40861c5b00396f63aae5f4cbb84ee9d568f716868a12606cfdd4b9e58683cd782c0e548ef8ebacafa736fe31bf95fe344a60ea574e11c63466f45f04b14600e3b499967506594bea092fe12c1f83a27c30875150298268720a205c1502701f0ae0dc4387309a15c3582d02606c000030160000c00e0180400700c018020000000000000000000000000000⟩ else ⟨11,186,0x6006014008018090120141081503e0240a80c04600c050240800e0310281400f82901901a19c178391461f44c8451760086183904c2884d0c221c1806d0a60500ec1701f0621881889318218c7188901c3fc1001d1883143895726a0ac0084006e658992b02686b85f1f44dc690b003702c4c4deb0d832f2d879c53122bc2c8662b07d9361846287518915e17c66d44a256a292d959972ce5f8b72023a8ad9b2366778608ab04e07a7f5bcc09972d5d61a1b2fe06c8c1d8624ae1902c8714908ee09c18657509a276dab15709e52b61ec3b81a218578dc184374518c81241380500f8450fe204598ad11a1442a84105a04c0301603c0500e01e03004004002⟩)) else (if i < 22 then (if i < 21 then ⟨11,192,0x20000000100400404800010008008060080381000c0260101400301e0740d8210280c43a82b008054248010521182b03806a1784f05a0dc0f0450a4220118210420b80600a88f1be2b4989953e685d24a0331a57c4a8030d4548e4268500c316436a5dc920a80c00fe4fcaeaaf4f68ecca9df10e1d4188be36c5d1132502e4400470bd49aafe01c1b722c7dc6a332ea074892244d4e02754de974ee15518c1942ccdea7b5aab3534a4335e3942c8603d8969502b04dc778ca0c625a73d25a6d5e6b95bdaed3ae48c6384514c5293927247c7d10c1d43083c0140170561245a8d92163844e8790fe19c1880f0340780900e0440900f016018020040080040000000000000000000⟩ else ⟨11,203,0x10000000060000000000002c0000001802c0180901802802003016078070240420480301e00200c0681f04405c1583f008134138170420a40300c0620b8250090600f04a04a13c170280b41302a0128720361d05a8412ea4b49298133a954609c50121d4300283a4778f228e4148a0c8220014138549bf3267d4d6a732565bc3191a1304e8a92bc368d98710da08c2686ca1f34b10c9ea632eec74429090704e8230a01f8ac8442160141280383012a5142f9690440201b05a1c03b89c288270758bd1a61dc5b81e1770ba59ca5a4137ed54f89673e67b4a888b1024e02a0c6248868bc1a02ec3609c1101640541704b086184448c713a1943c84d09a0cc1180a008020070140380680c00e0180200300200000000000⟩) else (if i < 23 then ⟨12,203,0x300000000400000000000000c00000000b00c00000800b00b00700500802100101702800301e00e01e01c00402601f02401900f06302302d07705f0710090000980400620fc1201280640d80050940070db1ad1db1332611852750ff0831ac16c1fa36438049633039a0a812c0b528b46f5fd64581564f6e34cb32902223a4a68628baaea9aaac28007204040021cb5535d99fb96fb0986d6dd4712630793ae48a7044f259636830e1101f539f5fb54f6ed5d35b33b51291f04de62e920978a629308b05f63bc1f015d30155564389b8358337675ed45f2e914914a1e02cc2fc35831837e2ee1c61881300b60220230d70cd04b03505f03301901302801604104f02101d02102303f03d01701301f01700300801801c01201001000c006004002000000000000000000000000000000⟩ else ⟨11,194,0x8000000140200000000404002012058018000080780780802405c098030141ac0c0330360c40702708e1d01082c0142c8050941000d82a05a15421c4201d06014c0a8111fe0c05d89328206c659650f2434749730fc6641c88a1a01587a2f4094ab0fe23017ca58fd01f23c2601517714453c9988b000404de8ae29e534c78fb4f2a646baf75aa7ec57a991b62202b0f85acda8db458798c710a33c3b0260a50361523d4199933024444792714e07c5386b0fa1b4b390f1a25acb492b1c249c3183904612084112228678b21822745004d0980d80200d85b0c625c3a8a91221fc2c85106606c0b8100140480601c02c0480a00c01802803000000000000000000000000000000000000⟩))) else (if i < 28 then (if i < 26 then (if i < 25 then ⟨10,185,0x40000601805004030341b044230cc1903c2100428058321f07e150a02a8661a85e094690dc8547cfb2dd032f46d1c483130aa01868378b001068058c31b41732d072c04a030b6771104926a360f0591863a4a1021656e55f4de6f144213bd271d07a4bc7a0f46f34cb61f5ab1f8001b4a16702a231a24c840319f62dc1a1a8c21f4582989d308c41e0b12b0b20cc571acab52c5b4c57144c1517cb11a822188562f814108940144d0dc062044b13c11010561403c2389e28050148460d80a05c3d1443f1045515c2f09419024030040c060100381003008020040000000000000000000000000⟩ else ⟨10,194,0x800000010000000c0200c00000060140001800000020380b058030040f00c170b4050940602c2001c300b02e0f8261581e1880f048351144920c572640f104220102c0c02419811188391184708c552644d364381748a0a8c6268d236025158671e8a70a0ad06c48054581650613950238a2178050dd6d3ddff485c533ca110c800352e14190150940f02a0252133e15325390acb531178772b07825a5b22e2d8481b4d73fd9f67e4b5ed6f2e493040b232130260ee0f8341b4bd2c4d92e52d254890400e1907e3f9563f8f62c0ca1603e1046715c591f49319c610dc2f07417050200681e068180400c008000000000000⟩) else (if i < 27 then ⟨10,186,0x140500800004080180005810034090201305c0007c2b028080c41103009060620a8241886e0a81e0800f0301c0884904c010448f1c44930c650c4473340610cef0ac401045d4488a1b0f42283d0914c174071b9262d8fc528064490a6584b250b809cff56d83eadf58f67b9e4631c55d4a8b21e05473882171c40587935c944947f0345e4f9eccc16296a30a70c2168523dcc356dc1d15eb6d62967caf054294a0ae258b42a8061a4301b46b2c44b10c0b07814208c0510dc320be3707a068191a45715c6f2b47d14c4b0fc2b06c00090200681c0781804008008000000000000000000000000000⟩ else ⟨11,191,0x1c020000020080200000a060048020080500980e020074008090141141702f01601c0f00004a1081d82e03e0e82680a00a0740403d0bc1144c0441601b84a11603c4000103e1960a4759a121280ca9a2305a7741080d0f44308825a0549f05f1820021103c91f0744f4061192bc238ee1f43a0b40b13340403408e939566f1571d516af0ccf7ae702e02c2c234430cf89f36c1b47186d00a1a25cc0a1610981946f0fc4a89f8d82542c8838280802265a4d5a4946ecf4f2a492964540f8020b44584d1081843f00206a0980080783d0320ec3b02a0501305109e0ec190090260240142d85909a1242285308a0dc078070000100801802c0500700c0100180100000000000000⟩)) else (if i < 30 then (if i < 29 then ⟨10,192,0x14000000501800014030580100c1801004078200bc10050170cc0b10479040511743f1081d0a0981209a34126188f42b85e00c2f16d6934581515c33ace950410040b40e2003c93c6e90c0c05d349d12952b4059b00c6c3dda6502305d35e7198489876085bb2bf61a56f1b06bf9dc8b76c821a9ea3826cb69347d0da389692096f7cd513954360ce432caa509e4391f89d8b85c0ce1b8e100ce9634fb48d27624453043f0487e1a0764b8681b83e218570f4332d4b91fc7d40c450a43901484180683589a1c89e2a0340e03e00c270844d19c3b0ec510f41d06c0f00403008140500c0380e02808010000000000000⟩ else ⟨10,189,0x2004000300e00000018090040709c370040f1042503c0d0085200828290a61106a2b01e1001e104b907c6348caf1dc7330c2a064062f8d61c8244802414499165435848966529294a023cae7e98a7eab2ca93a9e1e81908b05d0fb1d6987e5b93ca34b5472f8a23a8a67b8ac12072205bd97543ae6857b4eb4ec166b92489b58f9adce2b7a77164458356a57b72e7d8859d65d770fc050206a3b8da1c89e0a07131cd954589444ef41c631186c2611e4a94260962370c435046034551e4a31fc952dc851443b0e41703c0e080240601c0801404006008000000000000000000000000000000000000000000⟩) else (if i < 31 then ⟨10,187,0x100000004000200000002000020300a06c0301c0506c110ec2d0000f05423068071e8581f8602a0c42d0ba0803c0bc10254bd5ad3d5157d50d833dcc11683c2b132431565897a220ba120330145b2d5650206b390f85e1a2973286d1ee0706236cd9abf59f67f7d1ff5c2edd3141d67a2a87320b82b0751d01c049034eb39533395bd090d4501b081a9894b284206c1f47f56ddda0f1997e336dded47c991f9064b9764d956470c00d00908c931144517471094250909e1a8521b0c21c86a0204b0c4050bc7d17c510a4150743d0541606014040120401803000000000000000000000000000000000⟩ else ⟨10,177,0x200803000000140b0240f0440706c1b0101c0301c0783017864070121402e088111ac8103c492ac790e42d1707406c462e0680303e19c9f164cb65d334e5652fc27070d06f1b294ab8999f6731203c8742dd87645db795b385d83118a42492a3c0c64e8b25bd2f4d633a4e33d5ed34a5272dd0c92a38fbbf8d9b6ed59d84e10808cc9475ab7d57d6bd8b38465108a81e868290541245f47d433c5136a525334db0c4300b8a4671364e97e518d63d098024220405b214552748f17c6d1d4330441d0100c0100c07810030100380c030080000000000000000000000000⟩)))))

private def decodeCount (x : ℤ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n + 1, w => (w % 64 : ℕ) + x * decodeCount x n (w / 64)

private def packedCode (k : Fin 282) : ℤ := decodeCount seriesBase 16 (patternHistogram k)

private def checkPacked (k : Fin 282) : Bool :=
  decide (packedPattern seriesBase k = packedCode k)

private def calcConeTerm (c : Fin 128) : ℤ :=
  factors seriesBase (cofactor c) * fastConeEval seriesBase packedCode c

private def batchCones (k : Fin 32) : List (Fin 128) :=
  (List.finRange 4).map fun i => ⟨4 * k.val + i.val, by have := k.isLt; have := i.isLt; omega⟩

private def seriesBatch (k : Fin 32) : ℤ := ((batchCones k).map calcConeTerm).sum

private def signedDigit (n : ℕ) : ℤ :=
  if n % 2 = 0 then (n / 2 : ℕ) else -((n / 2 : ℕ) : ℤ) - 1

private def decodeCoeffs (x : ℤ) (b : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | n + 1, w => signedDigit (w % b) + x * decodeCoeffs x b n (w / b)

private def batchTerm (k : Fin 32) : ℤ :=
  let (b, n, w) := seriesWord k.val
  decodeCoeffs seriesBase (2 ^ b) n w

set_option maxRecDepth 4096 in
private theorem batchIndices : (List.finRange 32).flatMap batchCones = List.finRange 128 := by
  decide +kernel

private theorem batchSum :
    ((List.finRange 32).map seriesBatch).sum = ((List.finRange 128).map calcConeTerm).sum := by
  rw [← batchIndices, List.map_flatMap]
  generalize List.finRange 32 = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append]
    rw [ih]
    rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem evalSeriesTerms :
    evalList id seriesBase denominator * ((List.finRange 32).map batchTerm).sum =
      evalList id seriesBase numerator * factors seriesBase masterLengths := by
  decide +kernel

private theorem concreteSeries_of_cert
    (packed_eq : packedPattern seriesBase = packedCode)
    (checks : ∀ k, seriesBatch k = batchTerm k) :
    listSeries denominator * coneSum PowerSeries.X =
      listSeries numerator * factors PowerSeries.X masterLengths := by
  apply series_of_eval _ seriesBound
  rw [packed_eq]
  change evalList id seriesBase denominator * ((List.finRange 128).map calcConeTerm).sum = _
  rw [← batchSum]
  have h : (List.finRange 32).map seriesBatch = (List.finRange 32).map batchTerm :=
    List.map_congr_left (fun c _ => checks c)
  rw [h]
  exact evalSeriesTerms

private theorem finish_from_cert
    (checks : ∀ c, ((concreteFan allConeChecks).tileWindow dir rayBound c).all checkPoint = true)
    (hs : listSeries denominator * coneSum PowerSeries.X =
      listSeries numerator * factors PowerSeries.X masterLengths) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n + 1),
      denominator.getD j 0 * (coordination (n - j) : ℤ)) = numerator.getD n 0 := by
  let f := (concreteFan allConeChecks).globalValue dir rayLength tableValue fastLocate
  have h := window_bellman_of_checks checks
  apply finish_by_series f (bellman_edist anchorRoot h) (factors PowerSeries.X masterLengths)
  · apply factors_nonzero
    simp [masterLengths]
  · rw [series_coneSum (levels_finite f h)]
    exact hs

private def win (c : Fin 128) : Bool :=
  ((concreteFan allConeChecks).tileWindow dir rayBound c).all fastMarkedPoint

private def slice (x : Fin 83) : Bool := testSlice ((x.val : ℤ) - 41)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
mutual
private theorem allSlices (x : Fin 83) : slice x = true := by
  fin_cases x <;> decide +kernel

private theorem allLines (x : Fin 83) : lineSlice ((x.val : ℤ) - 41) = true := by
  fin_cases x <;> decide +kernel
private theorem allWin (x : Fin 128) : win x = true := by
  fin_cases x <;> decide +kernel


private theorem allPatterns (k : Fin 282) : checkPattern k = true := by
  have h : allFin 282 checkPattern = true := by decide +kernel
  exact allFin_eq.mp h k
end

private theorem allWindowChecks (c : Fin 128) :
    ((concreteFan allConeChecks).tileWindow dir rayBound c).all checkPoint = true := by
  apply List.all_eq_true.mpr
  intro p hp
  have h := List.all_eq_true.mp (allWin c) p hp
  exact checkReduced_spec allPatterns p
    (checkCachedPoint_spec (profile_verified allSlices) p (checkLinePoint_of_marked allLines p h))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem packed_eq : packedPattern seriesBase = packedCode := by
  funext k
  apply of_decide_eq_true
  apply List.all_eq_true.mp
    (list_all_of_blocks checkPacked (List.finRange 282) 18 16 (by decide) ?_) k (List.mem_finRange k)
  intro i hi
  interval_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem allSeries (x : Fin 32) : seriesBatch x = batchTerm x := by
  fin_cases x <;> decide +kernel

end OMA.BarProof

theorem OMA.solution : type_of% @OMA.S_oeis_a299896.main :=
  OMA.BarProof.finish_from_cert OMA.BarProof.allWindowChecks
    (OMA.BarProof.concreteSeries_of_cert OMA.BarProof.packed_eq OMA.BarProof.allSeries)

