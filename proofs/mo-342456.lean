import OMAStatements.S_mo_342456
import Mathlib

namespace OMA.S_mo_342456

open Polynomial

private noncomputable def listToPoly {R : Type*} [Semiring R] : List R → R[X]
  | [] => 0
  | a :: as => C a + X * listToPoly as

private lemma horner_eq_eval₂ {R S : Type*} [Semiring R] [CommSemiring S] (φ : R →+* S) (x : S) (L : List R) :
    horner φ x L = (listToPoly L).eval₂ φ x := by
  induction L with
  | nil => simp [horner, listToPoly]
  | cons a as ih =>
    simp [horner, listToPoly, ih]

private lemma horner_rat_cast (L : List ℚ) (u : ℚ) :
    horner (Rat.castHom ℝ) (u : ℝ) L = ((horner id u L : ℚ) : ℝ) := by
  induction L with
  | nil => simp [horner]
  | cons a as ih =>
    rw [horner, horner, ih]
    push_cast
    rfl

private lemma horner_id_eq_eval {R : Type*} [CommSemiring R] (x : R) (L : List R) :
    horner id x L = (listToPoly L).eval x := by
  induction L with
  | nil => simp [horner, listToPoly]
  | cons a as ih =>
    simp [horner, listToPoly, ih]

private lemma listToPoly_map {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (L : List R) :
    listToPoly (L.map φ) = (listToPoly L).map φ := by
  induction L with
  | nil => simp [listToPoly]
  | cons a as ih =>
    simp [listToPoly, ih, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X]

private lemma listToPoly_natDegree_le {R : Type*} [Semiring R] (L : List R) :
    (listToPoly L).natDegree ≤ L.length := by
  induction L with
  | nil => simp [listToPoly]
  | cons a as ih =>
    rw [listToPoly]
    refine (natDegree_add_le _ _).trans ?_
    simp only [natDegree_C, zero_le, max_eq_right, List.length_cons]
    refine (natDegree_mul_le).trans ?_
    have hX : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
    omega

private lemma coeff_listToPoly_range_aux {R : Type*} [Semiring R] (P : R[X]) (n off k : ℕ) :
    (listToPoly (List.map (fun i => P.coeff (off + i)) (List.range n))).coeff k =
      if k < n then P.coeff (off + k) else 0 := by
  induction n generalizing off k with
  | zero => simp [listToPoly]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, add_zero, listToPoly]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [coeff_add, coeff_C_succ, zero_add, coeff_X_mul]
      have hmap : List.map (fun x => P.coeff (off + (x + 1))) (List.range n) =
          List.map (fun i => P.coeff ((off + 1) + i)) (List.range n) := by
        congr 1; ext x; ring_nf
      rw [hmap, ih (off + 1) k']
      split_ifs with h1 h2 h2
      · congr 1; omega
      · omega
      · omega
      · rfl

private lemma listToPoly_coeffList_reverse {R : Type*} [Semiring R] (P : R[X]) :
    listToPoly P.coeffList.reverse = P := by
  rw [Polynomial.coeffList, List.map_reverse, List.reverse_reverse]
  ext k
  have h := coeff_listToPoly_range_aux P P.degree.succ 0 k
  simp only [zero_add] at h
  rw [h]
  split_ifs with hk
  · rfl
  · symm
    apply Polynomial.coeff_eq_zero_of_degree_lt
    by_cases hP : P = 0
    · simp [hP]
    · rw [Polynomial.degree_eq_natDegree hP]
      have hdeg : P.degree.succ = P.natDegree + 1 := by
        rw [Polynomial.degree_eq_natDegree hP]
        rfl
      rw [hdeg] at hk
      exact_mod_cast (by omega : P.natDegree < k)

private lemma listToPoly_int_cast (P : ℤ[X]) :
    listToPoly (P.coeffList.reverse.map (Int.cast : ℤ → ℚ)) = P.map (Int.castRingHom ℚ) := by
  change listToPoly (P.coeffList.reverse.map (Int.castRingHom ℚ)) = _
  rw [listToPoly_map, listToPoly_coeffList_reverse]

private lemma productCheck_sound (P G H : List ℚ) (m : ℕ) (hchk : productCheck P G H m = true) :
    listToPoly P = listToPoly G ^ m * listToPoly H := by
  rw [productCheck, List.all_eq_true] at hchk
  set D := max P.length (m * G.length + H.length)
  let Q := listToPoly P - listToPoly G ^ m * listToPoly H
  have hdeg : Q.natDegree ≤ D := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact (listToPoly_natDegree_le P).trans (le_max_left _ _)
    · refine (natDegree_mul_le).trans ?_
      refine (Nat.add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_left m (listToPoly_natDegree_le G)))
        (listToPoly_natDegree_le H)).trans (le_max_right _ _)
  let s : Finset ℚ := (Finset.range (D + 1)).image (Nat.cast : ℕ → ℚ)
  have hcard : Q.natDegree < s.card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    omega
  have heval : ∀ x ∈ s, Q.eval x = 0 := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    rw [Finset.mem_range] at hi
    have hi_chk := hchk i (List.mem_range.mpr hi)
    simp only [beq_iff_eq, horner_id_eq_eval] at hi_chk
    simp [Q, eval_sub, eval_mul, eval_pow, hi_chk]
  exact sub_eq_zero.mp (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q s heval hcard)

private lemma magnitude_nonneg (bound : ℚ) (hb : 0 ≤ bound) (L : List ℚ) :
    0 ≤ magnitude bound L := by
  induction L with
  | nil => simp [magnitude]
  | cons a as ih =>
    rw [magnitude]
    exact add_nonneg (abs_nonneg a) (mul_nonneg hb ih)

private lemma variation_nonneg (bound : ℚ) (hb : 0 ≤ bound) (L : List ℚ) :
    0 ≤ variation bound L := by
  induction L with
  | nil => simp [variation]
  | cons a as ih =>
    rw [variation]
    exact add_nonneg (magnitude_nonneg bound hb as) (mul_nonneg hb ih)

private lemma magnitude_bound (bound : ℚ) (hb : 0 ≤ bound) (L : List ℚ) (x : ℝ)
    (hx : |x| ≤ (bound : ℝ)) :
    |horner (Rat.castHom ℝ) x L| ≤ (magnitude bound L : ℝ) := by
  induction L with
  | nil => simp [horner, magnitude]
  | cons a as ih =>
    simp only [horner, magnitude, Rat.cast_add, Rat.cast_abs, Rat.cast_mul, Rat.coe_castHom]
    calc |(a : ℝ) + x * horner (Rat.castHom ℝ) x as|
        ≤ |(a : ℝ)| + |x * horner (Rat.castHom ℝ) x as| := abs_add_le _ _
      _ = |(a : ℝ)| + |x| * |horner (Rat.castHom ℝ) x as| := by rw [abs_mul]
      _ ≤ |(a : ℝ)| + (bound : ℝ) * (magnitude bound as : ℝ) := by
          gcongr

private lemma variation_lipschitz (bound : ℚ) (hb : 0 ≤ bound) (L : List ℚ) (x u : ℝ)
    (hx : |x| ≤ (bound : ℝ)) (hu : |u| ≤ (bound : ℝ)) :
    |horner (Rat.castHom ℝ) x L - horner (Rat.castHom ℝ) u L| ≤
      (variation bound L : ℝ) * |x - u| := by
  induction L with
  | nil => simp [horner, variation]
  | cons a as ih =>
    rw [horner, horner, variation]
    have hsplit : ((Rat.castHom ℝ a) + x * horner (Rat.castHom ℝ) x as) -
        ((Rat.castHom ℝ a) + u * horner (Rat.castHom ℝ) u as) =
        (x - u) * horner (Rat.castHom ℝ) x as +
        u * (horner (Rat.castHom ℝ) x as - horner (Rat.castHom ℝ) u as) := by ring
    rw [hsplit]
    calc |(x - u) * horner (Rat.castHom ℝ) x as +
          u * (horner (Rat.castHom ℝ) x as - horner (Rat.castHom ℝ) u as)|
        ≤ |(x - u) * horner (Rat.castHom ℝ) x as| +
          |u * (horner (Rat.castHom ℝ) x as - horner (Rat.castHom ℝ) u as)| := abs_add_le _ _
      _ = |x - u| * |horner (Rat.castHom ℝ) x as| +
          |u| * |horner (Rat.castHom ℝ) x as - horner (Rat.castHom ℝ) u as| := by
          rw [abs_mul, abs_mul]
      _ ≤ |x - u| * (magnitude bound as : ℝ) +
          (bound : ℝ) * ((variation bound as : ℝ) * |x - u|) := by
          gcongr
          exact magnitude_bound bound hb as x hx
      _ = ((magnitude bound as + bound * variation bound as : ℚ) : ℝ) * |x - u| := by
          push_cast; ring

private lemma intervalSign_sound (L : List ℚ) (bound u v : ℚ) (s : Ordering)
    (hb : 0 ≤ bound) (hu_ge : -(bound : ℝ) ≤ (u : ℝ)) (huv : u ≤ v) (hv_le : (v : ℝ) ≤ (bound : ℝ))
    (hs : intervalSign L bound u v = some s) :
    ∀ x : ℝ, (u : ℝ) ≤ x → x ≤ (v : ℝ) →
      HasSign (horner (Rat.castHom ℝ) x L) s := by
  intro x hux hxv
  have hx_bound : |x| ≤ (bound : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hu_bound : |((u : ℚ) : ℝ)| ≤ (bound : ℝ) := abs_le.mpr ⟨hu_ge, by
    have : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
    linarith⟩
  have hlip := variation_lipschitz bound hb L x u hx_bound hu_bound
  have hxu_le : |x - u| ≤ (v : ℝ) - (u : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hux)]
    linarith
  have hvar_nn : (0 : ℝ) ≤ (variation bound L : ℝ) := by exact_mod_cast variation_nonneg bound hb L
  have hdiff : |horner (Rat.castHom ℝ) x L - horner (Rat.castHom ℝ) u L| ≤
      (variation bound L : ℝ) * ((v : ℝ) - (u : ℝ)) :=
    hlip.trans (mul_le_mul_of_nonneg_left hxu_le hvar_nn)
  rw [horner_rat_cast] at hdiff
  dsimp only [intervalSign] at hs
  split_ifs at hs with h1 h2
  · cases hs
    have h1r : ((variation bound L * (v - u) : ℚ) : ℝ) < ((horner id u L : ℚ) : ℝ) := by
      exact_mod_cast h1
    push_cast at h1r
    rw [HasSign]
    rw [abs_sub_le_iff] at hdiff
    linarith
  · cases hs
    have h2r : ((horner id u L : ℚ) : ℝ) < -((variation bound L * (v - u) : ℚ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h2r
    rw [HasSign]
    rw [abs_sub_le_iff] at hdiff
    linarith

private lemma grid_mono (b bound : ℚ) (hb : b ≤ bound) (n : ℕ) (hn : 0 < n) {i j : ℕ}
    (hij : i ≤ j) : grid b bound n i ≤ grid b bound n j := by
  dsimp [grid]
  have hn_pos : (0 : ℚ) < n := by exact_mod_cast hn
  have hij_q : (i : ℚ) ≤ (j : ℚ) := by exact_mod_cast hij
  gcongr

private lemma intervalSign_ne_eq (L : List ℚ) (bound u v : ℚ) :
    intervalSign L bound u v ≠ some .eq := by
  dsimp only [intervalSign]
  split_ifs <;> simp

private lemma tailCheck_sound (L : List ℚ) (bound b : ℚ) (n : ℕ)
    (hbb : b ≤ bound) (hb0 : 0 ≤ bound) (hb_ge : -(bound : ℝ) ≤ (b : ℝ)) (hn : 0 < n)
    (htail : tailCheck L bound b n = true) :
    ∀ x : ℝ, (b : ℝ) ≤ x → x ≤ (bound : ℝ) →
      horner (Rat.castHom ℝ) x L ≠ 0 := by
  rw [tailCheck, List.all_eq_true] at htail
  intro x hbx hx_le
  let S := (Finset.range n).filter (fun i => (grid b bound n i : ℝ) ≤ x)
  have h0S : 0 ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, ?_⟩
    simpa [grid] using hbx
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  set i := S.max' hS_ne
  have hiS : i ∈ S := Finset.max'_mem S hS_ne
  have hi_lt : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hiS).1
  have hi_le_x : (grid b bound n i : ℝ) ≤ x := (Finset.mem_filter.mp hiS).2
  have hx_le_next : x ≤ (grid b bound n (i + 1) : ℝ) := by
    by_cases hin : i + 1 = n
    · rw [hin]
      have hgn : grid b bound n n = bound := by
        dsimp [grid]
        have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp [hn_ne]
        ring
      rw [hgn]
      exact hx_le
    · have hi1_lt : i + 1 < n := by omega
      have hi1_not : i + 1 ∉ S := fun hmem => by
        have := Finset.le_max' S (i + 1) hmem
        omega
      by_contra hgt
      push Not at hgt
      exact hi1_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1_lt, hgt.le⟩)
  have his := htail i (List.mem_range.mpr hi_lt)
  rw [Option.isSome_iff_exists] at his
  obtain ⟨s, hs⟩ := his
  have hgi_ge : -(bound : ℝ) ≤ (grid b bound n i : ℝ) := by
    have hbg : b ≤ grid b bound n i := by
      have h0 : grid b bound n 0 = b := by simp [grid]
      calc b = grid b bound n 0 := h0.symm
        _ ≤ grid b bound n i := grid_mono b bound hbb n hn (Nat.zero_le i)
    linarith [(by exact_mod_cast hbg : (b : ℝ) ≤ (grid b bound n i : ℝ))]
  have hgn_le : (grid b bound n (i + 1) : ℝ) ≤ (bound : ℝ) := by
    have : grid b bound n (i + 1) ≤ grid b bound n n := grid_mono b bound hbb n hn (by omega)
    have hgn : grid b bound n n = bound := by
      dsimp [grid]
      have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp [hn_ne]
      ring
    rw [hgn] at this
    exact_mod_cast this
  have hsign := intervalSign_sound L bound (grid b bound n i) (grid b bound n (i + 1)) s
    hb0 hgi_ge (grid_mono b bound hbb n hn (Nat.le_succ i)) hgn_le hs x hi_le_x hx_le_next
  cases s <;> simp only [HasSign] at hsign
  · linarith
  · exact absurd hs (intervalSign_ne_eq L bound _ _)
  · linarith

private lemma list_sum_map_range (m : ℕ) (g : ℕ → ℕ) :
    (List.map g (List.range m)).sum = ∑ k ∈ Finset.range m, g k := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private lemma rootLimit_bound (p : ℤ[X]) (hp : p ≠ 0) (x : ℝ)
    (hx : p.eval₂ (Int.castRingHom ℝ) x = 0) :
    |x| < (rootLimit p.coeffList.reverse : ℝ) := by
  set bound := rootLimit p.coeffList.reverse
  have hsum_eq : (p.coeffList.reverse.map Int.natAbs).sum =
      ∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k).natAbs := by
    rw [Polynomial.coeffList]
    simp only [List.map_reverse, List.reverse_reverse, List.map_map]
    have hdeg : p.degree.succ = p.natDegree + 1 := by
      rw [Polynomial.degree_eq_natDegree hp]
      rfl
    rw [hdeg]
    exact list_sum_map_range (p.natDegree + 1) (Int.natAbs ∘ p.coeff)
  have hcast : ∀ n : ℤ, (n.natAbs : ℝ) = |(n : ℝ)| := fun n => by
    by_cases hn0 : 0 ≤ n
    · rw [abs_of_nonneg (by exact_mod_cast hn0), ← Int.cast_natCast, Int.natAbs_of_nonneg hn0]
    · have hn' : n ≤ 0 := by omega
      rw [abs_of_nonpos (by exact_mod_cast hn'), ← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hn']
      simp
  have hbound_ge : (2 : ℝ) + ∑ k ∈ Finset.range p.natDegree, |(p.coeff k : ℝ)| ≤ (bound : ℝ) := by
    dsimp [bound, rootLimit]
    rw [hsum_eq, Finset.sum_range_succ]
    have hlead : 1 ≤ (p.coeff p.natDegree).natAbs :=
      Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)
    push_cast
    simp_rw [hcast]
    have hlead_r : (1 : ℝ) ≤ |(p.coeff p.natDegree : ℝ)| := by
      rw [← hcast]
      exact_mod_cast hlead
    linarith
  by_contra hge
  push Not at hge
  have hx1 : 1 < |x| := by
    have hnn : 0 ≤ ∑ k ∈ Finset.range p.natDegree, |(p.coeff k : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hx0 : x ≠ 0 := fun h0 => by rw [h0, abs_zero] at hx1; linarith
  have hxpos : 0 < |x| := abs_pos.mpr hx0
  rw [Polynomial.eval₂_eq_sum_range] at hx
  rw [Finset.sum_range_succ] at hx
  have hlead_eq : |(p.coeff p.natDegree : ℝ)| * |x| ^ p.natDegree =
      |∑ k ∈ Finset.range p.natDegree, (p.coeff k : ℝ) * x ^ k| := by
    have heq : (p.coeff p.natDegree : ℝ) * x ^ p.natDegree =
        -(∑ k ∈ Finset.range p.natDegree, (p.coeff k : ℝ) * x ^ k) := by
      simpa using eq_neg_of_add_eq_zero_right hx
    rw [← abs_pow, ← abs_mul, heq, abs_neg]
  cases hd : p.natDegree with
  | zero =>
    rw [hd] at hlead_eq
    simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty, abs_zero] at hlead_eq
    have hp0_ne : p.coeff 0 ≠ 0 := by
      intro hc0
      apply hp
      ext k
      cases k with
      | zero => exact hc0
      | succ k => exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega)
    have hlead : 1 ≤ (p.coeff 0).natAbs := Int.natAbs_pos.mpr hp0_ne
    have h1 : (1 : ℝ) ≤ |(p.coeff 0 : ℝ)| := by
      rw [← hcast]; exact_mod_cast hlead
    linarith
  | succ d =>
    have hle : |∑ k ∈ Finset.range (d + 1), (p.coeff k : ℝ) * x ^ k| ≤
        (∑ k ∈ Finset.range (d + 1), |(p.coeff k : ℝ)|) * |x| ^ d := by
      calc |∑ k ∈ Finset.range (d + 1), (p.coeff k : ℝ) * x ^ k|
          ≤ ∑ k ∈ Finset.range (d + 1), |(p.coeff k : ℝ) * x ^ k| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ k ∈ Finset.range (d + 1), |(p.coeff k : ℝ)| * |x| ^ k := by
            simp_rw [abs_mul, abs_pow]
        _ ≤ ∑ k ∈ Finset.range (d + 1), |(p.coeff k : ℝ)| * |x| ^ d := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_range] at hk
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1.le (by omega)) (abs_nonneg _)
        _ = (∑ k ∈ Finset.range (d + 1), |(p.coeff k : ℝ)|) * |x| ^ d := by
            rw [← Finset.sum_mul]
    rw [hd] at hlead_eq hbound_ge
    have hle' : |(p.coeff (d + 1) : ℝ)| * |x| ^ (d + 1) ≤
        (∑ k ∈ Finset.range (d + 1), |(p.coeff k : ℝ)|) * |x| ^ d := hlead_eq.symm ▸ hle
    rw [pow_succ'] at hle'
    have hxd : 0 < |x| ^ d := pow_pos hxpos d
    have hmul : |(p.coeff (d + 1) : ℝ)| * |x| ≤ ∑ k ∈ Finset.range (d + 1), |(p.coeff k : ℝ)| :=
      le_of_mul_le_mul_right (by linarith) hxd
    have hlead : (1 : ℝ) ≤ |(p.coeff (d + 1) : ℝ)| := by
      rw [← hcast]
      have hlc : p.coeff (d + 1) ≠ 0 := by rw [← hd]; exact Polynomial.leadingCoeff_ne_zero.mpr hp
      exact_mod_cast Int.natAbs_pos.mpr hlc
    have h1x : |x| ≤ |(p.coeff (d + 1) : ℝ)| * |x| := le_mul_of_one_le_left hxpos.le hlead
    linarith

private lemma intervalSign_isSome_of_margin (L : List ℚ) (bound a b : ℚ) (hb : 0 ≤ bound)
    (hab : a ≤ b) (L_eval_ne : horner (Rat.castHom ℝ) (a : ℝ) L ≠ 0)
    (hmargin : ((variation bound L * (b - a) : ℚ) : ℝ) < |horner (Rat.castHom ℝ) (a : ℝ) L|) :
    (intervalSign L bound a b).isSome = true := by
  have ha_eq : ((horner id a L : ℚ) : ℝ) = horner (Rat.castHom ℝ) (a : ℝ) L :=
    (horner_rat_cast L a).symm
  dsimp only [intervalSign]
  rcases lt_trichotomy 0 (horner id a L) with hpos | h0 | hneg
  · have hpos_r : (0 : ℝ) < ((horner id a L : ℚ) : ℝ) := by exact_mod_cast hpos
    rw [← ha_eq, abs_of_pos hpos_r] at hmargin
    have hm_q : variation bound L * (b - a) < horner id a L := by exact_mod_cast hmargin
    simp [hm_q]
  · rw [← h0, Rat.cast_zero] at ha_eq
    exact absurd ha_eq.symm L_eval_ne
  · have hneg_r : ((horner id a L : ℚ) : ℝ) < 0 := by exact_mod_cast hneg
    rw [← ha_eq, abs_of_neg hneg_r] at hmargin
    have hnot : ¬ variation bound L * (b - a) < horner id a L := by
      have := variation_nonneg bound hb L
      have : 0 ≤ variation bound L * (b - a) := mul_nonneg this (sub_nonneg.mpr hab)
      linarith
    have hm_q : horner id a L < -(variation bound L * (b - a)) := by
      exact_mod_cast (by linarith : ((horner id a L : ℚ) : ℝ) < -((variation bound L * (b - a) : ℚ) : ℝ))
    simp [hnot, hm_q]

private lemma soundness (p f : ℤ[X]) (r : ℝ)
    (hr : IsGreatest {x : ℝ | p.eval₂ (Int.castRingHom ℝ) x = 0} r) :
    ∀ n s, exactSignStep p.coeffList.reverse f.coeffList.reverse n = some s →
      HasSign (f.eval₂ (Int.castRingHom ℝ) r) s := by
  have hp0 : p ≠ 0 := by
    intro h0
    have hr1 : r + 1 ∈ {x : ℝ | p.eval₂ (Int.castRingHom ℝ) x = 0} := by simp [h0]
    have := hr.2 hr1
    linarith
  have hp_eval_r : p.eval₂ (Int.castRingHom ℝ) r = 0 := hr.1
  intro n s hs
  rw [exactSignStep, Option.bind_eq_some_iff] at hs
  obtain ⟨⟨a, b, n', m, g, h, q⟩, _, hchk⟩ := hs
  dsimp only [checkCertificate] at hchk
  set bound := rootLimit p.coeffList.reverse
  set pRat : List ℚ := p.coeffList.reverse.map (Int.cast : ℤ → ℚ)
  set fRat : List ℚ := f.coeffList.reverse.map (Int.cast : ℤ → ℚ)
  split_ifs at hchk with hcond hprod_f
  · obtain ⟨ha_ge, hab, hb_le, hn', hm', hprod_p, hsign_g, his_h, htail⟩ := hcond
    have hbound_pos : (0 : ℚ) ≤ bound := by dsimp [bound, rootLimit]; positivity
    have hp_eq : p.map (Int.castRingHom ℚ) = listToPoly g ^ m * listToPoly h := by
      have h1 := productCheck_sound pRat g h m hprod_p
      rw [listToPoly_int_cast p] at h1
      exact h1
    have hp_eval_eq : ∀ x : ℝ, p.eval₂ (Int.castRingHom ℝ) x =
        horner (Rat.castHom ℝ) x g ^ m * horner (Rat.castHom ℝ) x h := by
      intro x
      have hcast : p.eval₂ (Int.castRingHom ℝ) x =
          (p.map (Int.castRingHom ℚ)).eval₂ (Rat.castHom ℝ) x := by
        rw [Polynomial.eval₂_map]; rfl
      rw [hcast, hp_eq, eval₂_mul, eval₂_pow, ← horner_eq_eval₂, ← horner_eq_eval₂]
    have hg_cont : Continuous (fun x : ℝ => horner (Rat.castHom ℝ) x g) := by
      simp_rw [horner_eq_eval₂]
      exact (listToPoly g).continuous_eval₂ (Rat.castHom ℝ)
    have hga_lt : horner (Rat.castHom ℝ) (a : ℝ) g * horner (Rat.castHom ℝ) (b : ℝ) g < 0 := by
      rw [horner_rat_cast g a, horner_rat_cast g b]
      exact_mod_cast hsign_g
    have h_ivt : ∃ r' ∈ Set.Icc (a : ℝ) (b : ℝ), horner (Rat.castHom ℝ) r' g = 0 := by
      rcases mul_neg_iff.mp hga_lt with ⟨hga_pos, hgb_neg⟩ | ⟨hga_neg, hgb_pos⟩
      · exact intermediate_value_Icc' (by exact_mod_cast hab.le) hg_cont.continuousOn ⟨hgb_neg.le, hga_pos.le⟩
      · exact intermediate_value_Icc (by exact_mod_cast hab.le) hg_cont.continuousOn ⟨hga_neg.le, hgb_pos.le⟩
    obtain ⟨r', ⟨har', _⟩, hgr'⟩ := h_ivt
    have hpr' : p.eval₂ (Int.castRingHom ℝ) r' = 0 := by
      rw [hp_eval_eq, hgr', zero_pow hm'.ne', zero_mul]
    have ha_le_r : (a : ℝ) ≤ r := har'.trans (hr.2 hpr')
    have hr_lt_b : r < (b : ℝ) := by
      by_contra hbr
      push Not at hbr
      have hr_le_bound : r ≤ (bound : ℝ) := (le_abs_self r).trans (rootLimit_bound p hp0 r hp_eval_r).le
      have hp_ne := tailCheck_sound pRat bound b n' hb_le hbound_pos
        ((by exact_mod_cast ha_ge : -(bound : ℝ) ≤ (a : ℝ)).trans (by exact_mod_cast hab.le))
        hn' htail r hbr hr_le_bound
      have hp_eq_r : horner (Rat.castHom ℝ) r pRat = p.eval₂ (Int.castRingHom ℝ) r := by
        rw [horner_eq_eval₂, listToPoly_int_cast p, eval₂_map]
        rfl
      rw [hp_eq_r] at hp_ne
      exact hp_ne hp_eval_r
    have hr_in : r ∈ Set.Icc (a : ℝ) (b : ℝ) := ⟨ha_le_r, hr_lt_b.le⟩
    rw [Option.isSome_iff_exists] at his_h
    obtain ⟨sh, hsh⟩ := his_h
    have hh_sign := intervalSign_sound h bound a b sh hbound_pos (by exact_mod_cast ha_ge) hab.le
      (by exact_mod_cast hb_le) hsh r hr_in.1 hr_in.2
    have hh_ne : horner (Rat.castHom ℝ) r h ≠ 0 := by
      cases sh <;> simp only [HasSign] at hh_sign
      · linarith
      · exact absurd hsh (intervalSign_ne_eq h bound a b)
      · linarith
    have hg_r : horner (Rat.castHom ℝ) r g = 0 := by
      have hp0r := hp_eval_r
      rw [hp_eval_eq] at hp0r
      rcases mul_eq_zero.mp hp0r with hgm | hh0
      · exact eq_zero_of_pow_eq_zero hgm
      · exact absurd hh0 hh_ne
    have hf_eval_eq : f.eval₂ (Int.castRingHom ℝ) r = horner (Rat.castHom ℝ) r fRat := by
      rw [horner_eq_eval₂, listToPoly_int_cast f, eval₂_map]
      rfl
    cases hchk
    have hf_eq := productCheck_sound fRat g q 1 hprod_f
    rw [pow_one] at hf_eq
    rw [hf_eval_eq, horner_eq_eval₂, hf_eq, eval₂_mul, ← horner_eq_eval₂, hg_r, zero_mul]
    simp [HasSign]
  · obtain ⟨ha_ge, hab, hb_le, hn', hm', hprod_p, hsign_g, _, htail⟩ := hcond
    have hbound_pos : (0 : ℚ) ≤ bound := by dsimp [bound, rootLimit]; positivity
    have hp_eq : p.map (Int.castRingHom ℚ) = listToPoly g ^ m * listToPoly h := by
      have h1 := productCheck_sound pRat g h m hprod_p
      rw [listToPoly_int_cast p] at h1
      exact h1
    have hp_eval_eq : ∀ x : ℝ, p.eval₂ (Int.castRingHom ℝ) x =
        horner (Rat.castHom ℝ) x g ^ m * horner (Rat.castHom ℝ) x h := by
      intro x
      have hcast : p.eval₂ (Int.castRingHom ℝ) x =
          (p.map (Int.castRingHom ℚ)).eval₂ (Rat.castHom ℝ) x := by
        rw [Polynomial.eval₂_map]; rfl
      rw [hcast, hp_eq, eval₂_mul, eval₂_pow, ← horner_eq_eval₂, ← horner_eq_eval₂]
    have hg_cont : Continuous (fun x : ℝ => horner (Rat.castHom ℝ) x g) := by
      simp_rw [horner_eq_eval₂]
      exact (listToPoly g).continuous_eval₂ (Rat.castHom ℝ)
    have hga_lt : horner (Rat.castHom ℝ) (a : ℝ) g * horner (Rat.castHom ℝ) (b : ℝ) g < 0 := by
      rw [horner_rat_cast g a, horner_rat_cast g b]
      exact_mod_cast hsign_g
    have h_ivt : ∃ r' ∈ Set.Icc (a : ℝ) (b : ℝ), horner (Rat.castHom ℝ) r' g = 0 := by
      rcases mul_neg_iff.mp hga_lt with ⟨hga_pos, hgb_neg⟩ | ⟨hga_neg, hgb_pos⟩
      · exact intermediate_value_Icc' (by exact_mod_cast hab.le) hg_cont.continuousOn ⟨hgb_neg.le, hga_pos.le⟩
      · exact intermediate_value_Icc (by exact_mod_cast hab.le) hg_cont.continuousOn ⟨hga_neg.le, hgb_pos.le⟩
    obtain ⟨r', ⟨har', _⟩, hgr'⟩ := h_ivt
    have hpr' : p.eval₂ (Int.castRingHom ℝ) r' = 0 := by
      rw [hp_eval_eq, hgr', zero_pow hm'.ne', zero_mul]
    have ha_le_r : (a : ℝ) ≤ r := har'.trans (hr.2 hpr')
    have hr_lt_b : r < (b : ℝ) := by
      by_contra hbr
      push Not at hbr
      have hr_le_bound : r ≤ (bound : ℝ) := (le_abs_self r).trans (rootLimit_bound p hp0 r hp_eval_r).le
      have hp_ne := tailCheck_sound pRat bound b n' hb_le hbound_pos
        ((by exact_mod_cast ha_ge : -(bound : ℝ) ≤ (a : ℝ)).trans (by exact_mod_cast hab.le))
        hn' htail r hbr hr_le_bound
      have hp_eq_r : horner (Rat.castHom ℝ) r pRat = p.eval₂ (Int.castRingHom ℝ) r := by
        rw [horner_eq_eval₂, listToPoly_int_cast p, eval₂_map]
        rfl
      rw [hp_eq_r] at hp_ne
      exact hp_ne hp_eval_r
    have hf_eval_eq : f.eval₂ (Int.castRingHom ℝ) r = horner (Rat.castHom ℝ) r fRat := by
      rw [horner_eq_eval₂, listToPoly_int_cast f, eval₂_map]
      rfl
    rw [hf_eval_eq]
    exact intervalSign_sound fRat bound a b s hbound_pos (by exact_mod_cast ha_ge) hab.le
      (by exact_mod_cast hb_le) hchk r ha_le_r hr_lt_b.le

private lemma completeness (p f : ℤ[X]) (r : ℝ)
    (hr : IsGreatest {x : ℝ | p.eval₂ (Int.castRingHom ℝ) x = 0} r) :
    ∃ n s, exactSignStep p.coeffList.reverse f.coeffList.reverse n = some s := by
  have hp0 : p ≠ 0 := by
    intro h0
    have hr1 : r + 1 ∈ {x : ℝ | p.eval₂ (Int.castRingHom ℝ) x = 0} := by simp [h0]
    have := hr.2 hr1
    linarith
  have hp_eval_r : p.eval₂ (Int.castRingHom ℝ) r = 0 := hr.1
  set bound := rootLimit p.coeffList.reverse
  set pRat : List ℚ := p.coeffList.reverse.map (Int.cast : ℤ → ℚ)
  set fRat : List ℚ := f.coeffList.reverse.map (Int.cast : ℤ → ℚ)
  have hbound_pos : (0 : ℚ) ≤ bound := by dsimp [bound, rootLimit]; positivity
  let pQ : ℚ[X] := p.map (Int.castRingHom ℚ)
  let fQ : ℚ[X] := f.map (Int.castRingHom ℚ)
  have hpQ0 : pQ ≠ 0 := by
    intro h0
    apply hp0
    ext k
    have := congr_arg (fun q : ℚ[X] => q.coeff k) h0
    simpa [pQ] using this
  have haeval_p : Polynomial.aeval r pQ = 0 := by
    rw [Polynomial.aeval_def]
    change pQ.eval₂ (Rat.castHom ℝ) r = 0
    rw [Polynomial.eval₂_map]
    exact hp_eval_r
  have hr_alg : IsAlgebraic ℚ r := ⟨pQ, hpQ0, haeval_p⟩
  have hr_int : IsIntegral ℚ r := isAlgebraic_iff_isIntegral.mp hr_alg
  let gPoly : ℚ[X] := minpoly ℚ r
  have hg_irr : Irreducible gPoly := minpoly.irreducible hr_int
  have hg_sep : gPoly.Separable := hg_irr.separable
  have hg_monic : gPoly.Monic := minpoly.monic hr_int
  have hg_aeval : Polynomial.aeval r gPoly = 0 := minpoly.aeval ℚ r
  have hg_deriv_ne : Polynomial.aeval r gPoly.derivative ≠ 0 :=
    hg_sep.aeval_derivative_ne_zero hg_aeval
  classical
  have hm_exists : ∃ k : ℕ, ¬ gPoly ^ k ∣ pQ := by
    refine ⟨pQ.natDegree + 1, fun hdvd => ?_⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd hpQ0
    have hpow_deg : (gPoly ^ (pQ.natDegree + 1)).natDegree = (pQ.natDegree + 1) * gPoly.natDegree :=
      hg_monic.natDegree_pow (pQ.natDegree + 1)
    have hdeg_pos : 0 < gPoly.natDegree := minpoly.natDegree_pos hr_int
    rw [hpow_deg] at hle
    nlinarith
  let m0 := Nat.find hm_exists
  have hm0_not : ¬ gPoly ^ m0 ∣ pQ := Nat.find_spec hm_exists
  have hg_dvd_p : gPoly ∣ pQ := minpoly.dvd ℚ r haeval_p
  have hm0_ge2 : 2 ≤ m0 := by
    by_contra hlt
    push Not at hlt
    interval_cases h : m0
    · exact hm0_not (by simp)
    · exact hm0_not (by simpa using hg_dvd_p)
  set m := m0 - 1
  have hm_pos : 0 < m := by omega
  have hm_dvd : gPoly ^ m ∣ pQ := by
    by_contra hnd
    exact Nat.find_min hm_exists (by omega : m < m0) hnd
  obtain ⟨hPoly, hpQ_eq⟩ := hm_dvd
  have hh_ndvd : ¬ gPoly ∣ hPoly := by
    intro ⟨w, hw⟩
    apply hm0_not
    have hm1 : m0 = m + 1 := by omega
    rw [hm1, pow_succ]
    exact ⟨w, by rw [hpQ_eq, hw]; ring⟩
  have hh_aeval_ne : Polynomial.aeval r hPoly ≠ 0 :=
    fun hh0 => hh_ndvd (minpoly.dvd ℚ r hh0)
  let g := gPoly.coeffList.reverse
  let h := hPoly.coeffList.reverse
  let q := (if Polynomial.aeval r fQ = 0 then fQ / gPoly else 0).coeffList.reverse
  have hring : Rat.castHom ℝ = algebraMap ℚ ℝ := RingHom.ext fun _ => rfl
  let gR : ℝ[X] := gPoly.map (algebraMap ℚ ℝ)
  have hgR_eval_eq : ∀ x : ℝ, horner (Rat.castHom ℝ) x g = gR.eval x := fun x => by
    rw [horner_eq_eval₂, listToPoly_coeffList_reverse, hring, Polynomial.eval_map]
  have hgR_r : gR.eval r = 0 := by
    simpa [gR, Polynomial.aeval_def, Polynomial.eval_map] using hg_aeval
  have hgR_deriv : gR.derivative.eval r ≠ 0 := by
    have hdm : gR.derivative = gPoly.derivative.map (algebraMap ℚ ℝ) :=
      Polynomial.derivative_map (p := gPoly) (f := algebraMap ℚ ℝ)
    rw [hdm, Polynomial.eval_map]
    simpa [Polynomial.aeval_def] using hg_deriv_ne
  have htend_g : Filter.Tendsto (fun x : ℝ => (x - r)⁻¹ * (gR.eval x - gR.eval r))
      (nhdsWithin r {r}ᶜ) (nhds (gR.derivative.eval r)) :=
    hasDerivAt_iff_tendsto_slope.mp (gR.hasDerivAt r)
  rw [Metric.tendsto_nhds] at htend_g
  have hball_g := htend_g |gR.derivative.eval r| (abs_pos.mpr hgR_deriv)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hball_g
  obtain ⟨δg, hδg_pos, hδg⟩ := hball_g
  let hR : ℝ[X] := hPoly.map (algebraMap ℚ ℝ)
  have hhR_eval_eq : ∀ x : ℝ, horner (Rat.castHom ℝ) x h = hR.eval x := fun x => by
    rw [horner_eq_eval₂, listToPoly_coeffList_reverse, hring, Polynomial.eval_map]
  have hhR_r : hR.eval r ≠ 0 := by
    simpa [hR, Polynomial.aeval_def, Polynomial.eval_map] using hh_aeval_ne
  obtain ⟨δh1, hδh1_pos, hδh1⟩ := Metric.continuous_iff.mp hR.continuous r (|hR.eval r| / 2) (by positivity)
  let δh : ℝ := min δh1 (|hR.eval r| / (4 * ((variation bound h : ℝ) + 1)))
  have hδh_pos : 0 < δh := lt_min hδh1_pos (by
    have := variation_nonneg bound hbound_pos h; positivity)
  let fR : ℝ[X] := fQ.map (algebraMap ℚ ℝ)
  have hfR_eval_eq : ∀ x : ℝ, horner (Rat.castHom ℝ) x fRat = fR.eval x := fun x => by
    rw [horner_eq_eval₂, listToPoly_int_cast f, hring, Polynomial.eval_map]
  have hf_δ : ∃ δf : ℝ, 0 < δf ∧ (fR.eval r ≠ 0 →
      ∀ a b : ℚ, r - δf < (a : ℝ) → (a : ℝ) < r → r < (b : ℝ) → (b : ℝ) < r + δf →
        (intervalSign fRat bound a b).isSome = true) := by
    by_cases hfr0 : fR.eval r = 0
    · exact ⟨1, one_pos, fun hne => absurd hfr0 hne⟩
    · obtain ⟨δf1, hδf1_pos, hδf1⟩ := Metric.continuous_iff.mp fR.continuous r (|fR.eval r| / 2) (by positivity)
      let δf : ℝ := min δf1 (|fR.eval r| / (4 * ((variation bound fRat : ℝ) + 1)))
      have hδf_pos : 0 < δf := lt_min hδf1_pos (by
        have := variation_nonneg bound hbound_pos fRat; positivity)
      refine ⟨δf, hδf_pos, fun _ a b har' har hrb hrb' => ?_⟩
      have ha_dist : dist (a : ℝ) r < δf1 := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        linarith [min_le_left δf1 (|fR.eval r| / (4 * ((variation bound fRat : ℝ) + 1)))]
      have hfa_diff := hδf1 (a : ℝ) ha_dist
      rw [Real.dist_eq, abs_sub_comm] at hfa_diff
      have hfa_lb : |fR.eval r| / 2 < |fR.eval (a : ℝ)| := by
        have := abs_sub_abs_le_abs_sub (fR.eval r) (fR.eval (a : ℝ)); linarith
      have hba_lt : (b : ℝ) - (a : ℝ) < 2 * δf := by linarith
      have hmargin : ((variation bound fRat * (b - a) : ℚ) : ℝ) < |fR.eval (a : ℝ)| := by
        have hv_nn : (0 : ℝ) ≤ (variation bound fRat : ℝ) := by
          exact_mod_cast variation_nonneg bound hbound_pos fRat
        have hδf_le : δf ≤ |fR.eval r| / (4 * ((variation bound fRat : ℝ) + 1)) := min_le_right _ _
        have h1 : (variation bound fRat : ℝ) * ((b : ℝ) - (a : ℝ)) ≤
            (variation bound fRat : ℝ) * (2 * δf) := mul_le_mul_of_nonneg_left hba_lt.le hv_nn
        have h2 : (variation bound fRat : ℝ) * (2 * δf) ≤
            (variation bound fRat : ℝ) * (2 * (|fR.eval r| / (4 * ((variation bound fRat : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left (by linarith) hv_nn
        have h3 : (variation bound fRat : ℝ) * (2 * (|fR.eval r| / (4 * ((variation bound fRat : ℝ) + 1)))) <
            |fR.eval r| / 2 := by
          have hpos_den : (0 : ℝ) < (variation bound fRat : ℝ) + 1 := by linarith
          field_simp [hpos_den.ne']
          have : (0 : ℝ) < |fR.eval r| := abs_pos.mpr hfr0
          nlinarith
        push_cast; linarith
      rw [← hfR_eval_eq] at hmargin
      exact intervalSign_isSome_of_margin fRat bound a b hbound_pos (by exact_mod_cast (har.trans hrb).le)
        (by rw [hfR_eval_eq]; intro h0; rw [h0, abs_zero] at hfa_lb; linarith [abs_pos.mpr hfr0])
        hmargin
  obtain ⟨δf, hδf_pos, hδf⟩ := hf_δ
  have hrb_lim := rootLimit_bound p hp0 r hp_eval_r
  rw [abs_lt] at hrb_lim
  let δ := min (min δg δh) (min δf (min (r - (-(bound : ℝ))) ((bound : ℝ) - r)))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min hδg_pos hδh_pos) (lt_min hδf_pos (lt_min (by linarith) (by linarith)))
  obtain ⟨a, har1, har2⟩ := exists_rat_btwn (show r - δ < r by linarith)
  obtain ⟨b, hrb1, hrb2⟩ := exists_rat_btwn (show r < r + δ by linarith)
  have ha_ge : -bound ≤ a := by
    have : δ ≤ r - (-(bound : ℝ)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact_mod_cast (by linarith : -(bound : ℝ) ≤ (a : ℝ))
  have hb_lt_bound : (b : ℝ) < (bound : ℝ) := by
    have : δ ≤ (bound : ℝ) - r := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hb_le : b ≤ bound := by exact_mod_cast hb_lt_bound.le
  have hab : a < b := by exact_mod_cast har2.trans hrb1
  let pR : ℝ[X] := pQ.map (algebraMap ℚ ℝ)
  have hpR_eval : ∀ x : ℝ, pR.eval x = p.eval₂ (Int.castRingHom ℝ) x := fun x => by
    simp only [pR, pQ, Polynomial.eval_map, Polynomial.eval₂_map]
    rfl
  have hpR_ne_on : ∀ x ∈ Set.Icc (b : ℝ) (bound : ℝ), |pR.eval x| ≠ 0 := by
    intro x hx h0
    rw [abs_eq_zero, hpR_eval] at h0
    have := hr.2 h0
    linarith [hx.1]
  obtain ⟨x0, hx0_mem, hx0_min⟩ := isCompact_Icc.exists_isMinOn ⟨(b : ℝ), le_rfl, hb_lt_bound.le⟩
    pR.continuous.abs.continuousOn
  set m0 := |pR.eval x0|
  have hm0_pos : 0 < m0 := abs_pos.mpr (by simpa [m0] using hpR_ne_on x0 hx0_mem)
  obtain ⟨n', hn'_gt⟩ := exists_nat_gt ((variation bound pRat : ℝ) * ((bound : ℝ) - (b : ℝ)) / m0)
  have hn'_pos : 0 < n' := by
    have hnn : 0 ≤ (variation bound pRat : ℝ) * ((bound : ℝ) - (b : ℝ)) / m0 := by
      have := variation_nonneg bound hbound_pos pRat
      exact div_nonneg (mul_nonneg (by exact_mod_cast this) (by linarith)) hm0_pos.le
    exact_mod_cast hnn.trans_lt hn'_gt
  let cert : Certificate := (a, b, n', m, g, h, q)
  refine ⟨Encodable.encode cert, ?_⟩
  have hcheck_some : (checkCertificate p.coeffList.reverse f.coeffList.reverse cert).isSome = true := by
    dsimp only [checkCertificate, cert]
    have hprod_p : productCheck pRat g h m = true := by
      rw [productCheck, List.all_eq_true]
      intro i _
      rw [beq_iff_eq, horner_id_eq_eval, horner_id_eq_eval, horner_id_eq_eval]
      have h1 : listToPoly pRat = pQ := listToPoly_int_cast p
      rw [h1, listToPoly_coeffList_reverse gPoly, listToPoly_coeffList_reverse hPoly, hpQ_eq, eval_mul, eval_pow]
    have hsign_g : horner id a g * horner id b g < 0 := by
      have hδ_le_g : δ ≤ δg := (min_le_left _ _).trans (min_le_left _ _)
      have ha_dist : dist (a : ℝ) r < δg := by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
      have hb_dist : dist (b : ℝ) r < δg := by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
      have hga_sl := hδg ha_dist har2.ne
      have hgb_sl := hδg hb_dist hrb1.ne'
      rw [Real.dist_eq, hgR_r, sub_zero] at hga_sl hgb_sl
      have hsg : ∀ x : ℝ, |((x - r)⁻¹ * gR.eval x) - gR.derivative.eval r| < |gR.derivative.eval r| →
          0 < (x - r)⁻¹ * gR.eval x * gR.derivative.eval r := by
        intro x hxsl
        have := abs_sub_lt_iff.mp hxsl
        rcases lt_trichotomy (gR.derivative.eval r) 0 with hd | hd | hd
        · have : (x - r)⁻¹ * gR.eval x < 0 := by rw [abs_of_neg hd] at this; linarith
          exact mul_pos_of_neg_of_neg this hd
        · exact absurd hd hgR_deriv
        · have : 0 < (x - r)⁻¹ * gR.eval x := by rw [abs_of_pos hd] at this; linarith
          exact mul_pos this hd
      have hprod_pos := mul_pos (hsg a hga_sl) (hsg b hgb_sl)
      have hden_neg : ((a : ℝ) - r) * ((b : ℝ) - r) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by linarith)
      have hgR_prod : gR.eval (a : ℝ) * gR.eval (b : ℝ) < 0 := by
        have hd2 : 0 < gR.derivative.eval r ^ 2 := sq_pos_of_ne_zero hgR_deriv
        have hinv : ((a : ℝ) - r)⁻¹ * ((b : ℝ) - r)⁻¹ < 0 := by rw [← mul_inv]; exact inv_lt_zero.mpr hden_neg
        have hrew : (((a : ℝ) - r)⁻¹ * gR.eval (a : ℝ) * gR.derivative.eval r) *
            (((b : ℝ) - r)⁻¹ * gR.eval (b : ℝ) * gR.derivative.eval r) =
            (((a : ℝ) - r)⁻¹ * ((b : ℝ) - r)⁻¹) * (gR.eval (a : ℝ) * gR.eval (b : ℝ)) *
              gR.derivative.eval r ^ 2 := by ring
        rw [hrew] at hprod_pos
        by_contra hge
        push Not at hge
        have hle0 : ((a : ℝ) - r)⁻¹ * ((b : ℝ) - r)⁻¹ * (gR.eval (a : ℝ) * gR.eval (b : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hinv.le hge
        have hle1 : ((a : ℝ) - r)⁻¹ * ((b : ℝ) - r)⁻¹ * (gR.eval (a : ℝ) * gR.eval (b : ℝ)) *
            gR.derivative.eval r ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle0 hd2.le
        linarith
      have hga_eq : ((horner id a g : ℚ) : ℝ) = gR.eval (a : ℝ) := by
        rw [← hgR_eval_eq, horner_rat_cast]
      have hgb_eq : ((horner id b g : ℚ) : ℝ) = gR.eval (b : ℝ) := by
        rw [← hgR_eval_eq, horner_rat_cast]
      exact_mod_cast (by push_cast; rw [hga_eq, hgb_eq]; exact hgR_prod : ((horner id a g * horner id b g : ℚ) : ℝ) < 0)
    have his_h : (intervalSign h bound a b).isSome = true := by
      have hδ_le_h : δ ≤ δh := (min_le_left _ _).trans (min_le_right _ _)
      have ha_dist : dist (a : ℝ) r < δh1 := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        linarith [min_le_left δh1 (|hR.eval r| / (4 * ((variation bound h : ℝ) + 1)))]
      have hha_diff := hδh1 (a : ℝ) ha_dist
      rw [Real.dist_eq, abs_sub_comm] at hha_diff
      have hha_lb : |hR.eval r| / 2 < |hR.eval (a : ℝ)| := by
        have := abs_sub_abs_le_abs_sub (hR.eval r) (hR.eval (a : ℝ)); linarith
      have hba_lt : (b : ℝ) - (a : ℝ) < 2 * δh := by linarith
      have hmargin : ((variation bound h * (b - a) : ℚ) : ℝ) < |hR.eval (a : ℝ)| := by
        have hv_nn : (0 : ℝ) ≤ (variation bound h : ℝ) := by exact_mod_cast variation_nonneg bound hbound_pos h
        have hδh_le : δh ≤ |hR.eval r| / (4 * ((variation bound h : ℝ) + 1)) := min_le_right _ _
        have h1 : (variation bound h : ℝ) * ((b : ℝ) - (a : ℝ)) ≤ (variation bound h : ℝ) * (2 * δh) :=
          mul_le_mul_of_nonneg_left hba_lt.le hv_nn
        have h2 : (variation bound h : ℝ) * (2 * δh) ≤
            (variation bound h : ℝ) * (2 * (|hR.eval r| / (4 * ((variation bound h : ℝ) + 1)))) :=
          mul_le_mul_of_nonneg_left (by linarith) hv_nn
        have h3 : (variation bound h : ℝ) * (2 * (|hR.eval r| / (4 * ((variation bound h : ℝ) + 1)))) <
            |hR.eval r| / 2 := by
          have hpos_den : (0 : ℝ) < (variation bound h : ℝ) + 1 := by linarith
          field_simp [hpos_den.ne']
          have : (0 : ℝ) < |hR.eval r| := abs_pos.mpr hhR_r
          nlinarith
        push_cast; linarith
      rw [← hhR_eval_eq] at hmargin
      exact intervalSign_isSome_of_margin h bound a b hbound_pos hab.le
        (by rw [hhR_eval_eq]; intro h0; rw [h0, abs_zero] at hha_lb; linarith [abs_pos.mpr hhR_r])
        hmargin
    have htail : tailCheck pRat bound b n' = true := by
      rw [tailCheck, List.all_eq_true]
      intro i hi
      rw [List.mem_range] at hi
      set u := grid b bound n' i
      set v := grid b bound n' (i + 1)
      have hu_mem : (u : ℝ) ∈ Set.Icc (b : ℝ) (bound : ℝ) := by
        have hbu : b ≤ u := by
          have : grid b bound n' 0 = b := by simp [grid]
          rw [← this]; exact grid_mono b bound hb_le n' hn'_pos (Nat.zero_le i)
        have hub : u ≤ bound := by
          have := grid_mono b bound hb_le n' hn'_pos (by omega : i ≤ n')
          have hgn : grid b bound n' n' = bound := by
            dsimp [grid]; have hn_ne : (n' : ℚ) ≠ 0 := by exact_mod_cast hn'_pos.ne'
            field_simp [hn_ne]; ring
          rwa [hgn] at this
        exact ⟨by exact_mod_cast hbu, by exact_mod_cast hub⟩
      have hm0_le : m0 ≤ |pR.eval (u : ℝ)| := hx0_min hu_mem
      have hvu : (v : ℝ) - (u : ℝ) = ((bound : ℝ) - (b : ℝ)) / (n' : ℝ) := by
        dsimp [u, v, grid]; push_cast
        have hn_ne : (n' : ℝ) ≠ 0 := by exact_mod_cast hn'_pos.ne'
        field_simp [hn_ne]; ring
      have hmargin : ((variation bound pRat * (v - u) : ℚ) : ℝ) < |pR.eval (u : ℝ)| := by
        push_cast; rw [hvu]
        have hn_pos_r : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast hn'_pos
        have hlt_mul : (variation bound pRat : ℝ) * ((bound : ℝ) - (b : ℝ)) < m0 * (n' : ℝ) :=
          (div_lt_iff₀ hm0_pos).mp hn'_gt |>.trans_eq (mul_comm _ _)
        have hlt_div : (variation bound pRat : ℝ) * (((bound : ℝ) - (b : ℝ)) / (n' : ℝ)) < m0 := by
          rw [← mul_div_assoc, div_lt_iff₀ hn_pos_r]; exact hlt_mul
        linarith
      have hpu_eq : horner (Rat.castHom ℝ) (u : ℝ) pRat = pR.eval (u : ℝ) := by
        rw [horner_eq_eval₂, listToPoly_int_cast p, hring]
        simp [pR, pQ, Polynomial.eval_map]
      rw [← hpu_eq] at hmargin
      exact intervalSign_isSome_of_margin pRat bound u v hbound_pos
        (grid_mono b bound hb_le n' hn'_pos (Nat.le_succ i))
        (by rw [hpu_eq]; intro h0; rw [h0, abs_zero] at hm0_le; linarith)
        hmargin
    have hcond : -bound ≤ a ∧ a < b ∧ b ≤ bound ∧ 0 < n' ∧ 0 < m ∧
        productCheck pRat g h m = true ∧ horner id a g * horner id b g < 0 ∧
        (intervalSign h bound a b).isSome = true ∧ tailCheck pRat bound b n' = true :=
      ⟨ha_ge, hab, hb_le, hn'_pos, hm_pos, hprod_p, hsign_g, his_h, htail⟩
    rw [if_pos hcond]
    by_cases hfr0 : Polynomial.aeval r fQ = 0
    · have hprod_f : productCheck fRat g q 1 = true := by
        rw [productCheck, List.all_eq_true]
        intro i _
        rw [beq_iff_eq, horner_id_eq_eval, horner_id_eq_eval, horner_id_eq_eval, pow_one]
        have h1 : listToPoly fRat = fQ := by
          dsimp [fRat, fQ]
          change listToPoly (f.coeffList.reverse.map (Int.castRingHom ℚ)) = _
          rw [listToPoly_map, listToPoly_coeffList_reverse]
        have h3 : listToPoly q = fQ / gPoly := by
          dsimp [q]; rw [if_pos hfr0, listToPoly_coeffList_reverse]
        have hdvd_f : gPoly ∣ fQ := minpoly.dvd ℚ r hfr0
        rw [h1, listToPoly_coeffList_reverse gPoly, h3, ← eval_mul,
          EuclideanDomain.mul_div_cancel' hg_irr.ne_zero hdvd_f]
      have hprod_f' : productCheck (List.map Int.cast f.coeffList).reverse g q 1 = true := by
        simpa [fRat, List.map_reverse] using hprod_f
      simp [hprod_f']
    · have hfrR0 : fR.eval r ≠ 0 := by
        simpa [fR, Polynomial.aeval_def, Polynomial.eval_map] using hfr0
      have hδf_app := hδf hfrR0 a b
        (by have : δ ≤ δf := (min_le_right _ _).trans (min_le_left _ _); linarith) har2 hrb1
        (by have : δ ≤ δf := (min_le_right _ _).trans (min_le_left _ _); linarith)
      split_ifs with hpf
      · rfl
      · exact hδf_app
  rw [Option.isSome_iff_exists] at hcheck_some
  obtain ⟨s, hs⟩ := hcheck_some
  exact ⟨s, by simpa [exactSignStep, Encodable.encodek] using hs⟩

end OMA.S_mo_342456

open OMA.S_mo_342456

theorem OMA.solution : type_of% @OMA.S_mo_342456.main := fun p f r hr =>
  ⟨completeness p f r hr, soundness p f r hr⟩
