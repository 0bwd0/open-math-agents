import OMAStatements.S_mo_309500

/-!
# Regge symmetry of Wigner 6j-symbols for highest weights up to 4

Source: https://mathoverflow.net/questions/309500

We verify Regge symmetry for all admissible tuples `(a, b, c, d, e, f)` with entries
at most `4`. Using an unnormalized `ℤ × ℕ` rational pair representation `QPair` and a
list-indexed recursive sum `racahPairSum` matching `racahSum` over `Finset.Icc`, we
verify admissibility preservation, triangle-coefficient product equality, and Racah sum
equality across all `5^6` tuples (partitioned by `a = 0, 1, 2, 3, 4`) by `decide`.
-/

namespace OMA.P_mo_309500

private abbrev Adm := OMA.S_mo_309500.Adm

private def admB (x y z : ℕ) : Bool :=
  decide (Adm x y z)

private structure QPair where
  num : ℤ
  den : ℕ
  deriving DecidableEq

private def QPair.toRat (p : QPair) : ℚ :=
  (p.num : ℚ) / (p.den : ℚ)

private def QPair.add (p q : QPair) : QPair :=
  ⟨p.num * (q.den : ℤ) + q.num * (p.den : ℤ), p.den * q.den⟩

private lemma QPair.add_toRat {p q : QPair} (hp : 0 < p.den) (hq : 0 < q.den) :
    (p.add q).toRat = p.toRat + q.toRat := by
  have hp0 : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hq0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp only [QPair.toRat, QPair.add, Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp [hp0, hq0]

private lemma QPair.eq_of_cross {p q : QPair} (hp : 0 < p.den) (hq : 0 < q.den)
    (h : p.num * (q.den : ℤ) = q.num * (p.den : ℤ)) :
    p.toRat = q.toRat := by
  have hp0 : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hq0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hq_rat : (p.num : ℚ) * (q.den : ℚ) = (q.num : ℚ) * (p.den : ℚ) := by
    exact_mod_cast h
  simp only [QPair.toRat]
  rw [div_eq_div_iff hp0 hq0]
  exact hq_rat

private def triNum (x y z : ℕ) : ℕ :=
  ((x + y - z) / 2).factorial * ((x + z - y) / 2).factorial * ((y + z - x) / 2).factorial

private def triDen (x y z : ℕ) : ℕ :=
  ((x + y + z) / 2 + 1).factorial

private lemma triDen_pos (x y z : ℕ) : 0 < triDen x y z :=
  Nat.factorial_pos _

private lemma triSq_eq_div (x y z : ℕ) :
    OMA.S_mo_309500.triSq x y z = (triNum x y z : ℚ) / (triDen x y z : ℚ) := by
  simp only [OMA.S_mo_309500.triSq, triNum, triDen, Nat.cast_mul]

private def triProdNum (a b c d e f : ℕ) : ℕ :=
  triNum a b c * triNum a e f * triNum d b f * triNum d e c

private def triProdDen (a b c d e f : ℕ) : ℕ :=
  triDen a b c * triDen a e f * triDen d b f * triDen d e c

private lemma triProdDen_pos (a b c d e f : ℕ) : 0 < triProdDen a b c d e f := by
  unfold triProdDen
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (triDen_pos _ _ _) (triDen_pos _ _ _))
    (triDen_pos _ _ _)) (triDen_pos _ _ _)

private lemma triSqProd_eq_div (a b c d e f : ℕ) :
    OMA.S_mo_309500.triSq a b c * OMA.S_mo_309500.triSq a e f *
        OMA.S_mo_309500.triSq d b f * OMA.S_mo_309500.triSq d e c =
      (triProdNum a b c d e f : ℚ) / (triProdDen a b c d e f : ℚ) := by
  simp only [triSq_eq_div, triProdNum, triProdDen, Nat.cast_mul]
  ring

private def racahLo (a b c d e f : ℕ) : ℕ :=
  max (max ((a + b + c) / 2) ((a + e + f) / 2)) (max ((d + b + f) / 2) ((d + e + c) / 2))

private def racahHi (a b c d e f : ℕ) : ℕ :=
  min (min ((a + b + d + e) / 2) ((b + c + e + f) / 2)) ((a + c + d + f) / 2)

private def racahTermPair (a b c d e f t : ℕ) : QPair :=
  ⟨(-1 : ℤ) ^ t * ((t + 1).factorial : ℤ),
    (t - (a + b + c) / 2).factorial * (t - (a + e + f) / 2).factorial *
      (t - (d + b + f) / 2).factorial * (t - (d + e + c) / 2).factorial *
      ((a + b + d + e) / 2 - t).factorial * ((b + c + e + f) / 2 - t).factorial *
      ((a + c + d + f) / 2 - t).factorial⟩

private lemma racahTermPair_den_pos (a b c d e f t : ℕ) :
    0 < (racahTermPair a b c d e f t).den := by
  unfold racahTermPair
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
    (Nat.factorial_pos _)) (Nat.factorial_pos _)) (Nat.factorial_pos _))
    (Nat.factorial_pos _)) (Nat.factorial_pos _)

private lemma racahTermPair_toRat (a b c d e f t : ℕ) :
    (racahTermPair a b c d e f t).toRat =
      (-1 : ℚ) ^ t * (t + 1).factorial /
        ((t - (a + b + c) / 2).factorial * (t - (a + e + f) / 2).factorial *
          (t - (d + b + f) / 2).factorial * (t - (d + e + c) / 2).factorial *
          ((a + b + d + e) / 2 - t).factorial * ((b + c + e + f) / 2 - t).factorial *
          ((a + c + d + f) / 2 - t).factorial : ℚ) := by
  simp only [QPair.toRat, racahTermPair, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, Nat.cast_mul]

private def racahRecPair (a b c d e f lo : ℕ) : ℕ → QPair
  | 0 => ⟨0, 1⟩
  | k + 1 => (racahRecPair a b c d e f lo k).add (racahTermPair a b c d e f (lo + k))

private lemma racahRecPair_den_pos (a b c d e f lo : ℕ) :
    ∀ k : ℕ, 0 < (racahRecPair a b c d e f lo k).den
  | 0 => zero_lt_one
  | k + 1 => Nat.mul_pos (racahRecPair_den_pos a b c d e f lo k)
      (racahTermPair_den_pos a b c d e f (lo + k))

private lemma racahRecPair_toRat (a b c d e f lo : ℕ) :
    ∀ k : ℕ, (racahRecPair a b c d e f lo k).toRat =
      ∑ i ∈ Finset.range k, (racahTermPair a b c d e f (lo + i)).toRat
  | 0 => by simp [racahRecPair, QPair.toRat]
  | k + 1 => by
    rw [racahRecPair, QPair.add_toRat (racahRecPair_den_pos a b c d e f lo k)
      (racahTermPair_den_pos a b c d e f (lo + k)),
      racahRecPair_toRat a b c d e f lo k, Finset.sum_range_succ]

private lemma racahSum_eq_racahRecPair (a b c d e f : ℕ) :
    OMA.S_mo_309500.racahSum a b c d e f =
      (racahRecPair a b c d e f (racahLo a b c d e f)
        (racahHi a b c d e f + 1 - racahLo a b c d e f)).toRat := by
  rw [racahRecPair_toRat]
  simp only [OMA.S_mo_309500.racahSum, racahTermPair_toRat]
  change (∑ t ∈ Finset.Icc (racahLo a b c d e f) (racahHi a b c d e f), _) = _
  by_cases hle : racahLo a b c d e f ≤ racahHi a b c d e f + 1
  · have hbij : Finset.Icc (racahLo a b c d e f) (racahHi a b c d e f) =
        (Finset.range (racahHi a b c d e f + 1 - racahLo a b c d e f)).image
          (fun i => racahLo a b c d e f + i) := by
      ext t
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨t - racahLo a b c d e f, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨Nat.le_add_right _ _, by omega⟩
    rw [hbij, Finset.sum_image (fun i _ j _ h => Nat.add_left_cancel h)]
  · have hempty : Finset.Icc (racahLo a b c d e f) (racahHi a b c d e f) = ∅ := by
      ext t
      simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
      omega
    have hzero : racahHi a b c d e f + 1 - racahLo a b c d e f = 0 := by omega
    rw [hempty, hzero, Finset.sum_empty, Finset.sum_range_zero]

private def racahSumPair (a b c d e f : ℕ) : QPair :=
  racahRecPair a b c d e f (racahLo a b c d e f)
    (racahHi a b c d e f + 1 - racahLo a b c d e f)

private lemma racahSumPair_den_pos (a b c d e f : ℕ) :
    0 < (racahSumPair a b c d e f).den :=
  racahRecPair_den_pos a b c d e f _ _

private def checkTuple (a b c d e f : ℕ) : Bool :=
  if admB a b c && admB a e f && admB d b f && admB d e c then
    let s := (b + c + e + f) / 2
    let b' := s - b
    let c' := s - c
    let e' := s - e
    let f' := s - f
    admB a b' c' && admB a e' f' && admB d b' f' && admB d e' c' &&
      decide (triProdNum a b c d e f * triProdDen a b' c' d e' f' =
        triProdNum a b' c' d e' f' * triProdDen a b c d e f) &&
      let p1 := racahSumPair a b c d e f
      let p2 := racahSumPair a b' c' d e' f'
      decide (p1.num * (p2.den : ℤ) = p2.num * (p1.den : ℤ))
  else true

private def checkSlice (a : ℕ) : Bool :=
  (List.range 5).all fun b =>
    (List.range 5).all fun c =>
      (List.range 5).all fun d =>
        (List.range 5).all fun e =>
          (List.range 5).all fun f =>
            checkTuple a b c d e f

private lemma checkSlice_0 : checkSlice 0 = true := by decide
private lemma checkSlice_1 : checkSlice 1 = true := by decide
private lemma checkSlice_2 : checkSlice 2 = true := by decide
private lemma checkSlice_3 : checkSlice 3 = true := by decide
private lemma checkSlice_4 : checkSlice 4 = true := by decide

private lemma checkTuple_all : ∀ a b c d e f : ℕ,
    a ≤ 4 → b ≤ 4 → c ≤ 4 → d ≤ 4 → e ≤ 4 → f ≤ 4 →
    checkTuple a b c d e f = true := by
  intro a b c d e f ha hb hc hd he hf
  have hmem : ∀ n : ℕ, n ≤ 4 → n ∈ List.range 5 := fun n hn =>
    List.mem_range.mpr (Nat.lt_succ_of_le hn)
  have hslice : checkSlice a = true := by
    interval_cases a
    · exact checkSlice_0
    · exact checkSlice_1
    · exact checkSlice_2
    · exact checkSlice_3
    · exact checkSlice_4
  rw [checkSlice, List.all_eq_true] at hslice
  have hb1 := hslice b (hmem b hb)
  rw [List.all_eq_true] at hb1
  have hc1 := hb1 c (hmem c hc)
  rw [List.all_eq_true] at hc1
  have hd1 := hc1 d (hmem d hd)
  rw [List.all_eq_true] at hd1
  have he1 := hd1 e (hmem e he)
  rw [List.all_eq_true] at he1
  exact he1 f (hmem f hf)

private lemma prove_main : ∀ a b c d e f : ℕ,
    a ≤ 4 → b ≤ 4 → c ≤ 4 → d ≤ 4 → e ≤ 4 → f ≤ 4 →
    Adm a b c → Adm a e f → Adm d b f → Adm d e c →
    OMA.S_mo_309500.sixj a b c d e f =
      OMA.S_mo_309500.sixj a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) d
        ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f) := by
  intro a b c d e f ha hb hc hd he hf h1 h2 h3 h4
  have hchk := checkTuple_all a b c d e f ha hb hc hd he hf
  have hadm1 : (admB a b c && admB a e f && admB d b f && admB d e c) = true := by
    simp [admB, h1, h2, h3, h4]
  simp only [checkTuple, hadm1, ite_true, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨ha1', ha2'⟩, ha3'⟩, ha4'⟩, htri⟩, hrac⟩
  have h1' : Adm a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) := by
    simpa only [admB, decide_eq_true_eq] using ha1'
  have h2' : Adm a ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f) := by
    simpa only [admB, decide_eq_true_eq] using ha2'
  have h3' : Adm d ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - f) := by
    simpa only [admB, decide_eq_true_eq] using ha3'
  have h4' : Adm d ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - c) := by
    simpa only [admB, decide_eq_true_eq] using ha4'
  have htri_rat :
      OMA.S_mo_309500.triSq a b c * OMA.S_mo_309500.triSq a e f *
          OMA.S_mo_309500.triSq d b f * OMA.S_mo_309500.triSq d e c =
        OMA.S_mo_309500.triSq a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) *
          OMA.S_mo_309500.triSq a ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f) *
          OMA.S_mo_309500.triSq d ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - f) *
          OMA.S_mo_309500.triSq d ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - c) := by
    rw [triSqProd_eq_div, triSqProd_eq_div]
    have hd1 : (triProdDen a b c d e f : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (triProdDen_pos a b c d e f).ne'
    have hd2 :
        (triProdDen a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) d
          ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr
        (triProdDen_pos a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) d
          ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f)).ne'
    rw [div_eq_div_iff hd1 hd2]
    exact_mod_cast of_decide_eq_true htri
  have hrac_rat :
      OMA.S_mo_309500.racahSum a b c d e f =
        OMA.S_mo_309500.racahSum a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) d
          ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f) := by
    rw [racahSum_eq_racahRecPair, racahSum_eq_racahRecPair]
    exact QPair.eq_of_cross (racahSumPair_den_pos a b c d e f)
      (racahSumPair_den_pos a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) d
        ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f))
      (of_decide_eq_true hrac)
  rw [OMA.S_mo_309500.sixj, OMA.S_mo_309500.sixj,
    if_pos ⟨h1, h2, h3, h4⟩, if_pos ⟨h1', h2', h3', h4'⟩, htri_rat, hrac_rat]

end OMA.P_mo_309500

/-- Proves Regge symmetry of the Wigner 6j-symbol for all admissible tuples `(a, b, c, d, e, f)`
with entries at most `4` by verifying admissibility preservation, triangle-coefficient product
equality, and Racah sum equality via `decide` on an unnormalized `ℤ × ℕ` rational representation. -/
theorem OMA.solution : type_of% @OMA.S_mo_309500.main :=
  OMA.P_mo_309500.prove_main
