import OMAStatements.S_mo_56913
import Mathlib

namespace OMA.P279c

abbrev S2 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
abbrev S4 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

theorem mem3 (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, one_pow]

theorem mem5 (v : EuclideanSpace ℝ (Fin 5)) :
    v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 ↔
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 = 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_five, one_pow]

theorem sph (x : S2) : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := (mem3 x.1).mp x.2

noncomputable def sc (b : ℝ) : ℝ := Real.sqrt ((1 + b ^ 2) / 2)

theorem sc_pos (b : ℝ) : 0 < sc b := Real.sqrt_pos.mpr (by positivity)

theorem sc_sq (b : ℝ) : sc b ^ 2 = (1 + b ^ 2) / 2 := Real.sq_sqrt (by positivity)

noncomputable def vec (p : S2 × S2) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![p.1.1 0 * sc (p.2.1 2), p.1.1 1 * sc (p.2.1 2),
    p.2.1 0 * sc (p.1.1 2), p.2.1 1 * sc (p.1.1 2), p.1.1 2 * p.2.1 2]

theorem v0 (p : S2 × S2) : vec p 0 = p.1.1 0 * sc (p.2.1 2) := rfl
theorem v1 (p : S2 × S2) : vec p 1 = p.1.1 1 * sc (p.2.1 2) := rfl
theorem v2 (p : S2 × S2) : vec p 2 = p.2.1 0 * sc (p.1.1 2) := rfl
theorem v3 (p : S2 × S2) : vec p 3 = p.2.1 1 * sc (p.1.1 2) := rfl
theorem v4 (p : S2 × S2) : vec p 4 = p.1.1 2 * p.2.1 2 := rfl

theorem vec_mem (p : S2 × S2) : vec p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := by
  rw [mem5]
  rw [v0, v1, v2, v3, v4]
  have h1 := sph p.1
  have h2 := sph p.2
  have e1 := sc_sq (p.2.1 2)
  have e2 := sc_sq (p.1.1 2)
  have : (p.1.1 0 * sc (p.2.1 2)) ^ 2 + (p.1.1 1 * sc (p.2.1 2)) ^ 2 + (p.2.1 0 * sc (p.1.1 2)) ^ 2
      + (p.2.1 1 * sc (p.1.1 2)) ^ 2 + (p.1.1 2 * p.2.1 2) ^ 2 =
      (p.1.1 0 ^ 2 + p.1.1 1 ^ 2) * sc (p.2.1 2) ^ 2 + (p.2.1 0 ^ 2 + p.2.1 1 ^ 2) * sc (p.1.1 2) ^ 2
      + (p.1.1 2 * p.2.1 2) ^ 2 := by ring
  convert this.trans ?_ using 2
  rw [e1, e2]
  have ha : p.1.1 0 ^ 2 + p.1.1 1 ^ 2 = 1 - p.1.1 2 ^ 2 := by linarith
  have hb : p.2.1 0 ^ 2 + p.2.1 1 ^ 2 = 1 - p.2.1 2 ^ 2 := by linarith
  rw [ha, hb]; ring

noncomputable def psi (p : S2 × S2) : S4 := ⟨vec p, vec_mem p⟩

theorem cont_coord (i : Fin 3) : Continuous (fun x : S2 => x.1 i) :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

theorem psi_cont : Continuous psi := by
  apply Continuous.subtype_mk
  unfold vec
  apply (PiLp.continuous_toLp 2 _).comp
  have c1 : ∀ i, Continuous (fun p : S2 × S2 => p.1.1 i) := fun i => (cont_coord i).comp continuous_fst
  have c2 : ∀ i, Continuous (fun p : S2 × S2 => p.2.1 i) := fun i => (cont_coord i).comp continuous_snd
  have cs : Continuous sc := by unfold sc; fun_prop
  apply continuous_pi
  intro i
  fin_cases i
  · exact (c1 0).mul (cs.comp (c2 2))
  · exact (c1 1).mul (cs.comp (c2 2))
  · exact (c2 0).mul (cs.comp (c1 2))
  · exact (c2 1).mul (cs.comp (c1 2))
  · exact (c1 2).mul (c2 2)

theorem psi_coords {p q : S2 × S2} (h : psi p = psi q) (i : Fin 5) : vec p i = vec q i := by
  have := congrArg (fun z : S4 => z.1 i) h
  exact this

theorem pt_eq {x y : S2} (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1) (h2 : x.1 2 = y.1 2) : x = y := by
  apply Subtype.ext
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem sign_lemma (a b a' b' : ℝ) (ha : a' ^ 2 = a ^ 2) (hb : b' ^ 2 = b ^ 2) (hab : a' * b' = a * b) :
    (a' = a ∧ b' = b) ∨ (a' = -a ∧ b' = -b) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with h1 | h1 <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · rw [h1, h2] at hab
    have : a * b = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · right; rw [h1, h2, h]; simp
    · left; rw [h1, h2, h]; simp
  · rw [h1, h2] at hab
    have : a * b = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; rw [h1, h2, h]; simp
    · right; rw [h1, h2, h]; simp
  · exact Or.inr ⟨h1, h2⟩

theorem AB_lemma (A B A' B' : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hA' : 0 ≤ A') (hB' : 0 ≤ B')
    (e1 : (1 - A) * (1 + B) = (1 - A') * (1 + B')) (e2 : (1 - B) * (1 + A) = (1 - B') * (1 + A'))
    (e3 : A * B = A' * B') : A' = A ∧ B' = B := by
  have hd : B' - A' = B - A := by nlinarith
  have hk : (A' - A) * (A + B + (A' - A)) = 0 := by
    have : B' = B + (A' - A) := by linarith
    rw [this] at e3; nlinarith
  rcases mul_eq_zero.mp hk with h | h
  · constructor <;> linarith
  · have : A' + B = 0 := by linarith
    have hA'0 : A' = 0 := by linarith
    have hB0 : B = 0 := by linarith
    constructor <;> linarith

theorem psi_inj {p q : S2 × S2} (h : psi p = psi q) :
    p = q ∨ (OMA.S_mo_56913.reflects p.1 q.1 ∧ OMA.S_mo_56913.reflects p.2 q.2) := by
  have c := psi_coords h
  have c0 := c 0
  have c1 := c 1
  have c2 := c 2
  have c3 := c 3
  have c4 := c 4
  rw [v0, v0] at c0
  rw [v1, v1] at c1
  rw [v2, v2] at c2
  rw [v3, v3] at c3
  rw [v4, v4] at c4
  have hp1 := sph p.1
  have hp2 := sph p.2
  have hq1 := sph q.1
  have hq2 := sph q.2
  set a := p.1.1 2
  set b := p.2.1 2
  set a' := q.1.1 2
  set b' := q.2.1 2
  have s1 := sc_sq b
  have s2 := sc_sq a
  have s3 := sc_sq b'
  have s4 := sc_sq a'
  have e1 : (1 - a ^ 2) * (1 + b ^ 2) = (1 - a' ^ 2) * (1 + b' ^ 2) := by
    have : (p.1.1 0 * sc b) ^ 2 + (p.1.1 1 * sc b) ^ 2 = (q.1.1 0 * sc b') ^ 2 + (q.1.1 1 * sc b') ^ 2 := by
      rw [c0, c1]
    have l : (p.1.1 0 * sc b) ^ 2 + (p.1.1 1 * sc b) ^ 2 = (p.1.1 0 ^ 2 + p.1.1 1 ^ 2) * sc b ^ 2 := by ring
    have r : (q.1.1 0 * sc b') ^ 2 + (q.1.1 1 * sc b') ^ 2 = (q.1.1 0 ^ 2 + q.1.1 1 ^ 2) * sc b' ^ 2 := by ring
    rw [l, r, s1, s3, show p.1.1 0 ^ 2 + p.1.1 1 ^ 2 = 1 - a ^ 2 by linarith,
      show q.1.1 0 ^ 2 + q.1.1 1 ^ 2 = 1 - a' ^ 2 by linarith] at this
    linarith
  have e2 : (1 - b ^ 2) * (1 + a ^ 2) = (1 - b' ^ 2) * (1 + a' ^ 2) := by
    have : (p.2.1 0 * sc a) ^ 2 + (p.2.1 1 * sc a) ^ 2 = (q.2.1 0 * sc a') ^ 2 + (q.2.1 1 * sc a') ^ 2 := by
      rw [c2, c3]
    have l : (p.2.1 0 * sc a) ^ 2 + (p.2.1 1 * sc a) ^ 2 = (p.2.1 0 ^ 2 + p.2.1 1 ^ 2) * sc a ^ 2 := by ring
    have r : (q.2.1 0 * sc a') ^ 2 + (q.2.1 1 * sc a') ^ 2 = (q.2.1 0 ^ 2 + q.2.1 1 ^ 2) * sc a' ^ 2 := by ring
    rw [l, r, s2, s4, show p.2.1 0 ^ 2 + p.2.1 1 ^ 2 = 1 - b ^ 2 by linarith,
      show q.2.1 0 ^ 2 + q.2.1 1 ^ 2 = 1 - b' ^ 2 by linarith] at this
    linarith
  have e3 : a ^ 2 * b ^ 2 = a' ^ 2 * b' ^ 2 := by
    rw [← mul_pow, ← mul_pow, c4]
  obtain ⟨hA, hB⟩ := AB_lemma (a ^ 2) (b ^ 2) (a' ^ 2) (b' ^ 2) (sq_nonneg _) (sq_nonneg _)
    (sq_nonneg _) (sq_nonneg _) e1 e2 e3
  have hsb : sc b' = sc b := by unfold sc; rw [hB]
  have hsa : sc a' = sc a := by unfold sc; rw [hA]
  rw [hsb] at c0 c1
  rw [hsa] at c2 c3
  have x0 : p.1.1 0 = q.1.1 0 := mul_right_cancel₀ (sc_pos b).ne' c0
  have x1 : p.1.1 1 = q.1.1 1 := mul_right_cancel₀ (sc_pos b).ne' c1
  have y0 : p.2.1 0 = q.2.1 0 := mul_right_cancel₀ (sc_pos a).ne' c2
  have y1 : p.2.1 1 = q.2.1 1 := mul_right_cancel₀ (sc_pos a).ne' c3
  rcases sign_lemma a b a' b' hA hB c4.symm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact Prod.ext (pt_eq x0 x1 h1.symm) (pt_eq y0 y1 h2.symm)
  · right
    exact ⟨⟨x0.symm, x1.symm, h1⟩, ⟨y0.symm, y1.symm, h2⟩⟩

theorem psi_surj : Function.Surjective psi := by
  intro z
  have hz := (mem5 z.1).mp z.2
  set z0 := z.1 0
  set z1 := z.1 1
  set z2 := z.1 2
  set z3 := z.1 3
  set z4 := z.1 4
  set X := z0 ^ 2 + z1 ^ 2
  set Y := z2 ^ 2 + z3 ^ 2
  set D := X - Y
  set P := z4 ^ 2
  have hP : P = 1 - X - Y := by simp only [P, X, Y]; linarith
  set R := Real.sqrt (D ^ 2 + 4 * P)
  have hR2 : R ^ 2 = D ^ 2 + 4 * P := Real.sq_sqrt (by positivity)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hRD : D ≤ R := by nlinarith [sq_nonneg z4]
  have hRD' : -D ≤ R := by nlinarith [sq_nonneg z4]
  set A := (R - D) / 2 with hAdef
  set B := (R + D) / 2 with hBdef
  have hA0 : 0 ≤ A := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hAB : A * B = P := by rw [hAdef, hBdef]; nlinarith
  have hX : X = (1 - A) * (1 + B) / 2 := by
    have : (1 - A) * (1 + B) = 1 + (B - A) - A * B := by ring
    rw [this, hAB, hP]; simp only [A, B, D]; ring
  have hY : Y = (1 - B) * (1 + A) / 2 := by
    have : (1 - B) * (1 + A) = 1 - (B - A) - A * B := by ring
    rw [this, hAB, hP]; simp only [A, B, D]; ring
  set a := Real.sqrt A with ha
  set b := (if 0 ≤ z4 then Real.sqrt B else -Real.sqrt B) with hb
  have ha2 : a ^ 2 = A := Real.sq_sqrt hA0
  have hb2 : b ^ 2 = B := by
    rw [hb]; split_ifs
    · exact Real.sq_sqrt hB0
    · rw [neg_sq]; exact Real.sq_sqrt hB0
  have hab : a * b = z4 := by
    have hs : Real.sqrt A * Real.sqrt B = |z4| := by
      rw [← Real.sqrt_mul hA0, hAB, Real.sqrt_sq_eq_abs]
    rw [hb, ha]; split_ifs with h
    · rw [hs, abs_of_nonneg h]
    · rw [mul_neg, hs, abs_of_neg (lt_of_not_ge h), neg_neg]
  have sb := sc_sq b
  have sa := sc_sq a
  have pb := sc_pos b
  have pa := sc_pos a
  rw [hb2] at sb
  rw [ha2] at sa
  let x : S2 := ⟨WithLp.toLp 2 ![z0 / sc b, z1 / sc b, a], by
    rw [mem3]
    show (z0 / sc b) ^ 2 + (z1 / sc b) ^ 2 + a ^ 2 = 1
    rw [div_pow, div_pow, ← add_div, sb, ha2]
    have : z0 ^ 2 + z1 ^ 2 = X := rfl
    rw [this, hX]
    field_simp
    ring⟩
  let y : S2 := ⟨WithLp.toLp 2 ![z2 / sc a, z3 / sc a, b], by
    rw [mem3]
    show (z2 / sc a) ^ 2 + (z3 / sc a) ^ 2 + b ^ 2 = 1
    rw [div_pow, div_pow, ← add_div, sa, hb2]
    have : z2 ^ 2 + z3 ^ 2 = Y := rfl
    rw [this, hY]
    field_simp
    ring⟩
  refine ⟨(x, y), ?_⟩
  apply Subtype.ext
  ext i
  fin_cases i
  · show z0 / sc b * sc b = z0
    field_simp
  · show z1 / sc b * sc b = z1
    field_simp
  · show z2 / sc a * sc a = z2
    field_simp
  · show z3 / sc a * sc a = z3
    field_simp
  · exact hab

theorem sc_neg (b : ℝ) : sc (-b) = sc b := by unfold sc; rw [neg_sq]

theorem psi_rel {p q : S2 × S2}
    (h : OMA.S_mo_56913.reflects p.1 q.1 ∧ OMA.S_mo_56913.reflects p.2 q.2) : psi p = psi q := by
  obtain ⟨⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩⟩ := h
  apply Subtype.ext
  ext i
  fin_cases i
  · show vec p 0 = vec q 0
    rw [v0, v0, a0, b2, sc_neg]
  · show vec p 1 = vec q 1
    rw [v1, v1, a1, b2, sc_neg]
  · show vec p 2 = vec q 2
    rw [v2, v2, b0, a2, sc_neg]
  · show vec p 3 = vec q 3
    rw [v3, v3, b1, a2, sc_neg]
  · show vec p 4 = vec q 4
    rw [v4, v4, a2, b2, neg_mul_neg]

theorem psi_eqv {p q : S2 × S2} (h : Relation.EqvGen
    (fun p q : S2 × S2 => OMA.S_mo_56913.reflects p.1 q.1 ∧ OMA.S_mo_56913.reflects p.2 q.2) p q) :
    psi p = psi q := by
  induction h with
  | rel x y hxy => exact psi_rel hxy
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

end OMA.P279c


open OMA.P279c in
theorem OMA.solution : type_of% @OMA.S_mo_56913.main := by
  let F : Quotient OMA.S_mo_56913.diagonalOrbits → S4 :=
    Quotient.lift psi (fun p q h => psi_eqv h)
  have hF : Continuous F := Continuous.quotient_lift psi_cont _
  have hinj : Function.Injective F := by
    intro u w
    induction u using Quotient.inductionOn with
    | h p =>
    induction w using Quotient.inductionOn with
    | h q =>
    intro h
    apply Quotient.sound
    rcases psi_inj h with h1 | h1
    · subst h1; exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.rel _ _ h1
  have hsurj : Function.Surjective F := by
    intro z
    obtain ⟨p, hp⟩ := psi_surj z
    exact ⟨Quotient.mk _ p, hp⟩
  exact ⟨hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsurj⟩)⟩

