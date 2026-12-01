import OMAStatements.S_mo_124216

/-!
The real slice of the Mandelbrot set is the interval [-2, 1/4]. We derive
this directly from the quadratic iterates and compute the outer parameter
for every algebraic line along the real axis. Reflection and positive
rescaling then give two remaining families: horizontal lines above the
axis with unit direction, and lines with vertical component one.
-/

namespace OMA.R_mo_124216_R1
open OMA.S_mo_124216
private def orbit (c : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (orbit c n)^2 + c

private lemma cast_orbit (c : ℝ) (n : ℕ) :
    ((orbit c n : ℝ) : ℂ) = (fun z : ℂ => z ^ 2 + (c : ℂ))^[n] 0 := by
  induction n with
  | zero => simp [orbit]
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; simp [orbit]

private lemma real_slice (c : ℝ) : (c : ℂ) ∈ mandelbrot ↔ -2 ≤ c ∧ c ≤ 1/4 := by
  constructor
  · rintro ⟨R, hR⟩
    have upper (n : ℕ) : orbit c n ≤ R := by
      have h := hR n
      rw [← cast_orbit, Complex.norm_real, Real.norm_eq_abs] at h
      exact (le_abs_self _).trans h
    constructor
    · by_contra! h
      let δ := c^2 + 2*c
      have hδ : 0 < δ := by dsimp [δ]; nlinarith [mul_pos_of_neg_of_neg (show c < 0 by linarith) (show c+2 < 0 by linarith)]
      have grows (n : ℕ) : -c + (n : ℝ)*δ ≤ orbit c (n+2) := by
        induction n with
        | zero => simp [orbit]; linarith
        | succ n ih =>
          set x := orbit c (n+2)
          have hx : -c ≤ x := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ.le; linarith
          have hh := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x-c-1 by linarith)
          change -c + ((n+1 : ℕ) : ℝ)*δ ≤ x^2+c
          push_cast; dsimp [δ] at *; nlinarith
      obtain ⟨n, hn⟩ := exists_nat_gt ((R+c)/δ)
      have hn' := (div_lt_iff₀ hδ).mp hn
      linarith [grows n, upper (n+2)]
    · by_contra! h
      have grows (n : ℕ) : (n : ℝ)*(c-1/4) ≤ orbit c n := by
        induction n with
        | zero => simp [orbit]
        | succ n ih =>
          simp only [Nat.cast_succ, orbit]
          nlinarith [sq_nonneg (orbit c n - 1/2)]
      obtain ⟨n, hn⟩ := exists_nat_gt (R/(c-1/4))
      have hn' := (div_lt_iff₀ (show 0 < c-1/4 by linarith)).mp hn
      linarith [grows n, upper n]
  · rintro ⟨hc, hc'⟩
    let b := (1 + Real.sqrt (1-4*c))/2
    have hs := Real.sq_sqrt (show 0 ≤ 1-4*c by linarith)
    have hs0 := Real.sqrt_nonneg (1-4*c)
    have hb : 0 ≤ b := by dsimp [b]; linarith
    have hb2 : b ≤ 2 := by dsimp [b]; nlinarith
    have hfix : b^2+c=b := by dsimp [b]; nlinarith
    have hl : -b ≤ c := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hb2)]
    refine ⟨b, fun n => ?_⟩
    rw [← cast_orbit, Complex.norm_real, Real.norm_eq_abs, abs_le]
    induction n with
    | zero => simpa [orbit] using And.intro (neg_nonpos.mpr hb) hb
    | succ n ih =>
      simp only [orbit]
      constructor
      · nlinarith [sq_nonneg (orbit c n)]
      · nlinarith [mul_nonneg (show 0 ≤ b-orbit c n by linarith [ih.2])
                       (show 0 ≤ b+orbit c n by linarith [ih.1])]

open ComplexConjugate
open scoped Pointwise

private noncomputable def endpoint (a u : ℂ) : ℝ :=
  sSup {t : ℝ | a + (t : ℂ)*u ∈ mandelbrot}

private lemma real_endpoint (a u : ℝ) (hu : u ≠ 0) :
    endpoint (a : ℂ) (u : ℂ) = ((if 0 < u then 1/4 else -2) - a)/u := by
  let S := {t : ℝ | (a : ℂ) + (t : ℂ)*(u : ℂ) ∈ mandelbrot}
  have mem (t : ℝ) : t ∈ S ↔ -2 ≤ a+t*u ∧ a+t*u ≤ 1/4 := by
    simpa [S] using real_slice (a+t*u)
  change sSup S = _
  split_ifs with pos
  · apply IsGreatest.csSup_eq
    refine ⟨(mem _).mpr ?_, fun t ht => (le_div_iff₀ pos).mpr ?_⟩
    · field_simp; constructor <;> norm_num
    · linarith [(mem t).mp ht |>.2]
  · have neg : u < 0 := lt_of_le_of_ne (le_of_not_gt pos) hu
    apply IsGreatest.csSup_eq
    refine ⟨(mem _).mpr ?_, fun t ht => (le_div_iff_of_neg neg).mpr ?_⟩
    · field_simp; constructor <;> norm_num
    · linarith [(mem t).mp ht |>.1]

private lemma alg_rat_real (q : ℚ) : IsAlgebraic ℚ (q : ℝ) :=
  isAlgebraic_algebraMap (x := q)

private lemma alg_conj {z : ℂ} (h : IsAlgebraic ℚ z) : IsAlgebraic ℚ (conj z) :=
  h.algHom ((Complex.conjAe.restrictScalars ℚ).toAlgHom)

private lemma alg_cast {r : ℝ} : IsAlgebraic ℚ (r : ℂ) ↔ IsAlgebraic ℚ r :=
  isAlgebraic_algebraMap_iff (algebraMap ℝ ℂ).injective

private lemma alg_div {F : Type*} [Field F] [Algebra ℚ F] {a b : F}
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) : IsAlgebraic ℚ (a/b) :=
  mem_algebraicClosure_iff.mp ((algebraicClosure ℚ F).div_mem
    (mem_algebraicClosure_iff.mpr ha) (mem_algebraicClosure_iff.mpr hb))

private lemma alg_coords {z : ℂ} (h : IsAlgebraic ℚ z) :
    IsAlgebraic ℚ z.re ∧ IsAlgebraic ℚ z.im := by
  have h2 : IsAlgebraic ℚ (2 : ℂ) := by
    exact_mod_cast (isAlgebraic_algebraMap (A := ℂ) (x := (2 : ℚ)))
  have hI : IsAlgebraic ℚ Complex.I := by
    refine ⟨Polynomial.X^2+1, ?_, by simp⟩
    intro hp
    have hh := congrArg (fun f : Polynomial ℚ => f.coeff 0) hp
    simp at hh
  constructor
  · apply alg_cast.mp; rw [Complex.re_eq_add_conj]
    exact alg_div (h.add (alg_conj h)) h2
  · apply alg_cast.mp; rw [Complex.im_eq_sub_conj]
    exact alg_div (h.sub (alg_conj h)) (h2.mul hI)

private lemma conj_mem {z : ℂ} : conj z ∈ mandelbrot ↔ z ∈ mandelbrot := by
  have commute (c : ℂ) (n : ℕ) :
      (fun z : ℂ => z^2+conj c)^[n] 0 = conj ((fun z : ℂ => z^2+c)^[n] 0) := by
    induction n with
    | zero => simp
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add, map_pow]
  simp [mandelbrot, commute]

private lemma conj_endpoint (a u : ℂ) : endpoint (conj a) (conj u) = endpoint a u := by
  unfold endpoint
  congr 1
  ext t
  change (conj a + (t : ℂ) * conj u ∈ mandelbrot) ↔ _
  simpa using (conj_mem (z := a+(t : ℂ)*u))

private lemma scale_endpoint (a u : ℂ) {r : ℝ} (hr : 0 < r) :
    endpoint a u = r⁻¹ * endpoint a (u / (r : ℂ)) := by
  let S := {t : ℝ | a+(t : ℂ)*(u/(r : ℂ)) ∈ mandelbrot}
  have eqn : {t : ℝ | a+(t : ℂ)*u ∈ mandelbrot} = r⁻¹ • S := by
    ext t
    constructor
    · intro ht
      refine ⟨t*r, ?_, ?_⟩
      · change a+((t*r : ℝ) : ℂ)*(u/(r : ℂ)) ∈ mandelbrot
        change a+(t : ℂ)*u ∈ mandelbrot at ht
        have eqv : ((t*r : ℝ) : ℂ)*(u/(r : ℂ)) = (t : ℂ)*u := by
          push_cast; field_simp [show (r : ℂ) ≠ 0 by exact_mod_cast hr.ne']
        rwa [eqv]
      · change r⁻¹ * (t*r) = t
        field_simp
    · rintro ⟨q,hq,rfl⟩
      change a+((r⁻¹*q : ℝ) : ℂ)*u ∈ mandelbrot
      change a+(q : ℂ)*(u/(r : ℂ)) ∈ mandelbrot at hq
      convert hq using 1 <;> push_cast <;> ring
  exact (congrArg sSup eqn).trans (Real.sSup_smul_of_nonneg (inv_nonneg.mpr hr.le) S)

/-- Horizontal slices strictly above the real axis, in the two unit directions. -/
def H1 : Prop := ∀ a : ℂ, IsAlgebraic ℚ a → a ∈ mandelbrot → 0 < a.im →
  ∀ u : ℂ, u = 1 ∨ u = -1 →
    IsAlgebraic ℚ (sSup {t : ℝ | a + (t : ℂ) * u ∈ mandelbrot})

/-- Nonhorizontal lines, oriented upwards with vertical component one. -/
def H2 : Prop := ∀ a u : ℂ, IsAlgebraic ℚ a → IsAlgebraic ℚ u → a ∈ mandelbrot →
  u.im = 1 → IsAlgebraic ℚ (sSup {t : ℝ | a + (t : ℂ) * u ∈ mandelbrot})

theorem main : H1 → H2 → type_of% @OMA.S_mo_124216.main := by
  intro hor oblique a u ha hu haM hu0
  change IsAlgebraic ℚ (endpoint a u)
  have renorm (z w : ℂ) (r : ℝ) (hr : 0 < r) (halg : IsAlgebraic ℚ r)
      (h : IsAlgebraic ℚ (endpoint z (w/(r : ℂ)))) : IsAlgebraic ℚ (endpoint z w) := by
    rw [scale_endpoint z w hr, ← div_eq_inv_mul]
    exact alg_div h halg
  have upwards (z w : ℂ) (hz : IsAlgebraic ℚ z) (hw : IsAlgebraic ℚ w)
      (hm : z ∈ mandelbrot) (hi : 0 < w.im) : IsAlgebraic ℚ (endpoint z w) := by
    have hwi := (alg_coords hw).2
    apply renorm z w w.im hi hwi
    exact oblique z _ hz (alg_div hw (alg_cast.mpr hwi)) hm (by simp [hi.ne'])
  have horizontal (z : ℂ) (v : ℝ) (hz : IsAlgebraic ℚ z) (hv : IsAlgebraic ℚ v)
      (hm : z ∈ mandelbrot) (hi : 0 < z.im) (hne : v ≠ 0) :
      IsAlgebraic ℚ (endpoint z (v : ℂ)) := by
    rcases lt_or_gt_of_ne hne with hn|hp
    · apply renorm z v (-v) (by linarith) hv.neg
      apply hor z hz hm hi
      exact Or.inr (by simp [hne])
    · apply renorm z v v hp hv
      apply hor z hz hm hi
      exact Or.inl (by simp [hne])
  rcases lt_trichotomy u.im 0 with down|level|up
  · rw [← conj_endpoint]
    exact upwards _ _ (alg_conj ha) (alg_conj hu) (conj_mem.mpr haM) (by simpa using down)
  · have eu : (u.re : ℂ) = u := Complex.ext (by simp) (by simpa using level.symm)
    have ur : u.re ≠ 0 := fun h => hu0 (by rw [← eu,h]; simp)
    rw [← eu]
    rcases lt_trichotomy a.im 0 with below|realA|above
    · rw [← conj_endpoint, Complex.conj_ofReal]
      exact horizontal _ _ (alg_conj ha) (alg_coords hu).1 (conj_mem.mpr haM)
        (by simpa using below) ur
    · have ea : (a.re : ℂ) = a := Complex.ext (by simp) (by simpa using realA.symm)
      rw [← ea, real_endpoint _ _ ur]
      apply alg_div _ (alg_coords hu).1
      apply IsAlgebraic.sub _ (alg_coords ha).1
      split_ifs
      · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using alg_rat_real (1/4)
      · exact_mod_cast alg_rat_real (-2)
    · exact horizontal _ _ ha (alg_coords hu).1 haM above ur
  · exact upwards _ _ ha hu haM up

end OMA.R_mo_124216_R1
