import OMAStatements.S_mo_378052
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @henry200803

namespace Mo378052Proof

open Matrix Polynomial OMA.S_mo_378052
open scoped Classical BigOperators Matrix symmDiff

noncomputable section

/-- Explicit coordinate elimination on `Point (d + 1)` using pivot `p` where `v0 p ≠ 0`. -/
def liftPoint {d : ℕ} (v0 : Point (d + 1)) (c0 : ℝ) (p : Fin (d + 1)) (y : Point d) :
    Point (d + 1) :=
  Fin.succAboveCases p ((c0 - ∑ j : Fin d, v0 (p.succAbove j) * y j) / v0 p) y

def projPoint {d : ℕ} (p : Fin (d + 1)) (x : Point (d + 1)) : Point d :=
  fun j => x (p.succAbove j)

def restrictVec {d : ℕ} (v0 : Point (d + 1)) (p : Fin (d + 1)) (vi : Point (d + 1)) : Point d :=
  fun j => vi (p.succAbove j) - (vi p / v0 p) * v0 (p.succAbove j)

def restrictConst {d : ℕ} (v0 : Point (d + 1)) (c0 : ℝ) (p : Fin (d + 1))
    (vi : Point (d + 1)) (ci : ℝ) : ℝ :=
  ci - (vi p / v0 p) * c0

lemma proj_lift {d : ℕ} (v0 : Point (d + 1)) (c0 : ℝ) (p : Fin (d + 1)) (y : Point d) :
    projPoint p (liftPoint v0 c0 p y) = y := by
  ext j
  simp [projPoint, liftPoint]

lemma dot_eq_pivot_add_succAbove {d : ℕ} (p : Fin (d + 1)) (a x : Point (d + 1)) :
    a ⬝ᵥ x = a p * x p + ∑ j : Fin d, a (p.succAbove j) * x (p.succAbove j) := by
  simpa [dotProduct] using Fin.sum_univ_succAbove (fun i => a i * x i) p

lemma v0_dot_lift {d : ℕ} {v0 : Point (d + 1)} (c0 : ℝ) {p : Fin (d + 1)} (hp : v0 p ≠ 0)
    (y : Point d) :
    v0 ⬝ᵥ liftPoint v0 c0 p y = c0 := by
  rw [dot_eq_pivot_add_succAbove p]
  have h1 : liftPoint v0 c0 p y p = (c0 - ∑ j : Fin d, v0 (p.succAbove j) * y j) / v0 p := by
    simp [liftPoint]
  have h2 : ∀ j : Fin d, liftPoint v0 c0 p y (p.succAbove j) = y j := fun j => by
    simp [liftPoint]
  simp only [h1, h2]
  rw [mul_div_cancel₀ _ hp]
  ring

lemma lift_proj {d : ℕ} {v0 : Point (d + 1)} {c0 : ℝ} {p : Fin (d + 1)} (hp : v0 p ≠ 0)
    {x : Point (d + 1)} (hx : v0 ⬝ᵥ x = c0) :
    liftPoint v0 c0 p (projPoint p x) = x := by
  have hsum : v0 p * x p + ∑ j : Fin d, v0 (p.succAbove j) * x (p.succAbove j) = c0 := by
    rw [← dot_eq_pivot_add_succAbove p]; exact hx
  have hxp : (c0 - ∑ j : Fin d, v0 (p.succAbove j) * x (p.succAbove j)) / v0 p = x p := by
    rw [div_eq_iff hp]; linarith
  ext i
  refine Fin.succAboveCases p ?_ ?_ i
  · simp [liftPoint, projPoint, hxp]
  · intro j; simp [liftPoint, projPoint]

lemma dot_lift_sub {d : ℕ} {v0 : Point (d + 1)} (c0 : ℝ) {p : Fin (d + 1)} (hp : v0 p ≠ 0)
    (vi : Point (d + 1)) (ci : ℝ) (y : Point d) :
    vi ⬝ᵥ liftPoint v0 c0 p y - ci = restrictVec v0 p vi ⬝ᵥ y - restrictConst v0 c0 p vi ci := by
  rw [dot_eq_pivot_add_succAbove p]
  have h1 : liftPoint v0 c0 p y p = (c0 - ∑ j : Fin d, v0 (p.succAbove j) * y j) / v0 p := by
    simp [liftPoint]
  have h2 : ∀ j : Fin d, liftPoint v0 c0 p y (p.succAbove j) = y j := fun j => by
    simp [liftPoint]
  simp only [h1, h2, restrictVec, restrictConst, dotProduct]
  have hdiv : vi p * ((c0 - ∑ j : Fin d, v0 (p.succAbove j) * y j) / v0 p) =
      (vi p / v0 p) * (c0 - ∑ j : Fin d, v0 (p.succAbove j) * y j) := by
    field_simp [hp]
  rw [hdiv]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc]
  ring

lemma exists_pivot {d : ℕ} {v : Point d} (hv : v ≠ 0) : ∃ p : Fin d, v p ≠ 0 := by
  by_contra h
  push Not at h
  exact hv (funext h)

lemma linearIndependent_restrictVec {d : ℕ} {v0 : Point (d + 1)} {p : Fin (d + 1)}
    (hp : v0 p ≠ 0) {ι : Type*} [Fintype ι] {f : ι → Point (d + 1)}
    (hli : LinearIndependent ℝ (Sum.elim (fun _ : Unit => v0) f)) :
    LinearIndependent ℝ (fun i : ι => restrictVec v0 p (f i)) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg i
  let c0 : ℝ := - ∑ j : ι, g j * (f j p / v0 p)
  have hcomb : c0 • v0 + ∑ j : ι, g j • f j = 0 := by
    ext k
    refine Fin.succAboveCases p ?_ ?_ k
    · simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply, c0]
      have : (- ∑ j : ι, g j * (f j p / v0 p)) * v0 p = - ∑ j : ι, g j * f j p := by
        rw [neg_mul, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, div_mul_cancel₀ _ hp]
      linarith
    · intro r
      have hr := congr_fun hg r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, restrictVec, Pi.zero_apply] at hr
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply, c0]
      have : (- ∑ j : ι, g j * (f j p / v0 p)) * v0 (p.succAbove r) +
          ∑ j : ι, g j * f j (p.succAbove r) =
          ∑ j : ι, g j * (f j (p.succAbove r) - (f j p / v0 p) * v0 (p.succAbove r)) := by
        rw [neg_mul, Finset.sum_mul]
        simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]
        ring
      linarith
  have hsum : ∑ s : Unit ⊕ ι, Sum.elim (fun _ : Unit => c0) g s •
      Sum.elim (fun _ : Unit => v0) f s = 0 := by
    simpa [Fintype.sum_sum_type] using hcomb
  exact hli (Sum.elim (fun _ : Unit => c0) g) hsum (Sum.inr i)

/-- Surjectivity of evaluation against a linearly independent finite family in `Point d`,
and span characterization via common kernel. -/
lemma surj_and_span_of_linearIndependent :
    ∀ (d : ℕ) {k : ℕ} (f : Fin k → Point d),
      LinearIndependent ℝ f →
      (∀ target : Fin k → ℝ, ∃ u : Point d, ∀ i : Fin k, f i ⬝ᵥ u = target i) ∧
      (∀ w : Point d, (∀ u : Point d, (∀ i : Fin k, f i ⬝ᵥ u = 0) → w ⬝ᵥ u = 0) →
        ∃ coeff : Fin k → ℝ, w = ∑ i : Fin k, coeff i • f i)
  | d, 0, f, _ => by
      refine ⟨fun _ => ⟨0, fun i => Fin.elim0 i⟩, fun w hw => ⟨Fin.elim0, ?_⟩⟩
      ext j
      have h0 : w ⬝ᵥ Pi.single j 1 = 0 := hw (Pi.single j 1) (fun i => Fin.elim0 i)
      simpa [dotProduct, Pi.single_apply] using h0
  | 0, k + 1, f, hli => by
      exfalso
      have hf0 : f 0 = 0 := Subsingleton.elim _ _
      exact hli.ne_zero 0 hf0
  | d + 1, k + 1, f, hli => by
      have hf0 : f 0 ≠ 0 := hli.ne_zero 0
      obtain ⟨p, hp⟩ := exists_pivot hf0
      have hli_sum : LinearIndependent ℝ
          (Sum.elim (fun _ : Unit => f 0) (fun i : Fin k => f i.succ)) := by
        let e : Unit ⊕ Fin k ≃ Fin (k + 1) :=
          { toFun := Sum.elim (fun _ => 0) Fin.succ
            invFun := Fin.cases (Sum.inl ()) Sum.inr
            left_inv := fun x => by cases x <;> simp
            right_inv := fun x => by refine Fin.cases ?_ ?_ x <;> simp }
        have hcomp : Sum.elim (fun _ : Unit => f 0) (fun i : Fin k => f i.succ) = f ∘ e := by
          ext x; cases x <;> rfl
        rw [hcomp]
        exact hli.comp e e.injective
      let f' : Fin k → Point d := fun i => restrictVec (f 0) p (f i.succ)
      have hli' : LinearIndependent ℝ f' := linearIndependent_restrictVec hp hli_sum
      obtain ⟨ih_surj, ih_span⟩ := surj_and_span_of_linearIndependent d f' hli'
      refine ⟨?_, ?_⟩
      · intro target
        let target' : Fin k → ℝ := fun i =>
          target i.succ - (f i.succ p / f 0 p) * target 0
        obtain ⟨y, hy⟩ := ih_surj target'
        refine ⟨liftPoint (f 0) (target 0) p y, ?_⟩
        intro i
        refine Fin.cases ?_ ?_ i
        · exact v0_dot_lift (target 0) hp y
        · intro j
          have hj := dot_lift_sub (target 0) hp (f j.succ) (target j.succ) y
          have hyj := hy j
          have hrc : restrictConst (f 0) (target 0) p (f j.succ) (target j.succ) =
              target j.succ - (f j.succ p / f 0 p) * target 0 := rfl
          linarith
      · intro w hw
        let w' : Point d := restrictVec (f 0) p w
        have hw' : ∀ y : Point d, (∀ j : Fin k, f' j ⬝ᵥ y = 0) → w' ⬝ᵥ y = 0 := by
          intro y hy
          let u := liftPoint (f 0) 0 p y
          have hu0 : f 0 ⬝ᵥ u = 0 := v0_dot_lift 0 hp y
          have huj : ∀ j : Fin k, f j.succ ⬝ᵥ u = 0 := by
            intro j
            have hj := dot_lift_sub 0 hp (f j.succ) 0 y
            have hyj := hy j
            simp [restrictConst] at hj
            linarith
          have hwu : w ⬝ᵥ u = 0 := hw u (Fin.cases hu0 huj)
          have hw_sub := dot_lift_sub 0 hp w 0 y
          simp [restrictConst] at hw_sub
          linarith
        obtain ⟨c', hc'⟩ := ih_span w' hw'
        let c0 : ℝ := w p / f 0 p - ∑ j : Fin k, c' j * (f j.succ p / f 0 p)
        refine ⟨Fin.cons c0 c', ?_⟩
        ext q
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Pi.smul_apply,
          Finset.sum_apply, smul_eq_mul]
        refine Fin.succAboveCases p ?_ ?_ q
        · simp only [c0]
          have : (w p / f 0 p - ∑ j : Fin k, c' j * (f j.succ p / f 0 p)) * f 0 p =
              w p - ∑ j : Fin k, c' j * f j.succ p := by
            rw [sub_mul, div_mul_cancel₀ _ hp, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [mul_assoc, div_mul_cancel₀ _ hp]
          linarith
        · intro r
          have hr := congr_fun hc' r
          simp only [w', f', restrictVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hr
          simp only [c0]
          have : (w p / f 0 p - ∑ j : Fin k, c' j * (f j.succ p / f 0 p)) * f 0 (p.succAbove r) +
              ∑ j : Fin k, c' j * f j.succ (p.succAbove r) =
              (w p / f 0 p) * f 0 (p.succAbove r) +
              ∑ j : Fin k, c' j * (f j.succ (p.succAbove r) -
                (f j.succ p / f 0 p) * f 0 (p.succAbove r)) := by
            rw [sub_mul, Finset.sum_mul]
            simp only [mul_sub, Finset.sum_sub_distrib, mul_assoc]
            ring
          linarith

/-- Union of finitely many proper affine hyperplanes in `Point d` never covers `Point d`. -/
lemma exists_avoid_hyperplanes {d : ℕ} :
    ∀ {k : ℕ} (a : Fin k → Point d) (b : Fin k → ℝ),
      (∀ i : Fin k, ∃ x : Point d, a i ⬝ᵥ x ≠ b i) →
      ∃ x : Point d, ∀ i : Fin k, a i ⬝ᵥ x ≠ b i
  | 0, _, _, _ => ⟨0, fun i => Fin.elim0 i⟩
  | k + 1, a, b, hproper => by
      obtain ⟨x0, hx0⟩ := exists_avoid_hyperplanes (fun i : Fin k => a i.castSucc)
        (fun i : Fin k => b i.castSucc) (fun i => hproper i.castSucc)
      by_cases hlast : a (Fin.last k) ⬝ᵥ x0 ≠ b (Fin.last k)
      · refine ⟨x0, Fin.lastCases hlast hx0⟩
      · push Not at hlast
        obtain ⟨x1, hx1⟩ := hproper (Fin.last k)
        let dir : Point d := x1 - x0
        have hdir : a (Fin.last k) ⬝ᵥ dir ≠ 0 := by
          intro h0
          have : a (Fin.last k) ⬝ᵥ x1 = a (Fin.last k) ⬝ᵥ x0 + a (Fin.last k) ⬝ᵥ dir := by
            simp [dir, dotProduct_sub]
          exact hx1 (by linarith)
        -- Choose `t : ℝ` positive and smaller than all positive ratios `|b_i - a_i ⬝ x0| / (|a_i ⬝ dir| + 1)`
        let bound : Fin k → ℝ := fun i =>
          |b i.castSucc - a i.castSucc ⬝ᵥ x0| / (|a i.castSucc ⬝ᵥ dir| + 1)
        have hb_pos : ∀ i : Fin k, 0 < bound i := by
          intro i
          apply div_pos
          · exact abs_pos.mpr (sub_ne_zero.mpr (hx0 i).symm)
          · positivity
        obtain ⟨t, ht_pos, ht_lt⟩ : ∃ t : ℝ, 0 < t ∧ ∀ i : Fin k, t < bound i := by
          by_cases hk : k = 0
          · subst hk; exact ⟨1, zero_lt_one, fun i => Fin.elim0 i⟩
          · have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
              Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
            let m := (Finset.univ.image bound).min' (hne.image bound)
            have hm_pos : 0 < m := by
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image bound))
              dsimp only [m]
              rw [← hi]; exact hb_pos i
            refine ⟨m / 2, half_pos hm_pos, fun i => ?_⟩
            have hle : m ≤ bound i := Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            linarith
        refine ⟨x0 + t • dir, Fin.lastCases ?_ ?_⟩
        · intro heq
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hlast] at heq
          have : t * (a (Fin.last k) ⬝ᵥ dir) = 0 := by linarith
          rcases mul_eq_zero.mp this with rfl | h0
          · exact lt_irrefl 0 ht_pos
          · exact hdir h0
        · intro i heq
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at heq
          have h1 : b i.castSucc - a i.castSucc ⬝ᵥ x0 = t * (a i.castSucc ⬝ᵥ dir) := by linarith
          have habs : |b i.castSucc - a i.castSucc ⬝ᵥ x0| = t * |a i.castSucc ⬝ᵥ dir| := by
            rw [h1, abs_mul, abs_of_pos ht_pos]
          have hlt := ht_lt i
          dsimp only [bound] at hlt
          rw [lt_div_iff₀ (by positivity)] at hlt
          linarith [abs_nonneg (a i.castSucc ⬝ᵥ dir)]

/-- Fundamental attainment lemma for linear optimization on a feasible polyhedron bounded below. -/
lemma polyhedron_exists_min :
    ∀ (d : ℕ) {k : ℕ} (a : Fin k → Point d) (b : Fin k → ℝ) (ℓ : Point d) (β : ℝ),
      (∃ x : Point d, ∀ i : Fin k, b i ≤ a i ⬝ᵥ x) →
      (∀ x : Point d, (∀ i : Fin k, b i ≤ a i ⬝ᵥ x) → β ≤ ℓ ⬝ᵥ x) →
      ∃ z : Point d, (∀ i : Fin k, b i ≤ a i ⬝ᵥ z) ∧
        ∀ x : Point d, (∀ i : Fin k, b i ≤ a i ⬝ᵥ x) → ℓ ⬝ᵥ z ≤ ℓ ⬝ᵥ x
  | 0, _, a, b, ℓ, _, ⟨x0, hx0⟩, _ =>
      ⟨x0, hx0, fun x _ => by rw [Subsingleton.elim x0 x]⟩
  | d + 1, k, a, b, ℓ, β, ⟨x0, hx0⟩, hbdd => by
      -- Case 1: Check whether all `a i` vanish on some nonzero direction `u`
      by_cases hker : ∃ u : Point (d + 1), u ≠ 0 ∧ ∀ i : Fin k, a i ⬝ᵥ u = 0
      · obtain ⟨u, hu_ne, hu_ker⟩ := hker
        -- Then `ℓ ⬝ᵥ u = 0`, because `x0 + t • u` stays feasible for all `t : ℝ`
        have hℓu : ℓ ⬝ᵥ u = 0 := by
          by_contra hne
          let t : ℝ := (β - 1 - ℓ ⬝ᵥ x0) / (ℓ ⬝ᵥ u)
          have hfeas : ∀ i : Fin k, b i ≤ a i ⬝ᵥ (x0 + t • u) := by
            intro i
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hu_ker i, mul_zero, add_zero]
            exact hx0 i
          have hb := hbdd (x0 + t • u) hfeas
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hb
          have ht : t * (ℓ ⬝ᵥ u) = β - 1 - ℓ ⬝ᵥ x0 := div_mul_cancel₀ _ hne
          linarith
        obtain ⟨p, hp⟩ := exists_pivot hu_ne
        let a' : Fin k → Point d := fun i => restrictVec u p (a i)
        let b' : Fin k → ℝ := fun i => restrictConst u 0 p (a i) (b i)
        let ℓ' : Point d := restrictVec u p ℓ
        -- Project `x0` onto `u ⬝ᵥ x = 0` along `u`
        have hu_norm : u ⬝ᵥ u ≠ 0 := by
          intro h0
          have : u p * u p ≤ ∑ i, u i * u i :=
            Finset.single_le_sum (fun i _ => mul_self_nonneg (u i)) (Finset.mem_univ p)
          have hup : u p * u p = 0 := le_antisymm (by simpa [dotProduct] using this.trans_eq h0) (mul_self_nonneg _)
          exact hp (mul_self_eq_zero.mp hup)
        let projOrth : Point (d + 1) → Point (d + 1) :=
          fun x => x - ((u ⬝ᵥ x) / (u ⬝ᵥ u)) • u
        have hproj_u : ∀ x, u ⬝ᵥ projOrth x = 0 := by
          intro x
          simp only [projOrth, dotProduct_sub, dotProduct_smul, smul_eq_mul]
          rw [div_mul_cancel₀ _ hu_norm, sub_self]
        have hproj_a : ∀ x i, a i ⬝ᵥ projOrth x = a i ⬝ᵥ x := by
          intro x i
          simp [projOrth, dotProduct_sub, dotProduct_smul, hu_ker i]
        have hproj_ℓ : ∀ x, ℓ ⬝ᵥ projOrth x = ℓ ⬝ᵥ x := by
          intro x
          simp [projOrth, dotProduct_sub, dotProduct_smul, hℓu]
        have hfeas0' : ∀ i : Fin k, b' i ≤ a' i ⬝ᵥ projPoint p (projOrth x0) := by
          intro i
          have h1 := dot_lift_sub 0 hp (a i) (b i) (projPoint p (projOrth x0))
          rw [lift_proj hp (hproj_u x0), hproj_a] at h1
          linarith [hx0 i]
        have hbdd' : ∀ y : Point d, (∀ i : Fin k, b' i ≤ a' i ⬝ᵥ y) →
            β - (ℓ p / u p) * 0 ≤ ℓ' ⬝ᵥ y := by
          intro y hy
          have hfeas_y : ∀ i : Fin k, b i ≤ a i ⬝ᵥ liftPoint u 0 p y := by
            intro i
            have h1 := dot_lift_sub 0 hp (a i) (b i) y
            linarith [hy i]
          have hb := hbdd (liftPoint u 0 p y) hfeas_y
          have hℓ_sub := dot_lift_sub 0 hp ℓ 0 y
          simp [restrictConst] at hℓ_sub
          linarith
        obtain ⟨yStar, hyStar_feas, hyStar_min⟩ :=
          polyhedron_exists_min d a' b' ℓ' (β - (ℓ p / u p) * 0) ⟨_, hfeas0'⟩ hbdd'
        refine ⟨liftPoint u 0 p yStar, ?_, ?_⟩
        · intro i
          have h1 := dot_lift_sub 0 hp (a i) (b i) yStar
          linarith [hyStar_feas i]
        · intro x hx
          have hx' : ∀ i : Fin k, b' i ≤ a' i ⬝ᵥ projPoint p (projOrth x) := by
            intro i
            have h1 := dot_lift_sub 0 hp (a i) (b i) (projPoint p (projOrth x))
            rw [lift_proj hp (hproj_u x), hproj_a] at h1
            linarith [hx i]
          have hmin := hyStar_min (projPoint p (projOrth x)) hx'
          have hℓ1 := dot_lift_sub 0 hp ℓ 0 yStar
          have hℓ2 := dot_lift_sub 0 hp ℓ 0 (projPoint p (projOrth x))
          rw [lift_proj hp (hproj_u x), hproj_ℓ] at hℓ2
          simp [restrictConst] at hℓ1 hℓ2
          linarith
      · -- Case 2: Common kernel of `a` is `{0}`! Every feasible point can be pushed onto some facet `a i ⬝ᵥ x' = b i` without increasing `ℓ`.
        push Not at hker
        have hpush : ∀ x : Point (d + 1), (∀ i : Fin k, b i ≤ a i ⬝ᵥ x) →
            ∃ (i : Fin k) (x' : Point (d + 1)),
              a i ≠ 0 ∧ (∀ j : Fin k, b j ≤ a j ⬝ᵥ x') ∧ a i ⬝ᵥ x' = b i ∧ ℓ ⬝ᵥ x' ≤ ℓ ⬝ᵥ x := by
          intro x hx
          -- Choose `u ≠ 0` with `ℓ ⬝ᵥ u ≤ 0` and some `a i ⬝ᵥ u < 0`
          obtain ⟨u, hℓu_le, S_neg_ne⟩ :
              ∃ u : Point (d + 1), ℓ ⬝ᵥ u ≤ 0 ∧ (Finset.univ.filter fun i : Fin k => a i ⬝ᵥ u < 0).Nonempty := by
            by_cases hℓ0 : ℓ = 0
            · let u0 : Point (d + 1) := fun _ => 1
              have hu0_ne : u0 ≠ 0 := fun h => one_ne_zero (congr_fun h 0)
              obtain ⟨i0, hi0⟩ := hker u0 hu0_ne
              rcases lt_or_gt_of_ne hi0 with hlt | hgt
              · exact ⟨u0, by simp [hℓ0], ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩⟩
              · refine ⟨-u0, by simp [hℓ0], ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩⟩
                simpa [dotProduct_neg] using hgt
            · let u0 : Point (d + 1) := -ℓ
              obtain ⟨p, hp⟩ := exists_pivot hℓ0
              have hℓu0 : ℓ ⬝ᵥ u0 < 0 := by
                have hpos : 0 < ℓ p * ℓ p := mul_self_pos.mpr hp
                have hle : ℓ p * ℓ p ≤ ∑ r, ℓ r * ℓ r :=
                  Finset.single_le_sum (fun r _ => mul_self_nonneg (ℓ r)) (Finset.mem_univ p)
                have hsum_pos : 0 < ℓ ⬝ᵥ ℓ := lt_of_lt_of_le hpos hle
                simpa [u0, dotProduct_neg] using hsum_pos
              refine ⟨u0, hℓu0.le, ?_⟩
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              have hall : ∀ i : Fin k, 0 ≤ a i ⬝ᵥ u0 := by
                intro i
                by_contra hlt
                push Not at hlt
                have hm : i ∈ Finset.univ.filter (fun j : Fin k => a j ⬝ᵥ u0 < 0) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
                rw [hemp] at hm
                exact Finset.notMem_empty i hm
              let t : ℝ := (β - 1 - ℓ ⬝ᵥ x) / (ℓ ⬝ᵥ u0)
              have ht_nonneg : 0 ≤ t := by
                by_cases hnum : β - 1 - ℓ ⬝ᵥ x ≤ 0
                · exact div_nonneg_of_nonpos hnum hℓu0.le
                · have hbx := hbdd x hx; linarith
              have hfeas_t : ∀ i : Fin k, b i ≤ a i ⬝ᵥ (x + t • u0) := by
                intro i
                rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
                nlinarith [hx i, hall i, ht_nonneg]
              have hb := hbdd (x + t • u0) hfeas_t
              rw [dotProduct_add, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hℓu0.ne] at hb
              linarith
          let S_neg := Finset.univ.filter fun i : Fin k => a i ⬝ᵥ u < 0
          let ratio : Fin k → ℝ := fun i => (a i ⬝ᵥ x - b i) / (-(a i ⬝ᵥ u))
          obtain ⟨iStar, hiStar_mem, hiStar_min⟩ :
              ∃ iStar ∈ S_neg, ∀ j ∈ S_neg, ratio iStar ≤ ratio j :=
            S_neg.exists_min_image ratio S_neg_ne
          have hiStar_lt : a iStar ⬝ᵥ u < 0 := (Finset.mem_filter.mp hiStar_mem).2
          have hiStar_ne : a iStar ≠ 0 := by
            intro h0; simp [h0] at hiStar_lt
          let tStar : ℝ := ratio iStar
          have htStar_nonneg : 0 ≤ tStar :=
            div_nonneg (sub_nonneg.mpr (hx iStar)) (neg_nonneg.mpr hiStar_lt.le)
          refine ⟨iStar, x + tStar • u, hiStar_ne, ?_, ?_, ?_⟩
          · intro j
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
            by_cases hj : a j ⬝ᵥ u < 0
            · have hle := hiStar_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
              dsimp only [tStar, ratio] at hle ⊢
              rw [le_div_iff₀ (neg_pos.mpr hj)] at hle
              linarith
            · push Not at hj
              nlinarith [hx j, htStar_nonneg, hj]
          · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
            dsimp only [tStar, ratio]
            have hne : -(a iStar ⬝ᵥ u) ≠ 0 := ne_of_gt (neg_pos.mpr hiStar_lt)
            have : (a iStar ⬝ᵥ x - b iStar) / (-(a iStar ⬝ᵥ u)) * (a iStar ⬝ᵥ u) =
                -(a iStar ⬝ᵥ x - b iStar) := by
              rw [div_mul_eq_mul_div, div_eq_iff hne]; ring
            linarith
          · rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
            nlinarith [htStar_nonneg, hℓu_le]
        have hfacet_min : ∀ i : Fin k, a i ≠ 0 →
            (∃ x' : Point (d + 1), (∀ j : Fin k, b j ≤ a j ⬝ᵥ x') ∧ a i ⬝ᵥ x' = b i) →
            ∃ zi : Point (d + 1), (∀ j : Fin k, b j ≤ a j ⬝ᵥ zi) ∧
              ∀ x' : Point (d + 1), (∀ j : Fin k, b j ≤ a j ⬝ᵥ x') → a i ⬝ᵥ x' = b i →
                ℓ ⬝ᵥ zi ≤ ℓ ⬝ᵥ x' := by
          intro i hai ⟨x1, hx1_feas, hx1_eq⟩
          obtain ⟨p, hp⟩ := exists_pivot hai
          let a' : Fin k → Point d := fun j => restrictVec (a i) p (a j)
          let b' : Fin k → ℝ := fun j => restrictConst (a i) (b i) p (a j) (b j)
          let ℓ' : Point d := restrictVec (a i) p ℓ
          have hfeas1' : ∀ j : Fin k, b' j ≤ a' j ⬝ᵥ projPoint p x1 := by
            intro j
            have h1 := dot_lift_sub (b i) hp (a j) (b j) (projPoint p x1)
            rw [lift_proj hp hx1_eq] at h1
            linarith [hx1_feas j]
          have hbdd' : ∀ y : Point d, (∀ j : Fin k, b' j ≤ a' j ⬝ᵥ y) →
              β - (ℓ p / a i p) * b i ≤ ℓ' ⬝ᵥ y := by
            intro y hy
            have hfeas_y : ∀ j : Fin k, b j ≤ a j ⬝ᵥ liftPoint (a i) (b i) p y := by
              intro j
              have h1 := dot_lift_sub (b i) hp (a j) (b j) y
              linarith [hy j]
            have hb := hbdd (liftPoint (a i) (b i) p y) hfeas_y
            have hℓ_sub := dot_lift_sub (b i) hp ℓ 0 y
            simp [restrictConst] at hℓ_sub
            linarith
          obtain ⟨yStar, hyStar_feas, hyStar_min⟩ :=
            polyhedron_exists_min d a' b' ℓ' (β - (ℓ p / a i p) * b i) ⟨_, hfeas1'⟩ hbdd'
          refine ⟨liftPoint (a i) (b i) p yStar, ?_, ?_⟩
          · intro j
            have h1 := dot_lift_sub (b i) hp (a j) (b j) yStar
            linarith [hyStar_feas j]
          · intro x' hx' hx'_eq
            have hx'' : ∀ j : Fin k, b' j ≤ a' j ⬝ᵥ projPoint p x' := by
              intro j
              have h1 := dot_lift_sub (b i) hp (a j) (b j) (projPoint p x')
              rw [lift_proj hp hx'_eq] at h1
              linarith [hx' j]
            have hmin := hyStar_min (projPoint p x') hx''
            have hℓ1 := dot_lift_sub (b i) hp ℓ 0 yStar
            have hℓ2 := dot_lift_sub (b i) hp ℓ 0 (projPoint p x')
            rw [lift_proj hp hx'_eq] at hℓ2
            simp [restrictConst] at hℓ1 hℓ2
            linarith
        let Act := Finset.univ.filter fun i : Fin k =>
          a i ≠ 0 ∧ ∃ x' : Point (d + 1), (∀ j : Fin k, b j ≤ a j ⬝ᵥ x') ∧ a i ⬝ᵥ x' = b i
        obtain ⟨i0, x0', hi0_ne, hx0'_feas, hx0'_eq, _⟩ := hpush x0 hx0
        have hAct_ne : Act.Nonempty :=
          ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0_ne, ⟨x0', hx0'_feas, hx0'_eq⟩⟩⟩
        let bestOn : {i : Fin k // i ∈ Act} → Point (d + 1) := fun idx =>
          (hfacet_min idx.val (Finset.mem_filter.mp idx.property).2.1
            (Finset.mem_filter.mp idx.property).2.2).choose
        have hbestOn_spec : ∀ idx : {i : Fin k // i ∈ Act},
            (∀ j : Fin k, b j ≤ a j ⬝ᵥ bestOn idx) ∧
            ∀ x' : Point (d + 1), (∀ j : Fin k, b j ≤ a j ⬝ᵥ x') → a idx.val ⬝ᵥ x' = b idx.val →
              ℓ ⬝ᵥ bestOn idx ≤ ℓ ⬝ᵥ x' :=
          fun idx => (hfacet_min idx.val (Finset.mem_filter.mp idx.property).2.1
            (Finset.mem_filter.mp idx.property).2.2).choose_spec
        have huniv_ne : (Finset.univ : Finset {i : Fin k // i ∈ Act}).Nonempty :=
          ⟨⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0_ne, ⟨x0', hx0'_feas, hx0'_eq⟩⟩⟩,
            Finset.mem_univ _⟩
        obtain ⟨idxStar, _, hidxStar_min⟩ :=
          Finset.univ.exists_min_image (fun idx => ℓ ⬝ᵥ bestOn idx) huniv_ne
        refine ⟨bestOn idxStar, (hbestOn_spec idxStar).1, ?_⟩
        intro x hx
        obtain ⟨i, x', hi_ne, hx'_feas, hx'_eq, hx'_le⟩ := hpush x hx
        let idx : {j : Fin k // j ∈ Act} :=
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_ne, ⟨x', hx'_feas, hx'_eq⟩⟩⟩
        have h1 : ℓ ⬝ᵥ bestOn idxStar ≤ ℓ ⬝ᵥ bestOn idx := hidxStar_min idx (Finset.mem_univ _)
        have h2 : ℓ ⬝ᵥ bestOn idx ≤ ℓ ⬝ᵥ x' := (hbestOn_spec idx).2 x' hx'_feas hx'_eq
        linarith


/-- Sign `+1` if `i ∈ S`, `-1` if `i ∉ S`. -/
def sgnVal {m : ℕ} (S : Finset (Fin m)) (i : Fin m) : ℝ :=
  if i ∈ S then 1 else -1

@[simp]
lemma sgnVal_sq {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    sgnVal S i * sgnVal S i = 1 := by
  by_cases h : i ∈ S <;> simp [sgnVal, h]

lemma sgnVal_ne_zero {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    sgnVal S i ≠ 0 := by
  by_cases h : i ∈ S <;> simp [sgnVal, h]

lemma sgnVal_symmDiff_mem {m : ℕ} (S T : Finset (Fin m)) {i : Fin m} (hi : i ∈ T) :
    sgnVal (S ∆ T) i = - sgnVal S i := by
  by_cases hs : i ∈ S <;> simp [sgnVal, Finset.mem_symmDiff, hs, hi]

lemma sgnVal_symmDiff_notMem {m : ℕ} (S T : Finset (Fin m)) {i : Fin m} (hi : i ∉ T) :
    sgnVal (S ∆ T) i = sgnVal S i := by
  by_cases hs : i ∈ S <;> simp [sgnVal, Finset.mem_symmDiff, hs, hi]

/-- Strict sign realization of `S` at `x`. -/
def Realizes {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ)
    (S : Finset (Fin m)) (x : Point d) : Prop :=
  ∀ i : Fin m, if i ∈ S then c i < v i ⬝ᵥ x else v i ⬝ᵥ x < c i

lemma realizes_iff_sgnVal {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ)
    (S : Finset (Fin m)) (x : Point d) :
    Realizes v c S x ↔ ∀ i : Fin m, 0 < sgnVal S i * (v i ⬝ᵥ x - c i) := by
  refine forall_congr' fun i => ?_
  by_cases hi : i ∈ S <;> simp [sgnVal, hi, sub_pos]

/-- Closed polyhedron associated with sign pattern `S`. -/
def InClosure {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ)
    (S : Finset (Fin m)) (x : Point d) : Prop :=
  ∀ i : Fin m, 0 ≤ sgnVal S i * (v i ⬝ᵥ x - c i)

lemma realizes_imp_inClosure {d m : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ}
    {S : Finset (Fin m)} {x : Point d} (hx : Realizes v c S x) :
    InClosure v c S x :=
  fun i => ((realizes_iff_sgnVal v c S x).mp hx i).le

/-- Universal small positive step lemma for finite families of affine linear functions. -/
lemma exists_pos_eps_strict :
    ∀ {k : ℕ} (val slope : Fin k → ℝ),
      (∀ i : Fin k, 0 < val i ∨ (val i = 0 ∧ 0 < slope i)) →
      ∃ t : ℝ, 0 < t ∧ ∀ i : Fin k, 0 < val i + t * slope i
  | 0, _, _, _ => ⟨1, zero_lt_one, fun i => Fin.elim0 i⟩
  | k + 1, val, slope, h => by
      let bound : Fin (k + 1) → ℝ := fun i =>
        if 0 < val i then val i / (|slope i| + 1) else 1
      have hb_pos : ∀ i : Fin (k + 1), 0 < bound i := by
        intro i
        dsimp only [bound]
        split_ifs with hv
        · exact div_pos hv (by positivity)
        · exact zero_lt_one
      have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := Finset.univ_nonempty
      let m := (Finset.univ.image bound).min' (hne.image bound)
      have hm_pos : 0 < m := by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image bound))
        dsimp only [m]; rw [← hi]; exact hb_pos i
      refine ⟨m / 2, half_pos hm_pos, fun i => ?_⟩
      have hle : m ≤ bound i :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      rcases h i with hv | ⟨hv0, hs⟩
      · have hbi : bound i = val i / (|slope i| + 1) := if_pos hv
        have ht_lt : m / 2 < val i / (|slope i| + 1) := by linarith
        rw [lt_div_iff₀ (by positivity)] at ht_lt
        have hneg : -(m / 2 * |slope i|) ≤ m / 2 * slope i := by
          have := neg_abs_le (slope i)
          nlinarith [hm_pos]
        linarith [abs_nonneg (slope i)]
      · rw [hv0, zero_add]
        exact mul_pos (half_pos hm_pos) hs

lemma sep_eq_symmDiff {d m : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ}
    (P Q : Chamber v c) : sep P Q = (P.val ∆ Q.val).card := by
  simp [sep, Finset.symmDiff_def]

/-- Boolean-cube inclusion-exclusion cancellation over `Polynomial ℤ`. -/
lemma cube_ie_zero {m : ℕ} (J P Q : Finset (Fin m))
    (hne : ∃ j0 ∈ J, j0 ∈ P ∆ Q) :
    ∑ T ∈ J.powerset, (-X : Polynomial ℤ) ^ T.card * X ^ ((P ∆ T) ∆ Q).card = 0 := by
  obtain ⟨j0, hj0J, hj0PQ⟩ := hne
  let S0 := J.powerset.filter (fun T => j0 ∉ T)
  let S1 := J.powerset.filter (fun T => j0 ∈ T)
  have hunion : J.powerset = S0 ∪ S1 := by
    ext T
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro T h0 h1
    exact (Finset.mem_filter.mp h0).2 (Finset.mem_filter.mp h1).2
  rw [hunion, Finset.sum_union hdisj]
  have hbij : ∑ T ∈ S1, (-X : Polynomial ℤ) ^ T.card * X ^ ((P ∆ T) ∆ Q).card =
      ∑ T ∈ S0, (-X : Polynomial ℤ) ^ (insert j0 T).card * X ^ ((P ∆ insert j0 T) ∆ Q).card := by
    refine Finset.sum_bij (fun T _ => T.erase j0) ?_ ?_ ?_ ?_
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hsub, hj0T⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨(Finset.erase_subset j0 T).trans (Finset.mem_powerset.mp hsub), Finset.notMem_erase j0 T⟩
    · intro T1 hT1 T2 hT2 heq
      have h1 := (Finset.mem_filter.mp hT1).2
      have h2 := (Finset.mem_filter.mp hT2).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro T hT
      rcases Finset.mem_filter.mp hT with ⟨hsub, hj0nT⟩
      refine ⟨insert j0 T, ?_, Finset.erase_insert hj0nT⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset_iff.mpr ⟨hj0J, Finset.mem_powerset.mp hsub⟩,
        Finset.mem_insert_self j0 T⟩
    · intro T hT
      rw [Finset.insert_erase (Finset.mem_filter.mp hT).2]
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun T hT => ?_
  have hj0nT : j0 ∉ T := (Finset.mem_filter.mp hT).2
  have hcard_ins : (insert j0 T).card = T.card + 1 := Finset.card_insert_of_notMem hj0nT
  have hj0_mem : j0 ∈ (P ∆ T) ∆ Q := by
    simp only [Finset.mem_symmDiff] at hj0PQ ⊢
    tauto
  have herase_eq : (P ∆ insert j0 T) ∆ Q = ((P ∆ T) ∆ Q).erase j0 := by
    ext k
    by_cases hk : k = j0
    · subst hk
      by_cases hp : k ∈ P <;> by_cases hq : k ∈ Q <;>
        simp [Finset.mem_symmDiff, hp, hq, hj0nT] at hj0PQ ⊢
    · simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase, hk, false_or,
        ne_eq, not_false_eq_true, true_and]
  have hcard_diff : ((P ∆ T) ∆ Q).card = ((P ∆ insert j0 T) ∆ Q).card + 1 := by
    rw [herase_eq, Finset.card_erase_add_one hj0_mem]
  rw [hcard_ins, hcard_diff, pow_succ, pow_succ]
  ring

/-- Predicates describing which side(s) of `(vh, ch)` a chamber `P` of `(v', c')` meets. -/
def HasPlus {d m : ℕ} (v' : Fin m → Point d) (c' : Fin m → ℝ)
    (vh : Point d) (ch : ℝ) (P : Chamber v' c') : Prop :=
  ∃ x : Point d, Realizes v' c' P.val x ∧ ch < vh ⬝ᵥ x

def HasMinus {d m : ℕ} (v' : Fin m → Point d) (c' : Fin m → ℝ)
    (vh : Point d) (ch : ℝ) (P : Chamber v' c') : Prop :=
  ∃ x : Point d, Realizes v' c' P.val x ∧ vh ⬝ᵥ x < ch

lemma hasPlus_or_hasMinus {d m : ℕ} (v' : Fin m → Point d) (c' : Fin m → ℝ)
    {vh : Point d} (ch : ℝ) (hvh : vh ≠ 0) (P : Chamber v' c') :
    HasPlus v' c' vh ch P ∨ HasMinus v' c' vh ch P := by
  obtain ⟨x, hx⟩ := P.property
  rcases lt_trichotomy ch (vh ⬝ᵥ x) with hgt | heq | hlt
  · exact Or.inl ⟨x, hx, hgt⟩
  · obtain ⟨p, hp⟩ := exists_pivot hvh
    have hpos : 0 < vh ⬝ᵥ vh := by
      have h1 : 0 < vh p * vh p := mul_self_pos.mpr hp
      have h2 : vh p * vh p ≤ ∑ i, vh i * vh i :=
        Finset.single_le_sum (fun i _ => mul_self_nonneg (vh i)) (Finset.mem_univ p)
      exact lt_of_lt_of_le h1 h2
    have hx' := (realizes_iff_sgnVal v' c' P.val x).mp hx
    obtain ⟨t, ht_pos, ht⟩ := exists_pos_eps_strict
      (fun i : Fin m => sgnVal P.val i * (v' i ⬝ᵥ x - c' i))
      (fun i : Fin m => sgnVal P.val i * (v' i ⬝ᵥ vh))
      (fun i => Or.inl (hx' i))
    refine Or.inl ⟨x + t • vh, (realizes_iff_sgnVal v' c' P.val _).mpr fun i => ?_, ?_⟩
    · have hti := ht i
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith
    · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, ← heq]
      nlinarith
  · exact Or.inr ⟨x, hx, hlt⟩

/-- Non-dependent append at `Fin.last m`. -/
def appendLast {α : Type*} {m : ℕ} (f : Fin m → α) (x : α) : Fin (m + 1) → α :=
  Fin.lastCases x f

@[simp]
lemma appendLast_last {α : Type*} {m : ℕ} (f : Fin m → α) (x : α) :
    appendLast f x (Fin.last m) = x :=
  Fin.lastCases_last

@[simp]
lemma appendLast_castSucc {α : Type*} {m : ℕ} (f : Fin m → α) (x : α) (i : Fin m) :
    appendLast f x i.castSucc = f i :=
  Fin.lastCases_castSucc i

/-- Semigeneral preservation when appending `(vh, ch)` vs `(-vh, -ch)`. -/
lemma semigeneral_append_neg {d m : ℕ} {v' : Fin m → Point d} {c' : Fin m → ℝ}
    {vh : Point d} {ch : ℝ}
    (hsg : semigeneral (appendLast v' vh) (appendLast c' ch)) :
    semigeneral (appendLast v' (-vh)) (appendLast c' (-ch)) := by
  intro I ⟨x, hx⟩
  have hx' : ∀ i ∈ I, appendLast v' vh i ⬝ᵥ x = appendLast c' ch i := by
    intro i hi
    have hxi := hx i hi
    by_cases hlast : i = Fin.last m
    · subst hlast
      simp only [appendLast_last, neg_dotProduct] at hxi ⊢
      linarith
    · obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hlast
      simpa [appendLast_castSucc] using hxi
  have hli := hsg I ⟨x, hx'⟩
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hg idx
  let g' : I → ℝ := fun j => if j.val = Fin.last m then - g j else g j
  have hsum : ∑ j : I, g' j • appendLast v' vh j.val = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlast : j.val = Fin.last m
    · dsimp only [g']
      rw [if_pos hlast, hlast, appendLast_last, appendLast_last, neg_smul, smul_neg]
    · obtain ⟨k, hk⟩ := Fin.eq_castSucc_of_ne_last hlast
      dsimp only [g']
      rw [if_neg hlast, ← hk, appendLast_castSucc, appendLast_castSucc]
  have hg0 := hli g' hsum idx
  dsimp only [g'] at hg0
  split_ifs at hg0 with hlast
  · linarith
  · exact hg0

/-- Key geometric-algebraic transfer matrix lemma: every row of `CPlus` on `CZero ⊔ CMinus`
is a `ℤ[X]`-linear combination of rows of `CZero`. -/
lemma exists_transfer_rows {d m : ℕ} (v' : Fin m → Point (d + 1)) (c' : Fin m → ℝ)
    (vh : Point (d + 1)) (ch : ℝ) (_hvh : vh ≠ 0)
    (hsg : semigeneral (appendLast v' vh) (appendLast c' ch)) :
    ∃ M : Matrix {P : Chamber v' c' // HasPlus v' c' vh ch P ∧ ¬ HasMinus v' c' vh ch P}
                 {R : Chamber v' c' // HasPlus v' c' vh ch R ∧ HasMinus v' c' vh ch R}
                 (Polynomial ℤ),
      ∀ (P : {P : Chamber v' c' // HasPlus v' c' vh ch P ∧ ¬ HasMinus v' c' vh ch P})
        (Q : Chamber v' c'),
        HasMinus v' c' vh ch Q →
        (X : Polynomial ℤ) ^ (sep P.val Q) =
          ∑ R : {R : Chamber v' c' // HasPlus v' c' vh ch R ∧ HasMinus v' c' vh ch R},
            M P R * (X : Polynomial ℤ) ^ (sep R.val Q) := by
  let CPlus := {P : Chamber v' c' // HasPlus v' c' vh ch P ∧ ¬ HasMinus v' c' vh ch P}
  let CZero := {R : Chamber v' c' // HasPlus v' c' vh ch R ∧ HasMinus v' c' vh ch R}
  -- Step 1: For every `P : CPlus`, `vh ⬝ᵥ x ≥ ch` on `InClosure v' c' P.val.val`
  have hcl_bdd : ∀ (P : CPlus) (x : Point (d + 1)),
      InClosure v' c' P.val.val x → ch ≤ vh ⬝ᵥ x := by
    intro P x hx
    by_contra hlt
    push Not at hlt
    obtain ⟨x0, hx0, _⟩ := P.property.1
    have hx0' := (realizes_iff_sgnVal v' c' P.val.val x0).mp hx0
    -- Move slightly from `x` toward `x0`: `x + t • (x0 - x)`
    obtain ⟨t, ht_pos, ht⟩ := exists_pos_eps_strict
      (Fin.cons (ch - vh ⬝ᵥ x) (fun i : Fin m => sgnVal P.val.val i * (v' i ⬝ᵥ x - c' i)))
      (Fin.cons (-(vh ⬝ᵥ (x0 - x))) (fun i : Fin m => sgnVal P.val.val i * (v' i ⬝ᵥ (x0 - x))))
      (Fin.cases (Or.inl (sub_pos.mpr hlt)) fun i => by
        simp only [Fin.cons_succ]
        rcases lt_or_eq_of_le (hx i) with hpos | heq
        · exact Or.inl hpos
        · refine Or.inr ⟨heq.symm, ?_⟩
          have h1 := hx0' i
          have h2 : sgnVal P.val.val i * (v' i ⬝ᵥ (x0 - x)) =
              sgnVal P.val.val i * (v' i ⬝ᵥ x0 - c' i) -
              sgnVal P.val.val i * (v' i ⬝ᵥ x - c' i) := by
            simp [dotProduct_sub]; ring
          linarith)
    have hreal : Realizes v' c' P.val.val (x + t • (x0 - x)) := by
      rw [realizes_iff_sgnVal]
      intro i
      have hti := ht i.succ
      simp only [Fin.cons_succ] at hti
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith
    have hvh_lt : vh ⬝ᵥ (x + t • (x0 - x)) < ch := by
      have ht0 := ht 0
      simp only [Fin.cons_zero] at ht0
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
      linarith
    exact P.property.2 ⟨x + t • (x0 - x), hreal, hvh_lt⟩
  -- Step 2: Attainment of `minVal P` on `InClosure v' c' P.val.val`
  have hex_min : ∀ P : CPlus,
      ∃ z : Point (d + 1), InClosure v' c' P.val.val z ∧
        ∀ x : Point (d + 1), InClosure v' c' P.val.val x → vh ⬝ᵥ z ≤ vh ⬝ᵥ x := by
    intro P
    obtain ⟨x0, hx0, _⟩ := P.property.1
    let a : Fin m → Point (d + 1) := fun i => sgnVal P.val.val i • v' i
    let b : Fin m → ℝ := fun i => sgnVal P.val.val i * c' i
    have hiff : ∀ x : Point (d + 1), (∀ i : Fin m, b i ≤ a i ⬝ᵥ x) ↔ InClosure v' c' P.val.val x := by
      intro x
      refine forall_congr' fun i => ?_
      simp only [a, b, smul_dotProduct, smul_eq_mul]
      constructor <;> intro h <;> linarith
    obtain ⟨z, hz_feas, hz_min⟩ := polyhedron_exists_min (d + 1) a b vh ch
      ⟨x0, (hiff x0).mpr (realizes_imp_inClosure hx0)⟩
      (fun x hx => hcl_bdd P x ((hiff x).mp hx))
    exact ⟨z, (hiff z).mp hz_feas, fun x hx => hz_min x ((hiff x).mpr hx)⟩
  let minVal : CPlus → ℝ := fun P => vh ⬝ᵥ (hex_min P).choose
  have hminVal_le : ∀ (P : CPlus) (x : Point (d + 1)),
      InClosure v' c' P.val.val x → minVal P ≤ vh ⬝ᵥ x :=
    fun P x hx => (hex_min P).choose_spec.2 x hx
  have hminVal_att : ∀ P : CPlus,
      ∃ z : Point (d + 1), InClosure v' c' P.val.val z ∧ vh ⬝ᵥ z = minVal P :=
    fun P => ⟨(hex_min P).choose, (hex_min P).choose_spec.1, rfl⟩
  -- Step 3: Strong induction on `rankP P := #{P' : CPlus | minVal P' < minVal P}`
  let rankP : CPlus → ℕ := fun P =>
    (Finset.univ.filter fun P' : CPlus => minVal P' < minVal P).card
  let zeroSet : Point (d + 1) → Finset (Fin m) := fun z =>
    Finset.univ.filter fun i : Fin m => v' i ⬝ᵥ z = c' i
  have hrow_all : ∀ (rk : ℕ), ∀ P : CPlus, rankP P = rk →
      ∃ row : CZero → Polynomial ℤ,
        ∀ Q : Chamber v' c', HasMinus v' c' vh ch Q →
          (X : Polynomial ℤ) ^ (sep P.val Q) =
            ∑ R : CZero, row R * (X : Polynomial ℤ) ^ (sep R.val Q) := by
    intro rk
    refine Nat.strongRecOn rk fun rk ih P hrk => ?_
    -- Pick a minimizer `zStar` of `vh ⬝ᵥ ·` on `InClosure` with minimal `(zeroSet zStar).card`
    have hex_card : ∃ k : ℕ, ∃ z : Point (d + 1),
        InClosure v' c' P.val.val z ∧ vh ⬝ᵥ z = minVal P ∧ (zeroSet z).card = k := by
      obtain ⟨z, hz1, hz2⟩ := hminVal_att P
      exact ⟨(zeroSet z).card, z, hz1, hz2, rfl⟩
    let kMin : ℕ := Nat.find hex_card
    obtain ⟨zStar, hzStar_cl, hzStar_val, hzStar_card⟩ := Nat.find_spec hex_card
    let J : Finset (Fin m) := zeroSet zStar
    have hJ_card : J.card = kMin := hzStar_card
    have hzStar_zero : ∀ j ∈ J, v' j ⬝ᵥ zStar = c' j :=
      fun j hj => (Finset.mem_filter.mp hj).2
    have hzStar_pos : ∀ i : Fin m, i ∉ J → 0 < sgnVal P.val.val i * (v' i ⬝ᵥ zStar - c' i) := by
      intro i hi
      have hle := hzStar_cl i
      have hne : v' i ⬝ᵥ zStar ≠ c' i := by
        intro heq; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
      have hprod_ne : sgnVal P.val.val i * (v' i ⬝ᵥ zStar - c' i) ≠ 0 :=
        mul_ne_zero (sgnVal_ne_zero _ _) (sub_ne_zero.mpr hne)
      exact lt_of_le_of_ne hle hprod_ne.symm
    -- Show `ch < vh ⬝ᵥ zStar`
    have hch_lt : ch < vh ⬝ᵥ zStar := by
      have hle : ch ≤ vh ⬝ᵥ zStar := hcl_bdd P zStar hzStar_cl
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        let I_full : Finset (Fin (m + 1)) := insert (Fin.last m) (J.map Fin.castSuccEmb)
        have hI_inter : ∃ x : Point (d + 1), ∀ i ∈ I_full,
            appendLast v' vh i ⬝ᵥ x = appendLast c' ch i := by
          refine ⟨zStar, fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hj
          · simpa [appendLast_last] using heq.symm
          · obtain ⟨j, hjJ, rfl⟩ := Finset.mem_map.mp hj
            simpa [appendLast_castSucc] using hzStar_zero j hjJ
        have hli_I := hsg I_full hI_inter
        let eI := I_full.equivFin.symm
        have hli_fin : LinearIndependent ℝ (fun idx : Fin I_full.card => appendLast v' vh (eI idx).val) :=
          hli_I.comp eI eI.injective
        obtain ⟨hsurj_I, _⟩ := surj_and_span_of_linearIndependent (d + 1) _ hli_fin
        let targetI : Fin I_full.card → ℝ := fun idx =>
          Fin.lastCases (-1) (fun j => sgnVal P.val.val j) (eI idx).val
        obtain ⟨u, hu⟩ := hsurj_I targetI
        have huvh : vh ⬝ᵥ u = -1 := by
          let idxL := I_full.equivFin ⟨Fin.last m, Finset.mem_insert_self _ _⟩
          have h1 := hu idxL
          have heI : eI idxL = ⟨Fin.last m, Finset.mem_insert_self _ _⟩ :=
            I_full.equivFin.symm_apply_apply _
          simpa [eI, targetI, heI, appendLast_last] using h1
        have huvj : ∀ j ∈ J, v' j ⬝ᵥ u = sgnVal P.val.val j := by
          intro j hj
          have hmem : j.castSucc ∈ I_full :=
            Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
          let idxJ := I_full.equivFin ⟨j.castSucc, hmem⟩
          have h1 := hu idxJ
          have heI : eI idxJ = ⟨j.castSucc, hmem⟩ := I_full.equivFin.symm_apply_apply _
          simpa [eI, targetI, heI, appendLast_castSucc, Fin.lastCases_castSucc] using h1
        obtain ⟨t, ht_pos, ht⟩ := exists_pos_eps_strict
          (fun i : Fin m => sgnVal P.val.val i * (v' i ⬝ᵥ zStar - c' i))
          (fun i : Fin m => sgnVal P.val.val i * (v' i ⬝ᵥ u))
          (fun i => by
            by_cases hi : i ∈ J
            · refine Or.inr ⟨by simp [hzStar_zero i hi], ?_⟩
              rw [huvj i hi, sgnVal_sq]; exact zero_lt_one
            · exact Or.inl (hzStar_pos i hi))
        have hreal : Realizes v' c' P.val.val (zStar + t • u) := by
          rw [realizes_iff_sgnVal]
          intro i
          have hti := ht i
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          linarith
        have hvh_lt : vh ⬝ᵥ (zStar + t • u) < ch := by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, ← heq, huvh]
          linarith
        exact P.property.2 ⟨zStar + t • u, hreal, hvh_lt⟩
    -- Linear independence of `{v' j : j ∈ J}`
    let eJ := J.equivFin.symm
    have hli_J : LinearIndependent ℝ (fun idx : Fin J.card => v' (eJ idx).val) := by
      let IJ : Finset (Fin (m + 1)) := J.map Fin.castSuccEmb
      have hIJ : ∃ x : Point (d + 1), ∀ i ∈ IJ, appendLast v' vh i ⬝ᵥ x = appendLast c' ch i := by
        refine ⟨zStar, fun i hi => ?_⟩
        obtain ⟨j, hjJ, rfl⟩ := Finset.mem_map.mp hi
        simpa [appendLast_castSucc] using hzStar_zero j hjJ
      have hli0 := hsg IJ hIJ
      let emb : Fin J.card ↪ IJ :=
        { toFun := fun idx => ⟨(eJ idx).val.castSucc, Finset.mem_map.mpr ⟨(eJ idx).val, (eJ idx).property, rfl⟩⟩
          inj' := fun a b hab => by
            have h1 : (eJ a).val.castSucc = (eJ b).val.castSucc := congr_arg Subtype.val hab
            exact eJ.injective (Subtype.ext (Fin.castSucc_inj.mp h1)) }
      have hcomp : (fun idx : Fin J.card => v' (eJ idx).val) =
          (fun x : IJ => appendLast v' vh x.val) ∘ emb := by
        funext idx
        exact (appendLast_castSucc v' vh (eJ idx).val).symm
      rw [hcomp]
      exact hli0.comp emb emb.injective
    obtain ⟨hsurj_J, hspan_J⟩ := surj_and_span_of_linearIndependent (d + 1) _ hli_J
    -- Show `vh` vanishes on common kernel of `J`
    have hker_J : ∀ u : Point (d + 1),
        (∀ idx : Fin J.card, v' (eJ idx).val ⬝ᵥ u = 0) → vh ⬝ᵥ u = 0 := by
      intro u hu
      by_contra hne
      obtain ⟨w, hw_ker, hw_lt⟩ :
          ∃ w : Point (d + 1), (∀ j ∈ J, v' j ⬝ᵥ w = 0) ∧ vh ⬝ᵥ w < 0 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · refine ⟨u, fun j hj => ?_, hlt⟩
          have h1 := hu (J.equivFin ⟨j, hj⟩)
          simpa [eJ] using h1
        · refine ⟨-u, fun j hj => ?_, by simpa [dotProduct_neg] using hgt⟩
          have h1 := hu (J.equivFin ⟨j, hj⟩)
          simpa [eJ, dotProduct_neg] using h1
      obtain ⟨t, ht_pos, ht⟩ := exists_pos_eps_strict
        (fun i : Fin m => if i ∈ J then 1 else sgnVal P.val.val i * (v' i ⬝ᵥ zStar - c' i))
        (fun i : Fin m => if i ∈ J then 0 else sgnVal P.val.val i * (v' i ⬝ᵥ w))
        (fun i => by
          by_cases hi : i ∈ J
          · simp [hi]
          · simp only [hi, ↓reduceIte]
            exact Or.inl (hzStar_pos i hi))
      have hcl_w : InClosure v' c' P.val.val (zStar + t • w) := by
        intro i
        by_cases hi : i ∈ J
        · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hzStar_zero i hi, hw_ker i hi]
          simp
        · have hti := ht i
          simp only [hi, ↓reduceIte] at hti
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          linarith
      have hmin_le := hminVal_le P (zStar + t • w) hcl_w
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hzStar_val] at hmin_le
      nlinarith
    obtain ⟨α, hvh_eq⟩ := hspan_J vh hker_J
    -- Show `0 < sgnVal P.val.val (eJ idx).val * α idx` for every `idx : Fin J.card`
    have hα_pos : ∀ idx : Fin J.card, 0 < sgnVal P.val.val (eJ idx).val * α idx := by
      intro idx0
      obtain ⟨u, hu⟩ := hsurj_J (fun idx =>
        if idx = idx0 then sgnVal P.val.val (eJ idx0).val else 0)
      have hvhu : vh ⬝ᵥ u = α idx0 * sgnVal P.val.val (eJ idx0).val := by
        calc vh ⬝ᵥ u = (∑ idx : Fin J.card, α idx • v' (eJ idx).val) ⬝ᵥ u :=
              congrArg (· ⬝ᵥ u) hvh_eq
          _ = ∑ idx : Fin J.card, α idx • v' (eJ idx).val ⬝ᵥ u := by
              simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
              exact Finset.sum_comm
          _ = ∑ idx : Fin J.card, if idx = idx0 then α idx0 * sgnVal P.val.val (eJ idx0).val else 0 := by
              refine Finset.sum_congr rfl fun idx _ => ?_
              rw [smul_dotProduct, smul_eq_mul, hu idx]
              split_ifs with hidx
              · subst hidx; rfl
              · ring
          _ = α idx0 * sgnVal P.val.val (eJ idx0).val := by simp
      obtain ⟨t, ht_pos, ht⟩ := exists_pos_eps_strict
        (fun i : Fin m => if i ∈ J then 1 else sgnVal P.val.val i * (v' i ⬝ᵥ zStar - c' i))
        (fun i : Fin m => if i ∈ J then 0 else sgnVal P.val.val i * (v' i ⬝ᵥ u))
        (fun i => by
          by_cases hi : i ∈ J
          · simp [hi]
          · simp only [hi, ↓reduceIte]
            exact Or.inl (hzStar_pos i hi))
      have hcl_u : InClosure v' c' P.val.val (zStar + t • u) := by
        intro i
        by_cases hi : i ∈ J
        · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hzStar_zero i hi]
          let idxI := J.equivFin ⟨i, hi⟩
          have heJ : eJ idxI = ⟨i, hi⟩ := J.equivFin.symm_apply_apply _
          have hui : v' i ⬝ᵥ u = if idxI = idx0 then sgnVal P.val.val (eJ idx0).val else 0 := by
            simpa [heJ] using hu idxI
          rw [hui]
          split_ifs with hidx
          · subst hidx
            have he0 : (eJ idxI).val = i := congr_arg Subtype.val heJ
            rw [he0]
            have : sgnVal P.val.val i * (c' i + t * sgnVal P.val.val i - c' i) =
                t * (sgnVal P.val.val i * sgnVal P.val.val i) := by ring
            rw [this, sgnVal_sq]; linarith
          · simp
        · have hti := ht i
          simp only [hi, ↓reduceIte] at hti
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          linarith
      have hmin_le := hminVal_le P (zStar + t • u) hcl_u
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hzStar_val, hvhu] at hmin_le
      have hnonneg : 0 ≤ sgnVal P.val.val (eJ idx0).val * α idx0 := by nlinarith
      rcases lt_or_eq_of_le hnonneg with hpos | heq0
      · exact hpos
      · exfalso
        have hvhu0 : vh ⬝ᵥ u = 0 := by linarith
        have hval_eq : vh ⬝ᵥ (zStar + t • u) = minVal P := by
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hzStar_val, hvhu0, mul_zero, add_zero]
        have hzs_sub : zeroSet (zStar + t • u) ⊆ J.erase (eJ idx0).val := by
          intro i hi
          have hi_eq : v' i ⬝ᵥ (zStar + t • u) = c' i := (Finset.mem_filter.mp hi).2
          have hiJ : i ∈ J := by
            by_contra hniJ
            have hti := ht i
            simp only [hniJ, ↓reduceIte] at hti
            have : v' i ⬝ᵥ zStar + t * (v' i ⬝ᵥ u) = c' i := by
              simpa [dotProduct_add, dotProduct_smul, smul_eq_mul] using hi_eq
            have hsub : v' i ⬝ᵥ zStar - c' i + t * (v' i ⬝ᵥ u) = 0 := by linarith
            have : sgnVal P.val.val i * (v' i ⬝ᵥ zStar - c' i) +
                t * (sgnVal P.val.val i * (v' i ⬝ᵥ u)) = 0 := by
              have hmul : sgnVal P.val.val i * (v' i ⬝ᵥ zStar - c' i + t * (v' i ⬝ᵥ u)) = 0 := by
                rw [hsub, mul_zero]
              linarith
            linarith
          have hne0 : i ≠ (eJ idx0).val := by
            intro h_eq
            subst h_eq
            have hu0 := hu idx0
            simp only [↓reduceIte] at hu0
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul,
              hzStar_zero (eJ idx0).val (eJ idx0).property, hu0] at hi_eq
            have hts : t * sgnVal P.val.val (eJ idx0).val = 0 := by linarith
            exact mul_ne_zero ht_pos.ne' (sgnVal_ne_zero _ _) hts
          exact Finset.mem_erase.mpr ⟨hne0, hiJ⟩
        have hcard_lt : (zeroSet (zStar + t • u)).card < kMin := by
          have h1 := Finset.card_le_card hzs_sub
          have h2 : (J.erase (eJ idx0).val).card < J.card :=
            Finset.card_erase_lt_of_mem (eJ idx0).property
          omega
        exact Nat.find_min hex_card hcard_lt
          ⟨zStar + t • u, hcl_u, hval_eq, rfl⟩
    -- Every `T ⊆ J` gives a realized chamber `chOf T` in `H+`
    have hreal_T : ∀ T ∈ J.powerset,
        ∃ x : Point (d + 1), Realizes v' c' (P.val.val ∆ T) x ∧ ch < vh ⬝ᵥ x := by
      intro T hT
      obtain ⟨u, hu⟩ := hsurj_J (fun idx => sgnVal (P.val.val ∆ T) (eJ idx).val)
      obtain ⟨t, ht_pos, ht⟩ := exists_pos_eps_strict
        (Fin.cons (vh ⬝ᵥ zStar - ch)
          (fun i : Fin m => sgnVal (P.val.val ∆ T) i * (v' i ⬝ᵥ zStar - c' i)))
        (Fin.cons (vh ⬝ᵥ u)
          (fun i : Fin m => sgnVal (P.val.val ∆ T) i * (v' i ⬝ᵥ u)))
        (Fin.cases (Or.inl (sub_pos.mpr hch_lt)) fun i => by
          simp only [Fin.cons_succ]
          by_cases hi : i ∈ J
          · refine Or.inr ⟨by simp [hzStar_zero i hi], ?_⟩
            let idxI := J.equivFin ⟨i, hi⟩
            have heJ : eJ idxI = ⟨i, hi⟩ := J.equivFin.symm_apply_apply _
            have hui : v' i ⬝ᵥ u = sgnVal (P.val.val ∆ T) i := by
              simpa [heJ] using hu idxI
            rw [hui, sgnVal_sq]; exact zero_lt_one
          · have hiT : i ∉ T := fun hm => hi (Finset.mem_powerset.mp hT hm)
            rw [sgnVal_symmDiff_notMem _ _ hiT]
            exact Or.inl (hzStar_pos i hi))
      refine ⟨zStar + t • u, (realizes_iff_sgnVal _ _ _ _).mpr fun i => ?_, ?_⟩
      · have hti := ht i.succ
        simp only [Fin.cons_succ] at hti
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        linarith
      · have ht0 := ht 0
        simp only [Fin.cons_zero] at ht0
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        linarith
    let chOf : (T : {T : Finset (Fin m) // T ∈ J.powerset}) → Chamber v' c' :=
      fun T => ⟨P.val.val ∆ T.val, ⟨(hreal_T T.val T.property).choose,
        (hreal_T T.val T.property).choose_spec.1⟩⟩
    have hchOf_plus : ∀ T : {T : Finset (Fin m) // T ∈ J.powerset},
        HasPlus v' c' vh ch (chOf T) :=
      fun T => ⟨(hreal_T T.val T.property).choose, (hreal_T T.val T.property).choose_spec.1,
        (hreal_T T.val T.property).choose_spec.2⟩
    -- For every nonempty `T ⊆ J`, `chOf T` either lies in `CZero` or in `CPlus` with strictly smaller `rankP`
    have hsub_row : ∀ T : {T : Finset (Fin m) // T ∈ J.powerset}, T.val.Nonempty →
        ∃ rT : CZero → Polynomial ℤ,
          ∀ Q : Chamber v' c', HasMinus v' c' vh ch Q →
            (X : Polynomial ℤ) ^ (sep (chOf T) Q) =
              ∑ R : CZero, rT R * (X : Polynomial ℤ) ^ (sep R.val Q) := by
      intro T hTne
      by_cases hminus : HasMinus v' c' vh ch (chOf T)
      · let R0 : CZero := ⟨chOf T, hchOf_plus T, hminus⟩
        refine ⟨fun R => if R = R0 then 1 else 0, fun Q _ => ?_⟩
        rw [Finset.sum_eq_single R0]
        · simp [R0]
        · intro R _ hne; simp [hne]
        · intro hnc; exact False.elim (hnc (Finset.mem_univ R0))
      · let PT : CPlus := ⟨chOf T, hchOf_plus T, hminus⟩
        -- Prove `minVal PT < minVal P` using `j0 ∈ T`
        obtain ⟨j0, hj0T⟩ := hTne
        have hj0J : j0 ∈ J := Finset.mem_powerset.mp T.property hj0T
        let idx0 := J.equivFin ⟨j0, hj0J⟩
        have he0 : (eJ idx0).val = j0 := congr_arg Subtype.val (J.equivFin.symm_apply_apply _)
        obtain ⟨w, hw⟩ := hsurj_J (fun idx =>
          if idx = idx0 then - sgnVal P.val.val j0 else 0)
        have hvhw : vh ⬝ᵥ w = - (sgnVal P.val.val j0 * α idx0) := by
          calc vh ⬝ᵥ w = (∑ idx : Fin J.card, α idx • v' (eJ idx).val) ⬝ᵥ w :=
                congrArg (· ⬝ᵥ w) hvh_eq
            _ = ∑ idx : Fin J.card, α idx • v' (eJ idx).val ⬝ᵥ w := by
                simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
                exact Finset.sum_comm
            _ = ∑ idx : Fin J.card, if idx = idx0 then - (sgnVal P.val.val j0 * α idx0) else 0 := by
                refine Finset.sum_congr rfl fun idx _ => ?_
                rw [smul_dotProduct, smul_eq_mul, hw idx]
                split_ifs with hidx
                · subst hidx; ring
                · ring
            _ = - (sgnVal P.val.val j0 * α idx0) := by simp
        have hvhw_neg : vh ⬝ᵥ w < 0 := by
          have hp0 := hα_pos idx0
          rw [he0] at hp0
          linarith
        obtain ⟨t, ht_pos, ht⟩ := exists_pos_eps_strict
          (fun i : Fin m => if i ∈ J then 1 else sgnVal P.val.val i * (v' i ⬝ᵥ zStar - c' i))
          (fun i : Fin m => if i ∈ J then 0 else sgnVal P.val.val i * (v' i ⬝ᵥ w))
          (fun i => by
            by_cases hi : i ∈ J
            · simp [hi]
            · simp only [hi, ↓reduceIte]
              exact Or.inl (hzStar_pos i hi))
        have hcl_PT : InClosure v' c' PT.val.val (zStar + t • w) := by
          intro i
          change 0 ≤ sgnVal (P.val.val ∆ T.val) i * (v' i ⬝ᵥ (zStar + t • w) - c' i)
          by_cases hi : i ∈ J
          · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hzStar_zero i hi]
            let idxI := J.equivFin ⟨i, hi⟩
            have heJ : eJ idxI = ⟨i, hi⟩ := J.equivFin.symm_apply_apply _
            have hwi : v' i ⬝ᵥ w = if idxI = idx0 then - sgnVal P.val.val j0 else 0 := by
              simpa [heJ] using hw idxI
            rw [hwi]
            split_ifs with hidx
            · have hij0 : i = j0 := by
                have := congr_arg (fun x => (eJ x).val) hidx
                simpa [heJ, he0] using this
              subst hij0
              rw [sgnVal_symmDiff_mem _ _ hj0T]
              have : (- sgnVal P.val.val i) * (c' i + t * (- sgnVal P.val.val i) - c' i) =
                  t * (sgnVal P.val.val i * sgnVal P.val.val i) := by ring
              rw [this, sgnVal_sq]; linarith
            · simp
          · have hiT : i ∉ T.val := fun hm => hi (Finset.mem_powerset.mp T.property hm)
            rw [sgnVal_symmDiff_notMem _ _ hiT]
            have hti := ht i
            simp only [hi, ↓reduceIte] at hti
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
            linarith
        have hmin_PT : minVal PT < minVal P := by
          have h1 := hminVal_le PT (zStar + t • w) hcl_PT
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hzStar_val] at h1
          nlinarith
        have hrk_lt : rankP PT < rk := by
          rw [← hrk]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun Q' hQ' => ?_, ?_⟩
          · rw [Finset.mem_filter] at hQ' ⊢
            exact ⟨hQ'.1, hQ'.2.trans hmin_PT⟩
          · intro heq
            have hmem : PT ∈ Finset.univ.filter (fun P' : CPlus => minVal P' < minVal P) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ PT, hmin_PT⟩
            rw [← heq, Finset.mem_filter] at hmem
            exact lt_irrefl _ hmem.2
        exact ih (rankP PT) hrk_lt PT rfl
    -- Combine rows over all nonempty `T ∈ J.powerset`
    let S_ne := J.powerset.attach.filter (fun T => T.val.Nonempty)
    let chosenRow : (T : {T // T ∈ J.powerset}) → (h : T.val.Nonempty) → CZero → Polynomial ℤ :=
      fun T h => (hsub_row T h).choose
    refine ⟨fun R => ∑ T ∈ S_ne.attach,
        - ((-X : Polynomial ℤ) ^ T.val.val.card) *
          chosenRow T.val (Finset.mem_filter.mp T.property).2 R,
      fun Q hQ => ?_⟩
    -- Show `∃ j0 ∈ J, j0 ∈ P.val.val ∆ Q.val`
    have hJ_sep : ∃ j0 ∈ J, j0 ∈ P.val.val ∆ Q.val := by
      by_contra hno
      push Not at hno
      obtain ⟨y, hy_real, hy_lt⟩ := hQ
      have hy_sgn := (realizes_iff_sgnVal v' c' Q.val y).mp hy_real
      obtain ⟨t, ht_pos, ht⟩ := exists_pos_eps_strict
        (fun i : Fin m => sgnVal P.val.val i * (v' i ⬝ᵥ zStar - c' i))
        (fun i : Fin m => sgnVal P.val.val i * (v' i ⬝ᵥ (y - zStar)))
        (fun i => by
          by_cases hi : i ∈ J
          · refine Or.inr ⟨by simp [hzStar_zero i hi], ?_⟩
            have hsame : sgnVal P.val.val i = sgnVal Q.val i := by
              have hni := hno i hi
              by_cases hp : i ∈ P.val.val <;> by_cases hq : i ∈ Q.val <;>
                simp [Finset.mem_symmDiff, hp, hq, sgnVal] at hni ⊢
            rw [hsame, dotProduct_sub, hzStar_zero i hi]
            exact hy_sgn i
          · exact Or.inl (hzStar_pos i hi))
      have hcl_y : InClosure v' c' P.val.val (zStar + t • (y - zStar)) := by
        intro i
        have hti := ht i
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        linarith
      have hmin_y := hminVal_le P (zStar + t • (y - zStar)) hcl_y
      rw [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul, hzStar_val] at hmin_y
      have : vh ⬝ᵥ y < minVal P := by linarith
      nlinarith
    have hie := cube_ie_zero J P.val.val Q.val hJ_sep
    -- Split `J.powerset` into `T = ∅` and `T.Nonempty`
    have hsum_attach :
        ∑ T ∈ J.powerset.attach, (-X : Polynomial ℤ) ^ T.val.card *
          X ^ ((P.val.val ∆ T.val) ∆ Q.val).card = 0 := by
      rw [Finset.sum_attach J.powerset (fun T => (-X : Polynomial ℤ) ^ T.card *
        X ^ ((P.val.val ∆ T) ∆ Q.val).card)]
      exact hie
    let T0 : {T // T ∈ J.powerset} := ⟨∅, Finset.empty_mem_powerset J⟩
    have hsplit : J.powerset.attach = insert T0 S_ne := by
      ext T
      simp only [Finset.mem_attach, Finset.mem_insert, S_ne, Finset.mem_filter, true_and]
      rcases T with ⟨Tval, hTmem⟩
      by_cases hne : Tval.Nonempty
      · exact ⟨fun _ => Or.inr hne, fun _ => trivial⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        exact ⟨fun _ => Or.inl rfl, fun _ => trivial⟩
    have hT0_notMem : T0 ∉ S_ne := by
      simp [T0, S_ne]
    rw [hsplit, Finset.sum_insert hT0_notMem] at hsum_attach
    have hT0_val : (-X : Polynomial ℤ) ^ T0.val.card *
        X ^ ((P.val.val ∆ T0.val) ∆ Q.val).card = X ^ (sep P.val Q) := by
      have hemp : P.val.val ∆ (∅ : Finset (Fin m)) = P.val.val := symmDiff_bot _
      simp [T0, hemp, sep_eq_symmDiff]
    rw [hT0_val] at hsum_attach
    -- Rewrite RHS sum by swapping `R` and `T`
    have hrhs :
        ∑ R : CZero, (∑ T ∈ S_ne.attach,
          -((-X : Polynomial ℤ) ^ T.val.val.card) *
            chosenRow T.val (Finset.mem_filter.mp T.property).2 R) *
          (X : Polynomial ℤ) ^ sep R.val Q =
        ∑ T ∈ S_ne.attach, -((-X : Polynomial ℤ) ^ T.val.val.card) *
          (X : Polynomial ℤ) ^ ((P.val.val ∆ T.val.val) ∆ Q.val).card := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      simp_rw [mul_assoc, ← Finset.mul_sum]
      have hspec := (hsub_row T.val (Finset.mem_filter.mp T.property).2).choose_spec Q hQ
      rw [← hspec, sep_eq_symmDiff]
    rw [hrhs]
    have hattach2 :
        ∑ T ∈ S_ne.attach, -((-X : Polynomial ℤ) ^ T.val.val.card) *
          (X : Polynomial ℤ) ^ ((P.val.val ∆ T.val.val) ∆ Q.val).card =
        - ∑ T ∈ S_ne, (-X : Polynomial ℤ) ^ T.val.card *
          (X : Polynomial ℤ) ^ ((P.val.val ∆ T.val) ∆ Q.val).card := by
      rw [Finset.sum_attach S_ne (fun T => -((-X : Polynomial ℤ) ^ T.val.card) *
        (X : Polynomial ℤ) ^ ((P.val.val ∆ T.val) ∆ Q.val).card)]
      simp [Finset.sum_neg_distrib]
    rw [hattach2]
    exact eq_neg_of_add_eq_zero_left hsum_attach
  refine ⟨Matrix.of fun P R => (hrow_all (rankP P) P rfl).choose R, fun P Q hQ => ?_⟩
  simpa only [Matrix.of_apply] using (hrow_all (rankP P) P rfl).choose_spec Q hQ

/-! ### Abstract CommRing block-congruence lifting of scaled left inverses -/

section BlockLift

def proj34 {α β γ : Type*} : (α ⊕ β) ⊕ (β ⊕ γ) → α ⊕ β ⊕ γ
  | .inl (.inl a) => .inl a
  | .inl (.inr b) => .inr (.inl b)
  | .inr (.inl b) => .inr (.inl b)
  | .inr (.inr c) => .inr (.inr c)

def isLeft4 {α β γ : Type*} : (α ⊕ β) ⊕ (β ⊕ γ) → Bool
  | .inl _ => true
  | .inr _ => false

def hCat {R α β γ : Type*} (A : Matrix α β R) (B : Matrix α γ R) : Matrix α (β ⊕ γ) R :=
  Matrix.of fun a q => match q with | .inl b => A a b | .inr c => B a c

def vCat {R α β γ : Type*} (A : Matrix β α R) (B : Matrix γ α R) : Matrix (β ⊕ γ) α R :=
  Matrix.of fun q a => match q with | .inl b => A b a | .inr c => B c a

lemma mul_hCat {R α α' β γ : Type*} [Fintype α'] [Semiring R]
    (M : Matrix α α' R) (A : Matrix α' β R) (B : Matrix α' γ R) :
    M * hCat A B = hCat (M * A) (M * B) := by
  ext a q; cases q <;> simp [hCat, Matrix.mul_apply]

lemma hCat_mul_fromBlocks {R α β γ β' γ' : Type*} [Fintype β] [Fintype γ] [Semiring R]
    (A : Matrix α β R) (B : Matrix α γ R)
    (C11 : Matrix β β' R) (C12 : Matrix β γ' R) (C21 : Matrix γ β' R) (C22 : Matrix γ γ' R) :
    hCat A B * Matrix.fromBlocks C11 C12 C21 C22 =
      hCat (A * C11 + B * C21) (A * C12 + B * C22) := by
  ext a q; cases q <;> simp [hCat, Matrix.mul_apply, Fintype.sum_sum_type]

lemma hCat_mul_vCat {R α β γ δ : Type*} [Fintype β] [Fintype γ] [Semiring R]
    (A : Matrix α β R) (B : Matrix α γ R) (C : Matrix β δ R) (D : Matrix γ δ R) :
    hCat A B * vCat C D = A * C + B * D := by
  ext a d; simp [hCat, vCat, Matrix.mul_apply, Fintype.sum_sum_type]

lemma fromBlocks_mul_vCat {R α β γ β' γ' : Type*} [Fintype β'] [Fintype γ'] [Semiring R]
    (C11 : Matrix β β' R) (C12 : Matrix β γ' R) (C21 : Matrix γ β' R) (C22 : Matrix γ γ' R)
    (A : Matrix β' α R) (B : Matrix γ' α R) :
    Matrix.fromBlocks C11 C12 C21 C22 * vCat A B =
      vCat (C11 * A + C12 * B) (C21 * A + C22 * B) := by
  ext q a; cases q <;> simp [vCat, Matrix.mul_apply, Fintype.sum_sum_type]

lemma vCat_mul {R α α' β γ : Type*} [Fintype α] [Semiring R]
    (A : Matrix β α R) (B : Matrix γ α R) (M : Matrix α α' R) :
    vCat A B * M = vCat (A * M) (B * M) := by
  ext q a'; cases q <;> simp [vCat, Matrix.mul_apply]

lemma vCat_mul_hCat {R α β γ β' γ' : Type*} [Fintype α] [Semiring R]
    (A : Matrix β α R) (B : Matrix γ α R) (C : Matrix α β' R) (D : Matrix α γ' R) :
    vCat A B * hCat C D = Matrix.fromBlocks (A * C) (A * D) (B * C) (B * D) := by
  ext q1 q2; cases q1 <;> cases q2 <;> simp [vCat, hCat, Matrix.mul_apply]

lemma transpose_hCat {R α β γ : Type*} (A : Matrix α β R) (B : Matrix α γ R) :
    (hCat A B)ᵀ = vCat Aᵀ Bᵀ := by
  ext q a; cases q <;> rfl

lemma transpose_vCat {R α β γ : Type*} (A : Matrix β α R) (B : Matrix γ α R) :
    (vCat A B)ᵀ = hCat Aᵀ Bᵀ := by
  ext a q; cases q <;> rfl

lemma hCat_add {R α β γ : Type*} [Add R] (A C : Matrix α β R) (B D : Matrix α γ R) :
    hCat A B + hCat C D = hCat (A + C) (B + D) := by
  ext a q; cases q <;> rfl

lemma vCat_add {R α β γ : Type*} [Add R] (A C : Matrix β α R) (B D : Matrix γ α R) :
    vCat A B + vCat C D = vCat (A + C) (B + D) := by
  ext q a; cases q <;> rfl

lemma hCat_zero {R α β γ : Type*} [Zero R] : hCat (0 : Matrix α β R) (0 : Matrix α γ R) = 0 := by
  ext a q; cases q <;> rfl

lemma vCat_zero {R α β γ : Type*} [Zero R] : vCat (0 : Matrix β α R) (0 : Matrix γ α R) = 0 := by
  ext q a; cases q <;> rfl

lemma lift_left_inv_block {R : Type*} [CommRing R]
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (x k : R)
    (V3 : Matrix (α ⊕ β ⊕ γ) (α ⊕ β ⊕ γ) R)
    (V4 : Matrix ((α ⊕ β) ⊕ (β ⊕ γ)) ((α ⊕ β) ⊕ (β ⊕ γ)) R)
    (hSymm : ∀ p q, V3 p q = V3 q p)
    (hV4 : ∀ i j, V4 i j = V3 (proj34 i) (proj34 j) * (if isLeft4 i = isLeft4 j then 1 else x))
    (Mp : Matrix α β R)
    (Mm : Matrix γ β R)
    (hMp : ∀ (a : α) (q : β ⊕ γ),
      V3 (.inl a) (.inr q) = ∑ b : β, Mp a b * V3 (.inr (.inl b)) (.inr q))
    (hMm : ∀ (c : γ) (q : α ⊕ β),
      V3 (.inr (.inr c)) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) q) =
        ∑ b : β, Mm c b * V3 (.inr (.inl b)) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) q))
    (U3 : Matrix (α ⊕ β ⊕ γ) (α ⊕ β ⊕ γ) R)
    (hU3 : U3 * V3 = ((1 - x ^ 2) * k) • 1)
    (W0 : Matrix β β R)
    (hW0 : W0 * (Matrix.of fun b b' => V3 (.inr (.inl b)) (.inr (.inl b'))) = k • 1) :
    ∃ W4 : Matrix ((α ⊕ β) ⊕ (β ⊕ γ)) ((α ⊕ β) ⊕ (β ⊕ γ)) R,
      W4 * V4 = ((1 - x ^ 2) * k) • 1 := by
  let Vpp : Matrix α α R := Matrix.of fun a a' => V3 (.inl a) (.inl a')
  let Vp0 : Matrix α β R := Matrix.of fun a b => V3 (.inl a) (.inr (.inl b))
  let Vpm : Matrix α γ R := Matrix.of fun a c => V3 (.inl a) (.inr (.inr c))
  let V0p : Matrix β α R := Matrix.of fun b a => V3 (.inr (.inl b)) (.inl a)
  let V00 : Matrix β β R := Matrix.of fun b b' => V3 (.inr (.inl b)) (.inr (.inl b'))
  let V0m : Matrix β γ R := Matrix.of fun b c => V3 (.inr (.inl b)) (.inr (.inr c))
  let Vmp : Matrix γ α R := Matrix.of fun c a => V3 (.inr (.inr c)) (.inl a)
  let Vm0 : Matrix γ β R := Matrix.of fun c b => V3 (.inr (.inr c)) (.inr (.inl b))
  let Vmm : Matrix γ γ R := Matrix.of fun c c' => V3 (.inr (.inr c)) (.inr (.inr c'))
  have hW0_eq : W0 * V00 = k • 1 := hW0
  have hMp0 : Vp0 = Mp * V00 := by
    ext a b; simpa [Vp0, V00, Matrix.mul_apply] using hMp a (.inl b)
  have hMpm : Vpm = Mp * V0m := by
    ext a c; simpa [Vpm, V0m, Matrix.mul_apply] using hMp a (.inr c)
  have hMmp : Vmp = Mm * V0p := by
    ext c a; simpa [Vmp, V0p, Matrix.mul_apply] using hMm c (.inl a)
  have hMm0 : Vm0 = Mm * V00 := by
    ext c b; simpa [Vm0, V00, Matrix.mul_apply] using hMm c (.inr b)
  have h0p_eq : V0p = V00 * Mpᵀ := by
    have h1 : V0p = Vp0ᵀ := by ext b a; exact hSymm (.inr (.inl b)) (.inl a)
    have h2 : V00ᵀ = V00 := by ext b b'; exact hSymm (.inr (.inl b')) (.inr (.inl b))
    rw [h1, hMp0, Matrix.transpose_mul, h2]
  have h0m_eq : V0m = V00 * Mmᵀ := by
    have h1 : V0m = Vm0ᵀ := by ext b c; exact hSymm (.inr (.inl b)) (.inr (.inr c))
    have h2 : V00ᵀ = V00 := by ext b b'; exact hSymm (.inr (.inl b')) (.inr (.inl b))
    rw [h1, hMm0, Matrix.transpose_mul, h2]
  have hV3_eq : V3 = Matrix.fromBlocks Vpp (hCat Vp0 Vpm) (vCat V0p Vmp)
      (Matrix.fromBlocks V00 V0m Vm0 Vmm) := by
    ext p q
    rcases p with a | b | c <;> rcases q with a' | b' | c' <;> rfl
  let B_m : Matrix (β ⊕ γ) (β ⊕ γ) R := Matrix.fromBlocks 1 0 (-Mm) 1
  let B_minv : Matrix (β ⊕ γ) (β ⊕ γ) R := Matrix.fromBlocks 1 0 Mm 1
  have hBm_inv : B_minv * B_m = 1 := by
    simp [B_m, B_minv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hBm_mul : B_m * B_minv = 1 := by
    simp [B_m, B_minv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  let L3 : Matrix (α ⊕ β ⊕ γ) (α ⊕ β ⊕ γ) R :=
    Matrix.fromBlocks 1 (hCat (-Mp) 0) 0 B_m
  let L3inv : Matrix (α ⊕ β ⊕ γ) (α ⊕ β ⊕ γ) R :=
    Matrix.fromBlocks 1 (hCat Mp 0) 0 B_minv
  have hL3_inv : L3inv * L3 = 1 := by
    simp [L3, L3inv, B_m, B_minv, Matrix.fromBlocks_multiply, hCat_mul_fromBlocks,
      hCat_add, hCat_zero, Matrix.fromBlocks_one]
  have hL3_mul : L3 * L3inv = 1 := by
    simp [L3, L3inv, B_m, B_minv, Matrix.fromBlocks_multiply, hCat_mul_fromBlocks,
      hCat_add, hCat_zero, Matrix.fromBlocks_one]
  have hL3T_inv : L3invᵀ * L3ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hL3_mul, Matrix.transpose_one]
  let S_plus : Matrix α α R := Vpp - Mp * V0p
  let S_minus : Matrix γ γ R := Vmm - Mm * V0m
  have hSp_alt : Vpp + -(Mp * V0p) = S_plus := by
    simp [S_plus, sub_eq_add_neg]
  have hSm_alt : -(Mm * V0m) + Vmm = S_minus := by
    simp [S_minus, sub_eq_add_neg, add_comm]
  have hD3 : L3 * V3 * L3ᵀ =
      Matrix.fromBlocks S_plus 0 0 (Matrix.fromBlocks V00 0 0 S_minus) := by
    have hL3V3 : L3 * V3 = Matrix.fromBlocks S_plus 0
        (vCat V0p 0) (Matrix.fromBlocks V00 V0m 0 S_minus) := by
      rw [hV3_eq]
      simp only [L3, B_m, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul,
        add_zero, zero_add, hCat_mul_vCat, hCat_mul_fromBlocks, fromBlocks_mul_vCat]
      simp only [Matrix.neg_mul, hSp_alt, hSm_alt,
        hMp0, hMpm, hMmp, hMm0, hCat_add, add_neg_cancel, neg_add_cancel, hCat_zero]
    have hL3T : L3ᵀ = Matrix.fromBlocks 1 0 (vCat (-Mpᵀ) 0)
        (Matrix.fromBlocks 1 (-Mmᵀ) 0 1) := by
      simp [L3, B_m, Matrix.fromBlocks_transpose, transpose_hCat]
    rw [hL3V3, hL3T]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.mul_neg, neg_zero, add_zero, zero_add, fromBlocks_mul_vCat, vCat_add,
      h0p_eq, h0m_eq, add_neg_cancel, neg_add_cancel, vCat_zero]
  let U_tilde := L3invᵀ * U3 * L3inv
  have hU_tilde : U_tilde * Matrix.fromBlocks S_plus 0 0 (Matrix.fromBlocks V00 0 0 S_minus) =
      ((1 - x ^ 2) * k) • 1 := by
    rw [← hD3]
    calc U_tilde * (L3 * V3 * L3ᵀ)
        = L3invᵀ * U3 * (L3inv * L3) * V3 * L3ᵀ := by
            dsimp only [U_tilde]; simp only [Matrix.mul_assoc]
      _ = L3invᵀ * (U3 * V3) * L3ᵀ := by
            rw [hL3_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((1 - x ^ 2) * k) • (L3invᵀ * L3ᵀ) := by
            rw [hU3, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
      _ = ((1 - x ^ 2) * k) • 1 := by rw [hL3T_inv]
  let U_plus : Matrix α α R := Matrix.of fun a a' => U_tilde (.inl a) (.inl a')
  let U_minus : Matrix γ γ R := Matrix.of fun c c' => U_tilde (.inr (.inr c)) (.inr (.inr c'))
  have hU_plus : U_plus * S_plus = ((1 - x ^ 2) * k) • 1 := by
    ext a a'
    have h1 := congr_fun (congr_fun hU_tilde (.inl a)) (.inl a')
    simpa [U_plus, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply, Matrix.one_apply] using h1
  have hU_minus : U_minus * S_minus = ((1 - x ^ 2) * k) • 1 := by
    ext c c'
    have h1 := congr_fun (congr_fun hU_tilde (.inr (.inr c))) (.inr (.inr c'))
    simpa [U_minus, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply, Matrix.one_apply] using h1
  have hV4_eq : V4 = Matrix.fromBlocks
      (Matrix.fromBlocks Vpp Vp0 V0p V00)
      (x • Matrix.fromBlocks Vp0 Vpm V00 V0m)
      (x • Matrix.fromBlocks V0p V00 Vmp Vm0)
      (Matrix.fromBlocks V00 V0m Vm0 Vmm) := by
    ext i j
    rcases i with (a | b) | (b | c) <;> rcases j with (a' | b') | (b' | c') <;>
      simp [hV4, proj34, isLeft4, Vpp, Vp0, Vpm, V0p, V00, V0m, Vmp, Vm0, Vmm, mul_comm]
  let B_p : Matrix (α ⊕ β) (α ⊕ β) R := Matrix.fromBlocks 1 (-Mp) 0 1
  let B_pinv : Matrix (α ⊕ β) (α ⊕ β) R := Matrix.fromBlocks 1 Mp 0 1
  have hBp_inv : B_pinv * B_p = 1 := by
    simp [B_p, B_pinv, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  let L4 : Matrix ((α ⊕ β) ⊕ (β ⊕ γ)) ((α ⊕ β) ⊕ (β ⊕ γ)) R :=
    Matrix.fromBlocks B_p 0 0 B_m
  let L4inv : Matrix ((α ⊕ β) ⊕ (β ⊕ γ)) ((α ⊕ β) ⊕ (β ⊕ γ)) R :=
    Matrix.fromBlocks B_pinv 0 0 B_minv
  have hL4_inv : L4inv * L4 = 1 := by
    simp [L4, L4inv, Matrix.fromBlocks_multiply, hBp_inv, hBm_inv, Matrix.fromBlocks_one]
  have hL4T_mul : L4ᵀ * L4invᵀ = 1 := by
    rw [← Matrix.transpose_mul, hL4_inv, Matrix.transpose_one]
  let D4 : Matrix ((α ⊕ β) ⊕ (β ⊕ γ)) ((α ⊕ β) ⊕ (β ⊕ γ)) R :=
    Matrix.fromBlocks
      (Matrix.fromBlocks S_plus 0 0 V00)
      (Matrix.fromBlocks 0 0 (x • V00) 0)
      (Matrix.fromBlocks 0 (x • V00) 0 0)
      (Matrix.fromBlocks V00 0 0 S_minus)
  have hD4 : L4 * V4 * L4ᵀ = D4 := by
    have hL4V4 : L4 * V4 = Matrix.fromBlocks
        (Matrix.fromBlocks S_plus 0 V0p V00)
        (x • Matrix.fromBlocks 0 0 V00 V0m)
        (x • Matrix.fromBlocks V0p V00 0 0)
        (Matrix.fromBlocks V00 V0m 0 S_minus) := by
      rw [hV4_eq]
      simp only [L4, B_p, B_m, Matrix.fromBlocks_multiply, Matrix.mul_smul, Matrix.one_mul,
        Matrix.zero_mul, Matrix.neg_mul, smul_zero, add_zero, zero_add, hSp_alt, hSm_alt,
        hMp0, hMpm, hMmp, hMm0, add_neg_cancel, neg_add_cancel]
    have hL4T : L4ᵀ = Matrix.fromBlocks
        (Matrix.fromBlocks 1 0 (-Mpᵀ) 1) 0 0 (Matrix.fromBlocks 1 (-Mmᵀ) 0 1) := by
      simp [L4, B_p, B_m, Matrix.fromBlocks_transpose]
    rw [hL4V4, hL4T]
    simp only [Matrix.fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_zero,
      Matrix.zero_mul, Matrix.mul_neg, neg_zero, add_zero, zero_add, h0p_eq, h0m_eq,
      add_neg_cancel, neg_add_cancel, Matrix.fromBlocks_smul, smul_zero, D4]
  let W_D4 : Matrix ((α ⊕ β) ⊕ (β ⊕ γ)) ((α ⊕ β) ⊕ (β ⊕ γ)) R :=
    Matrix.fromBlocks
      (Matrix.fromBlocks U_plus 0 0 W0)
      (Matrix.fromBlocks 0 0 ((-x) • W0) 0)
      (Matrix.fromBlocks 0 ((-x) • W0) 0 0)
      (Matrix.fromBlocks W0 0 0 U_minus)
  have hWD4 : W_D4 * D4 = ((1 - x ^ 2) * k) • 1 := by
    have hmid1 : k • (1 : Matrix β β R) + -(x • (x • (k • 1))) = ((1 - x ^ 2) * k) • 1 := by
      ext b1 b2; simp [Matrix.smul_apply]; ring
    have hmid2 : -(x • (x • (k • (1 : Matrix β β R)))) + k • 1 = ((1 - x ^ 2) * k) • 1 := by
      ext b1 b2; simp [Matrix.smul_apply]; ring
    simp only [W_D4, D4, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
      Matrix.mul_zero, Matrix.zero_mul, smul_zero, add_zero, zero_add,
      Matrix.mul_smul, Matrix.smul_mul, neg_smul, smul_neg, Matrix.neg_mul,
      hU_plus, hU_minus, hW0_eq, add_neg_cancel, neg_add_cancel]
    rw [hmid1, hmid2]
    ext i j
    rcases i with (a | b) | (b | c) <;> rcases j with (a' | b') | (b' | c') <;>
      simp [Matrix.one_apply]
  refine ⟨L4ᵀ * W_D4 * L4, ?_⟩
  calc (L4ᵀ * W_D4 * L4) * V4
      = (L4ᵀ * W_D4 * L4 * V4) * (L4ᵀ * L4invᵀ) := by rw [hL4T_mul, Matrix.mul_one]
    _ = L4ᵀ * (W_D4 * (L4 * V4 * L4ᵀ)) * L4invᵀ := by simp only [Matrix.mul_assoc]
    _ = ((1 - x ^ 2) * k) • (L4ᵀ * L4invᵀ) := by
          rw [hD4, hWD4, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    _ = ((1 - x ^ 2) * k) • 1 := by rw [hL4T_mul]

end BlockLift

/-- Truncate a `Fin (m + 1)` set to `Fin m`, and lift back with or without `Fin.last m`. -/
def truncSet {m : ℕ} (S : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => i.castSucc ∈ S

def liftPlusSet {m : ℕ} (S' : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  insert (Fin.last m) (S'.map Fin.castSuccEmb)

def liftMinusSet {m : ℕ} (S' : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  S'.map Fin.castSuccEmb

lemma mem_liftPlusSet_last {m : ℕ} (S' : Finset (Fin m)) :
    Fin.last m ∈ liftPlusSet S' :=
  Finset.mem_insert_self _ _

lemma notMem_liftMinusSet_last {m : ℕ} (S' : Finset (Fin m)) :
    Fin.last m ∉ liftMinusSet S' := by
  simp only [liftMinusSet, Finset.mem_map, Fin.castSuccEmb_apply]
  rintro ⟨i, _, hi⟩
  exact Fin.castSucc_ne_last i hi

lemma mem_liftPlusSet_castSucc {m : ℕ} (S' : Finset (Fin m)) (i : Fin m) :
    i.castSucc ∈ liftPlusSet S' ↔ i ∈ S' := by
  simp [liftPlusSet, Fin.castSucc_ne_last]

lemma mem_liftMinusSet_castSucc {m : ℕ} (S' : Finset (Fin m)) (i : Fin m) :
    i.castSucc ∈ liftMinusSet S' ↔ i ∈ S' := by
  simp [liftMinusSet]

lemma truncSet_liftPlusSet {m : ℕ} (S' : Finset (Fin m)) :
    truncSet (liftPlusSet S') = S' := by
  ext i; simp [truncSet, mem_liftPlusSet_castSucc]

lemma truncSet_liftMinusSet {m : ℕ} (S' : Finset (Fin m)) :
    truncSet (liftMinusSet S') = S' := by
  ext i; simp [truncSet, mem_liftMinusSet_castSucc]

lemma liftPlusSet_truncSet {m : ℕ} {S : Finset (Fin (m + 1))} (h : Fin.last m ∈ S) :
    liftPlusSet (truncSet S) = S := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [mem_liftPlusSet_last, h]
  · intro j; simp [mem_liftPlusSet_castSucc, truncSet]

lemma liftMinusSet_truncSet {m : ℕ} {S : Finset (Fin (m + 1))} (h : Fin.last m ∉ S) :
    liftMinusSet (truncSet S) = S := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [notMem_liftMinusSet_last, h]
  · intro j; simp [mem_liftMinusSet_castSucc, truncSet]

lemma symmDiff_lift_same_plus {m : ℕ} (A B : Finset (Fin m)) :
    (liftPlusSet A ∆ liftPlusSet B).card = (A ∆ B).card := by
  have heq : liftPlusSet A ∆ liftPlusSet B = (A ∆ B).map Fin.castSuccEmb := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Finset.mem_symmDiff, mem_liftPlusSet_last]
    · intro j
      simp [Finset.mem_symmDiff, mem_liftPlusSet_castSucc]
  rw [heq, Finset.card_map]

lemma symmDiff_lift_same_minus {m : ℕ} (A B : Finset (Fin m)) :
    (liftMinusSet A ∆ liftMinusSet B).card = (A ∆ B).card := by
  have heq : liftMinusSet A ∆ liftMinusSet B = (A ∆ B).map Fin.castSuccEmb := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Finset.mem_symmDiff, notMem_liftMinusSet_last]
    · intro j
      simp [Finset.mem_symmDiff, mem_liftMinusSet_castSucc]
  rw [heq, Finset.card_map]

lemma symmDiff_lift_pm {m : ℕ} (A B : Finset (Fin m)) :
    (liftPlusSet A ∆ liftMinusSet B).card = (A ∆ B).card + 1 := by
  have heq : liftPlusSet A ∆ liftMinusSet B = insert (Fin.last m) ((A ∆ B).map Fin.castSuccEmb) := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [Finset.mem_symmDiff, mem_liftPlusSet_last, notMem_liftMinusSet_last]
    · intro j
      simp [Finset.mem_symmDiff, mem_liftPlusSet_castSucc, mem_liftMinusSet_castSucc,
        Fin.castSucc_ne_last]
  have hnot : Fin.last m ∉ (A ∆ B).map Fin.castSuccEmb := notMem_liftMinusSet_last (A ∆ B)
  rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_map]

lemma symmDiff_lift_mp {m : ℕ} (A B : Finset (Fin m)) :
    (liftMinusSet A ∆ liftPlusSet B).card = (A ∆ B).card + 1 := by
  rw [symmDiff_comm, symmDiff_lift_pm, symmDiff_comm]

lemma realizes_appendLast_plus {d m : ℕ} (v' : Fin m → Point d) (c' : Fin m → ℝ)
    (vh : Point d) (ch : ℝ) (S' : Finset (Fin m)) (x : Point d) :
    Realizes (appendLast v' vh) (appendLast c' ch) (liftPlusSet S') x ↔
      Realizes v' c' S' x ∧ ch < vh ⬝ᵥ x := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have hi := h i.castSucc
      simpa [appendLast_castSucc, mem_liftPlusSet_castSucc] using hi
    · have hl := h (Fin.last m)
      simpa [appendLast_last, mem_liftPlusSet_last] using hl
  · rintro ⟨h1, h2⟩ i
    refine Fin.lastCases ?_ ?_ i
    · simpa [appendLast_last, mem_liftPlusSet_last] using h2
    · intro j
      simpa [appendLast_castSucc, mem_liftPlusSet_castSucc] using h1 j

lemma realizes_appendLast_minus {d m : ℕ} (v' : Fin m → Point d) (c' : Fin m → ℝ)
    (vh : Point d) (ch : ℝ) (S' : Finset (Fin m)) (x : Point d) :
    Realizes (appendLast v' vh) (appendLast c' ch) (liftMinusSet S') x ↔
      Realizes v' c' S' x ∧ vh ⬝ᵥ x < ch := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have hi := h i.castSucc
      simpa [appendLast_castSucc, mem_liftMinusSet_castSucc] using hi
    · have hl := h (Fin.last m)
      simpa [appendLast_last, notMem_liftMinusSet_last] using hl
  · rintro ⟨h1, h2⟩ i
    refine Fin.lastCases ?_ ?_ i
    · simpa [appendLast_last, notMem_liftMinusSet_last] using h2
    · intro j
      simpa [appendLast_castSucc, mem_liftMinusSet_castSucc] using h1 j

/-- Bijection between `CZero` (chambers meeting both open halfspaces) and chambers of `(vH, cH)`. -/
def equivZeroH {d m : ℕ} (v' : Fin m → Point (d + 1)) (c' : Fin m → ℝ)
    (vh : Point (d + 1)) (ch : ℝ) (p : Fin (d + 1)) (hp : vh p ≠ 0) :
    {R : Chamber v' c' // HasPlus v' c' vh ch R ∧ HasMinus v' c' vh ch R} ≃
      Chamber (fun i => restrictVec vh p (v' i))
              (fun i => restrictConst vh ch p (v' i) (c' i)) where
  toFun R :=
    ⟨R.val.val, by
      obtain ⟨xp, hxp_r, hxp_gt⟩ := R.property.1
      obtain ⟨xm, hxm_r, hxm_lt⟩ := R.property.2
      let t : ℝ := (ch - vh ⬝ᵥ xm) / (vh ⬝ᵥ xp - vh ⬝ᵥ xm)
      have hden_pos : 0 < vh ⬝ᵥ xp - vh ⬝ᵥ xm := by linarith
      have ht_pos : 0 < t := div_pos (by linarith) hden_pos
      have ht_lt1 : t < 1 := (div_lt_one hden_pos).mpr (by linarith)
      let x0 : Point (d + 1) := (1 - t) • xm + t • xp
      have hv0 : vh ⬝ᵥ x0 = ch := by
        simp only [x0, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have : t * (vh ⬝ᵥ xp - vh ⬝ᵥ xm) = ch - vh ⬝ᵥ xm := div_mul_cancel₀ _ hden_pos.ne'
        linarith
      have hx0_real : Realizes v' c' R.val.val x0 := by
        rw [realizes_iff_sgnVal]
        intro i
        have hp_i := (realizes_iff_sgnVal v' c' R.val.val xp).mp hxp_r i
        have hm_i := (realizes_iff_sgnVal v' c' R.val.val xm).mp hxm_r i
        simp only [x0, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have : sgnVal R.val.val i * (v' i ⬝ᵥ xm * (1 - t) + v' i ⬝ᵥ xp * t - c' i) =
            (1 - t) * (sgnVal R.val.val i * (v' i ⬝ᵥ xm - c' i)) +
            t * (sgnVal R.val.val i * (v' i ⬝ᵥ xp - c' i)) := by ring
        -- Note `dotProduct_smul` vs `smul_dotProduct`:
        have hlin : v' i ⬝ᵥ ((1 - t) • xm + t • xp) - c' i =
            (1 - t) * (v' i ⬝ᵥ xm - c' i) + t * (v' i ⬝ᵥ xp - c' i) := by
          simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
        have hmul : sgnVal R.val.val i * (v' i ⬝ᵥ x0 - c' i) =
            (1 - t) * (sgnVal R.val.val i * (v' i ⬝ᵥ xm - c' i)) +
            t * (sgnVal R.val.val i * (v' i ⬝ᵥ xp - c' i)) := by
          dsimp only [x0]; rw [hlin]; ring
        -- Return via `hlin` directly
        nlinarith [ht_pos, ht_lt1, hp_i, hm_i, hmul]
      refine ⟨projPoint p x0, (realizes_iff_sgnVal _ _ _ _).mpr fun i => ?_⟩
      have hsub := dot_lift_sub ch hp (v' i) (c' i) (projPoint p x0)
      rw [lift_proj hp hv0] at hsub
      have hi0 := (realizes_iff_sgnVal v' c' R.val.val x0).mp hx0_real i
      rw [← hsub]; exact hi0⟩
  invFun S :=
    ⟨⟨S.val, by
        obtain ⟨y0, hy0⟩ := S.property
        refine ⟨liftPoint vh ch p y0, (realizes_iff_sgnVal _ _ _ _).mpr fun i => ?_⟩
        have hsub := dot_lift_sub ch hp (v' i) (c' i) y0
        have hi0 := (realizes_iff_sgnVal _ _ S.val y0).mp hy0 i
        rw [hsub]; exact hi0⟩,
     by
       obtain ⟨y0, hy0⟩ := S.property
       let x0 := liftPoint vh ch p y0
       have hv0 : vh ⬝ᵥ x0 = ch := v0_dot_lift ch hp y0
       have hx0_r : Realizes v' c' S.val x0 := by
         rw [realizes_iff_sgnVal]
         intro i
         rw [dot_lift_sub ch hp (v' i) (c' i) y0]
         exact (realizes_iff_sgnVal _ _ S.val y0).mp hy0 i
       have hvh_pos : 0 < vh ⬝ᵥ vh := by
         have h1 : 0 < vh p * vh p := mul_self_pos.mpr hp
         have h2 : vh p * vh p ≤ ∑ r, vh r * vh r :=
           Finset.single_le_sum (fun r _ => mul_self_nonneg (vh r)) (Finset.mem_univ p)
         exact lt_of_lt_of_le h1 h2
       have hx0_s := (realizes_iff_sgnVal v' c' S.val x0).mp hx0_r
       refine ⟨?_, ?_⟩
       · obtain ⟨t, ht_pos, ht⟩ := exists_pos_eps_strict
           (fun i : Fin m => sgnVal S.val i * (v' i ⬝ᵥ x0 - c' i))
           (fun i : Fin m => sgnVal S.val i * (v' i ⬝ᵥ vh))
           (fun i => Or.inl (hx0_s i))
         refine ⟨x0 + t • vh, (realizes_iff_sgnVal _ _ _ _).mpr fun i => ?_, ?_⟩
         · have hti := ht i
           rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith
         · rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hv0]; nlinarith
       · obtain ⟨t, ht_pos, ht⟩ := exists_pos_eps_strict
           (fun i : Fin m => sgnVal S.val i * (v' i ⬝ᵥ x0 - c' i))
           (fun i : Fin m => sgnVal S.val i * (v' i ⬝ᵥ (-vh)))
           (fun i => Or.inl (hx0_s i))
         refine ⟨x0 + t • (-vh), (realizes_iff_sgnVal _ _ _ _).mpr fun i => ?_, ?_⟩
         · have hti := ht i
           rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith
         · rw [dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul, hv0]; nlinarith⟩
  left_inv R := Subtype.ext (Subtype.ext rfl)
  right_inv S := Subtype.ext rfl

/-- Three-way partition of `Chamber v' c'` wrt `(vh, ch)` (`vh ≠ 0`). -/
def equivSplit3 {d m : ℕ} (v' : Fin m → Point d) (c' : Fin m → ℝ)
    (vh : Point d) (ch : ℝ) (hvh : vh ≠ 0) :
    {P : Chamber v' c' // HasPlus v' c' vh ch P ∧ ¬ HasMinus v' c' vh ch P} ⊕
    {R : Chamber v' c' // HasPlus v' c' vh ch R ∧ HasMinus v' c' vh ch R} ⊕
    {Q : Chamber v' c' // ¬ HasPlus v' c' vh ch Q ∧ HasMinus v' c' vh ch Q} ≃
      Chamber v' c' where
  toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  invFun P :=
    if hp : HasPlus v' c' vh ch P then
      if hm : HasMinus v' c' vh ch P then .inr (.inl ⟨P, hp, hm⟩)
      else .inl ⟨P, hp, hm⟩
    else
      .inr (.inr ⟨P, hp, (hasPlus_or_hasMinus v' c' ch hvh P).resolve_left hp⟩)
  left_inv x := by
    rcases x with ⟨P, hp, hm⟩ | ⟨P, hp, hm⟩ | ⟨P, hp, hm⟩
    · simp [hp, hm]
    · simp [hp, hm]
    · simp [hp]
  right_inv P := by
    by_cases hp : HasPlus v' c' vh ch P <;> by_cases hm : HasMinus v' c' vh ch P <;> simp [hp, hm]

/-- Four-way partition of `Chamber (appendLast v' vh) (appendLast c' ch)`. -/
def equivSplit4ToFun {d m : ℕ} (v' : Fin m → Point d) (c' : Fin m → ℝ)
    (vh : Point d) (ch : ℝ) :
    ({P : Chamber v' c' // HasPlus v' c' vh ch P ∧ ¬ HasMinus v' c' vh ch P} ⊕
     {R : Chamber v' c' // HasPlus v' c' vh ch R ∧ HasMinus v' c' vh ch R}) ⊕
    ({R : Chamber v' c' // HasPlus v' c' vh ch R ∧ HasMinus v' c' vh ch R} ⊕
     {Q : Chamber v' c' // ¬ HasPlus v' c' vh ch Q ∧ HasMinus v' c' vh ch Q}) →
      Chamber (appendLast v' vh) (appendLast c' ch)
  | .inl (.inl P) =>
      ⟨liftPlusSet P.val.val, by
        obtain ⟨x, hx1, hx2⟩ := P.property.1
        exact ⟨x, (realizes_appendLast_plus v' c' vh ch P.val.val x).mpr ⟨hx1, hx2⟩⟩⟩
  | .inl (.inr R) =>
      ⟨liftPlusSet R.val.val, by
        obtain ⟨x, hx1, hx2⟩ := R.property.1
        exact ⟨x, (realizes_appendLast_plus v' c' vh ch R.val.val x).mpr ⟨hx1, hx2⟩⟩⟩
  | .inr (.inl R) =>
      ⟨liftMinusSet R.val.val, by
        obtain ⟨x, hx1, hx2⟩ := R.property.2
        exact ⟨x, (realizes_appendLast_minus v' c' vh ch R.val.val x).mpr ⟨hx1, hx2⟩⟩⟩
  | .inr (.inr Q) =>
      ⟨liftMinusSet Q.val.val, by
        obtain ⟨x, hx1, hx2⟩ := Q.property.2
        exact ⟨x, (realizes_appendLast_minus v' c' vh ch Q.val.val x).mpr ⟨hx1, hx2⟩⟩⟩

def equivSplit4InvFun {d m : ℕ} (v' : Fin m → Point d) (c' : Fin m → ℝ)
    (vh : Point d) (ch : ℝ) (S : Chamber (appendLast v' vh) (appendLast c' ch)) :
    ({P : Chamber v' c' // HasPlus v' c' vh ch P ∧ ¬ HasMinus v' c' vh ch P} ⊕
     {R : Chamber v' c' // HasPlus v' c' vh ch R ∧ HasMinus v' c' vh ch R}) ⊕
    ({R : Chamber v' c' // HasPlus v' c' vh ch R ∧ HasMinus v' c' vh ch R} ⊕
     {Q : Chamber v' c' // ¬ HasPlus v' c' vh ch Q ∧ HasMinus v' c' vh ch Q}) :=
  if hlast : Fin.last m ∈ S.val then
    let P' : Chamber v' c' := ⟨truncSet S.val, by
      obtain ⟨x, hx⟩ := S.property
      rw [← liftPlusSet_truncSet hlast] at hx
      exact ⟨x, ((realizes_appendLast_plus v' c' vh ch _ x).mp hx).1⟩⟩
    have hp : HasPlus v' c' vh ch P' := by
      obtain ⟨x, hx⟩ := S.property
      rw [← liftPlusSet_truncSet hlast] at hx
      exact ⟨x, (realizes_appendLast_plus v' c' vh ch _ x).mp hx⟩
    if hm : HasMinus v' c' vh ch P' then .inl (.inr ⟨P', hp, hm⟩)
    else .inl (.inl ⟨P', hp, hm⟩)
  else
    let P' : Chamber v' c' := ⟨truncSet S.val, by
      obtain ⟨x, hx⟩ := S.property
      rw [← liftMinusSet_truncSet hlast] at hx
      exact ⟨x, ((realizes_appendLast_minus v' c' vh ch _ x).mp hx).1⟩⟩
    have hm : HasMinus v' c' vh ch P' := by
      obtain ⟨x, hx⟩ := S.property
      rw [← liftMinusSet_truncSet hlast] at hx
      exact ⟨x, (realizes_appendLast_minus v' c' vh ch _ x).mp hx⟩
    if hp : HasPlus v' c' vh ch P' then .inr (.inl ⟨P', hp, hm⟩)
    else .inr (.inr ⟨P', hp, hm⟩)

lemma equivSplit4_right_inv {d m : ℕ} (v' : Fin m → Point d) (c' : Fin m → ℝ)
    (vh : Point d) (ch : ℝ) (S : Chamber (appendLast v' vh) (appendLast c' ch)) :
    equivSplit4ToFun v' c' vh ch (equivSplit4InvFun v' c' vh ch S) = S := by
  dsimp only [equivSplit4InvFun]
  by_cases hlast : Fin.last m ∈ S.val
  · simp only [hlast, ↓reduceDIte]
    split_ifs <;> exact Subtype.ext (liftPlusSet_truncSet hlast)
  · simp only [hlast, ↓reduceDIte]
    split_ifs <;> exact Subtype.ext (liftMinusSet_truncSet hlast)

lemma equivSplit4_injective {d m : ℕ} (v' : Fin m → Point d) (c' : Fin m → ℝ)
    (vh : Point d) (ch : ℝ) :
    Function.Injective (equivSplit4ToFun v' c' vh ch) := by
  let toF := equivSplit4ToFun v' c' vh ch
  intro s1 s2 hs
  have hval : (toF s1).val = (toF s2).val := congrArg Subtype.val hs
  rcases s1 with (P1 | R1) | (R1 | Q1) <;> rcases s2 with (P2 | R2) | (R2 | Q2)
  · have ht := congrArg truncSet hval
    simp only [toF, equivSplit4ToFun, truncSet_liftPlusSet] at ht
    congr 1; congr 1; exact Subtype.ext (Subtype.ext ht)
  · have ht := congrArg truncSet hval
    simp only [toF, equivSplit4ToFun, truncSet_liftPlusSet] at ht
    have hPR : P1.val = R2.val := Subtype.ext ht
    exact False.elim (P1.property.2 (hPR ▸ R2.property.2))
  · have hm : Fin.last m ∈ (toF (.inl (.inl P1))).val := mem_liftPlusSet_last _
    rw [hval] at hm
    exact False.elim (notMem_liftMinusSet_last _ hm)
  · have hm : Fin.last m ∈ (toF (.inl (.inl P1))).val := mem_liftPlusSet_last _
    rw [hval] at hm
    exact False.elim (notMem_liftMinusSet_last _ hm)
  · have ht := congrArg truncSet hval
    simp only [toF, equivSplit4ToFun, truncSet_liftPlusSet] at ht
    have hRP : R1.val = P2.val := Subtype.ext ht
    exact False.elim (P2.property.2 (hRP ▸ R1.property.2))
  · have ht := congrArg truncSet hval
    simp only [toF, equivSplit4ToFun, truncSet_liftPlusSet] at ht
    congr 1; congr 1; exact Subtype.ext (Subtype.ext ht)
  · have hm : Fin.last m ∈ (toF (.inl (.inr R1))).val := mem_liftPlusSet_last _
    rw [hval] at hm
    exact False.elim (notMem_liftMinusSet_last _ hm)
  · have hm : Fin.last m ∈ (toF (.inl (.inr R1))).val := mem_liftPlusSet_last _
    rw [hval] at hm
    exact False.elim (notMem_liftMinusSet_last _ hm)
  · have hm : Fin.last m ∈ (toF (.inl (.inl P2))).val := mem_liftPlusSet_last _
    rw [← hval] at hm
    exact False.elim (notMem_liftMinusSet_last _ hm)
  · have hm : Fin.last m ∈ (toF (.inl (.inr R2))).val := mem_liftPlusSet_last _
    rw [← hval] at hm
    exact False.elim (notMem_liftMinusSet_last _ hm)
  · have ht := congrArg truncSet hval
    simp only [toF, equivSplit4ToFun, truncSet_liftMinusSet] at ht
    congr 1; congr 1; exact Subtype.ext (Subtype.ext ht)
  · have ht := congrArg truncSet hval
    simp only [toF, equivSplit4ToFun, truncSet_liftMinusSet] at ht
    have hRQ : R1.val = Q2.val := Subtype.ext ht
    exact False.elim (Q2.property.1 (hRQ ▸ R1.property.1))
  · have hm : Fin.last m ∈ (toF (.inl (.inl P2))).val := mem_liftPlusSet_last _
    rw [← hval] at hm
    exact False.elim (notMem_liftMinusSet_last _ hm)
  · have hm : Fin.last m ∈ (toF (.inl (.inr R2))).val := mem_liftPlusSet_last _
    rw [← hval] at hm
    exact False.elim (notMem_liftMinusSet_last _ hm)
  · have ht := congrArg truncSet hval
    simp only [toF, equivSplit4ToFun, truncSet_liftMinusSet] at ht
    have hQR : Q1.val = R2.val := Subtype.ext ht
    exact False.elim (Q1.property.1 (hQR ▸ R2.property.1))
  · have ht := congrArg truncSet hval
    simp only [toF, equivSplit4ToFun, truncSet_liftMinusSet] at ht
    congr 1; congr 1; exact Subtype.ext (Subtype.ext ht)

def equivSplit4 {d m : ℕ} (v' : Fin m → Point d) (c' : Fin m → ℝ)
    (vh : Point d) (ch : ℝ) :
    ({P : Chamber v' c' // HasPlus v' c' vh ch P ∧ ¬ HasMinus v' c' vh ch P} ⊕
     {R : Chamber v' c' // HasPlus v' c' vh ch R ∧ HasMinus v' c' vh ch R}) ⊕
    ({R : Chamber v' c' // HasPlus v' c' vh ch R ∧ HasMinus v' c' vh ch R} ⊕
     {Q : Chamber v' c' // ¬ HasPlus v' c' vh ch Q ∧ HasMinus v' c' vh ch Q}) ≃
      Chamber (appendLast v' vh) (appendLast c' ch) where
  toFun := equivSplit4ToFun v' c' vh ch
  invFun := equivSplit4InvFun v' c' vh ch
  left_inv s := equivSplit4_injective v' c' vh ch
    (equivSplit4_right_inv v' c' vh ch (equivSplit4ToFun v' c' vh ch s))
  right_inv := equivSplit4_right_inv v' c' vh ch

/-- Deletion-restriction cardinality formula for chambers of any hyperplane addition with `vh ≠ 0`. -/
lemma card_chamber_append {d m : ℕ} (v' : Fin m → Point (d + 1)) (c' : Fin m → ℝ)
    (vh : Point (d + 1)) (ch : ℝ) (p : Fin (d + 1)) (hp : vh p ≠ 0) :
    Fintype.card (Chamber (appendLast v' vh) (appendLast c' ch)) =
      Fintype.card (Chamber v' c') +
      Fintype.card (Chamber (fun i => restrictVec vh p (v' i))
                            (fun i => restrictConst vh ch p (v' i) (c' i))) := by
  have hvh : vh ≠ 0 := fun h0 => hp (by simp [h0])
  have h3 := Fintype.card_congr (equivSplit3 v' c' vh ch hvh)
  have h4 := Fintype.card_congr (equivSplit4 v' c' vh ch)
  have h0 := Fintype.card_congr (equivZeroH v' c' vh ch p hp)
  simp only [Fintype.card_sum] at h3 h4
  omega

/-- Reindexing transport for scaled left inverse along a `sep`-preserving chamber equivalence. -/
lemma transport_left_inv {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [CommRing R] (e : α ≃ β) (Vα : Matrix α α R) (Vβ : Matrix β β R)
    (hV : ∀ i j : α, Vβ (e i) (e j) = Vα i j) (s : R)
    (Wα : Matrix α α R) (hW : Wα * Vα = s • 1) :
    ∃ Wβ : Matrix β β R, Wβ * Vβ = s • 1 := by
  refine ⟨Matrix.of fun b1 b2 => Wα (e.symm b1) (e.symm b2), ?_⟩
  ext b1 b2
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply]
  have hsum : ∑ k : β, Wα (e.symm b1) (e.symm k) * Vβ k b2 =
      ∑ i : α, Wα (e.symm b1) i * Vα i (e.symm b2) := by
    refine Fintype.sum_equiv e.symm _ _ fun k => ?_
    have hk : Vβ k b2 = Vα (e.symm k) (e.symm b2) := by
      have h1 := hV (e.symm k) (e.symm b2)
      rwa [e.apply_symm_apply, e.apply_symm_apply] at h1
    rw [hk]
  rw [hsum]
  have hw := congr_fun (congr_fun hW (e.symm b1)) (e.symm b2)
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at hw
  rw [hw]
  by_cases hb : b1 = b2
  · subst hb; simp
  · have hne : e.symm b1 ≠ e.symm b2 := fun h => hb (e.symm.injective h)
    simp [hb, hne]

/-- Complete sufficiency theorem (generalized to all `d, m : ℕ` without `v i ≠ 0`). -/
theorem forward_aux :
    ∀ (d m : ℕ) (v : Fin m → Point d) (c : Fin m → ℝ),
      semigeneral v c →
      ∃ W : Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ),
        W * varchenko v c = ((1 - X ^ 2 : Polynomial ℤ) ^ d) • (1 : Matrix _ _ _)
  | 0, m, v, c, _ => by
      have hsub : Subsingleton (Chamber v c) :=
        ⟨fun P Q => Subtype.ext <| by
          obtain ⟨x, hx⟩ := P.property
          obtain ⟨y, hy⟩ := Q.property
          have hxy : x = y := Subsingleton.elim x y
          subst hxy
          ext i
          by_cases hp : i ∈ P.val <;> by_cases hq : i ∈ Q.val
          · simp [hp, hq]
          · have h1 := hx i; have h2 := hy i; simp [hp, hq] at h1 h2; linarith
          · have h1 := hx i; have h2 := hy i; simp [hp, hq] at h1 h2; linarith
          · simp [hp, hq]⟩
      refine ⟨1, ?_⟩
      ext P Q
      have hPQ : P = Q := Subsingleton.elim P Q
      subst hPQ
      simp [varchenko, sep]
  | d + 1, 0, v, c, _ => by
      have hsub : Subsingleton (Chamber v c) :=
        ⟨fun P Q => Subtype.ext <| by ext i; exact Fin.elim0 i⟩
      refine ⟨((1 - X ^ 2 : Polynomial ℤ) ^ (d + 1)) • 1, ?_⟩
      ext P Q
      have hPQ : P = Q := Subsingleton.elim P Q
      subst hPQ
      simp [varchenko, sep]
  | d + 1, m + 1, v, c, hsg => by
      let v' : Fin m → Point (d + 1) := fun i => v i.castSucc
      let c' : Fin m → ℝ := fun i => c i.castSucc
      let vh : Point (d + 1) := v (Fin.last m)
      let ch : ℝ := c (Fin.last m)
      have hv_eq : v = appendLast v' vh := by
        ext i x; refine Fin.lastCases ?_ ?_ i <;> simp [v', vh, appendLast]
      have hc_eq : c = appendLast c' ch := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [c', ch, appendLast]
      have hsg_app : semigeneral (appendLast v' vh) (appendLast c' ch) := by
        rwa [← hv_eq, ← hc_eq]
      have hsg' : semigeneral v' c' := by
        intro I ⟨x, hx⟩
        let I' : Finset (Fin (m + 1)) := I.map Fin.castSuccEmb
        have hI' : ∃ x : Point (d + 1), ∀ j ∈ I', v j ⬝ᵥ x = c j := by
          refine ⟨x, fun j hj => ?_⟩
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
          exact hx i hi
        have hli := hsg I' hI'
        let emb : I ↪ I' :=
          { toFun := fun i => ⟨i.val.castSucc, Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩⟩
            inj' := fun a b hab => Subtype.ext (Fin.castSucc_inj.mp (congr_arg Subtype.val hab)) }
        exact hli.comp emb emb.injective
      obtain ⟨U, hU⟩ := forward_aux (d + 1) m v' c' hsg'
      by_cases hvh : vh = 0
      · -- Degenerate empty hyperplane `vh = 0`, `ch ≠ 0`
        have hch_ne : ch ≠ 0 := by
          intro hch0
          have hI : ∃ x : Point (d + 1), ∀ i ∈ ({Fin.last m} : Finset (Fin (m + 1))),
              v i ⬝ᵥ x = c i := by
            refine ⟨0, fun i hi => ?_⟩
            rw [Finset.mem_singleton.mp hi]
            change vh ⬝ᵥ (0 : Point (d + 1)) = ch
            simp [hvh, hch0]
          have hli := hsg {Fin.last m} hI
          have hne := hli.ne_zero ⟨Fin.last m, Finset.mem_singleton_self _⟩
          exact hne hvh
        -- Every `P : Chamber v' c'` lifts uniquely to `Chamber v c` preserving `sep`
        let eToFun : Chamber v' c' → Chamber v c := fun P =>
          if hpos : ch < 0 then
            ⟨liftPlusSet P.val, by
              obtain ⟨x, hx⟩ := P.property
              refine ⟨x, ?_⟩
              rw [hv_eq, hc_eq]
              exact (realizes_appendLast_plus v' c' vh ch P.val x).mpr ⟨hx, by simp [hvh, hpos]⟩⟩
          else
            ⟨liftMinusSet P.val, by
              have hlt : 0 < ch := lt_of_le_of_ne (not_lt.mp hpos) hch_ne.symm
              obtain ⟨x, hx⟩ := P.property
              refine ⟨x, ?_⟩
              rw [hv_eq, hc_eq]
              exact (realizes_appendLast_minus v' c' vh ch P.val x).mpr ⟨hx, by simp [hvh, hlt]⟩⟩
        let e : Chamber v' c' ≃ Chamber v c :=
          { toFun := eToFun
            invFun := fun S =>
              ⟨truncSet S.val, by
                obtain ⟨x, hx⟩ := S.property
                refine ⟨x, fun i => ?_⟩
                have hi := hx i.castSucc
                simpa [truncSet, v', c'] using hi⟩
            left_inv := fun P => Subtype.ext <| by
              dsimp only [eToFun]
              by_cases hpos : ch < 0 <;> simp [hpos, truncSet_liftPlusSet, truncSet_liftMinusSet]
            right_inv := fun S => Subtype.ext <| by
              dsimp only [eToFun]
              obtain ⟨x, hx⟩ := S.property
              have hl := hx (Fin.last m)
              change (if Fin.last m ∈ S.val then ch < vh ⬝ᵥ x else vh ⬝ᵥ x < ch) at hl
              simp only [hvh, zero_dotProduct] at hl
              by_cases hpos : ch < 0
              · have hmem : Fin.last m ∈ S.val := by
                  by_contra hnm; simp [hnm] at hl; linarith
                simp [hpos, liftPlusSet_truncSet hmem]
              · have hnm : Fin.last m ∉ S.val := by
                  intro hm; simp [hm] at hl; exact hpos hl
                simp [hpos, liftMinusSet_truncSet hnm] }
        have he_val : ∀ P : Chamber v' c',
            (e P).val = if ch < 0 then liftPlusSet P.val else liftMinusSet P.val := by
          intro P
          change (eToFun P).val = _
          dsimp only [eToFun]
          by_cases hpos : ch < 0 <;> simp [hpos]
        have hV_eq : ∀ P Q : Chamber v' c', varchenko v c (e P) (e Q) = varchenko v' c' P Q := by
          intro P Q
          simp only [varchenko, sep_eq_symmDiff, he_val]
          split_ifs
          · rw [symmDiff_lift_same_plus]
          · rw [symmDiff_lift_same_minus]
        exact transport_left_inv e (varchenko v' c') (varchenko v c) hV_eq
          ((1 - X ^ 2 : Polynomial ℤ) ^ (d + 1)) U hU
      · -- Nonzero hyperplane `vh ≠ 0`: apply deletion-restriction and `lift_left_inv_block`
        obtain ⟨p, hp⟩ := exists_pivot hvh
        let vH : Fin m → Point d := fun i => restrictVec vh p (v' i)
        let cH : Fin m → ℝ := fun i => restrictConst vh ch p (v' i) (c' i)
        have hsgH : semigeneral vH cH := by
          intro I ⟨y, hy⟩
          let x := liftPoint vh ch p y
          let I_full : Finset (Fin (m + 1)) := insert (Fin.last m) (I.map Fin.castSuccEmb)
          have hI_full : ∃ x0 : Point (d + 1), ∀ k ∈ I_full,
              appendLast v' vh k ⬝ᵥ x0 = appendLast c' ch k := by
            refine ⟨x, fun k hk => ?_⟩
            rcases Finset.mem_insert.mp hk with rfl | hj
            · simpa [appendLast_last] using v0_dot_lift ch hp y
            · obtain ⟨i, hiI, rfl⟩ := Finset.mem_map.mp hj
              have hsub := dot_lift_sub ch hp (v' i) (c' i) y
              have hyi : restrictVec vh p (v' i) ⬝ᵥ y = restrictConst vh ch p (v' i) (c' i) :=
                hy i hiI
              rw [Fin.castSuccEmb_apply, appendLast_castSucc, appendLast_castSucc]
              change v' i ⬝ᵥ liftPoint vh ch p y = c' i
              linarith
          have hli_full := hsg_app I_full hI_full
          have hsum_li : LinearIndependent ℝ
              (Sum.elim (fun _ : Unit => vh) (fun i : I => v' i.val)) := by
            let emb : Unit ⊕ I ↪ I_full :=
              { toFun := Sum.elim
                  (fun _ => ⟨Fin.last m, Finset.mem_insert_self _ _⟩)
                  (fun i => ⟨i.val.castSucc,
                    Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩)⟩)
                inj' := fun a b hab => by
                  rcases a with ⟨⟩ | ia <;> rcases b with ⟨⟩ | ib
                  · rfl
                  · exfalso; exact (Fin.castSucc_ne_last ib.val) (congr_arg Subtype.val hab).symm
                  · exfalso; exact (Fin.castSucc_ne_last ia.val) (congr_arg Subtype.val hab)
                  · congr 1; exact Subtype.ext (Fin.castSucc_inj.mp (congr_arg Subtype.val hab)) }
            have hcomp : Sum.elim (fun _ : Unit => vh) (fun i : I => v' i.val) =
                (fun z : I_full => appendLast v' vh z.val) ∘ emb := by
              funext z
              rcases z with ⟨⟩ | i
              · exact (appendLast_last v' vh).symm
              · exact (appendLast_castSucc v' vh i.val).symm
            rw [hcomp]
            exact hli_full.comp emb emb.injective
          exact linearIndependent_restrictVec hp hsum_li
        obtain ⟨W0H, hW0H⟩ := forward_aux d m vH cH hsgH
        -- Transport `U` to `T3 = CPlus ⊕ CZero ⊕ CMinus` and `W0H` to `CZero`
        let e3 := equivSplit3 v' c' vh ch hvh
        let e0 := equivZeroH v' c' vh ch p hp
        let e4 := equivSplit4 v' c' vh ch
        let V3 : Matrix _ _ (Polynomial ℤ) := Matrix.of fun i j => varchenko v' c' (e3 i) (e3 j)
        let V4 : Matrix _ _ (Polynomial ℤ) :=
          Matrix.of fun i j => varchenko (appendLast v' vh) (appendLast c' ch) (e4 i) (e4 j)
        obtain ⟨U3, hU3⟩ := transport_left_inv e3.symm (varchenko v' c') V3
          (fun P Q => by simp [V3]) ((1 - X ^ 2 : Polynomial ℤ) ^ (d + 1)) U hU
        obtain ⟨W0, hW0⟩ := transport_left_inv e0.symm (varchenko vH cH)
          (Matrix.of fun b b' => V3 (.inr (.inl b)) (.inr (.inl b')))
          (fun S1 S2 => by
            simp only [V3, e3, equivSplit3, Matrix.of_apply, varchenko, sep_eq_symmDiff]
            rfl)
          ((1 - X ^ 2 : Polynomial ℤ) ^ d) W0H hW0H
        -- Transfer matrices `Mp` (for `(vh, ch)`) and `Mm` (for `(-vh, -ch)`)
        obtain ⟨Mp, hMp_raw⟩ := exists_transfer_rows v' c' vh ch hvh hsg_app
        have hvh_neg : -vh ≠ 0 := neg_ne_zero.mpr hvh
        obtain ⟨Mm_neg, hMm_raw⟩ :=
          exists_transfer_rows v' c' (-vh) (-ch) hvh_neg (semigeneral_append_neg hsg_app)
        have hPlus_neg : ∀ Q : Chamber v' c',
            HasPlus v' c' (-vh) (-ch) Q ↔ HasMinus v' c' vh ch Q := by
          intro Q; refine exists_congr fun x => and_congr_right fun _ => ?_
          simp only [neg_dotProduct]; constructor <;> intro h <;> linarith
        have hMinus_neg : ∀ Q : Chamber v' c',
            HasMinus v' c' (-vh) (-ch) Q ↔ HasPlus v' c' vh ch Q := by
          intro Q; refine exists_congr fun x => and_congr_right fun _ => ?_
          simp only [neg_dotProduct]; constructor <;> intro h <;> linarith
        let toNegPlus : {Q : Chamber v' c' // ¬ HasPlus v' c' vh ch Q ∧ HasMinus v' c' vh ch Q} →
            {Q : Chamber v' c' // HasPlus v' c' (-vh) (-ch) Q ∧ ¬ HasMinus v' c' (-vh) (-ch) Q} :=
          fun Q => ⟨Q.val, (hPlus_neg Q.val).mpr Q.property.2,
            fun hm => Q.property.1 ((hMinus_neg Q.val).mp hm)⟩
        let eZeroNeg : {R : Chamber v' c' // HasPlus v' c' vh ch R ∧ HasMinus v' c' vh ch R} ≃
            {R : Chamber v' c' // HasPlus v' c' (-vh) (-ch) R ∧ HasMinus v' c' (-vh) (-ch) R} :=
          { toFun := fun R => ⟨R.val, (hPlus_neg R.val).mpr R.property.2,
              (hMinus_neg R.val).mpr R.property.1⟩
            invFun := fun R => ⟨R.val, (hMinus_neg R.val).mp R.property.2,
              (hPlus_neg R.val).mp R.property.1⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext rfl }
        let Mm : Matrix _ _ (Polynomial ℤ) := Matrix.of fun c b => Mm_neg (toNegPlus c) (eZeroNeg b)
        have hMp : ∀ a (q : _ ⊕ _),
            V3 (.inl a) (.inr q) = ∑ b, Mp a b * V3 (.inr (.inl b)) (.inr q) := by
          intro a q
          rcases q with b | c
          · simpa [V3, e3, equivSplit3, varchenko] using hMp_raw a b.val b.property.2
          · simpa [V3, e3, equivSplit3, varchenko] using hMp_raw a c.val c.property.2
        have hMm : ∀ c (q : _ ⊕ _),
            V3 (.inr (.inr c)) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) q) =
              ∑ b, Mm c b * V3 (.inr (.inl b)) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) q) := by
          intro c q
          have hq : HasMinus v' c' (-vh) (-ch)
              (e3 (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) q)) := by
            rcases q with a | b
            · exact (hMinus_neg a.val).mpr a.property.1
            · exact (hMinus_neg b.val).mpr b.property.1
          have hraw := hMm_raw (toNegPlus c) (e3 (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl) q)) hq
          have he3c : e3 (.inr (.inr c)) = c.val := rfl
          simp only [V3, Matrix.of_apply, he3c, varchenko]
          change (X : Polynomial ℤ) ^ sep (toNegPlus c).val _ = _
          rw [hraw]
          refine Fintype.sum_equiv eZeroNeg.symm _ _ fun R => ?_
          simp [Mm, eZeroNeg, e3, equivSplit3]
        have hSymm : ∀ p q, V3 p q = V3 q p := by
          intro p q
          simp [V3, varchenko, sep_eq_symmDiff, symmDiff_comm]
        have h4_val : ∀ s, (e4 s).val =
            match s with
            | .inl (.inl P) => liftPlusSet P.val.val
            | .inl (.inr R) => liftPlusSet R.val.val
            | .inr (.inl R) => liftMinusSet R.val.val
            | .inr (.inr Q) => liftMinusSet Q.val.val := by
          intro s; rcases s with (a | b) | (b | c) <;> rfl
        have hV4 : ∀ i j, V4 i j = V3 (proj34 i) (proj34 j) *
            (if isLeft4 i = isLeft4 j then 1 else X) := by
          intro i j
          simp only [V4, V3, Matrix.of_apply, varchenko, sep_eq_symmDiff, h4_val]
          rcases i with (a | b) | (b | c) <;> rcases j with (a' | b') | (b' | c') <;>
            simp [e3, equivSplit3, proj34, isLeft4,
              symmDiff_lift_same_plus, symmDiff_lift_same_minus,
              symmDiff_lift_pm, symmDiff_lift_mp, pow_succ]
        have hpow_succ : ((1 - X ^ 2 : Polynomial ℤ) ^ (d + 1)) =
            (1 - X ^ 2) * (1 - X ^ 2) ^ d := by ring
        rw [hpow_succ] at hU3
        obtain ⟨W4, hW4⟩ := lift_left_inv_block (X : Polynomial ℤ)
          ((1 - X ^ 2 : Polynomial ℤ) ^ d) V3 V4 hSymm hV4 Mp Mm hMp hMm U3 hU3 W0 hW0
        rw [← hpow_succ] at hW4
        obtain ⟨W_app, hW_app⟩ := transport_left_inv e4 V4
          (varchenko (appendLast v' vh) (appendLast c' ch))
          (fun i j => rfl) ((1 - X ^ 2 : Polynomial ℤ) ^ (d + 1)) W4 hW4
        let e_vc : Chamber (appendLast v' vh) (appendLast c' ch) ≃ Chamber v c :=
          { toFun := fun S => ⟨S.val, by obtain ⟨x, hx⟩ := S.property; refine ⟨x, ?_⟩; rwa [hv_eq, hc_eq]⟩
            invFun := fun S => ⟨S.val, by obtain ⟨x, hx⟩ := S.property; refine ⟨x, ?_⟩; rwa [← hv_eq, ← hc_eq]⟩
            left_inv := fun _ => Subtype.ext rfl
            right_inv := fun _ => Subtype.ext rfl }
        exact transport_left_inv e_vc (varchenko (appendLast v' vh) (appendLast c' ch))
          (varchenko v c) (fun _ _ => rfl) ((1 - X ^ 2 : Polynomial ℤ) ^ (d + 1)) W_app hW_app


/-! ### Part A: Polynomial & Determinant Algebra over `ℤ[X]` -/

lemma one_sub_X_sq_ne_zero : (1 - X ^ 2 : Polynomial ℤ) ≠ 0 := by
  intro h
  have h0 : (1 - X ^ 2 : Polynomial ℤ).eval 0 = 0 := by rw [h, eval_zero]
  norm_num at h0

lemma one_sub_X_sq_natDegree : (1 - X ^ 2 : Polynomial ℤ).natDegree = 2 := by
  have h : (1 - X ^ 2 : Polynomial ℤ) = -(X ^ 2 - 1) := by ring
  rw [h, natDegree_neg]
  compute_degree!

lemma pow_one_sub_X_sq_natDegree (k : ℕ) :
    ((1 - X ^ 2 : Polynomial ℤ) ^ k).natDegree = 2 * k := by
  rw [Polynomial.natDegree_pow, one_sub_X_sq_natDegree, mul_comm]

/-- Left-inverse up to nonzero scalar implies right-inverse over `Polynomial ℤ`. -/
lemma mul_comm_of_left_inv_smul_one {n : Type*} [Fintype n] [DecidableEq n]
    {s : Polynomial ℤ} (hs : s ≠ 0)
    {W V : Matrix n n (Polynomial ℤ)} (hWV : W * V = s • 1) :
    V * W = s • 1 := by
  have hdet_mul : W.det * V.det = s ^ Fintype.card n := by
    rw [← Matrix.det_mul, hWV, Matrix.det_smul, Matrix.det_one, mul_one]
  have hs_pow : s ^ Fintype.card n ≠ 0 := pow_ne_zero _ hs
  have hVdet_ne : V.det ≠ 0 := right_ne_zero_of_mul (hdet_mul.trans_ne hs_pow)
  have hassoc : (V * W) * V = (s • (1 : Matrix n n (Polynomial ℤ))) * V := by
    rw [Matrix.mul_assoc, hWV, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have hadj : V.det • (V * W) = V.det • (s • (1 : Matrix n n (Polynomial ℤ))) := by
    calc V.det • (V * W) = (V * W) * (V.det • 1) := by
            rw [Matrix.mul_smul, Matrix.mul_one]
      _ = ((V * W) * V) * V.adjugate := by
            rw [← Matrix.mul_adjugate V, ← Matrix.mul_assoc]
      _ = ((s • (1 : Matrix n n (Polynomial ℤ))) * V) * V.adjugate := by rw [hassoc]
      _ = s • (V * V.adjugate) := by rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
      _ = V.det • (s • 1) := by rw [Matrix.mul_adjugate, smul_comm]
  refine Matrix.ext fun i j => ?_
  have hij := congr_fun (congr_fun hadj i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ hVdet_ne hij

lemma sep_eq_zero_iff {d m : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ}
    (P Q : Chamber v c) : sep P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    rw [sep_eq_symmDiff, Finset.card_eq_zero] at h
    apply Subtype.ext
    ext i
    have hm : i ∉ P.val ∆ Q.val := by simp [h]
    by_cases hp : i ∈ P.val <;> by_cases hq : i ∈ Q.val <;>
      simp [Finset.mem_symmDiff, hp, hq] at hm ⊢
  · rintro rfl
    simp [sep]

lemma map_eval_zero_varchenko {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) :
    (varchenko v c).map (Polynomial.eval 0) = 1 := by
  refine Matrix.ext fun P Q => ?_
  simp only [Matrix.map_apply, varchenko, eval_pow, eval_X, Matrix.one_apply]
  by_cases h : P = Q
  · subst h; simp [sep]
  · have hne : sep P Q ≠ 0 := mt (sep_eq_zero_iff P Q).mp h
    simp [h, zero_pow hne]

lemma det_varchenko_eval_zero {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) :
    ((varchenko v c).det).eval 0 = 1 := by
  let φ : Polynomial ℤ →+* ℤ := Polynomial.evalRingHom 0
  change φ (varchenko v c).det = 1
  rw [RingHom.map_det]
  change ((varchenko v c).map (Polynomial.eval 0)).det = 1
  rw [map_eval_zero_varchenko, Matrix.det_one]

lemma map_eval_zero_of_left_inv {d m k : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ}
    {W : Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ)}
    (hW : W * varchenko v c = ((1 - X ^ 2 : Polynomial ℤ) ^ k) • 1) :
    W.map (Polynomial.eval 0) = 1 := by
  let φ : Polynomial ℤ →+* ℤ := Polynomial.evalRingHom 0
  have hmap := congrArg (fun M => M.map φ) hW
  have hmul : (W * varchenko v c).map φ = W.map φ * (varchenko v c).map φ :=
    Matrix.map_mul
  rw [hmul] at hmap
  have hv0 : (varchenko v c).map φ = 1 := map_eval_zero_varchenko v c
  rw [hv0, Matrix.mul_one] at hmap
  refine Matrix.ext fun P Q => ?_
  have hPQ := congr_fun (congr_fun hmap P) Q
  by_cases h : P = Q
  · subst h
    simpa [φ, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply] using hPQ
  · simpa [φ, h, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply] using hPQ

lemma one_sub_X_sq_dvd_of_roots (h : Polynomial ℤ) (h1 : h.eval 1 = 0) (hm1 : h.eval (-1) = 0) :
    (1 - X ^ 2 : Polynomial ℤ) ∣ h := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h1
  have hqm1 : q.eval (-1) = 0 := by
    have := congrArg (Polynomial.eval (-1)) hq
    simp only [eval_mul, eval_sub, eval_X, eval_C] at this
    linarith
  obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hqm1
  refine ⟨-r, ?_⟩
  rw [hq, hr]
  simp only [C_1, C_neg]
  ring

/-- Even polynomial dividing `(1 - X^2)^M` in `ℤ[X]` with `f(0) = 1` is `(1 - X^2)^a`. -/
lemma even_divisor_of_one_sub_X_sq_pow :
    ∀ (M : ℕ) (f g : Polynomial ℤ),
      f * g = (1 - X ^ 2 : Polynomial ℤ) ^ M →
      f.eval 0 = 1 →
      f.comp (-X) = f →
      ∃ a : ℕ, f = (1 - X ^ 2 : Polynomial ℤ) ^ a
  | 0, f, g, hfg, hf0, _ => by
      rw [pow_zero] at hfg
      have hf_ne : f ≠ 0 := left_ne_zero_of_mul_eq_one hfg
      have hg_ne : g ≠ 0 := right_ne_zero_of_mul_eq_one hfg
      have hdeg : f.natDegree + g.natDegree = 0 := by
        rw [← Polynomial.natDegree_mul hf_ne hg_ne, hfg, natDegree_one]
      have hf_deg : f.natDegree = 0 := Nat.eq_zero_of_add_eq_zero_right hdeg
      have hfC : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hf_deg
      have hc0 : f.coeff 0 = 1 := by
        rw [hfC, eval_C] at hf0
        exact hf0
      exact ⟨0, by rw [pow_zero, hfC, hc0, C_1]⟩
  | M + 1, f, g, hfg, hf0, hfeven => by
      have hfm1_eq : f.eval (-1) = f.eval 1 := by
        calc f.eval (-1) = (f.comp (-X)).eval 1 := by simp [Polynomial.eval_comp]
          _ = f.eval 1 := by rw [hfeven]
      by_cases hf1 : f.eval 1 = 0
      · have hfm1 : f.eval (-1) = 0 := hfm1_eq.trans hf1
        obtain ⟨f', hf'⟩ := one_sub_X_sq_dvd_of_roots f hf1 hfm1
        have hfg' : f' * g = (1 - X ^ 2 : Polynomial ℤ) ^ M := by
          apply mul_left_cancel₀ one_sub_X_sq_ne_zero
          calc (1 - X ^ 2) * (f' * g) = ((1 - X ^ 2) * f') * g := by ring
            _ = f * g := by rw [← hf']
            _ = (1 - X ^ 2) * (1 - X ^ 2) ^ M := by rw [hfg]; ring
        have hf'0 : f'.eval 0 = 1 := by
          have := congrArg (Polynomial.eval 0) hf'
          simpa [hf0] using this.symm
        have hf'even : f'.comp (-X) = f' := by
          apply mul_left_cancel₀ one_sub_X_sq_ne_zero
          have hcomp := congrArg (fun p : Polynomial ℤ => p.comp (-X)) hf'
          have h1comp : (1 - X ^ 2 : Polynomial ℤ).comp (-X) = 1 - X ^ 2 := by
            simp [Polynomial.sub_comp, Polynomial.pow_comp]
          rw [hfeven, Polynomial.mul_comp, h1comp] at hcomp
          exact hcomp.symm.trans hf'
        obtain ⟨a, ha⟩ := even_divisor_of_one_sub_X_sq_pow M f' g hfg' hf'0 hf'even
        exact ⟨a + 1, by rw [hf', ha]; ring⟩
      · have hprod1 : f.eval 1 * g.eval 1 = 0 := by
          have := congrArg (Polynomial.eval 1) hfg
          simpa using this
        have hg1 : g.eval 1 = 0 := (mul_eq_zero.mp hprod1).resolve_left hf1
        have hprodm1 : f.eval (-1) * g.eval (-1) = 0 := by
          have := congrArg (Polynomial.eval (-1)) hfg
          simpa using this
        have hfm1_ne : f.eval (-1) ≠ 0 := by rwa [hfm1_eq]
        have hgm1 : g.eval (-1) = 0 := (mul_eq_zero.mp hprodm1).resolve_left hfm1_ne
        obtain ⟨g', hg'⟩ := one_sub_X_sq_dvd_of_roots g hg1 hgm1
        have hfg' : f * g' = (1 - X ^ 2 : Polynomial ℤ) ^ M := by
          apply mul_left_cancel₀ one_sub_X_sq_ne_zero
          calc (1 - X ^ 2) * (f * g') = f * ((1 - X ^ 2) * g') := by ring
            _ = f * g := by rw [← hg']
            _ = (1 - X ^ 2) * (1 - X ^ 2) ^ M := by rw [hfg]; ring
        exact even_divisor_of_one_sub_X_sq_pow M f g' hfg' hf0 hfeven

lemma neg_one_pow_symmDiff {α : Type*} [DecidableEq α] (A B : Finset α) :
    (-1 : Polynomial ℤ) ^ (A ∆ B).card = (-1) ^ A.card * (-1) ^ B.card := by
  induction B using Finset.induction_on with
  | empty => simp [Finset.symmDiff_def]
  | @insert x B hx ih =>
      rw [Finset.card_insert_of_notMem hx, pow_succ]
      by_cases hxA : x ∈ A
      · have hmem : x ∈ A ∆ B := by simp [Finset.mem_symmDiff, hxA, hx]
        have heq : A ∆ insert x B = (A ∆ B).erase x := by
          ext y
          by_cases hy : y = x
          · subst hy; simp [Finset.mem_symmDiff, hxA, hx]
          · simp [Finset.mem_symmDiff, hy]
        have hcard : (A ∆ B).card = (A ∆ insert x B).card + 1 := by
          rw [heq, Finset.card_erase_add_one hmem]
        calc (-1 : Polynomial ℤ) ^ (A ∆ insert x B).card
            = (-1) ^ (A ∆ insert x B).card * ((-1) * (-1)) := by ring
          _ = (-1) ^ ((A ∆ insert x B).card + 1) * (-1) := by rw [pow_succ]; ring
          _ = (-1) ^ (A ∆ B).card * (-1) := by rw [← hcard]
          _ = (-1) ^ A.card * ((-1) ^ B.card * (-1)) := by rw [ih]; ring
      · have hnot : x ∉ A ∆ B := by simp [Finset.mem_symmDiff, hxA, hx]
        have heq : A ∆ insert x B = insert x (A ∆ B) := by
          ext y
          by_cases hy : y = x
          · subst hy; simp [Finset.mem_symmDiff, hxA, hx]
          · simp [Finset.mem_symmDiff, hy]
        rw [heq, Finset.card_insert_of_notMem hnot, pow_succ, ih]
        ring

lemma det_varchenko_comp_neg_X {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) :
    ((varchenko v c).det).comp (-X) = (varchenko v c).det := by
  let φ : Polynomial ℤ →+* Polynomial ℤ := Polynomial.compRingHom (-X)
  change φ (varchenko v c).det = (varchenko v c).det
  rw [RingHom.map_det]
  let D : Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ) :=
    Matrix.diagonal fun P => (-1 : Polynomial ℤ) ^ P.val.card
  have hDD : D * D = 1 := by
    refine Matrix.ext fun P Q => ?_
    by_cases h : P = Q
    · subst h
      simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rw [← pow_add]
      have : P.val.card + P.val.card = 2 * P.val.card := by omega
      rw [this, pow_mul]
      norm_num
    · simp [D, h]
  have hmap : (RingHom.mapMatrix φ) (varchenko v c) = D * varchenko v c * D := by
    refine Matrix.ext fun P Q => ?_
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, D, Matrix.diagonal_mul,
      Matrix.mul_diagonal, varchenko, sep_eq_symmDiff]
    have hφ : φ ((X : Polynomial ℤ) ^ (P.val ∆ Q.val).card) = (-X) ^ (P.val ∆ Q.val).card := by
      change ((X : Polynomial ℤ) ^ (P.val ∆ Q.val).card).comp (-X) = _
      rw [Polynomial.pow_comp, Polynomial.X_comp]
    rw [hφ]
    have hneg : (-X : Polynomial ℤ) ^ (P.val ∆ Q.val).card =
        (-1 : Polynomial ℤ) ^ (P.val ∆ Q.val).card * X ^ (P.val ∆ Q.val).card := by
      rw [← mul_pow]; congr 1; ring
    rw [hneg, neg_one_pow_symmDiff]; ring
  rw [hmap, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hDD,
    Matrix.det_one, one_mul]

lemma coeff_two_pow_one_sub_X_sq :
    ∀ a : ℕ, ((1 - X ^ 2 : Polynomial ℤ) ^ a).coeff 0 = 1 ∧
      ((1 - X ^ 2 : Polynomial ℤ) ^ a).coeff 2 = - (a : ℤ)
  | 0 => by simp [Polynomial.coeff_one]
  | a + 1 => by
      obtain ⟨hc0, hc2⟩ := coeff_two_pow_one_sub_X_sq a
      have hpow : (1 - X ^ 2 : Polynomial ℤ) ^ (a + 1) =
          (1 - X ^ 2) ^ a - X ^ 2 * (1 - X ^ 2) ^ a := by ring
      refine ⟨?_, ?_⟩
      · rw [hpow, coeff_sub, hc0, Polynomial.coeff_X_pow_mul']
        simp
      · rw [hpow, coeff_sub, hc2, Polynomial.coeff_X_pow_mul']
        simp only [Nat.sub_self, hc0]
        push_cast; ring

/-- Number of ordered adjacent chamber pairs `(P, Q)` with `sep P Q = 1`. -/
def adjPairs {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) : ℕ :=
  (Finset.univ.filter fun pq : Chamber v c × Chamber v c => sep pq.1 pq.2 = 1).card

lemma two_mul_coeff_two_det_varchenko {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) :
    2 * (((varchenko v c).det).coeff 2) = - (adjPairs v c : ℤ) := by
  let C := Chamber v c
  let degPerm : Equiv.Perm C → ℕ := fun σ => ∑ P : C, sep (σ P) P
  have hdet_sum : (varchenko v c).det =
      ∑ σ : Equiv.Perm C, (Equiv.Perm.sign σ : ℤ) • (X : Polynomial ℤ) ^ degPerm σ := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    simp only [varchenko, degPerm]
    exact Finset.prod_pow_eq_pow_sum Finset.univ (fun P : C => sep (σ P) P) X
  have hcoeff : ((varchenko v c).det).coeff 2 =
      ∑ σ : Equiv.Perm C, if degPerm σ = 2 then (Equiv.Perm.sign σ : ℤ) else 0 := by
    rw [hdet_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow, smul_eq_mul]
    by_cases h : degPerm σ = 2
    · simp [h]
    · have h2 : ¬ (2 = degPerm σ) := fun heq => h heq.symm
      simp [h, h2]
  let GoodPerm := Finset.univ.filter fun σ : Equiv.Perm C => degPerm σ = 2
  let Moved : Equiv.Perm C → Finset C := fun σ => Finset.univ.filter fun P : C => σ P ≠ P
  have hgood_struct : ∀ σ ∈ GoodPerm,
      (Moved σ).card = 2 ∧ (∀ P ∈ Moved σ, sep (σ P) P = 1) ∧
      (Equiv.Perm.sign σ : ℤ) = -1 := by
    intro σ hσ
    have hdeg2 : ∑ P : C, sep (σ P) P = 2 := (Finset.mem_filter.mp hσ).2
    have hsum_moved : ∑ P ∈ Moved σ, sep (σ P) P = 2 := by
      rw [← hdeg2]
      refine Finset.sum_subset (Finset.subset_univ _) fun P _ hnm => ?_
      have hfix : σ P = P := by
        by_contra hne; exact hnm (Finset.mem_filter.mpr ⟨Finset.mem_univ P, hne⟩)
      rw [hfix]; simp [sep]
    have hpos_moved : ∀ P ∈ Moved σ, 1 ≤ sep (σ P) P := by
      intro P hP
      have hne : σ P ≠ P := (Finset.mem_filter.mp hP).2
      have hs0 : sep (σ P) P ≠ 0 := mt (sep_eq_zero_iff _ _).mp hne
      omega
    have hcard_le : (Moved σ).card ≤ 2 := by
      calc (Moved σ).card = ∑ _P ∈ Moved σ, 1 := by simp
        _ ≤ ∑ P ∈ Moved σ, sep (σ P) P := Finset.sum_le_sum hpos_moved
        _ = 2 := hsum_moved
    have hcard_ne0 : (Moved σ).card ≠ 0 := by
      intro hc0
      have hemp : Moved σ = ∅ := Finset.card_eq_zero.mp hc0
      rw [hemp] at hsum_moved; norm_num at hsum_moved
    have hcard_ne1 : (Moved σ).card ≠ 1 := by
      intro hc1
      obtain ⟨P0, hP0⟩ := Finset.card_eq_one.mp hc1
      have hmem0 : P0 ∈ Moved σ := by rw [hP0]; exact Finset.mem_singleton_self P0
      have hne0 : σ P0 ≠ P0 := (Finset.mem_filter.mp hmem0).2
      have hne1 : σ (σ P0) ≠ σ P0 := fun h => hne0 (σ.injective h)
      have hmem1 : σ P0 ∈ Moved σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1⟩
      rw [hP0, Finset.mem_singleton] at hmem1
      exact hne0 hmem1
    have hcard2 : (Moved σ).card = 2 := by omega
    obtain ⟨A, B, hAB, hMoved_eq⟩ := Finset.card_eq_two.mp hcard2
    have hA_mem : A ∈ Moved σ := by rw [hMoved_eq]; simp
    have hB_mem : B ∈ Moved σ := by rw [hMoved_eq]; simp
    have hsAB : sep (σ A) A + sep (σ B) B = 2 := by
      simpa [hMoved_eq, Finset.sum_pair hAB] using hsum_moved
    have h1A : 1 ≤ sep (σ A) A := hpos_moved A hA_mem
    have h1B : 1 ≤ sep (σ B) B := hpos_moved B hB_mem
    have hall1 : ∀ P ∈ Moved σ, sep (σ P) P = 1 := by
      intro P hP
      rw [hMoved_eq, Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl <;> omega
    have hσA : σ A = B := by
      have hneA : σ A ≠ A := (Finset.mem_filter.mp hA_mem).2
      have hmem_sA : σ A ∈ Moved σ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hneA (σ.injective h)⟩
      rw [hMoved_eq, Finset.mem_insert, Finset.mem_singleton] at hmem_sA
      exact hmem_sA.resolve_left hneA
    have hσB : σ B = A := by
      have hneB : σ B ≠ B := (Finset.mem_filter.mp hB_mem).2
      have hmem_sB : σ B ∈ Moved σ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hneB (σ.injective h)⟩
      rw [hMoved_eq, Finset.mem_insert, Finset.mem_singleton] at hmem_sB
      rcases hmem_sB with rfl | hEq
      · rfl
      · exact False.elim (hneB hEq)
    have hσ_swap : σ = Equiv.swap A B := by
      ext P
      by_cases hPA : P = A
      · subst hPA; simp [hσA]
      · by_cases hPB : P = B
        · subst hPB; simp [hσB]
        · have hnot : P ∉ Moved σ := by simp [hMoved_eq, hPA, hPB]
          have hfix : σ P = P := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ P, hne⟩)
          rw [hfix, Equiv.swap_apply_of_ne_of_ne hPA hPB]
    have hsign : (Equiv.Perm.sign σ : ℤ) = -1 := by
      rw [hσ_swap, Equiv.Perm.sign_swap hAB]
      rfl
    exact ⟨hcard2, hall1, hsign⟩
  have hcoeff_eq : ((varchenko v c).det).coeff 2 = - (GoodPerm.card : ℤ) := by
    rw [hcoeff, ← Finset.sum_filter]
    change ∑ σ ∈ GoodPerm, (Equiv.Perm.sign σ : ℤ) = - (GoodPerm.card : ℤ)
    have : ∑ σ ∈ GoodPerm, (Equiv.Perm.sign σ : ℤ) = ∑ _σ ∈ GoodPerm, (-1 : ℤ) :=
      Finset.sum_congr rfl fun σ hσ => (hgood_struct σ hσ).2.2
    rw [this]; simp
  let AdjSet := Finset.univ.filter fun pq : C × C => sep pq.1 pq.2 = 1
  have hmaps : ∀ pq ∈ AdjSet, Equiv.swap pq.1 pq.2 ∈ GoodPerm := by
    intro pq hpq
    have hs1 : sep pq.1 pq.2 = 1 := (Finset.mem_filter.mp hpq).2
    have hne : pq.1 ≠ pq.2 := by
      intro heq; rw [heq] at hs1; simp [sep] at hs1
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [degPerm]
    have hpair : ∑ P : C, sep (Equiv.swap pq.1 pq.2 P) P =
        ∑ P ∈ ({pq.1, pq.2} : Finset C), sep (Equiv.swap pq.1 pq.2 P) P := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun P _ hnot => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      rw [Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]; simp [sep]
    rw [hpair, Finset.sum_pair hne, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have hsym : sep pq.2 pq.1 = sep pq.1 pq.2 := by
      simp [sep_eq_symmDiff, symmDiff_comm]
    omega
  have hfib_card : ∀ σ ∈ GoodPerm,
      (AdjSet.filter fun pq => Equiv.swap pq.1 pq.2 = σ).card = 2 := by
    intro σ hσ
    obtain ⟨hcard2, hall1, _⟩ := hgood_struct σ hσ
    have hbij : (AdjSet.filter fun pq => Equiv.swap pq.1 pq.2 = σ) =
        (Moved σ).image (fun P => (P, σ P)) := by
      ext ⟨A, B⟩
      simp only [Finset.mem_filter, AdjSet, Finset.mem_univ, true_and, Finset.mem_image, Moved]
      constructor
      · rintro ⟨hs1, rfl⟩
        have hAB : A ≠ B := fun h => by rw [h] at hs1; simp [sep] at hs1
        refine ⟨A, by simpa using hAB.symm, by simp⟩
      · rintro ⟨P, hneP, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        have hmemP : P ∈ Moved σ := Finset.mem_filter.mpr ⟨Finset.mem_univ P, hneP⟩
        have hs1 : sep P (σ P) = 1 := by
          have := hall1 P hmemP
          rwa [sep_eq_symmDiff, symmDiff_comm, ← sep_eq_symmDiff] at this
        refine ⟨hs1, ?_⟩
        obtain ⟨A0, B0, hAB0, hM0⟩ := Finset.card_eq_two.mp hcard2
        have hP_in : P = A0 ∨ P = B0 := by simpa [hM0] using hmemP
        have hA0_mem : A0 ∈ Moved σ := by rw [hM0]; simp
        have hB0_mem : B0 ∈ Moved σ := by rw [hM0]; simp
        have hσA0 : σ A0 = B0 := by
          have hneA : σ A0 ≠ A0 := (Finset.mem_filter.mp hA0_mem).2
          have hm : σ A0 ∈ Moved σ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hneA (σ.injective h)⟩
          rw [hM0, Finset.mem_insert, Finset.mem_singleton] at hm
          exact hm.resolve_left hneA
        have hσB0 : σ B0 = A0 := by
          have hneB : σ B0 ≠ B0 := (Finset.mem_filter.mp hB0_mem).2
          have hm : σ B0 ∈ Moved σ :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hneB (σ.injective h)⟩
          rw [hM0, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | heq
          · rfl
          · exact False.elim (hneB heq)
        have hσ_eq : σ = Equiv.swap A0 B0 := by
          ext Q
          by_cases hQA : Q = A0
          · subst hQA; simp [hσA0]
          · by_cases hQB : Q = B0
            · subst hQB; simp [hσB0]
            · have hnQ : Q ∉ Moved σ := by simp [hM0, hQA, hQB]
              have hfQ : σ Q = Q := by
                by_contra hne; exact hnQ (Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hne⟩)
              rw [hfQ, Equiv.swap_apply_of_ne_of_ne hQA hQB]
        rcases hP_in with rfl | rfl
        · rw [hσA0, hσ_eq]
        · rw [hσB0, Equiv.swap_comm, hσ_eq]
    rw [hbij, Finset.card_image_of_injective _ (fun P1 P2 h => (Prod.mk.inj h).1), hcard2]
  have hadj_card : adjPairs v c = 2 * GoodPerm.card := by
    change AdjSet.card = 2 * GoodPerm.card
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have : ∑ σ ∈ GoodPerm, (AdjSet.filter fun pq => Equiv.swap pq.1 pq.2 = σ).card =
        ∑ _σ ∈ GoodPerm, 2 :=
      Finset.sum_congr rfl fun σ hσ => hfib_card σ hσ
    rw [this]; simp [mul_comm]
  rw [hcoeff_eq, hadj_card]
  push_cast; ring

/-- Master determinant degree theorem: whenever `W * varchenko v c = (1 - X^2)^k • 1`,
`(varchenko v c).det = (1 - X^2)^a` with `2 * a = adjPairs v c` and `natDegree = adjPairs v c`. -/
lemma det_varchenko_of_left_inv {d m k : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ}
    {W : Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ)}
    (hW : W * varchenko v c = ((1 - X ^ 2 : Polynomial ℤ) ^ k) • 1) :
    ∃ a : ℕ, (varchenko v c).det = (1 - X ^ 2 : Polynomial ℤ) ^ a ∧
      2 * a = adjPairs v c ∧ ((varchenko v c).det).natDegree = adjPairs v c := by
  have hdet_mul : (varchenko v c).det * W.det =
      (1 - X ^ 2 : Polynomial ℤ) ^ (k * Fintype.card (Chamber v c)) := by
    rw [mul_comm, ← Matrix.det_mul, hW, Matrix.det_smul, Matrix.det_one, mul_one, ← pow_mul,
      mul_comm k]
  obtain ⟨a, ha⟩ := even_divisor_of_one_sub_X_sq_pow
    (k * Fintype.card (Chamber v c)) (varchenko v c).det W.det hdet_mul
    (det_varchenko_eval_zero v c) (det_varchenko_comp_neg_X v c)
  have hc2 := (coeff_two_pow_one_sub_X_sq a).2
  have h2c := two_mul_coeff_two_det_varchenko v c
  rw [ha, hc2] at h2c
  have h2a : 2 * a = adjPairs v c := by omega
  have hdeg : ((varchenko v c).det).natDegree = adjPairs v c := by
    rw [ha, pow_one_sub_X_sq_natDegree, h2a]
  exact ⟨a, ha, h2a, hdeg⟩

/-! ### Part B: Universal Localization to Central Subarrangements -/

lemma localize_left_inv {d m k : ℕ} {v : Fin m → Point d} {c : Fin m → ℝ}
    {W : Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ)}
    (hW : W * varchenko v c = ((1 - X ^ 2 : Polynomial ℤ) ^ k) • 1)
    (x0 : Point d) :
    let J0 : Finset (Fin m) := Finset.univ.filter fun i : Fin m => v i ⬝ᵥ x0 = c i
    let eJ := J0.equivFin.symm
    let v0 : Fin J0.card → Point d := fun r => v (eJ r).val
    ∃ W0 : Matrix (Chamber v0 0) (Chamber v0 0) (Polynomial ℤ),
      W0 * varchenko v0 0 = ((1 - X ^ 2 : Polynomial ℤ) ^ k) • 1 := by
  intro J0 eJ v0
  have hx0_eq : ∀ i ∈ J0, v i ⬝ᵥ x0 = c i := fun i hi => (Finset.mem_filter.mp hi).2
  have hx0_ne : ∀ i ∉ J0, v i ⬝ᵥ x0 ≠ c i := by
    intro i hni heq
    exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
  let starSet : Chamber v0 0 → Finset (Fin m) := fun S =>
    Finset.univ.filter fun i : Fin m =>
      if hi : i ∈ J0 then J0.equivFin ⟨i, hi⟩ ∈ S.val else c i < v i ⬝ᵥ x0
  have hstar_real : ∀ S : Chamber v0 0, ∃ x : Point d, Realizes v c (starSet S) x := by
    intro S
    obtain ⟨u, hu⟩ := S.property
    have hu_sgn := (realizes_iff_sgnVal v0 0 S.val u).mp hu
    obtain ⟨t, ht_pos, ht⟩ := exists_pos_eps_strict
      (fun i : Fin m => sgnVal (starSet S) i * (v i ⬝ᵥ x0 - c i))
      (fun i : Fin m => sgnVal (starSet S) i * (v i ⬝ᵥ u))
      (fun i => by
        by_cases hi : i ∈ J0
        · refine Or.inr ⟨by simp [hx0_eq i hi], ?_⟩
          let r := J0.equivFin ⟨i, hi⟩
          have hr : (eJ r).val = i := congr_arg Subtype.val (J0.equivFin.symm_apply_apply _)
          have hmem_iff : i ∈ starSet S ↔ r ∈ S.val := by simp [starSet, hi, r]
          have hsgn_eq : sgnVal (starSet S) i = sgnVal S.val r := by
            by_cases hm : r ∈ S.val
            · simp [sgnVal, hm, hmem_iff.mpr hm]
            · simp [sgnVal, hm, mt hmem_iff.mp hm]
          have hu_r := hu_sgn r
          simp only [v0, hr, Pi.zero_apply, sub_zero] at hu_r
          rwa [hsgn_eq]
        · refine Or.inl ?_
          have hne := hx0_ne i hi
          have hmem_iff : i ∈ starSet S ↔ c i < v i ⬝ᵥ x0 := by simp [starSet, hi]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hnm : i ∉ starSet S := by rw [hmem_iff]; linarith
            simp [sgnVal, hnm]; linarith
          · have hm : i ∈ starSet S := hmem_iff.mpr hgt
            simp [sgnVal, hm]; linarith)
    refine ⟨x0 + t • u, (realizes_iff_sgnVal v c (starSet S) _).mpr fun i => ?_⟩
    have hti := ht i
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith
  let embedStar : Chamber v0 0 → Chamber v c :=
    fun S => ⟨starSet S, hstar_real S⟩
  let projStar : Chamber v c → Chamber v0 0 := fun Q =>
    ⟨Finset.univ.filter fun r : Fin J0.card => (eJ r).val ∈ Q.val, by
      obtain ⟨xQ, hxQ⟩ := Q.property
      refine ⟨xQ - x0, fun r => ?_⟩
      have hQ_i := hxQ (eJ r).val
      have h0_i := hx0_eq (eJ r).val (eJ r).property
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, v0, Pi.zero_apply,
        dotProduct_sub, h0_i] at hQ_i ⊢
      by_cases hm : (eJ r).val ∈ Q.val <;> simp only [hm, ↓reduceIte] at hQ_i ⊢ <;> linarith⟩
  have hproj_embed : ∀ S : Chamber v0 0, projStar (embedStar S) = S := by
    intro S
    apply Subtype.ext
    ext r
    simp only [projStar, embedStar, starSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hmem : (eJ r).val ∈ J0 := (eJ r).property
    simp only [hmem, ↓reduceDIte]
    have heq : J0.equivFin ⟨(eJ r).val, hmem⟩ = r := J0.equivFin.apply_symm_apply r
    rw [heq]
  have hembed_inj : Function.Injective embedStar :=
    Function.LeftInverse.injective hproj_embed
  have hsep_add : ∀ (Q : Chamber v c) (S : Chamber v0 0),
      sep Q (embedStar S) = sep Q (embedStar (projStar Q)) + sep (projStar Q) S := by
    intro Q S
    simp only [sep_eq_symmDiff]
    let D1 := Q.val ∆ (embedStar (projStar Q)).val
    let D2 := (embedStar (projStar Q)).val ∆ (embedStar S).val
    have hdisj : Disjoint D1 D2 := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      by_cases hiJ : i ∈ J0
      · have hm_eq : i ∈ (embedStar (projStar Q)).val ↔ i ∈ Q.val := by
          simp only [embedStar, starSet, projStar, Finset.mem_filter, Finset.mem_univ, true_and,
            hiJ, ↓reduceDIte]
          have : (eJ (J0.equivFin ⟨i, hiJ⟩)).val = i :=
            congr_arg Subtype.val (J0.equivFin.symm_apply_apply _)
          rw [this]
        simp [D1, Finset.mem_symmDiff, hm_eq] at hi1
      · have hm_eq : i ∈ (embedStar (projStar Q)).val ↔ i ∈ (embedStar S).val := by
          simp [embedStar, starSet, hiJ]
        simp [D2, Finset.mem_symmDiff, hm_eq] at hi2
    have hunion : Q.val ∆ (embedStar S).val = D1 ∪ D2 := by
      ext i
      by_cases hiJ : i ∈ J0
      · have hm_eq : i ∈ (embedStar (projStar Q)).val ↔ i ∈ Q.val := by
          simp only [embedStar, starSet, projStar, Finset.mem_filter, Finset.mem_univ, true_and,
            hiJ, ↓reduceDIte]
          have : (eJ (J0.equivFin ⟨i, hiJ⟩)).val = i :=
            congr_arg Subtype.val (J0.equivFin.symm_apply_apply _)
          rw [this]
        simp [D1, D2, Finset.mem_symmDiff, hm_eq]
      · have hm_eq : i ∈ (embedStar (projStar Q)).val ↔ i ∈ (embedStar S).val := by
          simp [embedStar, starSet, hiJ]
        simp [D1, D2, Finset.mem_symmDiff, hm_eq]
    have hcard_D2 : D2.card = ((projStar Q).val ∆ S.val).card := by
      refine Finset.card_bij (fun i hi => J0.equivFin ⟨i, by
        by_contra hniJ
        have hm_eq : i ∈ (embedStar (projStar Q)).val ↔ i ∈ (embedStar S).val := by
          simp [embedStar, starSet, hniJ]
        simp [D2, Finset.mem_symmDiff, hm_eq] at hi⟩) ?_ ?_ ?_
      · intro i hi
        have hiJ : i ∈ J0 := by
          by_contra hniJ
          have hm_eq : i ∈ (embedStar (projStar Q)).val ↔ i ∈ (embedStar S).val := by
            simp [embedStar, starSet, hniJ]
          simp [D2, Finset.mem_symmDiff, hm_eq] at hi
        simpa [D2, embedStar, starSet, hiJ, Finset.mem_symmDiff] using hi
      · intro i1 hi1 i2 hi2 heq
        have hsub := J0.equivFin.injective heq
        exact congrArg Subtype.val hsub
      · intro r hr
        refine ⟨(eJ r).val, ?_, ?_⟩
        · have hm : (eJ r).val ∈ J0 := (eJ r).property
          have heq : J0.equivFin ⟨(eJ r).val, hm⟩ = r := J0.equivFin.apply_symm_apply r
          simpa [D2, embedStar, starSet, hm, heq, Finset.mem_symmDiff] using hr
        · exact J0.equivFin.apply_symm_apply r
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_D2]
  let W0 : Matrix (Chamber v0 0) (Chamber v0 0) (Polynomial ℤ) := Matrix.of fun S1 S2 =>
    ∑ Q : Chamber v c, if projStar Q = S2 then
      W (embedStar S1) Q * (X : Polynomial ℤ) ^ sep Q (embedStar S2)
    else 0
  refine ⟨W0, ?_⟩
  refine Matrix.ext fun S1 S => ?_
  simp only [W0, Matrix.mul_apply, Matrix.of_apply, varchenko, Matrix.smul_apply, Matrix.one_apply]
  have hsum : ∑ S2 : Chamber v0 0,
      (∑ Q : Chamber v c, if projStar Q = S2 then
        W (embedStar S1) Q * (X : Polynomial ℤ) ^ sep Q (embedStar S2) else 0) *
      (X : Polynomial ℤ) ^ sep S2 S =
      ∑ Q : Chamber v c, W (embedStar S1) Q * (X : Polynomial ℤ) ^ sep Q (embedStar S) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [Finset.sum_eq_single (projStar Q)]
    · simp only [↓reduceIte, mul_assoc, ← pow_add, ← hsep_add]
    · intro S2 _ hne; simp [hne.symm]
    · intro hnc; exact False.elim (hnc (Finset.mem_univ _))
  rw [hsum]
  have hw := congr_fun (congr_fun hW (embedStar S1)) (embedStar S)
  simp only [Matrix.mul_apply, varchenko, Matrix.smul_apply, Matrix.one_apply] at hw
  rw [hw]
  by_cases h : S1 = S
  · subst h; simp
  · have hne : embedStar S1 ≠ embedStar S := fun heq => h (hembed_inj heq)
    simp [h, hne]

/-! ### Part C: Uniform Central Reduction, Generic Perturbation & Degree Contradiction -/

lemma det_congr_equiv {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [CommRing R] (e : α ≃ β) (M : Matrix β β R) :
    (Matrix.of fun i j : α => M (e i) (e j)).det = M.det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  refine Fintype.sum_equiv (Equiv.permCongr e) _ _ fun σ => ?_
  rw [Equiv.Perm.sign_permCongr e σ]
  congr 1
  refine Fintype.prod_equiv e _ _ fun i => ?_
  simp [Equiv.permCongr_apply]

lemma card_le_of_linearIndependent :
    ∀ (r k : ℕ) (f : Fin k → Point r), LinearIndependent ℝ f → k ≤ r
  | r, 0, _, _ => Nat.zero_le r
  | 0, _ + 1, f, hli => False.elim (hli.ne_zero 0 (Subsingleton.elim _ _))
  | r + 1, k + 1, f, hli => by
      obtain ⟨p, hp⟩ := exists_pivot (hli.ne_zero 0)
      let e : Unit ⊕ Fin k ≃ Fin (k + 1) :=
        { toFun := Sum.elim (fun _ => 0) Fin.succ
          invFun := Fin.cases (Sum.inl ()) Sum.inr
          left_inv := fun x => by cases x <;> simp
          right_inv := fun x => by refine Fin.cases ?_ ?_ x <;> simp }
      have hli_sum : LinearIndependent ℝ
          (Sum.elim (fun _ : Unit => f 0) (fun i : Fin k => f i.succ)) := by
        have hcomp : Sum.elim (fun _ : Unit => f 0) (fun i : Fin k => f i.succ) = f ∘ e := by
          ext x; cases x <;> rfl
        rw [hcomp]
        exact hli.comp e e.injective
      have hli' := linearIndependent_restrictVec hp hli_sum
      exact Nat.succ_le_succ (card_le_of_linearIndependent r k _ hli')

lemma ker_zero_of_linearIndependent_dim :
    ∀ (r : ℕ) (f : Fin r → Point r),
      LinearIndependent ℝ f →
      ∀ u : Point r, (∀ i : Fin r, f i ⬝ᵥ u = 0) → u = 0
  | 0, _, _, u, _ => Subsingleton.elim u 0
  | r + 1, f, hli, u, hu => by
      obtain ⟨p, hp⟩ := exists_pivot (hli.ne_zero 0)
      let e : Unit ⊕ Fin r ≃ Fin (r + 1) :=
        { toFun := Sum.elim (fun _ => 0) Fin.succ
          invFun := Fin.cases (Sum.inl ()) Sum.inr
          left_inv := fun x => by cases x <;> simp
          right_inv := fun x => by refine Fin.cases ?_ ?_ x <;> simp }
      have hli_sum : LinearIndependent ℝ
          (Sum.elim (fun _ : Unit => f 0) (fun i : Fin r => f i.succ)) := by
        have hcomp : Sum.elim (fun _ : Unit => f 0) (fun i : Fin r => f i.succ) = f ∘ e := by
          ext x; cases x <;> rfl
        rw [hcomp]
        exact hli.comp e e.injective
      have hli' := linearIndependent_restrictVec hp hli_sum
      have hu' : ∀ j : Fin r, restrictVec (f 0) p (f j.succ) ⬝ᵥ projPoint p u = 0 := by
        intro j
        have hsub := dot_lift_sub 0 hp (f j.succ) 0 (projPoint p u)
        rw [lift_proj hp (hu 0)] at hsub
        have hj := hu j.succ
        simp [restrictConst] at hsub
        linarith
      have hp0 : projPoint p u = 0 := ker_zero_of_linearIndependent_dim r _ hli' _ hu'
      have hlp : liftPoint (f 0) 0 p (projPoint p u) = u := lift_proj hp (hu 0)
      rw [hp0] at hlp
      rw [← hlp]
      ext i
      refine Fin.succAboveCases p ?_ ?_ i
      · simp [liftPoint]
      · intro j; simp [liftPoint]

/-- Simultaneous avoidance of finitely many linear forms outside a common kernel. -/
lemma exists_ker_avoid {d r' : ℕ} (f : Fin r' → Point d) :
    ∀ {q : ℕ} (g : Fin q → Point d),
      (∀ l : Fin q, ∃ u : Point d, (∀ j : Fin r', f j ⬝ᵥ u = 0) ∧ g l ⬝ᵥ u ≠ 0) →
      ∃ dir : Point d, (∀ j : Fin r', f j ⬝ᵥ dir = 0) ∧ ∀ l : Fin q, g l ⬝ᵥ dir ≠ 0
  | 0, _, _ => ⟨0, fun _ => by simp, fun l => Fin.elim0 l⟩
  | q + 1, g, hg => by
      obtain ⟨dir0, hker0, hne0⟩ := exists_ker_avoid f
        (fun l : Fin q => g l.castSucc) (fun l => hg l.castSucc)
      by_cases hlast : g (Fin.last q) ⬝ᵥ dir0 ≠ 0
      · exact ⟨dir0, hker0, Fin.lastCases hlast hne0⟩
      · push Not at hlast
        obtain ⟨u1, hu1_ker, hu1_ne⟩ := hg (Fin.last q)
        let sgn : Fin q → ℝ := fun l => if 0 < g l.castSucc ⬝ᵥ dir0 then 1 else -1
        have hsgn_pos : ∀ l : Fin q, 0 < sgn l * (g l.castSucc ⬝ᵥ dir0) := by
          intro l
          rcases lt_or_gt_of_ne (hne0 l) with hlt | hgt
          · have hng : ¬ (0 < g l.castSucc ⬝ᵥ dir0) := not_lt.mpr hlt.le
            simp [sgn, hng]; linarith
          · simp [sgn, hgt]
        obtain ⟨t, ht_pos, ht⟩ := exists_pos_eps_strict
          (fun l : Fin q => sgn l * (g l.castSucc ⬝ᵥ dir0))
          (fun l : Fin q => sgn l * (g l.castSucc ⬝ᵥ u1))
          (fun l => Or.inl (hsgn_pos l))
        refine ⟨dir0 + t • u1, ?_, Fin.lastCases ?_ ?_⟩
        · intro j
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hker0 j, hu1_ker j]
          ring
        · intro heq
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hlast, zero_add] at heq
          rcases mul_eq_zero.mp heq with rfl | h0
          · exact lt_irrefl 0 ht_pos
          · exact hu1_ne h0
        · intro l heq
          have htl := ht l
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at heq
          have hzero : sgn l * (g l.castSucc ⬝ᵥ dir0) +
              t * (sgn l * (g l.castSucc ⬝ᵥ u1)) = 0 := by
            calc sgn l * (g l.castSucc ⬝ᵥ dir0) + t * (sgn l * (g l.castSucc ⬝ᵥ u1))
                = sgn l * (g l.castSucc ⬝ᵥ dir0 + t * (g l.castSucc ⬝ᵥ u1)) := by ring
              _ = 0 := by rw [heq, mul_zero]
          linarith

def IsUniform (r : ℕ) {d N : ℕ} (w : Fin N → Point d) : Prop :=
  ∀ K : Finset (Fin N), K.card ≤ r → LinearIndependent ℝ (fun k : K => w k.val)

def IsGeneric (r : ℕ) {d N : ℕ} (w : Fin N → Point d) (δ : Fin N → ℝ) : Prop :=
  ∀ I : Finset (Fin N), (∃ x : Point d, ∀ i ∈ I, w i ⬝ᵥ x = δ i) → I.card ≤ r

lemma semigeneral_of_uniform_generic {r d N : ℕ} {w : Fin N → Point d} {δ : Fin N → ℝ}
    (hU : IsUniform r w) (hG : IsGeneric r w δ) : semigeneral w δ :=
  fun I hI => hU I (hG I hI)

lemma isUniform_perm {r d N : ℕ} {w : Fin N → Point d} (hU : IsUniform r w)
    (σ : Equiv.Perm (Fin N)) : IsUniform r (w ∘ σ) := by
  intro K hK
  let K' : Finset (Fin N) := K.map σ.toEmbedding
  have hK' : K'.card ≤ r := by simpa [K'] using hK
  have hli := hU K' hK'
  let emb : K ↪ K' :=
    { toFun := fun k => ⟨σ k.val, Finset.mem_map.mpr ⟨k.val, k.property, rfl⟩⟩
      inj' := fun a b hab => Subtype.ext (σ.injective (congrArg Subtype.val hab)) }
  exact hli.comp emb emb.injective

lemma isGeneric_perm {r d N : ℕ} {w : Fin N → Point d} {δ : Fin N → ℝ}
    (hG : IsGeneric r w δ) (σ : Equiv.Perm (Fin N)) : IsGeneric r (w ∘ σ) (δ ∘ σ) := by
  intro I ⟨x, hx⟩
  let I' : Finset (Fin N) := I.map σ.toEmbedding
  have hI' : ∃ x : Point d, ∀ j ∈ I', w j ⬝ᵥ x = δ j := by
    refine ⟨x, fun j hj => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact hx i hi
  simpa [I'] using hG I' hI'

lemma isUniform_init {r d n : ℕ} {w : Fin (n + 1) → Point d} (hU : IsUniform r w) :
    IsUniform r (fun i : Fin n => w i.castSucc) := by
  intro K hK
  let K' : Finset (Fin (n + 1)) := K.map Fin.castSuccEmb
  have hli := hU K' (by simpa [K'] using hK)
  let emb : K ↪ K' :=
    { toFun := fun k => ⟨k.val.castSucc, Finset.mem_map.mpr ⟨k.val, k.property, rfl⟩⟩
      inj' := fun a b hab => Subtype.ext (Fin.castSucc_inj.mp (congrArg Subtype.val hab)) }
  exact hli.comp emb emb.injective

lemma isGeneric_init {r d n : ℕ} {w : Fin (n + 1) → Point d} {δ : Fin (n + 1) → ℝ}
    (hG : IsGeneric r w δ) :
    IsGeneric r (fun i : Fin n => w i.castSucc) (fun i : Fin n => δ i.castSucc) := by
  intro I ⟨x, hx⟩
  let I' : Finset (Fin (n + 1)) := I.map Fin.castSuccEmb
  have hI' : ∃ x : Point d, ∀ j ∈ I', w j ⬝ᵥ x = δ j := by
    refine ⟨x, fun j hj => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
    exact hx i hi
  simpa [I'] using hG I' hI'

lemma isUniform_restrict {r' d n : ℕ} {w : Fin (n + 1) → Point (d + 1)}
    (hU : IsUniform (r' + 1) w) {p : Fin (d + 1)} (hp : w (Fin.last n) p ≠ 0) :
    IsUniform r' (fun i : Fin n => restrictVec (w (Fin.last n)) p (w i.castSucc)) := by
  intro K hK
  let K_full : Finset (Fin (n + 1)) := insert (Fin.last n) (K.map Fin.castSuccEmb)
  have hnot : Fin.last n ∉ K.map Fin.castSuccEmb := notMem_liftMinusSet_last K
  have hcard : K_full.card ≤ r' + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
    omega
  have hli_full := hU K_full hcard
  have hsum_li : LinearIndependent ℝ
      (Sum.elim (fun _ : Unit => w (Fin.last n)) (fun i : K => w i.val.castSucc)) := by
    let emb : Unit ⊕ K ↪ K_full :=
      { toFun := Sum.elim
          (fun _ => ⟨Fin.last n, Finset.mem_insert_self _ _⟩)
          (fun i => ⟨i.val.castSucc,
            Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩)⟩)
        inj' := fun a b hab => by
          rcases a with ⟨⟩ | ia <;> rcases b with ⟨⟩ | ib
          · rfl
          · exfalso; exact (Fin.castSucc_ne_last ib.val) (congrArg Subtype.val hab).symm
          · exfalso; exact (Fin.castSucc_ne_last ia.val) (congrArg Subtype.val hab)
          · congr 1; exact Subtype.ext (Fin.castSucc_inj.mp (congrArg Subtype.val hab)) }
    have hcomp : Sum.elim (fun _ : Unit => w (Fin.last n)) (fun i : K => w i.val.castSucc) =
        (fun z : K_full => w z.val) ∘ emb := by
      funext z; rcases z with ⟨⟩ | i <;> rfl
    rw [hcomp]
    exact hli_full.comp emb emb.injective
  exact linearIndependent_restrictVec hp hsum_li

lemma isGeneric_restrict {r' d n : ℕ} {w : Fin (n + 1) → Point (d + 1)} {δ : Fin (n + 1) → ℝ}
    (hG : IsGeneric (r' + 1) w δ) {p : Fin (d + 1)} (hp : w (Fin.last n) p ≠ 0) :
    IsGeneric r'
      (fun i : Fin n => restrictVec (w (Fin.last n)) p (w i.castSucc))
      (fun i : Fin n => restrictConst (w (Fin.last n)) (δ (Fin.last n)) p
        (w i.castSucc) (δ i.castSucc)) := by
  intro I ⟨y, hy⟩
  let x := liftPoint (w (Fin.last n)) (δ (Fin.last n)) p y
  let I_full : Finset (Fin (n + 1)) := insert (Fin.last n) (I.map Fin.castSuccEmb)
  have hI_full : ∃ x0 : Point (d + 1), ∀ k ∈ I_full, w k ⬝ᵥ x0 = δ k := by
    refine ⟨x, fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hj
    · exact v0_dot_lift (δ (Fin.last n)) hp y
    · obtain ⟨i, hiI, rfl⟩ := Finset.mem_map.mp hj
      have hsub := dot_lift_sub (δ (Fin.last n)) hp (w i.castSucc) (δ i.castSucc) y
      have hyi := hy i hiI
      rw [Fin.castSuccEmb_apply]
      change w i.castSucc ⬝ᵥ liftPoint (w (Fin.last n)) (δ (Fin.last n)) p y = δ i.castSucc
      linarith
  have hle := hG I_full hI_full
  have hnot : Fin.last n ∉ I.map Fin.castSuccEmb := notMem_liftMinusSet_last I
  rw [Finset.card_insert_of_notMem hnot, Finset.card_map] at hle
  omega

/-- Generic perturbation offset construction for any uniform family in `Point r` (`1 ≤ r`). -/
lemma exists_generic_offsets {r : ℕ} (hr : 1 ≤ r) :
    ∀ (N : ℕ) (w : Fin N → Point r), IsUniform r w → ∃ δ : Fin N → ℝ, IsGeneric r w δ
  | 0, w, _ =>
      ⟨Fin.elim0, fun I _ => by
        have hI : I = ∅ := Finset.eq_empty_of_isEmpty I
        simp [hI]⟩
  | n + 1, w, hU => by
      let w' : Fin n → Point r := fun i => w i.castSucc
      let wh : Point r := w (Fin.last n)
      have hU' : IsUniform r w' := isUniform_init hU
      obtain ⟨δ', hG'⟩ := exists_generic_offsets hr n w' hU'
      let Feas : Finset (Fin n) → Prop :=
        fun S => S.card = r ∧ ∃ x : Point r, ∀ i ∈ S, w' i ⬝ᵥ x = δ' i
      let Subs : Finset (Finset (Fin n)) := Finset.univ.filter Feas
      let ptOf : (S : Finset (Fin n)) → Feas S → Point r := fun _ hS => Classical.choose hS.2
      let vals : Finset ℝ :=
        insert 0 (Subs.attach.image fun S => wh ⬝ᵥ ptOf S.val (Finset.mem_filter.mp S.property).2)
      let δh : ℝ := vals.max' (Finset.insert_nonempty _ _) + 1
      refine ⟨appendLast δ' δh, ?_⟩
      intro I ⟨x, hx⟩
      let I' : Finset (Fin n) := truncSet I
      have hx' : ∀ i ∈ I', w' i ⬝ᵥ x = δ' i := by
        intro i hi
        have hm : i.castSucc ∈ I := (Finset.mem_filter.mp hi).2
        simpa [w', appendLast_castSucc] using hx i.castSucc hm
      have hcard' : I'.card ≤ r := hG' I' ⟨x, hx'⟩
      by_cases hlast : Fin.last n ∈ I
      · have hI_eq : I = liftPlusSet I' := (liftPlusSet_truncSet hlast).symm
        have hnot_I' : Fin.last n ∉ I'.map Fin.castSuccEmb := notMem_liftMinusSet_last I'
        have hcard_I : I.card = I'.card + 1 := by
          rw [hI_eq]
          exact (Finset.card_insert_of_notMem hnot_I').trans (by rw [Finset.card_map])
        have hne_r : I'.card ≠ r := by
          intro heqr
          have hFeas : Feas I' := ⟨heqr, x, hx'⟩
          have hmemS : I' ∈ Subs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFeas⟩
          let xS := ptOf I' hFeas
          have hxS : ∀ i ∈ I', w' i ⬝ᵥ xS = δ' i := Classical.choose_spec hFeas.2
          let eI : Fin r ≃ I' := (Fintype.equivFinOfCardEq ((Fintype.card_coe I').trans heqr)).symm
          have hli_I' : LinearIndependent ℝ (fun j : Fin r => w' (eI j).val) := by
            have h1 := hU' I' (le_of_eq heqr)
            exact h1.comp eI eI.injective
          have hdiff : x - xS = 0 := by
            refine ker_zero_of_linearIndependent_dim r (fun j => w' (eI j).val) hli_I' (x - xS) ?_
            intro j
            rw [dotProduct_sub, hx' (eI j).val (eI j).property, hxS (eI j).val (eI j).property,
              sub_self]
          have hxxS : x = xS := sub_eq_zero.mp hdiff
          have hwh_eq : wh ⬝ᵥ x = δh := by
            simpa [wh, appendLast_last] using hx (Fin.last n) hlast
          have hmem_val : wh ⬝ᵥ xS ∈ vals := by
            refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_)
            exact ⟨⟨I', hmemS⟩, Finset.mem_attach _ _, rfl⟩
          have hle_max : wh ⬝ᵥ xS ≤ vals.max' (Finset.insert_nonempty _ _) :=
            Finset.le_max' vals _ hmem_val
          rw [hxxS] at hwh_eq
          dsimp only [δh] at hwh_eq
          linarith
        omega
      · have hI_eq : I = liftMinusSet I' := (liftMinusSet_truncSet hlast).symm
        have hcard_I : I.card = I'.card := by
          rw [hI_eq]; exact Finset.card_map _
        omega

/-! ### Binomial Sum Helpers & Exact Chamber / Adjacency Counts -/

def binomSum (m s : ℕ) : ℕ := ∑ k ∈ Finset.range (s + 1), m.choose k

lemma binomSum_zero_left (s : ℕ) : binomSum 0 s = 1 := by
  unfold binomSum
  rw [Finset.sum_range_succ']
  simp

lemma binomSum_zero_right (m : ℕ) : binomSum m 0 = 1 := by
  simp [binomSum]

lemma binomSum_pascal (m s : ℕ) :
    binomSum (m + 1) (s + 1) = binomSum m (s + 1) + binomSum m s := by
  unfold binomSum
  rw [Finset.sum_range_succ' _ (s + 1), Finset.sum_range_succ' _ (s + 1)]
  simp only [Nat.choose_zero_right, Nat.choose_succ_succ, Finset.sum_add_distrib,
    Nat.succ_eq_add_one]
  omega

lemma binomSum_double (m s : ℕ) :
    binomSum (m + 1) (s + 1) = 2 * binomSum m s + m.choose (s + 1) := by
  rw [binomSum_pascal]
  unfold binomSum
  have h : ∑ k ∈ Finset.range (s + 1 + 1), m.choose k =
      (∑ k ∈ Finset.range (s + 1), m.choose k) + m.choose (s + 1) :=
    Finset.sum_range_succ (fun k => m.choose k) (s + 1)
  omega

lemma choose_absorb : ∀ (n r : ℕ), (r + 1) * (n + 1).choose (r + 1) = (n + 1) * n.choose r
  | 0, 0 => by simp
  | 0, r + 1 => by
      rw [Nat.choose_eq_zero_of_lt (by omega : 1 < r + 2),
        Nat.choose_eq_zero_of_lt (by omega : 0 < r + 1)]
      simp
  | n + 1, 0 => by simp
  | n + 1, r + 1 => by
      have ih1 := choose_absorb n (r + 1)
      have ih2 := choose_absorb n r
      calc (r + 2) * (n + 2).choose (r + 2)
          = (r + 2) * ((n + 1).choose (r + 1) + (n + 1).choose (r + 2)) := by
              rw [Nat.choose_succ_succ]
        _ = (r + 1) * (n + 1).choose (r + 1) + (n + 1).choose (r + 1) +
            (r + 2) * (n + 1).choose (r + 2) := by ring
        _ = (n + 1) * n.choose r + (n + 1).choose (r + 1) + (n + 1) * n.choose (r + 1) := by
              rw [ih2, ih1]
        _ = (n + 1) * (n.choose r + n.choose (r + 1)) + (n + 1).choose (r + 1) := by ring
        _ = (n + 1) * (n + 1).choose (r + 1) + (n + 1).choose (r + 1) := by
              rw [← Nat.choose_succ_succ]
        _ = (n + 2) * (n + 1).choose (r + 1) := by ring

lemma card_chamber_uniform_generic :
    ∀ (r N : ℕ) (w : Fin N → Point r) (δ : Fin N → ℝ),
      IsUniform r w → IsGeneric r w δ →
      Fintype.card (Chamber w δ) = binomSum N r
  | 0, N, w, δ, _, hG => by
      rw [binomSum_zero_right]
      have hδ_ne : ∀ i : Fin N, δ i ≠ 0 := by
        intro i hi0
        have h1 : ({i} : Finset (Fin N)).card ≤ 0 := by
          refine hG {i} ⟨0, fun j hj => ?_⟩
          rw [Finset.mem_singleton.mp hj, hi0]
          simp
        simp at h1
      let S0 : Chamber w δ :=
        ⟨Finset.univ.filter fun i : Fin N => δ i < 0, 0, fun i => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, dotProduct_zero]
          by_cases h : δ i < 0
          · simp [h]
          · have hpos : 0 < δ i := lt_of_le_of_ne (not_lt.mp h) (hδ_ne i).symm
            simp [h, hpos]⟩
      have huniq : Unique (Chamber w δ) :=
        { default := S0
          uniq := fun P => Subtype.ext <| by
            obtain ⟨x, hx⟩ := P.property
            ext i
            have hi := hx i
            have hx0 : w i ⬝ᵥ x = 0 := by simp [Subsingleton.elim x 0]
            rw [hx0] at hi
            simp only [S0, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hp : i ∈ P.val
            · simp [hp] at hi ⊢; exact hi
            · simp [hp] at hi ⊢; linarith }
      exact Fintype.card_unique
  | r + 1, 0, w, δ, _, _ => by
      rw [binomSum_zero_left]
      have huniq : Unique (Chamber w δ) :=
        { default := ⟨∅, 0, fun i => Fin.elim0 i⟩
          uniq := fun P => Subtype.ext <| by ext i; exact Fin.elim0 i }
      exact Fintype.card_unique
  | r + 1, n + 1, w, δ, hU, hG => by
      let w' : Fin n → Point (r + 1) := fun i => w i.castSucc
      let δ' : Fin n → ℝ := fun i => δ i.castSucc
      let wh : Point (r + 1) := w (Fin.last n)
      let δh : ℝ := δ (Fin.last n)
      have hw_eq : w = appendLast w' wh := by
        ext i x; refine Fin.lastCases ?_ ?_ i <;> simp [w', wh, appendLast]
      have hδ_eq : δ = appendLast δ' δh := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [δ', δh, appendLast]
      have hwh_ne : wh ≠ 0 := by
        have hli := hU {Fin.last n} (by simp)
        exact hli.ne_zero ⟨Fin.last n, Finset.mem_singleton_self _⟩
      obtain ⟨p, hp⟩ := exists_pivot hwh_ne
      have hcard_eq : Fintype.card (Chamber w δ) =
          Fintype.card (Chamber (appendLast w' wh) (appendLast δ' δh)) := by
        rw [← hw_eq, ← hδ_eq]
      rw [hcard_eq, card_chamber_append w' δ' wh δh p hp]
      have ih1 := card_chamber_uniform_generic (r + 1) n w' δ'
        (isUniform_init hU) (isGeneric_init hG)
      have ih2 := card_chamber_uniform_generic r n
        (fun i => restrictVec wh p (w' i))
        (fun i => restrictConst wh δh p (w' i) (δ' i))
        (isUniform_restrict hU hp) (isGeneric_restrict hG hp)
      rw [ih1, ih2, binomSum_pascal]

/-- Explicit 2-chamber structure of any loopless central arrangement in `Point 1`. -/
def centralDimOneToFun {N : ℕ} (w : Fin N → Point 1) (hw : ∀ i, w i 0 ≠ 0) (k : Fin 2) :
    Chamber w 0 :=
  if k.val = 0 then
    ⟨Finset.univ.filter fun i : Fin N => 0 < w i 0, fun _ => 1, fun i => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply,
        dotProduct, Fin.sum_univ_one, mul_one]
      by_cases h : 0 < w i 0
      · simp [h]
      · have hlt : w i 0 < 0 := lt_of_le_of_ne (not_lt.mp h) (hw i)
        simp [h, hlt]⟩
  else
    ⟨Finset.univ.filter fun i : Fin N => w i 0 < 0, fun _ => -1, fun i => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply,
        dotProduct, Fin.sum_univ_one, mul_neg, mul_one]
      by_cases h : w i 0 < 0
      · simp [h]
      · have hgt : 0 < w i 0 := lt_of_le_of_ne (not_lt.mp h) (hw i).symm
        simp [h]; linarith⟩

def centralDimOneInvFun {N : ℕ} (hN : 1 ≤ N) (w : Fin N → Point 1) (S : Chamber w 0) : Fin 2 :=
  if (⟨0, hN⟩ : Fin N) ∈ S.val then
    if 0 < w ⟨0, hN⟩ 0 then 0 else 1
  else
    if 0 < w ⟨0, hN⟩ 0 then 1 else 0

def centralDimOneEquiv {N : ℕ} (hN : 1 ≤ N) (w : Fin N → Point 1) (hw : ∀ i, w i 0 ≠ 0) :
    Fin 2 ≃ Chamber w 0 where
  toFun := centralDimOneToFun w hw
  invFun := centralDimOneInvFun hN w
  left_inv k := by
    fin_cases k
    · by_cases h0 : 0 < w ⟨0, hN⟩ 0 <;> simp [centralDimOneToFun, centralDimOneInvFun, h0]
    · by_cases h0 : 0 < w ⟨0, hN⟩ 0
      · have hnot : ¬ (w ⟨0, hN⟩ 0 < 0) := by linarith
        simp [centralDimOneToFun, centralDimOneInvFun, h0, hnot]
      · have hlt : w ⟨0, hN⟩ 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) (hw ⟨0, hN⟩)
        simp [centralDimOneToFun, centralDimOneInvFun, h0, hlt]
  right_inv S := by
    obtain ⟨x, hx⟩ := S.property
    have hx0_ne : x 0 ≠ 0 := by
      intro h0
      have hi := hx ⟨0, hN⟩
      simp [dotProduct, h0] at hi
    have hS_eq : S.val = if 0 < x 0 then
        Finset.univ.filter (fun i : Fin N => 0 < w i 0)
      else Finset.univ.filter (fun i : Fin N => w i 0 < 0) := by
      ext i
      have hi := hx i
      simp only [Pi.zero_apply, dotProduct, Fin.sum_univ_one] at hi
      rcases lt_or_gt_of_ne hx0_ne with hxneg | hxpos
      · have hn : ¬ (0 < x 0) := by linarith
        simp only [hn, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hm : i ∈ S.val
        · simp [hm] at hi ⊢; nlinarith
        · simp [hm] at hi ⊢; nlinarith
      · simp only [hxpos, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hm : i ∈ S.val
        · simp [hm] at hi ⊢; nlinarith
        · simp [hm] at hi ⊢; nlinarith
    rcases lt_or_gt_of_ne hx0_ne with hxneg | hxpos
    · have hn : ¬ (0 < x 0) := by linarith
      have h0mem : (⟨0, hN⟩ : Fin N) ∈ S.val ↔ w ⟨0, hN⟩ 0 < 0 := by
        rw [hS_eq]; simp [hn]
      have hinv1 : centralDimOneInvFun hN w S = 1 := by
        unfold centralDimOneInvFun
        by_cases hw0 : 0 < w ⟨0, hN⟩ 0
        · have hnotm : (⟨0, hN⟩ : Fin N) ∉ S.val := by rw [h0mem]; linarith
          simp [hnotm, hw0]
        · have hlt : w ⟨0, hN⟩ 0 < 0 := lt_of_le_of_ne (not_lt.mp hw0) (hw ⟨0, hN⟩)
          have hm : (⟨0, hN⟩ : Fin N) ∈ S.val := h0mem.mpr hlt
          simp [hm, hw0]
      rw [hinv1]
      apply Subtype.ext
      simp [centralDimOneToFun, hS_eq, hn]
    · have h0mem : (⟨0, hN⟩ : Fin N) ∈ S.val ↔ 0 < w ⟨0, hN⟩ 0 := by
        rw [hS_eq]; simp [hxpos]
      have hinv0 : centralDimOneInvFun hN w S = 0 := by
        unfold centralDimOneInvFun
        by_cases hw0 : 0 < w ⟨0, hN⟩ 0
        · have hm : (⟨0, hN⟩ : Fin N) ∈ S.val := h0mem.mpr hw0
          simp [hm, hw0]
        · have hnotm : (⟨0, hN⟩ : Fin N) ∉ S.val := by rwa [h0mem]
          simp [hnotm, hw0]
      rw [hinv0]
      apply Subtype.ext
      simp [centralDimOneToFun, hS_eq, hxpos]

lemma card_chamber_uniform_central :
    ∀ (r' n : ℕ) (w : Fin (n + 1) → Point (r' + 1)),
      IsUniform (r' + 1) w →
      Fintype.card (Chamber w 0) = 2 * binomSum n r'
  | 0, n, w, hU => by
      rw [binomSum_zero_right, mul_one]
      have hw : ∀ i : Fin (n + 1), w i 0 ≠ 0 := by
        intro i hi0
        have hli := hU {i} (by simp)
        refine hli.ne_zero ⟨i, Finset.mem_singleton_self i⟩ ?_
        ext j; fin_cases j; exact hi0
      exact (Fintype.card_congr (centralDimOneEquiv (Nat.succ_pos n) w hw)).symm.trans
        (Fintype.card_fin 2)
  | r' + 1, 0, w, hU => by
      rw [binomSum_zero_left, mul_one]
      have hw0_ne : w 0 ≠ 0 :=
        (hU {0} (by simp)).ne_zero ⟨0, Finset.mem_singleton_self 0⟩
      obtain ⟨p, hp⟩ := exists_pivot hw0_ne
      let u : Point (r' + 2) := (w 0 p) • Pi.single p 1
      have hdot_pos : 0 < w 0 ⬝ᵥ u := by
        change 0 < ∑ j : Fin (r' + 2), w 0 j * ((w 0 p) * (Pi.single p 1 : Point (r' + 2)) j)
        rw [Finset.sum_eq_single p]
        · simp only [Pi.single_eq_same, mul_one]; exact mul_self_pos.mpr hp
        · intro j _ hne; simp [Pi.single_eq_of_ne hne]
        · intro hnc; exact False.elim (hnc (Finset.mem_univ p))
      let eTo : Bool → Chamber w 0 := fun b =>
        if b then
          ⟨{0}, u, fun i => by fin_cases i; simp [hdot_pos]⟩
        else
          ⟨∅, -u, fun i => by fin_cases i; simp [dotProduct_neg, hdot_pos]⟩
      let e : Bool ≃ Chamber w 0 :=
        { toFun := eTo
          invFun := fun S => 0 ∈ S.val
          left_inv := fun b => by cases b <;> simp [eTo]
          right_inv := fun S => Subtype.ext <| by
            by_cases h0 : (0 : Fin 1) ∈ S.val
            · change (eTo (0 ∈ S.val)).val = S.val
              simp only [h0, eTo]
              ext i; fin_cases i; simp [h0]
            · change (eTo (0 ∈ S.val)).val = S.val
              simp only [h0, eTo]
              ext i; fin_cases i; simp [h0] }
      exact (Fintype.card_congr e).symm.trans Fintype.card_bool
  | r' + 1, n + 1, w, hU => by
      let w' : Fin (n + 1) → Point (r' + 2) := fun i => w i.castSucc
      let wh : Point (r' + 2) := w (Fin.last (n + 1))
      have hw_eq : w = appendLast w' wh := by
        ext i x; refine Fin.lastCases ?_ ?_ i <;> simp [w', wh, appendLast]
      have hc0_eq : (0 : Fin (n + 2) → ℝ) = appendLast (0 : Fin (n + 1) → ℝ) 0 := by
        ext i; refine Fin.lastCases ?_ ?_ i <;> simp [appendLast]
      have hwh_ne : wh ≠ 0 :=
        (hU {Fin.last (n + 1)} (by simp)).ne_zero ⟨_, Finset.mem_singleton_self _⟩
      obtain ⟨p, hp⟩ := exists_pivot hwh_ne
      have hrc0 : (fun i : Fin (n + 1) =>
          restrictConst wh 0 p (w' i) ((0 : Fin (n + 1) → ℝ) i)) = 0 := by
        ext i; simp [restrictConst]
      have hcard_eq : Fintype.card (Chamber w 0) =
          Fintype.card (Chamber (appendLast w' wh) (appendLast (0 : Fin (n + 1) → ℝ) 0)) := by
        rw [← hw_eq, ← hc0_eq]
      rw [hcard_eq, card_chamber_append w' 0 wh 0 p hp, hrc0]
      have ih1 := card_chamber_uniform_central (r' + 1) n w' (isUniform_init hU)
      have ih2 := card_chamber_uniform_central r' n
        (fun i => restrictVec wh p (w' i)) (isUniform_restrict hU hp)
      rw [ih1, ih2, binomSum_pascal]
      ring

/-- Partition of `adjPairs` by the unique separating hyperplane index `i`. -/
lemma adjPairs_eq_sum_fibers {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) :
    adjPairs v c = ∑ i : Fin m,
      (Finset.univ.filter fun pq : Chamber v c × Chamber v c => pq.1.val ∆ pq.2.val = {i}).card := by
  unfold adjPairs
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun pq _ => ?_
  rw [sep_eq_symmDiff]
  by_cases h1 : (pq.1.val ∆ pq.2.val).card = 1
  · obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp h1
    rw [if_pos h1, hi0]
    rw [Finset.sum_eq_single i0]
    · simp
    · intro i _ hne
      have hns : ({i0} : Finset (Fin m)) ≠ {i} := by simp [hne.symm]
      simp [hns]
    · intro hnc; exact False.elim (hnc (Finset.mem_univ i0))
  · rw [if_neg h1]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have hns : pq.1.val ∆ pq.2.val ≠ {i} := fun heq => h1 (by rw [heq]; simp)
    simp [hns]

/-- Reindexing chambers under a permutation of hyperplane indices. -/
def permChamberToFun {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (S : Chamber v c) : Chamber (v ∘ σ) (c ∘ σ) :=
  ⟨Finset.univ.filter fun j : Fin m => σ j ∈ S.val, by
    obtain ⟨x, hx⟩ := S.property
    refine ⟨x, fun j => ?_⟩
    simpa [Finset.mem_filter] using hx (σ j)⟩

def permChamber {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    Chamber v c ≃ Chamber (v ∘ σ) (c ∘ σ) where
  toFun := permChamberToFun v c σ
  invFun T :=
    ⟨Finset.univ.filter fun i : Fin m => σ.symm i ∈ T.val, by
      obtain ⟨x, hx⟩ := T.property
      refine ⟨x, fun i => ?_⟩
      have h := hx (σ.symm i)
      simpa [Finset.mem_filter] using h⟩
  left_inv S := Subtype.ext <| by ext i; simp [permChamberToFun]
  right_inv T := Subtype.ext <| by ext j; simp [permChamberToFun]

lemma adjFiber_perm_card {d m : ℕ} (v : Fin m → Point d) (c : Fin m → ℝ)
    (σ : Equiv.Perm (Fin m)) (j0 : Fin m) :
    (Finset.univ.filter fun pq : Chamber v c × Chamber v c =>
      pq.1.val ∆ pq.2.val = {σ j0}).card =
    (Finset.univ.filter fun pq : Chamber (v ∘ σ) (c ∘ σ) × Chamber (v ∘ σ) (c ∘ σ) =>
      pq.1.val ∆ pq.2.val = {j0}).card := by
  let e := permChamber v c σ
  have he_val : ∀ P : Chamber v c, (e P).val = Finset.univ.filter fun j => σ j ∈ P.val :=
    fun _ => rfl
  have hsymm : ∀ P Q : Chamber v c,
      P.val ∆ Q.val = {σ j0} ↔ (e P).val ∆ (e Q).val = {j0} := by
    intro P Q
    constructor
    · intro h
      ext j
      have hj : σ j ∈ P.val ∆ Q.val ↔ σ j = σ j0 := by rw [h, Finset.mem_singleton]
      rw [he_val, he_val]
      simpa [Finset.mem_symmDiff, σ.injective.eq_iff] using hj
    · intro h
      ext i
      have hi : σ.symm i ∈ (e P).val ∆ (e Q).val ↔ σ.symm i = j0 := by
        rw [h, Finset.mem_singleton]
      have hmem : σ.symm i ∈ (e P).val ∆ (e Q).val ↔ i ∈ P.val ∆ Q.val := by
        rw [he_val, he_val]
        simp [Finset.mem_symmDiff]
      rw [Finset.mem_singleton, ← hmem, hi]
      exact ⟨fun h1 => by rw [← h1, σ.apply_symm_apply], fun h1 => by rw [h1, σ.symm_apply_apply]⟩
  refine Finset.card_bij (fun pq _ => (e pq.1, e pq.2)) ?_ ?_ ?_
  · intro pq hpq
    have h1 := (Finset.mem_filter.mp hpq).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsymm pq.1 pq.2).mp h1⟩
  · intro pq1 _ pq2 _ heq
    exact Prod.ext (e.injective (Prod.mk.inj heq).1) (e.injective (Prod.mk.inj heq).2)
  · intro pq' hpq'
    refine ⟨(e.symm pq'.1, e.symm pq'.2), ?_, by simp⟩
    have h1 := (Finset.mem_filter.mp hpq').2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsymm _ _).mpr ?_⟩
    simpa using h1

/-- Exact size of the `{Fin.last n}` adjacency fiber via `equivZeroH`. -/
lemma adjFiber_last_card {d n : ℕ} (v' : Fin n → Point (d + 1)) (c' : Fin n → ℝ)
    (vh : Point (d + 1)) (ch : ℝ) {p : Fin (d + 1)} (hp : vh p ≠ 0) :
    (Finset.univ.filter fun pq :
      Chamber (appendLast v' vh) (appendLast c' ch) ×
      Chamber (appendLast v' vh) (appendLast c' ch) =>
        pq.1.val ∆ pq.2.val = {Fin.last n}).card =
    2 * Fintype.card (Chamber (fun i => restrictVec vh p (v' i))
                              (fun i => restrictConst vh ch p (v' i) (c' i))) := by
  let C := Chamber (appendLast v' vh) (appendLast c' ch)
  let CZero := {R : Chamber v' c' // HasPlus v' c' vh ch R ∧ HasMinus v' c' vh ch R}
  let mkPlus : CZero → C := fun R => equivSplit4ToFun v' c' vh ch (.inl (.inr R))
  let mkMinus : CZero → C := fun R => equivSplit4ToFun v' c' vh ch (.inr (.inl R))
  have hSym_pm : ∀ R : CZero, (mkPlus R).val ∆ (mkMinus R).val = {Fin.last n} := by
    intro R
    change liftPlusSet R.val.val ∆ liftMinusSet R.val.val = {Fin.last n}
    ext k
    refine Fin.lastCases ?_ ?_ k
    · simp [Finset.mem_symmDiff, mem_liftPlusSet_last, notMem_liftMinusSet_last]
    · intro j
      simp [Finset.mem_symmDiff, mem_liftPlusSet_castSucc, mem_liftMinusSet_castSucc,
        Fin.castSucc_ne_last]
  have hSym_mp : ∀ R : CZero, (mkMinus R).val ∆ (mkPlus R).val = {Fin.last n} := by
    intro R; rw [symmDiff_comm]; exact hSym_pm R
  let Fib := Finset.univ.filter fun pq : C × C => pq.1.val ∆ pq.2.val = {Fin.last n}
  have hcard_eq : Fib.card = Fintype.card (Bool × CZero) := by
    rw [← Finset.card_univ]
    symm
    refine Finset.card_bij
      (fun bR _ => if bR.1 then (mkPlus bR.2, mkMinus bR.2) else (mkMinus bR.2, mkPlus bR.2))
      ?_ ?_ ?_
    · intro bR _
      rcases bR with ⟨b, R⟩
      cases b
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSym_mp R⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSym_pm R⟩
    · intro bR1 _ bR2 _ heq
      rcases bR1 with ⟨b1, R1⟩
      rcases bR2 with ⟨b2, R2⟩
      cases b1 <;> cases b2
      · have h1 : (mkMinus R1).val = (mkMinus R2).val := congrArg Subtype.val (Prod.mk.inj heq).1
        have ht := congrArg truncSet h1
        change truncSet (liftMinusSet R1.val.val) = truncSet (liftMinusSet R2.val.val) at ht
        rw [truncSet_liftMinusSet, truncSet_liftMinusSet] at ht
        exact Prod.ext rfl (Subtype.ext (Subtype.ext ht))
      · exfalso
        have h1 : (mkMinus R1).val = (mkPlus R2).val := congrArg Subtype.val (Prod.mk.inj heq).1
        have hm : Fin.last n ∈ (mkPlus R2).val := mem_liftPlusSet_last _
        rw [← h1] at hm
        exact notMem_liftMinusSet_last _ hm
      · exfalso
        have h1 : (mkPlus R1).val = (mkMinus R2).val := congrArg Subtype.val (Prod.mk.inj heq).1
        have hm : Fin.last n ∈ (mkPlus R1).val := mem_liftPlusSet_last _
        rw [h1] at hm
        exact notMem_liftMinusSet_last _ hm
      · have h1 : (mkPlus R1).val = (mkPlus R2).val := congrArg Subtype.val (Prod.mk.inj heq).1
        have ht := congrArg truncSet h1
        change truncSet (liftPlusSet R1.val.val) = truncSet (liftPlusSet R2.val.val) at ht
        rw [truncSet_liftPlusSet, truncSet_liftPlusSet] at ht
        exact Prod.ext rfl (Subtype.ext (Subtype.ext ht))
    · intro pq hpq
      rcases pq with ⟨P, Q⟩
      have hSym : P.val ∆ Q.val = {Fin.last n} := (Finset.mem_filter.mp hpq).2
      have htrunc_eq : truncSet P.val = truncSet Q.val := by
        ext j
        have hj : j.castSucc ∉ P.val ∆ Q.val := by
          rw [hSym, Finset.mem_singleton]; exact Fin.castSucc_ne_last j
        by_cases hpj : j.castSucc ∈ P.val <;> by_cases hqj : j.castSucc ∈ Q.val <;>
          simp [truncSet, Finset.mem_symmDiff, hpj, hqj] at hj ⊢
      have hlast_mem : Fin.last n ∈ P.val ∆ Q.val := by rw [hSym]; simp
      by_cases hPlast : Fin.last n ∈ P.val
      · have hQlast : Fin.last n ∉ Q.val := by
          intro hQ; simp [Finset.mem_symmDiff, hPlast, hQ] at hlast_mem
        obtain ⟨xP, hxP⟩ := P.property
        rw [← liftPlusSet_truncSet hPlast] at hxP
        have hP_pair := (realizes_appendLast_plus v' c' vh ch (truncSet P.val) xP).mp hxP
        obtain ⟨xQ, hxQ⟩ := Q.property
        rw [← liftMinusSet_truncSet hQlast, ← htrunc_eq] at hxQ
        have hQ_pair := (realizes_appendLast_minus v' c' vh ch (truncSet P.val) xQ).mp hxQ
        let R : CZero := ⟨⟨truncSet P.val, xP, hP_pair.1⟩, ⟨xP, hP_pair⟩, ⟨xQ, hQ_pair⟩⟩
        refine ⟨(true, R), Finset.mem_univ _, ?_⟩
        simp only [↓reduceIte]
        refine Prod.ext (Subtype.ext (liftPlusSet_truncSet hPlast)) (Subtype.ext ?_)
        change liftMinusSet (truncSet P.val) = Q.val
        rw [htrunc_eq, liftMinusSet_truncSet hQlast]
      · have hQlast : Fin.last n ∈ Q.val := by
          by_contra hQ; simp [Finset.mem_symmDiff, hPlast, hQ] at hlast_mem
        obtain ⟨xP, hxP⟩ := P.property
        rw [← liftMinusSet_truncSet hPlast] at hxP
        have hP_pair := (realizes_appendLast_minus v' c' vh ch (truncSet P.val) xP).mp hxP
        obtain ⟨xQ, hxQ⟩ := Q.property
        rw [← liftPlusSet_truncSet hQlast, ← htrunc_eq] at hxQ
        have hQ_pair := (realizes_appendLast_plus v' c' vh ch (truncSet P.val) xQ).mp hxQ
        let R : CZero := ⟨⟨truncSet P.val, xP, hP_pair.1⟩, ⟨xQ, hQ_pair⟩, ⟨xP, hP_pair⟩⟩
        refine ⟨(false, R), Finset.mem_univ _, ?_⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Prod.ext (Subtype.ext (liftMinusSet_truncSet hPlast)) (Subtype.ext ?_)
        change liftPlusSet (truncSet P.val) = Q.val
        rw [htrunc_eq, liftPlusSet_truncSet hQlast]
  rw [hcard_eq, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_congr (equivZeroH v' c' vh ch p hp)]

lemma adjPairs_uniform_generic {r0 n : ℕ} (w : Fin (n + 2) → Point (r0 + 2))
    (δ : Fin (n + 2) → ℝ) (hU : IsUniform (r0 + 2) w) (hG : IsGeneric (r0 + 2) w δ) :
    adjPairs w δ = 2 * (n + 2) * binomSum (n + 1) (r0 + 1) := by
  rw [adjPairs_eq_sum_fibers]
  have hfib : ∀ i : Fin (n + 2),
      (Finset.univ.filter fun pq : Chamber w δ × Chamber w δ =>
        pq.1.val ∆ pq.2.val = {i}).card = 2 * binomSum (n + 1) (r0 + 1) := by
    intro i
    let σ := Equiv.swap i (Fin.last (n + 1))
    have hσ_last : σ (Fin.last (n + 1)) = i := Equiv.swap_apply_right i (Fin.last (n + 1))
    rw [← hσ_last, adjFiber_perm_card w δ σ (Fin.last (n + 1))]
    let wσ := w ∘ σ
    let δσ := δ ∘ σ
    have hUσ : IsUniform (r0 + 2) wσ := isUniform_perm hU σ
    have hGσ : IsGeneric (r0 + 2) wσ δσ := isGeneric_perm hG σ
    let w' : Fin (n + 1) → Point (r0 + 2) := fun j => wσ j.castSucc
    let δ' : Fin (n + 1) → ℝ := fun j => δσ j.castSucc
    let wh : Point (r0 + 2) := wσ (Fin.last (n + 1))
    let δh : ℝ := δσ (Fin.last (n + 1))
    have hw_eq : wσ = appendLast w' wh := by
      ext j x; refine Fin.lastCases ?_ ?_ j <;> simp [w', wh, appendLast]
    have hδ_eq : δσ = appendLast δ' δh := by
      ext j; refine Fin.lastCases ?_ ?_ j <;> simp [δ', δh, appendLast]
    have hwh_ne : wh ≠ 0 :=
      (hUσ {Fin.last (n + 1)} (by simp)).ne_zero ⟨_, Finset.mem_singleton_self _⟩
    obtain ⟨p, hp⟩ := exists_pivot hwh_ne
    have hrew : (Finset.univ.filter fun pq : Chamber wσ δσ × Chamber wσ δσ =>
        pq.1.val ∆ pq.2.val = {Fin.last (n + 1)}).card =
        (Finset.univ.filter fun pq :
          Chamber (appendLast w' wh) (appendLast δ' δh) ×
          Chamber (appendLast w' wh) (appendLast δ' δh) =>
            pq.1.val ∆ pq.2.val = {Fin.last (n + 1)}).card := by
      rw [← hw_eq, ← hδ_eq]
    rw [hrew, adjFiber_last_card w' δ' wh δh hp]
    rw [card_chamber_uniform_generic (r0 + 1) (n + 1) _ _
      (isUniform_restrict hUσ hp) (isGeneric_restrict hGσ hp)]
  simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

lemma adjPairs_uniform_central {r0 n : ℕ} (w : Fin (n + 2) → Point (r0 + 2))
    (hU : IsUniform (r0 + 2) w) :
    adjPairs w 0 = 4 * (n + 2) * binomSum n r0 := by
  rw [adjPairs_eq_sum_fibers]
  have hfib : ∀ i : Fin (n + 2),
      (Finset.univ.filter fun pq : Chamber w 0 × Chamber w 0 =>
        pq.1.val ∆ pq.2.val = {i}).card = 4 * binomSum n r0 := by
    intro i
    let σ := Equiv.swap i (Fin.last (n + 1))
    have hσ_last : σ (Fin.last (n + 1)) = i := Equiv.swap_apply_right i (Fin.last (n + 1))
    have hc0_comp : (0 : Fin (n + 2) → ℝ) ∘ σ = 0 := rfl
    rw [← hσ_last, adjFiber_perm_card w 0 σ (Fin.last (n + 1)), hc0_comp]
    let wσ := w ∘ σ
    have hUσ : IsUniform (r0 + 2) wσ := isUniform_perm hU σ
    let w' : Fin (n + 1) → Point (r0 + 2) := fun j => wσ j.castSucc
    let wh : Point (r0 + 2) := wσ (Fin.last (n + 1))
    have hw_eq : wσ = appendLast w' wh := by
      ext j x; refine Fin.lastCases ?_ ?_ j <;> simp [w', wh, appendLast]
    have hc0_eq : (0 : Fin (n + 2) → ℝ) = appendLast (0 : Fin (n + 1) → ℝ) 0 := by
      ext j; refine Fin.lastCases ?_ ?_ j <;> simp [appendLast]
    have hwh_ne : wh ≠ 0 :=
      (hUσ {Fin.last (n + 1)} (by simp)).ne_zero ⟨_, Finset.mem_singleton_self _⟩
    obtain ⟨p, hp⟩ := exists_pivot hwh_ne
    have hrc0 : (fun j : Fin (n + 1) =>
        restrictConst wh 0 p (w' j) ((0 : Fin (n + 1) → ℝ) j)) = 0 := by
      ext j; simp [restrictConst]
    have hrew : (Finset.univ.filter fun pq : Chamber wσ 0 × Chamber wσ 0 =>
        pq.1.val ∆ pq.2.val = {Fin.last (n + 1)}).card =
        (Finset.univ.filter fun pq :
          Chamber (appendLast w' wh) (appendLast (0 : Fin (n + 1) → ℝ) 0) ×
          Chamber (appendLast w' wh) (appendLast (0 : Fin (n + 1) → ℝ) 0) =>
            pq.1.val ∆ pq.2.val = {Fin.last (n + 1)}).card := by
      rw [← hw_eq, ← hc0_eq]
    rw [hrew, adjFiber_last_card w' 0 wh 0 hp, hrc0]
    rw [card_chamber_uniform_central r0 n _ (isUniform_restrict hUσ hp)]
    ring
  simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Block-triangular degree inequality relating `(w, 0)` and a generic perturbation `(w, δ)`. -/
lemma adjPairs_perturbation_le {r N k : ℕ} (w : Fin N → Point r) (δ : Fin N → ℝ)
    (hsg : semigeneral w δ)
    {W0 : Matrix (Chamber w 0) (Chamber w 0) (Polynomial ℤ)}
    (hW0 : W0 * varchenko w 0 = ((1 - X ^ 2 : Polynomial ℤ) ^ k) • 1) :
    ∃ cardK : ℕ,
      Fintype.card (Chamber w δ) = Fintype.card (Chamber w 0) + cardK ∧
      adjPairs w δ ≤ adjPairs w 0 + 2 * r * cardK := by
  obtain ⟨Wδ, hWδ⟩ := forward_aux r N w δ hsg
  have hVWδ : varchenko w δ * Wδ = ((1 - X ^ 2 : Polynomial ℤ) ^ r) • 1 :=
    mul_comm_of_left_inv_smul_one (pow_ne_zero r one_sub_X_sq_ne_zero) hWδ
  have hscale : ∀ S : Chamber w 0, ∃ x : Point r, Realizes w δ S.val x := by
    intro S
    obtain ⟨u, hu⟩ := S.property
    have hu_sgn := (realizes_iff_sgnVal w 0 S.val u).mp hu
    obtain ⟨ε, hε_pos, hε⟩ := exists_pos_eps_strict
      (fun i : Fin N => sgnVal S.val i * (w i ⬝ᵥ u))
      (fun i : Fin N => -(sgnVal S.val i * δ i))
      (fun i => Or.inl (by simpa using hu_sgn i))
    refine ⟨ε⁻¹ • u, (realizes_iff_sgnVal w δ S.val _).mpr fun i => ?_⟩
    have hi := hε i
    have hinv_pos : 0 < ε⁻¹ := inv_pos.mpr hε_pos
    have hlin : sgnVal S.val i * (w i ⬝ᵥ (ε⁻¹ • u) - δ i) =
        ε⁻¹ * (sgnVal S.val i * (w i ⬝ᵥ u) + ε * (-(sgnVal S.val i * δ i))) := by
      rw [dotProduct_smul, smul_eq_mul]
      field_simp [hε_pos.ne']
      ring
    rw [hlin]
    exact mul_pos hinv_pos hi
  let InC0 : Chamber w δ → Prop := fun Q => ∃ u : Point r, Realizes w 0 Q.val u
  let CK := {Q : Chamber w δ // ¬ InC0 Q}
  let eSplitTo : Chamber w 0 ⊕ CK → Chamber w δ
    | .inl S => ⟨S.val, hscale S⟩
    | .inr K => K.val
  let eSplitInv : Chamber w δ → Chamber w 0 ⊕ CK := fun Q =>
    if h : InC0 Q then .inl ⟨Q.val, h⟩ else .inr ⟨Q, h⟩
  let eSplit : Chamber w 0 ⊕ CK ≃ Chamber w δ :=
    { toFun := eSplitTo
      invFun := eSplitInv
      left_inv := fun s => by
        rcases s with S | K
        · have h0 : InC0 ⟨S.val, hscale S⟩ := S.property
          simp only [eSplitTo, eSplitInv, h0, ↓reduceDIte]
          congr 1
        · have hn0 : ¬ InC0 K.val := K.property
          simp [eSplitTo, eSplitInv, hn0]
      right_inv := fun Q => by
        dsimp only [eSplitInv]
        by_cases h : InC0 Q
        · simp only [h, ↓reduceDIte, eSplitTo]
          exact Subtype.ext rfl
        · simp [h, eSplitTo] }
  have hcard_split : Fintype.card (Chamber w δ) =
      Fintype.card (Chamber w 0) + Fintype.card CK := by
    rw [← Fintype.card_congr eSplit, Fintype.card_sum]
  let V : Matrix (Chamber w 0 ⊕ CK) (Chamber w 0 ⊕ CK) (Polynomial ℤ) :=
    Matrix.of fun i j => varchenko w δ (eSplit i) (eSplit j)
  let W : Matrix (Chamber w 0 ⊕ CK) (Chamber w 0 ⊕ CK) (Polynomial ℤ) :=
    Matrix.of fun i j => Wδ (eSplit i) (eSplit j)
  have hV_det : V.det = (varchenko w δ).det := det_congr_equiv eSplit (varchenko w δ)
  have hVW : V * W = ((1 - X ^ 2 : Polynomial ℤ) ^ r) • 1 := by
    refine Matrix.ext fun i j => ?_
    simp only [V, W, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply]
    have hsum : ∑ s : Chamber w 0 ⊕ CK, varchenko w δ (eSplit i) (eSplit s) * Wδ (eSplit s) (eSplit j) =
        ∑ q : Chamber w δ, varchenko w δ (eSplit i) q * Wδ q (eSplit j) :=
      Fintype.sum_equiv eSplit _ _ fun _ => rfl
    rw [hsum]
    have h1 := congr_fun (congr_fun hVWδ (eSplit i)) (eSplit j)
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h1
    rw [h1]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : eSplit i ≠ eSplit j := fun heq => hij (eSplit.injective heq)
      simp [hij, hne]
  let V0K : Matrix (Chamber w 0) CK (Polynomial ℤ) := Matrix.of fun s k => V (.inl s) (.inr k)
  let VK0 : Matrix CK (Chamber w 0) (Polynomial ℤ) := Matrix.of fun k s => V (.inr k) (.inl s)
  let VKK : Matrix CK CK (Polynomial ℤ) := Matrix.of fun k1 k2 => V (.inr k1) (.inr k2)
  have hV_blocks : V = Matrix.fromBlocks (varchenko w 0) V0K VK0 VKK := by
    refine Matrix.ext fun i j => ?_
    rcases i with s | k <;> rcases j with s' | k'
    · change (X : Polynomial ℤ) ^ sep (eSplitTo (.inl s)) (eSplitTo (.inl s')) = X ^ sep s s'
      congr 1
    · rfl
    · rfl
    · rfl
  let W0K : Matrix (Chamber w 0) CK (Polynomial ℤ) := Matrix.of fun s k => W (.inl s) (.inr k)
  let WKK : Matrix CK CK (Polynomial ℤ) := Matrix.of fun k1 k2 => W (.inr k1) (.inr k2)
  have htop_right : varchenko w 0 * W0K + V0K * WKK = 0 := by
    refine Matrix.ext fun s k => ?_
    have h1 := congr_fun (congr_fun hVW (.inl s)) (.inr k)
    rw [hV_blocks] at h1
    simpa [W0K, WKK, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply,
      Matrix.one_apply] using h1
  have hbot_right : VK0 * W0K + VKK * WKK =
      ((1 - X ^ 2 : Polynomial ℤ) ^ r) • (1 : Matrix CK CK (Polynomial ℤ)) := by
    refine Matrix.ext fun k1 k2 => ?_
    have h1 := congr_fun (congr_fun hVW (.inr k1)) (.inr k2)
    rw [hV_blocks] at h1
    simpa [W0K, WKK, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply,
      Matrix.one_apply] using h1
  have hblock_mul : V * Matrix.fromBlocks 1 W0K 0 WKK =
      Matrix.fromBlocks (varchenko w 0) 0 VK0
        (((1 - X ^ 2 : Polynomial ℤ) ^ r) • (1 : Matrix CK CK (Polynomial ℤ))) := by
    rw [hV_blocks]
    simp only [Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero,
      htop_right, hbot_right]
  have hdet_id : (varchenko w δ).det * WKK.det =
      (varchenko w 0).det * (1 - X ^ 2 : Polynomial ℤ) ^ (r * Fintype.card CK) := by
    have hd := congrArg Matrix.det hblock_mul
    rw [Matrix.det_mul, hV_det, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, mul_one, ← pow_mul] at hd
    exact hd
  have hWKK_det_ne : WKK.det ≠ 0 := by
    intro h0
    have hWδ0 := map_eval_zero_of_left_inv hWδ
    have hWKK0 : WKK.map (Polynomial.eval 0) = 1 := by
      refine Matrix.ext fun k1 k2 => ?_
      have h1 := congr_fun (congr_fun hWδ0 (eSplit (.inr k1))) (eSplit (.inr k2))
      by_cases hk : k1 = k2
      · subst hk; simpa [WKK, W, Matrix.map_apply] using h1
      · have hne : eSplit (.inr k1) ≠ eSplit (.inr k2) :=
          fun heq => hk (Sum.inr.inj (eSplit.injective heq))
        simpa [WKK, W, Matrix.map_apply, hk, hne] using h1
    let φ : Polynomial ℤ →+* ℤ := Polynomial.evalRingHom 0
    have hev : φ WKK.det = 1 := by
      rw [RingHom.map_det]
      change (WKK.map (Polynomial.eval 0)).det = 1
      rw [hWKK0, Matrix.det_one]
    rw [h0, map_zero] at hev
    norm_num at hev
  have hVδ_det_ne : (varchenko w δ).det ≠ 0 := by
    intro h0
    have hev := det_varchenko_eval_zero w δ
    rw [h0, eval_zero] at hev; norm_num at hev
  have hV0_det_ne : (varchenko w 0).det ≠ 0 := by
    intro h0
    have hev := det_varchenko_eval_zero w 0
    rw [h0, eval_zero] at hev; norm_num at hev
  have hpow_ne : (1 - X ^ 2 : Polynomial ℤ) ^ (r * Fintype.card CK) ≠ 0 :=
    pow_ne_zero _ one_sub_X_sq_ne_zero
  have hdeg_eq : ((varchenko w δ).det).natDegree + WKK.det.natDegree =
      ((varchenko w 0).det).natDegree + 2 * (r * Fintype.card CK) := by
    rw [← Polynomial.natDegree_mul hVδ_det_ne hWKK_det_ne, hdet_id,
      Polynomial.natDegree_mul hV0_det_ne hpow_ne, pow_one_sub_X_sq_natDegree]
  obtain ⟨_, _, _, hdegδ⟩ := det_varchenko_of_left_inv hWδ
  obtain ⟨_, _, _, hdeg0⟩ := det_varchenko_of_left_inv hW0
  rw [hdegδ, hdeg0, ← mul_assoc] at hdeg_eq
  exact ⟨Fintype.card CK, hcard_split, by omega⟩

/-- No uniform central arrangement `w : Fin N → Point r` with `1 ≤ r` and `r + 1 ≤ N`
admits a `(1 - X^2)^d`-scaled left inverse! -/
lemma false_of_uniform_central {d r N : ℕ} (hr : 1 ≤ r) (hN : r + 1 ≤ N)
    (w : Fin N → Point r) (hU : IsUniform r w)
    {W0 : Matrix (Chamber w 0) (Chamber w 0) (Polynomial ℤ)}
    (hW0 : W0 * varchenko w 0 = ((1 - X ^ 2 : Polynomial ℤ) ^ d) • 1) : False := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' + 1 := ⟨r - 1, by omega⟩
  rcases r' with _ | r0
  · -- Case `r = 1`: `Chamber w 0` has 2 opposite chambers with `sep = n + 2 ≥ 2`
    have hw : ∀ i : Fin (n + 2), w i 0 ≠ 0 := by
      intro i hi0
      have hli := hU {i} (by simp)
      refine hli.ne_zero ⟨i, Finset.mem_singleton_self i⟩ ?_
      ext j; fin_cases j; exact hi0
    let e2 := centralDimOneEquiv (Nat.succ_pos (n + 1)) w hw
    have hsep01 : sep (e2 0) (e2 1) = n + 2 := by
      rw [sep_eq_symmDiff]
      have huniv : (e2 0).val ∆ (e2 1).val = Finset.univ := by
        ext i
        change i ∈ (Finset.univ.filter fun j => 0 < w j 0) ∆
                   (Finset.univ.filter fun j => w j 0 < 0) ↔ i ∈ Finset.univ
        rcases lt_or_gt_of_ne (hw i) with hlt | hgt
        · have hn : ¬ (0 < w i 0) := by linarith
          simp [Finset.mem_symmDiff, hlt, hn]
        · have hn : ¬ (w i 0 < 0) := by linarith
          simp [Finset.mem_symmDiff, hgt, hn]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    have hsep10 : sep (e2 1) (e2 0) = n + 2 := by
      rw [sep_eq_symmDiff, symmDiff_comm, ← sep_eq_symmDiff, hsep01]
    have hadj0 : adjPairs w 0 = 0 := by
      unfold adjPairs
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro pq _ hs1
      rcases pq with ⟨P, Q⟩
      dsimp only at hs1
      obtain ⟨i, rfl⟩ := e2.surjective P
      obtain ⟨j, rfl⟩ := e2.surjective Q
      fin_cases i <;> fin_cases j
      · simp [sep] at hs1
      · change sep (e2 0) (e2 1) = 1 at hs1; rw [hsep01] at hs1; omega
      · change sep (e2 1) (e2 0) = 1 at hs1; rw [hsep10] at hs1; omega
      · simp [sep] at hs1
    obtain ⟨a, ha, h2a, _⟩ := det_varchenko_of_left_inv hW0
    rw [hadj0] at h2a
    have ha0 : a = 0 := by omega
    rw [ha0, pow_zero] at ha
    let M2 : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
      Matrix.of fun i j => varchenko w 0 (e2 i) (e2 j)
    have hM2_det : M2.det = 1 := (det_congr_equiv e2 (varchenko w 0)).trans ha
    rw [Matrix.det_fin_two] at hM2_det
    have hev := congrArg (Polynomial.eval 1) hM2_det
    simp [M2, varchenko, sep] at hev
  · -- Case `r = r0 + 2 ≥ 2`: perturb `(w, 0)` to generic `(w, δ)` and compare `adjPairs`
    have hr0_le : r0 + 1 ≤ n := by omega
    obtain ⟨δ, hG⟩ := exists_generic_offsets (by omega : 1 ≤ r0 + 2) (n + 2) w hU
    have hsg : semigeneral w δ := semigeneral_of_uniform_generic hU hG
    obtain ⟨cardK, hcard_split, hadj_le⟩ := adjPairs_perturbation_le w δ hsg hW0
    have hcard_δ : Fintype.card (Chamber w δ) = binomSum (n + 2) (r0 + 2) :=
      card_chamber_uniform_generic (r0 + 2) (n + 2) w δ hU hG
    have hcard_0 : Fintype.card (Chamber w 0) = 2 * binomSum (n + 1) (r0 + 1) :=
      card_chamber_uniform_central (r0 + 1) (n + 1) w hU
    have hbd1 : binomSum (n + 2) (r0 + 2) =
        2 * binomSum (n + 1) (r0 + 1) + (n + 1).choose (r0 + 2) :=
      binomSum_double (n + 1) (r0 + 1)
    rw [hcard_δ, hcard_0, hbd1] at hcard_split
    have hcardK : cardK = (n + 1).choose (r0 + 2) := by omega
    have hadj_δ := adjPairs_uniform_generic w δ hU hG
    have hadj_0 := adjPairs_uniform_central w hU
    have hbd0 := binomSum_double n r0
    have habs : (r0 + 2) * (n + 1).choose (r0 + 2) = (n + 1) * n.choose (r0 + 1) :=
      choose_absorb n (r0 + 1)
    have hpos : 0 < n.choose (r0 + 1) := Nat.choose_pos hr0_le
    change adjPairs w δ ≤ adjPairs w 0 + 2 * (r0 + 2) * cardK at hadj_le
    rw [hadj_δ, hadj_0, hcardK, hbd0] at hadj_le
    nlinarith

def subEmbedding {α : Type*} {A B : Finset α} (h : A ⊆ B) : A ↪ B where
  toFun x := ⟨x.val, h x.property⟩
  inj' _ _ hab := Subtype.ext (Subtype.mk.inj hab)

lemma sum_smul_dotProduct {d : ℕ} {ι : Type*} (S : Finset ι) (α : ι → ℝ) (f : ι → Point d)
    (u : Point d) :
    (∑ i ∈ S, α i • f i) ⬝ᵥ u = ∑ i ∈ S, α i * (f i ⬝ᵥ u) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

lemma dotProduct_sum_smul {d : ℕ} {ι : Type*} (u : Point d) (S : Finset ι) (α : ι → ℝ)
    (f : ι → Point d) :
    u ⬝ᵥ (∑ i ∈ S, α i • f i) = ∑ i ∈ S, α i * (u ⬝ᵥ f i) := by
  simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun _ _ => by ring

lemma span_of_max_linearIndependent {d m : ℕ} (v : Fin m → Point d)
    {S B : Finset (Fin m)} (hBS : B ⊆ S)
    (hB_li : LinearIndependent ℝ (fun b : B => v b.val))
    (hB_max : ∀ B' : Finset (Fin m), B' ⊆ S →
      LinearIndependent ℝ (fun b : B' => v b.val) → B'.card ≤ B.card)
    {r : ℕ} (eB : Fin r ≃ B)
    {i : Fin m} (hiS : i ∈ S) :
    ∃ α : Fin r → ℝ, v i = ∑ j : Fin r, α j • v (eB j).val := by
  let fB : Fin r → Point d := fun j => v (eB j).val
  have hfB_li : LinearIndependent ℝ fB := hB_li.comp eB eB.injective
  obtain ⟨_, hB_span⟩ := surj_and_span_of_linearIndependent d fB hfB_li
  refine hB_span (v i) fun u hu => ?_
  by_contra hiu
  have hi_notB : i ∉ B := by
    intro hm
    let j0 := eB.symm ⟨i, hm⟩
    have hj0 : (eB j0).val = i := congrArg Subtype.val (eB.apply_symm_apply _)
    have h0 := hu j0
    simp only [fB, hj0] at h0
    exact hiu h0
  let B1 : Finset (Fin m) := insert i B
  have hB1_li : LinearIndependent ℝ (fun b : B1 => v b.val) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hdot_u : (∑ b : B1, g b • v b.val) ⬝ᵥ u = 0 := by rw [hg, zero_dotProduct]
    rw [sum_smul_dotProduct] at hdot_u
    let bi : B1 := ⟨i, Finset.mem_insert_self i B⟩
    have hsum_i : ∑ b : B1, g b * (v b.val ⬝ᵥ u) = g bi * (v i ⬝ᵥ u) := by
      refine Finset.sum_eq_single_of_mem bi (Finset.mem_univ bi) fun b _ hb_ne => ?_
      have hbB : b.val ∈ B := by
        rcases Finset.mem_insert.mp b.property with heq | hm
        · exact False.elim (hb_ne (Subtype.ext heq))
        · exact hm
      let j := eB.symm ⟨b.val, hbB⟩
      have hj : (eB j).val = b.val := congrArg Subtype.val (eB.apply_symm_apply _)
      have h0 := hu j
      simp only [fB, hj] at h0
      rw [h0, mul_zero]
    rw [hsum_i] at hdot_u
    have hg_i : g bi = 0 := (mul_eq_zero.mp hdot_u).resolve_right hiu
    let gExt : Fin m → Point d := fun j => if hj : j ∈ B1 then g ⟨j, hj⟩ • v j else 0
    have hsum_B1 : ∑ b : B1, g b • v b.val = ∑ j ∈ B1, gExt j := by
      refine Finset.sum_bij (fun b _ => b.val) (fun b _ => b.property)
        (fun a _ b _ h => Subtype.ext h)
        (fun j hj => ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩) ?_
      intro b _
      simp [gExt, b.property]
    have hsum_B : ∑ b : B, g ⟨b.val, Finset.mem_insert_of_mem b.property⟩ • v b.val =
        ∑ j ∈ B, gExt j := by
      refine Finset.sum_bij (fun b _ => b.val) (fun b _ => b.property)
        (fun a _ b _ h => Subtype.ext h)
        (fun j hj => ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩) ?_
      intro b _
      have hj : b.val ∈ B1 := Finset.mem_insert_of_mem b.property
      simp [gExt, hj]
    have hrem : ∑ b : B, g ⟨b.val, Finset.mem_insert_of_mem b.property⟩ • v b.val = 0 := by
      rw [hsum_B]
      have hins : ∑ j ∈ B1, gExt j = gExt i + ∑ j ∈ B, gExt j :=
        Finset.sum_insert hi_notB
      have hgi_ext : gExt i = 0 := by
        have hi1 : i ∈ B1 := Finset.mem_insert_self i B
        change (if hj : i ∈ B1 then g ⟨i, hj⟩ • v i else 0) = 0
        rw [dif_pos hi1]
        change g bi • v i = 0
        rw [hg_i, zero_smul]
      rw [← hsum_B1, hg, hgi_ext, zero_add] at hins
      exact hins.symm
    have hgB := Fintype.linearIndependent_iff.mp hB_li
      (fun b : B => g ⟨b.val, Finset.mem_insert_of_mem b.property⟩) hrem
    intro b
    rcases Finset.mem_insert.mp b.property with heq | hm
    · have hbeq : b = bi := Subtype.ext heq
      rw [hbeq, hg_i]
    · exact hgB ⟨b.val, hm⟩
  have hle := hB_max B1 (Finset.insert_subset hiS hBS) hB1_li
  have hcard1 : B1.card = B.card + 1 := Finset.card_insert_of_notMem hi_notB
  omega

/-- Minimal-rank degenerate flat reduction: if `¬ semigeneral v c` and `∀ i, v i ≠ 0`,
localizing and projecting onto a minimal-rank degenerate flat produces a uniform central
subarrangement `w : Fin N → Point r` with `1 ≤ r` and `r + 1 ≤ N`. -/
theorem converse_aux (d m : ℕ) (v : Fin m → Point d) (c : Fin m → ℝ)
    (hv_ne : ∀ i : Fin m, v i ≠ 0)
    (hW_ex : ∃ W : Matrix (Chamber v c) (Chamber v c) (Polynomial ℤ),
      W * varchenko v c = ((1 - X ^ 2 : Polynomial ℤ) ^ d) • 1) :
    semigeneral v c := by
  obtain ⟨W, hW⟩ := hW_ex
  by_contra hnot_sg
  let J0 : Point d → Finset (Fin m) :=
    fun x => Finset.univ.filter fun i : Fin m => v i ⬝ᵥ x = c i
  let HasDepFlat : ℕ → Prop := fun r =>
    ∃ (x : Point d) (B : Finset (Fin m)),
      B ⊆ J0 x ∧ B.card = r ∧
      LinearIndependent ℝ (fun b : B => v b.val) ∧
      (∀ B' : Finset (Fin m), B' ⊆ J0 x → LinearIndependent ℝ (fun b : B' => v b.val) → B'.card ≤ r) ∧
      ¬ LinearIndependent ℝ (fun i : J0 x => v i.val)
  have hex_max_li : ∀ S : Finset (Fin m), ∃ B : Finset (Fin m),
      B ⊆ S ∧ LinearIndependent ℝ (fun b : B => v b.val) ∧
      ∀ B' : Finset (Fin m), B' ⊆ S → LinearIndependent ℝ (fun b : B' => v b.val) →
        B'.card ≤ B.card := by
    intro S
    let Indep := S.powerset.filter fun (B : Finset (Fin m)) =>
      LinearIndependent ℝ (fun b : B => v b.val)
    have hemp_mem : ∅ ∈ Indep :=
      Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, linearIndependent_empty_type⟩
    have hne : Indep.Nonempty := ⟨∅, hemp_mem⟩
    obtain ⟨B, hB_mem, hB_card⟩ :=
      Finset.mem_image.mp (Finset.max'_mem (Indep.image Finset.card) (hne.image Finset.card))
    refine ⟨B, Finset.mem_powerset.mp (Finset.mem_filter.mp hB_mem).1,
      (Finset.mem_filter.mp hB_mem).2, fun B' hB'S hB'li => ?_⟩
    have hB'_mem : B' ∈ Indep :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB'S, hB'li⟩
    have hle := Finset.le_max' (Indep.image Finset.card) B'.card
      (Finset.mem_image_of_mem Finset.card hB'_mem)
    omega
  have hex_dep : ∃ r : ℕ, HasDepFlat r := by
    unfold semigeneral at hnot_sg
    push Not at hnot_sg
    obtain ⟨I, ⟨x, hx⟩, hI_dep⟩ := hnot_sg
    have hI_sub : I ⊆ J0 x := fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx i hi⟩
    have hJ0_dep : ¬ LinearIndependent ℝ (fun i : J0 x => v i.val) :=
      fun hli => hI_dep (hli.comp (subEmbedding hI_sub) (subEmbedding hI_sub).injective)
    obtain ⟨B, hBS, hBli, hBmax⟩ := hex_max_li (J0 x)
    exact ⟨B.card, x, B, hBS, rfl, hBli, hBmax, hJ0_dep⟩
  let r := Nat.find hex_dep
  obtain ⟨x0, B, hB_sub, hB_card_raw, hB_li, hB_max, hS0_dep⟩ := Nat.find_spec hex_dep
  have hB_card : B.card = r := hB_card_raw
  have hr_min : ∀ r' : ℕ, r' < r → ¬ HasDepFlat r' := fun r' hr' => Nat.find_min hex_dep hr'
  let S0 := J0 x0
  let N := S0.card
  let eS := S0.equivFin.symm
  let v0 : Fin N → Point d := fun k => v (eS k).val
  have hN_pos : 1 ≤ N := by
    by_contra h0
    have hc0 : S0.card = 0 := by omega
    have hemp : S0 = ∅ := Finset.card_eq_zero.mp hc0
    have : IsEmpty S0 := by rw [hemp]; infer_instance
    exact hS0_dep linearIndependent_empty_type
  have hr_pos : 1 ≤ r := by
    let i0 := (eS ⟨0, hN_pos⟩).val
    have hi0_mem : i0 ∈ S0 := (eS ⟨0, hN_pos⟩).property
    have hli_single : LinearIndependent ℝ (fun b : ({i0} : Finset (Fin m)) => v b.val) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg b
      let b0 : ({i0} : Finset (Fin m)) := ⟨i0, Finset.mem_singleton_self i0⟩
      have hb : b = b0 := Subsingleton.elim b b0
      subst hb
      have huniv : (Finset.univ : Finset ({i0} : Finset (Fin m))) = {b0} := by
        ext x
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subsingleton.elim x b0
      have h1 : g b0 • v i0 = 0 := by
        rw [huniv, Finset.sum_singleton] at hg
        exact hg
      exact (smul_eq_zero.mp h1).resolve_right (hv_ne i0)
    have h1 : ({i0} : Finset (Fin m)).card ≤ r :=
      hB_max {i0} (Finset.singleton_subset_iff.mpr hi0_mem) hli_single
    rwa [Finset.card_singleton] at h1
  have hr_lt_N : r + 1 ≤ N := by
    have hle : r ≤ N := by
      rw [← hB_card]
      exact Finset.card_le_card hB_sub
    by_contra hnot
    have heq_card : N ≤ B.card := by omega
    have hBS0 : B = S0 := Finset.eq_of_subset_of_card_le hB_sub heq_card
    subst hBS0
    exact hS0_dep hB_li
  obtain ⟨W0, hW0⟩ := localize_left_inv hW x0
  let eB : Fin r ≃ B := (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hB_card)).symm
  let fB : Fin r → Point d := fun j => v (eB j).val
  have hfB_li : LinearIndependent ℝ fB := hB_li.comp eB eB.injective
  obtain ⟨hB_surj, _⟩ := surj_and_span_of_linearIndependent d fB hfB_li
  let uDual : Fin r → Point d := fun j => Classical.choose (hB_surj (Pi.single j 1 : Point r))
  have huDual : ∀ l j : Fin r, fB l ⬝ᵥ uDual j = (Pi.single j 1 : Point r) l := by
    intro l j
    dsimp only [uDual]
    exact Classical.choose_spec (hB_surj (Pi.single j 1 : Point r)) l
  have hB_max_card : ∀ B' : Finset (Fin m), B' ⊆ S0 →
      LinearIndependent ℝ (fun b : B' => v b.val) → B'.card ≤ B.card := by
    intro B' h1 h2; rw [hB_card]; exact hB_max B' h1 h2
  have hv0_span : ∀ k : Fin N, ∃ α : Fin r → ℝ, v0 k = ∑ j : Fin r, α j • fB j :=
    fun k => span_of_max_linearIndependent v hB_sub hB_li hB_max_card eB (eS k).property
  let w : Fin N → Point r := fun k j => v0 k ⬝ᵥ uDual j
  let projR : Point d → Point r := fun x j => fB j ⬝ᵥ x
  let liftR : Point r → Point d := fun y => ∑ j : Fin r, y j • uDual j
  have hdot_proj : ∀ (k : Fin N) (x : Point d), w k ⬝ᵥ projR x = v0 k ⬝ᵥ x := by
    intro k x
    obtain ⟨α, hα⟩ := hv0_span k
    have hw_eq : ∀ j : Fin r, w k j = α j := by
      intro j
      dsimp only [w]
      rw [hα, sum_smul_dotProduct]
      simp [huDual, Pi.single_apply]
    rw [hα, sum_smul_dotProduct]
    simp [dotProduct, hw_eq, projR]
  have hdot_lift : ∀ (k : Fin N) (y : Point r), v0 k ⬝ᵥ liftR y = w k ⬝ᵥ y := by
    intro k y
    dsimp only [liftR, w]
    rw [dotProduct_sum_smul]
    simp [dotProduct, mul_comm]
  let eCh : Chamber v0 0 ≃ Chamber w 0 :=
    { toFun := fun S => ⟨S.val, by
        obtain ⟨x, hx⟩ := S.property
        refine ⟨projR x, fun k => ?_⟩
        simpa [hdot_proj k x] using hx k⟩
      invFun := fun S => ⟨S.val, by
        obtain ⟨y, hy⟩ := S.property
        refine ⟨liftR y, fun k => ?_⟩
        simpa [hdot_lift k y] using hy k⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  obtain ⟨Ww, hWw⟩ := transport_left_inv eCh (varchenko v0 0) (varchenko w 0)
    (fun _ _ => rfl) ((1 - X ^ 2 : Polynomial ℤ) ^ d) W0 hW0
  have hUw : IsUniform r w := by
    intro K hK_le
    by_contra hK_dep_w
    have hK_dep_v0 : ¬ LinearIndependent ℝ (fun k : K => v0 k.val) := by
      intro hli
      refine hK_dep_w ?_
      rw [Fintype.linearIndependent_iff] at hli ⊢
      intro g hg
      refine hli g ?_
      ext p
      let ep : Point d := Pi.single p 1
      have hdot_p : (∑ k : K, g k • v0 k.val) ⬝ᵥ ep = 0 := by
        rw [sum_smul_dotProduct]
        have h1 : ∑ k : K, g k * (v0 k.val ⬝ᵥ ep) =
            ∑ k : K, g k * (w k.val ⬝ᵥ projR ep) :=
          Finset.sum_congr rfl fun k _ => by rw [hdot_proj]
        rw [h1, ← sum_smul_dotProduct, hg, zero_dotProduct]
      simpa [ep, dotProduct, Pi.single_apply] using hdot_p
    let toM : Fin N ↪ Fin m :=
      { toFun := fun k => (eS k).val
        inj' := fun a b h => eS.injective (Subtype.ext h) }
    let Km : Finset (Fin m) := K.map toM
    have hKm_sub : Km ⊆ S0 := by
      intro i hi
      obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hi
      exact (eS k).property
    have hKm_dep : ¬ LinearIndependent ℝ (fun i : Km => v i.val) := by
      intro hli
      let embK : K ↪ Km :=
        { toFun := fun k => ⟨toM k.val, Finset.mem_map.mpr ⟨k.val, k.property, rfl⟩⟩
          inj' := fun a b hab => Subtype.ext (toM.injective (Subtype.mk.inj hab)) }
      exact hK_dep_v0 (hli.comp embK embK.injective)
    obtain ⟨BK, hBK_sub, hBK_li, hBK_max⟩ := hex_max_li Km
    let r' := BK.card
    have hr'_lt : r' < r := by
      have hBK_le : BK.card ≤ Km.card := Finset.card_le_card hBK_sub
      have hKm_card : Km.card = K.card := Finset.card_map toM
      have hne_card : BK.card ≠ Km.card := by
        intro heq
        have hBK_eq : BK = Km := Finset.eq_of_subset_of_card_le hBK_sub (le_of_eq heq.symm)
        subst hBK_eq
        exact hKm_dep hBK_li
      omega
    let eBK : Fin r' ≃ BK := BK.equivFin.symm
    let fBK : Fin r' → Point d := fun j => v (eBK j).val
    have hfBK_li : LinearIndependent ℝ fBK := hBK_li.comp eBK eBK.injective
    obtain ⟨hBK_surj, hBK_span⟩ := surj_and_span_of_linearIndependent d fBK hfBK_li
    have hKm_span : ∀ i ∈ Km, ∃ β : Fin r' → ℝ, v i = ∑ j : Fin r', β j • fBK j :=
      fun _ hiKm => span_of_max_linearIndependent v hBK_sub hBK_li hBK_max eBK hiKm
    let Bad := S0.filter fun i => ¬ ∃ β : Fin r' → ℝ, v i = ∑ j : Fin r', β j • fBK j
    let eBad := Bad.equivFin.symm
    obtain ⟨dir, hdir_ker, hdir_bad⟩ := exists_ker_avoid fBK
      (fun l : Fin Bad.card => v (eBad l).val)
      (fun l => by
        have hnot_sp : ¬ ∃ β : Fin r' → ℝ, v (eBad l).val = ∑ j : Fin r', β j • fBK j :=
          (Finset.mem_filter.mp (eBad l).property).2
        by_contra hall
        push Not at hall
        exact hnot_sp (hBK_span (v (eBad l).val) hall))
    let Out := Finset.univ.filter fun i : Fin m => i ∉ S0
    let eOut := Out.equivFin.symm
    let sgnOut : Fin Out.card → ℝ :=
      fun l => if c (eOut l).val < v (eOut l).val ⬝ᵥ x0 then 1 else -1
    have hsgnOut_pos : ∀ l : Fin Out.card,
        0 < sgnOut l * (v (eOut l).val ⬝ᵥ x0 - c (eOut l).val) := by
      intro l
      have hnS0 : (eOut l).val ∉ S0 := (Finset.mem_filter.mp (eOut l).property).2
      have hne : v (eOut l).val ⬝ᵥ x0 ≠ c (eOut l).val :=
        fun heq => hnS0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hn : ¬ (c (eOut l).val < v (eOut l).val ⬝ᵥ x0) := by linarith
        simp [sgnOut, hn]; linarith
      · simp [sgnOut, hgt]
    obtain ⟨t, ht_pos, ht_out⟩ := exists_pos_eps_strict
      (fun l : Fin Out.card => sgnOut l * (v (eOut l).val ⬝ᵥ x0 - c (eOut l).val))
      (fun l : Fin Out.card => sgnOut l * (v (eOut l).val ⬝ᵥ dir))
      (fun l => Or.inl (hsgnOut_pos l))
    let x1 : Point d := x0 + t • dir
    have hKm_sub_x1 : Km ⊆ J0 x1 := by
      intro i hiKm
      obtain ⟨β, hβ⟩ := hKm_span i hiKm
      have hiS0 : i ∈ S0 := hKm_sub hiKm
      have hx0i : v i ⬝ᵥ x0 = c i := (Finset.mem_filter.mp hiS0).2
      have hdiri : v i ⬝ᵥ dir = 0 := by
        rw [hβ, sum_smul_dotProduct]
        simp [hdir_ker]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hx0i, hdiri, mul_zero, add_zero]
    have hJ0x1_span : ∀ i ∈ J0 x1, ∃ β : Fin r' → ℝ, v i = ∑ j : Fin r', β j • fBK j := by
      intro i hi1
      have hx1i : v i ⬝ᵥ x1 = c i := (Finset.mem_filter.mp hi1).2
      have hiS0 : i ∈ S0 := by
        by_contra hnS0
        have hmOut : i ∈ Out := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnS0⟩
        let l := Out.equivFin ⟨i, hmOut⟩
        have hl : (eOut l).val = i := congrArg Subtype.val (Out.equivFin.symm_apply_apply _)
        have hpos := ht_out l
        have heq_zero : sgnOut l * (v (eOut l).val ⬝ᵥ x0 - c (eOut l).val) +
            t * (sgnOut l * (v (eOut l).val ⬝ᵥ dir)) = 0 := by
          calc sgnOut l * (v (eOut l).val ⬝ᵥ x0 - c (eOut l).val) +
                t * (sgnOut l * (v (eOut l).val ⬝ᵥ dir))
              = sgnOut l * (v i ⬝ᵥ x1 - c i) := by
                  simp only [hl, x1, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
            _ = 0 := by rw [hx1i, sub_self, mul_zero]
        linarith
      by_contra hnot_sp
      have hmBad : i ∈ Bad := Finset.mem_filter.mpr ⟨hiS0, hnot_sp⟩
      let l := Bad.equivFin ⟨i, hmBad⟩
      have hl : (eBad l).val = i := congrArg Subtype.val (Bad.equivFin.symm_apply_apply _)
      have hx0i : v i ⬝ᵥ x0 = c i := (Finset.mem_filter.mp hiS0).2
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hx0i] at hx1i
      have hprod0 : t * (v i ⬝ᵥ dir) = 0 := by linarith
      rcases mul_eq_zero.mp hprod0 with rfl | h0
      · exact lt_irrefl 0 ht_pos
      · exact hdir_bad l (by rwa [hl])
    let uDual' : Fin r' → Point d := fun j => Classical.choose (hBK_surj (Pi.single j 1 : Point r'))
    have huDual' : ∀ l j : Fin r', fBK l ⬝ᵥ uDual' j = (Pi.single j 1 : Point r') l := by
      intro l j
      dsimp only [uDual']
      exact Classical.choose_spec (hBK_surj (Pi.single j 1 : Point r')) l
    have hJ0x1_max : ∀ B' : Finset (Fin m), B' ⊆ J0 x1 →
        LinearIndependent ℝ (fun b : B' => v b.val) → B'.card ≤ r' := by
      intro B' hB'sub hB'li
      let eB' := B'.equivFin.symm
      let fProj : Fin B'.card → Point r' := fun s j => v (eB' s).val ⬝ᵥ uDual' j
      have hfProj_li : LinearIndependent ℝ fProj := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hcomb : ∑ s : Fin B'.card, g s • v (eB' s).val = 0 := by
          have hall_sp : ∀ s : Fin B'.card,
              v (eB' s).val = ∑ j : Fin r', fProj s j • fBK j := by
            intro s
            obtain ⟨β, hβ⟩ := hJ0x1_span (eB' s).val (hB'sub (eB' s).property)
            have hβ_eq : ∀ j : Fin r', fProj s j = β j := by
              intro j
              dsimp only [fProj]
              rw [hβ, sum_smul_dotProduct]
              simp [huDual', Pi.single_apply]
            rw [hβ]
            refine Finset.sum_congr rfl fun j _ => by rw [hβ_eq j]
          calc ∑ s : Fin B'.card, g s • v (eB' s).val
              = ∑ s : Fin B'.card, g s • ∑ j : Fin r', fProj s j • fBK j :=
                  Finset.sum_congr rfl fun s _ => by rw [← hall_sp s]
            _ = ∑ j : Fin r', (∑ s : Fin B'.card, g s * fProj s j) • fBK j := by
                  ext p
                  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
                    Finset.sum_mul, mul_assoc]
                  exact Finset.sum_comm
            _ = 0 := by
                  refine Finset.sum_eq_zero fun j _ => ?_
                  have hj := congr_fun hg j
                  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
                  rw [hj, zero_smul]
        have hli' := hB'li.comp eB' eB'.injective
        exact Fintype.linearIndependent_iff.mp hli' g hcomb
      exact card_le_of_linearIndependent r' B'.card fProj hfProj_li
    have hJ0x1_dep : ¬ LinearIndependent ℝ (fun i : J0 x1 => v i.val) :=
      fun hli => hKm_dep (hli.comp (subEmbedding hKm_sub_x1) (subEmbedding hKm_sub_x1).injective)
    exact hr_min r' hr'_lt ⟨x1, BK, hBK_sub.trans hKm_sub_x1, rfl, hBK_li, hJ0x1_max, hJ0x1_dep⟩
  exact false_of_uniform_central hr_pos hr_lt_N w hUw hWw


end

end Mo378052Proof

theorem OMA.solution : type_of% @OMA.S_mo_378052.main := by
  intro d m _hd v c hv_ne
  exact ⟨Mo378052Proof.converse_aux d m v c hv_ne,
    Mo378052Proof.forward_aux d m v c⟩
