import OMAStatements.S_mo_231789
import Mathlib
open MvPolynomial
private lemma line_cancel {K : Type*} [Field K] [Infinite K] {n : ℕ}
 (p w : Fin n → K) (q g : MvPolynomial (Fin n) K) (hw : eval w q ≠ 0)
 (h : ∀ a b : K, eval (a • p + b • w) (q*g) = 0) (a b : K) : eval (a • p + b • w) g = 0 := by
 let v := a • p + b • w
 let φ := eval₂Hom (Polynomial.C : K →+* Polynomial K) (fun i => Polynomial.C (v i) + Polynomial.X * Polynomial.C (w i - v i))
 have ev (t : K) (f : MvPolynomial (Fin n) K) : (φ f).eval t = eval (fun i => v i + t*(w i-v i)) f := by
  change ((Polynomial.evalRingHom t).comp φ) f = _
  rw [show (Polynomial.evalRingHom t).comp φ = eval (fun i => v i + t*(w i-v i)) by ext i <;> simp [φ]]
 have hz : φ (q*g) = 0 := by
  apply Polynomial.funext
  intro t
  rw [ev, Polynomial.eval_zero]
  have he : (fun i => v i + t*(w i-v i)) = ((1-t)*a) • p + ((1-t)*b+t) • w := by
   funext i
   simp [v, smul_eq_mul]; ring
  rw [he]; apply h
 rw [map_mul, mul_eq_zero] at hz
 rcases hz with hh|hh
 · exfalso; apply hw
   simpa [hh] using (ev 1 q).symm
 · change eval v g = 0
   simpa only [hh, Polynomial.eval_zero, zero_mul, add_zero] using (ev 0 g).symm

theorem OMA.solution : type_of% @OMA.S_mo_231789.main := by
 intro K _ _ n hn q hq hdeg E hE D hD dense lines
 classical
 choose w hw hl using lines
 let P (f : MvPolynomial (Fin n) K) := ∀ p (hp : p ∈ D) (a b : K), eval (a • p + b • w p hp) f = 0
 have kill (f : MvPolynomial (Fin n) K) (hf : P f) : f = 0 := by
  induction m : f.totalDegree using Nat.strong_induction_on generalizing f with
  | h m ih =>
   by_contra hnz
   have hd := dense f (fun p hp t => by simpa using hf p hp t 0)
   let I : Ideal (MvPolynomial (Fin n) K) := Ideal.span {q}
   have hmem : f ∈ vanishingIdeal K (zeroLocus K I) := by
    intro x hx
    apply hd
    exact hx q (Ideal.subset_span (by simp))
   rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
   change f ∈ (Ideal.span {q}).radical at hmem
   rw [((Ideal.span_singleton_prime hq.ne_zero).2 hq.prime).radical] at hmem
   obtain ⟨g,hg⟩ := Ideal.mem_span_singleton.mp hmem
   have hg0 : g ≠ 0 := by rintro rfl; simp_all
   have lt : g.totalDegree < f.totalDegree := by
    rw [hg, totalDegree_mul_of_isDomain hq.ne_zero hg0]
    have := hdeg.totalDegree hq.ne_zero
    omega
   apply hg0
   apply ih g.totalDegree (by omega) g _ rfl
   intro p hp a b
   apply line_cancel p (w p hp) q g (hw p hp) _ a b
   simpa [← hg] using hf p hp
 intro x hx f hf
 rw [kill f (fun p hp a b => hl p hp a b f hf), map_zero]
