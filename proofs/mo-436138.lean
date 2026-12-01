import OMAStatements.S_mo_436138
import Mathlib
open OMA.S_mo_436138 Filter Topology
open scoped BigOperators
private noncomputable def r {n : ℕ} (x : V n) := ∑ i, (x i)^2
private def b (s : ℝ) := 1 + (s-1)^2*(4*s-1)
private lemma rn {n} (x : V n) : 0 ≤ r x := Finset.sum_nonneg fun i _ => sq_nonneg _
private lemma rs {n} (x : V n) (t : ℝ) : r (t • x) = t^2 * r x := by
  simp [r, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
private lemma rz {n} : r (0 : V n) = 0 := by simp [r]
private lemma br {s : ℝ} (h : b s = 0) : s = 0 := by
  have h' : s * ((2*s-9/4)^2+15/16) = 0 := by unfold b at h; linarith only [show s * ((2*s-9/4)^2+15/16) = 1+(s-1)^2*(4*s-1) by ring, h]
  rcases mul_eq_zero.mp h' with h1|h2
  · exact h1
  · nlinarith [sq_nonneg (2*s-9/4)]
private lemma goodR {n} : Good (@r n) := by
  intro x hx y
  have hh : IsLocalMin (fun t : ℝ => r (t • x)) 1 := by
    apply IsLocalMin.comp_continuous (f := r) (g := fun t : ℝ => t • x) (b := 1)
    · simpa using hx
    · fun_prop
  simp_rw [rs] at hh
  have hd := hh.deriv_eq_zero
  have hd' : HasDerivAt (fun t : ℝ => t^2*r x) (2*r x) 1 := by simpa using (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const (r x))
  rw [hd'.deriv] at hd
  linarith [rn y]
theorem OMA.solution : type_of% @OMA.S_mo_436138.main := by
  intro n
  let p : MvPolynomial (Fin (n+1)) ℝ := ∑ i : Fin (n+1), MvPolynomial.X i ^ 2
  let q := 1 + (p-1)^2*(4*p-1)
  have hp : valP p = @r n := by funext x; simp [valP,p,r]
  have hq : valP q = fun x => b (r x) := by funext x; simp [valP,p,q,r,b]
  refine ⟨p,q,?_,?_,?_⟩ <;> simp only [hp,hq]
  · exact goodR
  · intro h
    let u : V n := Pi.single 0 1
    have hu : r u = 1 := by classical simp [r,u,Pi.single_apply,ite_pow]
    have hc : Continuous (@r n) := by unfold r; fun_prop
    have he : ∀ᶠ x in 𝓝 u, (1/4 : ℝ) < r x := tendsto_const_nhds.eventually_lt hc.continuousAt (by rw [hu]; norm_num)
    have hl : IsLocalMin (fun x : V n => b (r x)) u := by
      filter_upwards [he] with x hx
      change b (r u) ≤ b (r x)
      rw [hu]; unfold b; nlinarith [mul_nonneg (sq_nonneg (r x-1)) (show 0 ≤ 4*r x-1 by linarith)]
    have := h u hl 0
    norm_num [hu,rz,b] at this
  · intro A
    constructor
    · intro h x; rw [h]
    · intro h x
      have h0 : r (A 0) = 0 := br (by simpa [rz,b] using h 0)
      have ha : A 0 = 0 := by
        funext i
        have hi : (A 0 i)^2 ≤ r (A 0) := Finset.single_le_sum (f := fun i => (A 0 i)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        rw [h0] at hi
        change A 0 i = 0
        nlinarith [sq_nonneg (A 0 i)]
      have map (v : V n) : A v = A.linear v := by simpa [ha] using A.map_vadd (0 : V n) v
      have ht (t : ℝ) : b (t^2 * r (A x)) = b (t^2*r x) := by
        have hh := h (t • x)
        simpa only [map, map_smul,rs] using hh
      have h1 := ht 1
      have h2 := ht 2
      have h3 := ht 3
      unfold b at h1 h2 h3
      linear_combination 1/4*h1 - 1/40*h2 + 1/540*h3
