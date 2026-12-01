import OMAStatements.S_mo_92082
import Mathlib
open OMA.S_mo_92082
open scoped Topology
namespace OMA.FaceProof
private lemma lin {m} (u x y : V m) (s t : ℝ) : dotProduct u (s • x + t • y) = s * dotProduct u x + t * dotProduct u y := by simp [dotProduct_add, dotProduct_smul, smul_eq_mul]
private lemma bound {s t p q b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t=1) (hp : p ≤ b) (hq : q ≤ b) : s*p+t*q ≤ b := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hp), mul_nonneg ht (sub_nonneg.mpr hq), congrArg (· * b) hst]
private lemma slices {m n} (a : Fin n → V m) (b : Fin n → ℝ) (I : Finset (Fin n)) : Face (region a b) (slice a b I) := by
  constructor
  · intro x hx y hy s t hs ht hst
    constructor
    · intro i
      rw [lin]; exact bound hs ht hst (hx.1 i) (hy.1 i)
    · intro i hi; rw [lin, hx.2 i hi, hy.2 i hi, ← add_mul, hst, one_mul]
  · constructor
    · exact fun _ h => h.1
    · intro x hx y hy z hz hseg
      obtain ⟨s,t,hs,ht,hst,rfl⟩ := hseg
      refine ⟨hx, fun i hi => ?_⟩
      have h := hz.2 i hi
      rw [lin] at h
      by_contra! hne
      have hlt := lt_of_le_of_ne (hx i) hne
      nlinarith [mul_pos hs (sub_pos.mpr hlt), mul_nonneg ht.le (sub_nonneg.mpr (hy i)), congrArg (· * b i) hst]
private lemma classify {m n} (a : Fin n → V m) (b : Fin n → ℝ) (F : Set (V m)) : Face (region a b) F ↔ F = ∅ ∨ ∃ I, F = slice a b I := by
  classical
  constructor
  · intro ⟨hc,he⟩
    rcases F.eq_empty_or_nonempty with h|⟨w,hw⟩
    · exact Or.inl h
    right
    let A := fun x : V m => Finset.univ.filter (fun i => dotProduct (a i) x = b i)
    have hex : ∃ j : ℕ, ∃ x ∈ F, (A x).card = j := ⟨_,w,hw,rfl⟩
    obtain ⟨x,hx,hcard⟩ := Nat.find_spec hex
    refine ⟨A x, Set.Subset.antisymm ?_ ?_⟩
    · intro y hy
      let z := (1/2 : ℝ) • x + (1/2 : ℝ) • y
      have hz : z ∈ F := hc hx hy (by norm_num) (by norm_num) (by norm_num)
      have hsub : A z ⊆ A x ∩ A y := by
        intro i hi
        have h := (Finset.mem_filter.mp hi).2
        change dotProduct (a i) ((1/2 : ℝ) • x + (1/2 : ℝ) • y) = b i at h
        rw [lin] at h
        have h1 := he.subset hx i
        have h2 := he.subset hy i
        simp only [A, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor <;> linarith
      have hzx : A z = A x := Finset.eq_of_subset_of_card_le (fun i hi => (Finset.mem_inter.mp (hsub hi)).1) (by rw [hcard]; exact Nat.find_min' hex ⟨z,hz,rfl⟩)
      refine ⟨he.subset hy, fun i hi => ?_⟩
      rw [← hzx] at hi
      exact (Finset.mem_filter.mp (Finset.mem_inter.mp (hsub hi)).2).2
    · intro y hy
      have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, (1+t)*dotProduct (a i) x + (-t)*dotProduct (a i) y ≤ b i := by
        apply Filter.eventually_all.mpr
        intro i
        by_cases h : dotProduct (a i) x = b i
        · have h' := hy.2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
          filter_upwards [] with t; rw [h,h']; linarith
        · have hlt := lt_of_le_of_ne (he.subset hx i) h
          let f := fun t : ℝ => (1+t)*dotProduct (a i) x + (-t)*dotProduct (a i) y
          have hc' : Continuous f := by dsimp [f]; fun_prop
          have hlt' : f 0 < b i := by simpa [f] using hlt
          exact (hc'.continuousAt.eventually_lt continuousAt_const hlt').mono (fun _ h => h.le)
      have hev' := Filter.Eventually.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0) hev
      obtain ⟨t, ht, h⟩ := (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi 0) hev').exists
      change 0 < t at ht
      let z := (1+t) • x + (-t) • y
      have hz : z ∈ region a b := fun i => by change dotProduct (a i) ((1+t) • x + (-t) • y) ≤ b i; rw [lin]; exact h i
      apply he.left_mem_of_mem_openSegment hy.1 hz hx
      have hne : 1+t ≠ 0 := by positivity
      refine ⟨t/(1+t),1/(1+t),by positivity,by positivity,by field_simp; ring,?_⟩
      ext j; simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
  · rintro (rfl|⟨I,rfl⟩)
    · exact ⟨convex_empty, ⟨Set.empty_subset _, by simp⟩⟩
    · exact slices a b I
end OMA.FaceProof

theorem OMA.solution : type_of% @OMA.S_mo_92082.main := by
  intro n m k hn hk a hgen hbdd
  dsimp only
  refine ⟨fun F => OMA.FaceProof.classify .., ?_⟩
  rw [OMA.FaceProof.classify]
  let b : Fin n → ℝ := fun i => if i.val < k then 0 else 1
  have h0 : (0 : V m) ∈ region a b := by intro i; simp [b]; split <;> norm_num
  change (region a b = ∅ ∨ _) ↔ region a b = _
  constructor
  · rintro (he|⟨I,hI⟩)
    · rw [he] at h0; contradiction
    · change region a b = _ at hI
      rw [hI] at h0 ⊢
      have hem : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by intro i hi; have hh := h0.2 i hi; simpa using hh)
      subst I; ext x; simp [slice]
  · intro h; right; refine ⟨∅,?_⟩; change region a b = _; rw [h]; ext x; simp [slice]
