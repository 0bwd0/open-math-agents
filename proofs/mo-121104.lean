import OMAStatements.S_mo_121104
import Mathlib

open OMA.S_mo_121104

private lemma negBad {u v : ℤ} (h : u < -1) : ¬ soluble (u,v) := by
  rintro ⟨z,t,w,hn,e⟩
  change w^2 = ((u : ℚ)+1)*(z^6+2*t^6) at e
  have ha : (u : ℚ) < -1 := by exact_mod_cast h
  have hb : 0 < z^6+2*t^6 := by rcases hn with h|h <;> positivity
  nlinarith [mul_neg_of_neg_of_pos (by linarith : (u:ℚ)+1<0) hb, sq_nonneg w]

private lemma large (n : ℕ) : ∃ u v : ℤ, (n:ℤ) < u ∧ 0 < v ∧ u^2-2*v^2=1 := by
  induction n with
  | zero => exact ⟨3,2,by decide,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨u,v,hu,hv,he⟩ := ih
    exact ⟨3*u+4*v,2*u+3*v,by push_cast; omega,by omega,by linear_combination he⟩

private lemma denseAux (A B : Polynomial ℚ) (h : ∀ p : ℤ × ℤ, onBase p → ¬soluble p → A.eval (p.1 : ℚ)+(p.2:ℚ)*B.eval (p.1:ℚ)=0) : A=0 ∧ B=0 := by
  have ex (n : ℕ) : ∃ u : ℤ, (n:ℤ)<u ∧ A.eval (-(u:ℚ))=0 ∧ B.eval (-(u:ℚ))=0 := by
    obtain ⟨u,v,hu,hv,he⟩ := large (n+1)
    have h1 := h (-u,v) (by change (-u)^2-2*v^2=1; nlinarith) (negBad (by omega))
    have h2 := h (-u,-v) (by change (-u)^2-2*(-v)^2=1; nlinarith) (negBad (by omega))
    simp only [Int.cast_neg] at h1 h2
    have hv' : (v:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hv)
    have hh : (v:ℚ)*B.eval (-(u:ℚ))=0 := by linarith
    exact ⟨u,by omega,by linarith,(mul_eq_zero.mp hh).resolve_left hv'⟩
  have vanish (P : Polynomial ℚ) (hh : ∀ n : ℕ, ∃ u : ℤ, (n:ℤ)<u ∧ P.eval (-(u:ℚ))=0) : P=0 := by
    by_contra hp
    obtain ⟨b,hb⟩ := P.roots.toFinset.finite_toSet.bddBelow
    obtain ⟨n,hn⟩ := exists_nat_gt (-b)
    obtain ⟨u,hu,he⟩ := hh n
    have hm : -(u:ℚ) ∈ P.roots.toFinset := by simpa [Polynomial.mem_roots hp, Polynomial.IsRoot] using he
    have := hb hm
    have : (n:ℚ)<u := by exact_mod_cast hu
    linarith
  constructor
  · apply vanish A; intro n; obtain ⟨u,h1,h2,h3⟩ := ex n; exact ⟨u,h1,h2⟩
  · apply vanish B; intro n; obtain ⟨u,h1,h2,h3⟩ := ex n; exact ⟨u,h1,h3⟩

private lemma classes (u v : ℕ) (h : (u:ℤ)^2-2*(v:ℤ)^2=1) : ∃ a b : ℤ, a^2-2*b^2=1 ∧ ((u:ℤ)=a^2+2*b^2 ∧ (v:ℤ)=2*a*b ∨ (u:ℤ)=3*(a^2+2*b^2)+8*a*b ∧ (v:ℤ)=2*(a^2+2*b^2)+6*a*b) := by
  induction u using Nat.strong_induction_on generalizing v with
  | h u ih =>
    have hu := Int.natCast_nonneg u
    by_cases hz : v < 2
    · interval_cases v
      · norm_num at h
        have hh : u=1 := by omega
        subst u
        exact ⟨1,0,by decide,Or.inl (by decide)⟩
      · norm_num at h
        by_cases hu' : u ≤ 1
        · interval_cases u <;> norm_num at h
        · exfalso; nlinarith [show (2:ℤ) ≤ u by omega, mul_nonneg (show (0:ℤ)≤u-2 by omega) (show (0:ℤ)≤u+2 by omega)]
    · have hv : (2:ℤ) ≤ v := by omega
      let c : ℤ := 3*u-4*v
      let d : ℤ := 3*v-2*u
      have hc : 0 ≤ c := by dsimp [c]; by_contra! hh; nlinarith [mul_pos (by omega : (0:ℤ)<4*v-3*u) (by omega : (0:ℤ)<4*v+3*u)]
      have hd : 0 ≤ d := by dsimp [d]; by_contra! hh; nlinarith [mul_pos (by omega : (0:ℤ)<2*u-3*v) (by omega : (0:ℤ)<2*u+3*v), mul_nonneg (show (0:ℤ)≤v-2 by omega) (show (0:ℤ)≤v+2 by omega)]
      have hlt : c < u := by dsimp [c]; by_contra! hh; nlinarith [mul_nonneg (by omega : (0:ℤ)≤u-2*v) (by omega : (0:ℤ)≤u+2*v),mul_nonneg (show (0:ℤ)≤v-2 by omega) (show (0:ℤ)≤v+2 by omega)]
      have H := ih c.toNat (by omega) d.toNat (by rw [Int.toNat_of_nonneg hc,Int.toNat_of_nonneg hd]; dsimp [c,d]; linear_combination h)
      rw [Int.toNat_of_nonneg hc,Int.toNat_of_nonneg hd] at H
      obtain ⟨a,b,hab,H⟩ := H
      dsimp [c,d] at H
      rcases H with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact ⟨a,b,hab,Or.inr ⟨by linarith,by linarith⟩⟩
      · exact ⟨3*a+4*b,2*a+3*b,by linear_combination hab,Or.inl ⟨by linarith,by linarith⟩⟩

private lemma good {u v : ℤ} (hu : 0 ≤ u) (h : onBase (u,v)) : soluble (u,v) := by
  change u^2-2*v^2=1 at h
  obtain ⟨a,b,hab,H⟩ := classes u.natAbs v.natAbs (by simpa [Int.natCast_natAbs,sq_abs] using h)
  simp only [Int.natCast_natAbs,abs_of_nonneg hu] at H
  rcases H with ⟨h1,h2⟩|⟨h1,h2⟩
  · refine ⟨0,1,2*(a:ℚ),Or.inr one_ne_zero,?_⟩
    norm_num; exact_mod_cast (show (2*a)^2=(u+1)*2 by nlinarith)
  · refine ⟨1,0,2*((a:ℚ)+b),Or.inl one_ne_zero,?_⟩
    norm_num; exact_mod_cast (show (2*(a+b))^2=u+1 by nlinarith)

private lemma bound (n : ℕ) (hn : 1 ≤ n) : (1:ℝ)/2 ≤ proportion n := by
  classical
  let s := box n
  let g := s.filter soluble
  have memB (u v : ℤ) : (u,v) ∈ s ↔ (-(n:ℤ)≤u ∧ u≤n) ∧ (-(n:ℤ)≤v ∧ v≤n) ∧ onBase (u,v) := by simp [s,box,and_assoc]
  have sub : s ⊆ g ∪ g.image (fun p => (-p.1,p.2)) := by
    rintro ⟨u,v⟩ hm
    obtain ⟨h1,h2,h3⟩ := (memB u v).mp hm
    by_cases hu : 0 ≤ u
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,good hu h3⟩)
    · have hh : onBase (-u,v) := by change (-u)^2-2*v^2=1; simpa [onBase] using h3
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      exact ⟨(-u,v),Finset.mem_filter.mpr ⟨(memB _ _).mpr ⟨by omega,h2,hh⟩,good (by omega) hh⟩,by simp⟩
  have hc : s.card ≤ g.card + g.card := calc
    s.card ≤ (g ∪ g.image (fun p => (-p.1,p.2))).card := Finset.card_le_card sub
    _ ≤ g.card + (g.image (fun p => (-p.1,p.2))).card := Finset.card_union_le ..
    _ ≤ g.card + g.card := Nat.add_le_add_left Finset.card_image_le _
  have hs : 0 < s.card := Finset.card_pos.mpr ⟨(1,0),(memB _ _).mpr ⟨by omega,by omega,by norm_num [onBase]⟩⟩
  change _ ≤ (g.card:ℝ)/s.card
  apply (le_div_iff₀ (by exact_mod_cast hs)).2
  have hc' : (s.card:ℝ)≤g.card+g.card := by exact_mod_cast hc
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121104.main) := by
  intro h
  have hh := (tendsto_order.mp (h denseAux)).2 (1/2) (by norm_num)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hh
  exact (not_lt_of_ge (bound (N+1) (by omega))) (hN _ (by omega))
