import OMAStatements.S_mo_284437
import Mathlib
open OMA.S_mo_284437 Filter Topology
private lemma smallPow {k R e : ℝ} (hk : 0 ≤ k) (hk' : k < 1) (he : 0 < e) : ∃ N : ℕ, ∀ n ≥ N, k^n * R < e := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hk hk').mul_const R
  rw [zero_mul] at h
  exact eventually_atTop.mp (h.eventually_lt_const he)

theorem OMA.solution : type_of% @OMA.S_mo_284437.main := by
  intro S hs P _ hI complete G k hk hk1 contract
  let x : S := Classical.choice hs
  let u : ℕ → S := fun n => G^[n] x
  have step (n : ℕ) : u (n+1) = G (u n) := Function.iterate_succ_apply' G n x
  have iter (p q : S) (r : ℝ) (hr : 0 < r) (n : ℕ) : P.F p q r ≤ P.F (G^[n] p) (G^[n] q) (k^n*r) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
      exact ih.trans (contract _ _ _ (by positivity))
  have chain (a : I) (ha : (a : ℝ) < 1) (hi : P.T a a = a) : ∃ R : ℝ, 0 < R ∧ ∀ m, a ≤ P.F x (u m) R := by
    obtain ⟨t,ht,hat⟩ := P.tail x (G x) a ha
    let R := t/(1-k)
    have hd : 0 < 1-k := by linarith
    have hr : 0 < R := div_pos ht hd
    have heq : t + k*R = R := by dsimp [R]; field_simp; ring
    refine ⟨R,hr,?_⟩
    intro m
    induction m with
    | zero => change a ≤ P.F x x R; rw [(P.separated x x).mp rfl R hr]; exact a.property.2
    | succ m ih =>
      rw [step, ← heq]
      calc
        a = P.T a a := hi.symm
        _ ≤ P.T (P.F x (G x) t) (P.F (G x) (G (u m)) (k*R)) := P.mono hat (ih.trans (contract _ _ _ hr))
        _ ≤ _ := P.triangle _ _ _ _ _ ht.le (by positivity)
  have fund : Fundamental P u := by
    intro e he l hl
    obtain ⟨a,ha,ha1,hi⟩ := hI (1-l) (by linarith)
    obtain ⟨R,hR,hm⟩ := chain a ha1 hi
    obtain ⟨N,hN⟩ := smallPow (R := R) hk.le hk1 he
    have aux (i j : ℕ) (h : N ≤ i) (hij : i ≤ j) : a ≤ P.F (u i) (u j) e := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hij
      have h0 := (hm d).trans (iter x (u d) R hR i)
      change a ≤ P.F (G^[i] x) (G^[i+d] x) e
      rw [Function.iterate_add_apply]
      exact h0.trans (P.increasing _ _ (hN i h).le)
    refine ⟨N, fun n hn m hm' => ?_⟩
    rcases le_total n m with h | h
    · exact ha.trans_le (aux n m hn h)
    · rw [P.symm]; exact ha.trans_le (aux m n hm' h)
  obtain ⟨p,hp⟩ := complete u fund
  have eqOne (b : I) (h : ∀ r : ℝ, r < 1 → r ≤ (b : ℝ)) : b = 1 := by
    apply Subtype.ext
    change (b : ℝ) = 1
    apply le_antisymm b.property.2
    by_contra! hb
    obtain ⟨v,hv,hv'⟩ := exists_between hb
    exact (not_le_of_gt hv) (h v hv')
  have fixed : G p = p := by
    apply (P.separated _ _).mpr
    intro e he
    apply eqOne
    intro r hr
    obtain ⟨a,hra,ha,hi⟩ := hI r hr
    have he2 : 0 < e/2 := by linarith
    obtain ⟨N,hN⟩ := hp (e/2) he2 (1-a) (by linarith)
    have low (n : ℕ) (hn : N ≤ n) : a ≤ P.F (u n) p (e/2) := by
      have := hN n hn
      change (a : ℝ) ≤ _
      linarith
    have h1 := (low N le_rfl).trans (contract _ _ _ he2)
    have h2 := h1.trans (P.increasing _ _ (show k*(e/2) ≤ e/2 by nlinarith [mul_pos (sub_pos.mpr hk1) he2]))
    rw [P.symm, ← step] at h2
    have h3 := P.mono h2 (low (N+1) (by omega))
    rw [hi] at h3
    have h4 := h3.trans (P.triangle _ _ _ _ _ he2.le he2.le)
    rw [show e/2+e/2=e by ring] at h4
    exact hra.le.trans h4
  refine ⟨p,fixed,?_⟩
  intro q hq
  apply (P.separated _ _).mpr
  intro e he
  apply eqOne
  intro r hr
  obtain ⟨R,hR,h⟩ := P.tail q p r hr
  obtain ⟨N,hN⟩ := smallPow (R := R) hk.le hk1 he
  have h' := iter q p R hR N
  rw [Function.IsFixedPt.iterate hq N, Function.IsFixedPt.iterate fixed N] at h'
  exact h.trans (h'.trans (P.increasing _ _ (hN N le_rfl).le))
