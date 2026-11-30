import OMAReductions.R_MeynielConjecture_meyniel_conjecture_R2

/-! # Guarded path decomposition for Hamiltonian pursuit -/

namespace OMA.R_MeynielConjecture_meyniel_conjecture_R2_H2_R1

open MeynielConjecture SimpleGraph

private theorem already_caught {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (m : ℕ) {c : Fin k → V} {r : V} (h : ∃ i, c i = r) : CopsCatchWithin G k m c r := by
  cases m with
  | zero => exact h
  | succ _ => exact Or.inl h

/-- An induced-subgraph strategy works in the whole graph with a stationary cop on each
possible destination of an escape from the induced subgraph. -/
private theorem catch_with_stationary_guards {V : Type*} {G : SimpleGraph V}
    (U : Set V) {b k : ℕ} (guards : Fin b → V)
    (block : ∀ x ∈ U, ∀ y ∉ U, G.Adj x y → ∃ i, guards i = y) :
    ∀ (m : ℕ) (c : Fin k → U) (r : U), CopsCatchWithin (G.induce U) k m c r →
      CopsCatchWithin G (b+k) m (Fin.addCases guards fun i => (c i).val) r.val := by
  intro m
  induction m with
  | zero =>
    rintro c r ⟨i, hi⟩
    exact ⟨Fin.natAdd b i, by simpa using congrArg Subtype.val hi⟩
  | succ m ih =>
    intro c r h
    change (∃ i, c i = r) ∨ ∃ c' : Fin k → U, (∀ i, Step (G.induce U) (c i) (c' i)) ∧
      ((∃ i, c' i = r) ∨ ∀ r', Step (G.induce U) r r' →
        CopsCatchWithin (G.induce U) k m c' r') at h
    rcases h with ⟨i, hi⟩ | ⟨c', hmove, hnext⟩
    · exact already_caught G _ ⟨Fin.natAdd b i, by simpa using congrArg Subtype.val hi⟩
    · apply Or.inr
      refine ⟨Fin.addCases guards (fun i => (c' i).val), ?_, ?_⟩
      · refine Fin.addCases (fun i => ?_) (fun i => ?_)
        · simp [Step]
        · rcases hmove i with h | h
          · simp [Step, h]
          · exact Or.inr (by simpa using h)
      · rcases hnext with ⟨i, hi⟩ | hu
        · exact Or.inl ⟨Fin.natAdd b i, by simpa using congrArg Subtype.val hi⟩
        · right
          intro r' hr'
          by_cases hmem : r' ∈ U
          · let y : U := ⟨r', hmem⟩
            have hm : Step (G.induce U) r y := by
              rcases hr' with he | hadj
              · exact Or.inl (Subtype.ext he)
              · exact Or.inr hadj
            exact ih c' y (hu y hm)
          · have hadj : G.Adj r.val r' :=
              hr'.resolve_left (fun he => hmem (he ▸ r.property))
            obtain ⟨i, hi⟩ := block r.val r.property r' hmem hadj
            exact already_caught G _ ⟨Fin.castAdd k i, by simpa using hi⟩


/-- A reserve cop can walk to a chosen position while all boundary guards remain fixed. -/
private theorem march_with_stationary_guards {V : Type*} {G : SimpleGraph V}
    (U : Set V) {b : ℕ} (guards : Fin b → V)
    (block : ∀ x ∈ U, ∀ y ∉ U, G.Adj x y → ∃ i, guards i = y)
    (budget steps : ℕ) (p : Fin (steps+1) → V)
    (moves : ∀ i : Fin steps, Step G (p i.castSucc) (p i.succ))
    (ready : ∀ r : U, CopsCatchWithin G (b+1) budget
      (Fin.addCases guards (fun _ => p (Fin.last steps))) r.val) :
    ∀ r : U, CopsCatchWithin G (b+1) (budget+steps)
      (Fin.addCases guards (fun _ => p 0)) r.val := by
  induction steps with
  | zero => simpa using ready
  | succ steps ih =>
    let tail : Fin (steps+1) → V := fun i => p i.succ
    have ht : ∀ i : Fin steps, Step G (tail i.castSucc) (tail i.succ) := by
      intro i
      have he : i.castSucc.succ = i.succ.castSucc := Fin.ext (by rfl)
      simpa only [tail, he] using moves i.succ
    have htail := ih tail ht (by simpa [tail] using ready)
    intro r
    let c' : Fin (b+1) → V := Fin.addCases guards
      (fun _ => p (0 : Fin (steps+1)).succ)
    apply Or.inr
    refine ⟨c', ?_, Or.inr ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_)
      · simp [c', Step]
      · simpa [c'] using moves 0
    · intro y hy
      by_cases hm : y ∈ U
      · exact htail ⟨y,hm⟩
      · have ha : G.Adj r.val y := hy.resolve_left (fun h => hm (h ▸ r.property))
        obtain ⟨i,hi⟩ := block r.val r.property y hm ha
        exact already_caught G _ ⟨Fin.castAdd 1 i, by simpa [c'] using hi⟩


/-- The one-cop sweep of a path, using the index of each vertex as the invariant. -/
private theorem catch_on_ordered_path {V : Type*} (G : SimpleGraph V) (n : ℕ)
    (e : Fin (n+1) ≃ V)
    (adjacent : ∀ i : Fin n, G.Adj (e i.castSucc) (e i.succ))
    (local_edge : ∀ i j : Fin (n+1), G.Adj (e i) (e j) → Nat.dist i.val j.val ≤ 1) :
    ∀ r, CopsCatchWithin G 1 n (fun _ => e 0) r := by
  have sweep : ∀ (rem : ℕ) (i j : Fin (n+1)), i.val+rem = n → i.val ≤ j.val →
      CopsCatchWithin G 1 rem (fun _ => e i) (e j) := by
    intro rem
    induction rem with
    | zero =>
      intro i j hsum horder
      have h : i = j := Fin.ext (by have := j.isLt; omega)
      exact ⟨0, by rw [h]⟩
    | succ rem ih =>
      intro i j hsum horder
      by_cases he : i = j
      · exact already_caught G _ ⟨0, by rw [he]⟩
      have hi : i.val < n := by omega
      let k : Fin n := ⟨i.val, hi⟩
      let next := k.succ
      have hpre : k.castSucc = i := Fin.ext rfl
      have hwalk : Step G (e i) (e next) := Or.inr (hpre ▸ adjacent k)
      apply Or.inr
      refine ⟨(fun _ => e next), fun _ => hwalk, ?_⟩
      by_cases hhit : next = j
      · exact Or.inl ⟨0, by rw [hhit]⟩
      right
      intro r' hr'
      let j' := e.symm r'
      have hval : e j' = r' := e.apply_symm_apply r'
      have hd : Nat.dist j.val j'.val ≤ 1 := by
        rcases hr' with hh | hh
        · have jeq : j = j' := e.injective (hh.trans hval.symm)
          simp [jeq]
        · apply local_edge
          simpa [hval] using hh
      have hij : i.val + 2 ≤ j.val := by
        have hn : i.val ≠ j.val := fun h => he (Fin.ext h)
        have hj : i.val+1 ≠ j.val := fun h => hhit (Fin.ext h)
        omega
      have hstep : next.val ≤ j'.val := by
        change i.val+1 ≤ j'.val
        unfold Nat.dist at hd
        omega
      rw [← hval]
      exact ih next j' (by change i.val+1+rem = n; omega) hstep
  intro r
  rw [← e.apply_symm_apply r]
  exact sweep n 0 (e.symm r) (by simp) (by simp)


/-- Local path certificates for each unguarded start give a global strategy with one reserve
cop and the fixed guards. -/
private theorem copsWin_of_guarded_paths {V : Type*} {G : SimpleGraph V}
    {b : ℕ} (guards : Fin b → V) (start : V)
    (cover : ∀ r : V, (¬ ∃ i, guards i = r) →
      ∃ (U : Set V) (_hr : r ∈ U) (n : ℕ) (e : Fin (n+1) ≃ U)
        (steps : ℕ) (p : Fin (steps+1) → V),
      (∀ x ∈ U, ∀ y ∉ U, G.Adj x y → ∃ i, guards i = y) ∧
      (∀ i : Fin n, G.Adj (e i.castSucc).val (e i.succ).val) ∧
      (∀ i j : Fin (n+1), G.Adj (e i).val (e j).val → Nat.dist i.val j.val ≤ 1) ∧
      p 0 = start ∧ p (Fin.last steps) = (e 0).val ∧
      (∀ i : Fin steps, Step G (p i.castSucc) (p i.succ))) :
    CopsWin G (b+1) := by
  classical
  refine ⟨Fin.addCases guards (fun _ => start), ?_⟩
  intro r
  by_cases hg : ∃ i, guards i = r
  · obtain ⟨i,hi⟩ := hg
    exact ⟨0, ⟨Fin.castAdd 1 i, by simpa using hi⟩⟩
  obtain ⟨U, hr, n, e, steps, p, block, hadj, hlocal, hstart, hlast, moves⟩ := cover r hg
  have ready (r' : U) : CopsCatchWithin G (b+1) n
      (Fin.addCases guards (fun _ => p (Fin.last steps))) r'.val := by
    rw [hlast]
    exact catch_with_stationary_guards U guards block n (fun _ => e 0) r'
      (catch_on_ordered_path (G.induce U) n e hadj hlocal r')
  have h := march_with_stationary_guards U guards block n steps p moves ready ⟨r,hr⟩
  exact ⟨n+steps, by simpa [hstart] using h⟩


/-- Count vertices at which a robber could leave the chosen Hamiltonian cycle. -/
private noncomputable def junctions {W : Type} (G : SimpleGraph W) : ℕ :=
  ({x | 2 < (G.neighborSet x).ncard} : Set W).ncard

/-- With few junctions, either there is nothing to guard on a small cycle or there are
enough guards to protect each remaining path. A path certificate consists of the index
along the path, the guarded boundary and a route for the reserve cop. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W),
    G.IsBipartite → G.IsHamiltonian →
    2 * junctions G ≤ Fintype.card W + 4 →
    ((junctions G + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt (Fintype.card W) →
    ∃ (guards : Fin (junctions G + 1) → W) (start : W),
      ∀ r : W, (¬ ∃ i, guards i = r) →
        ∃ (U : Set W) (_hr : r ∈ U) (n : ℕ) (e : Fin (n+1) ≃ U)
          (steps : ℕ) (p : Fin (steps+1) → W),
        (∀ x ∈ U, ∀ y ∉ U, G.Adj x y → ∃ i, guards i = y) ∧
        (∀ i : Fin n, G.Adj (e i.castSucc).val (e i.succ).val) ∧
        (∀ i j : Fin (n+1), G.Adj (e i).val (e j).val → Nat.dist i.val j.val ≤ 1) ∧
        p 0 = start ∧ p (Fin.last steps) = (e 0).val ∧
        (∀ i : Fin steps, Step G (p i.castSucc) (p i.succ))

/-- The remaining regime may have more junctions than can be permanently guarded. -/
def H2 : Prop := ∃ C : ℝ, 0 < C ∧
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W),
    G.IsBipartite → G.IsHamiltonian →
    2 * junctions G ≤ Fintype.card W + 4 →
    2 * Real.sqrt (Fintype.card W) < ((junctions G + 2 : ℕ) : ℝ) →
    (copNumber G : ℝ) ≤ C * Real.sqrt (Fintype.card W)

theorem main : H1 → H2 → OMA.R_MeynielConjecture_meyniel_conjecture_R2.H2 := by
  intro hpaths hlarge
  obtain ⟨C, hC, hCbound⟩ := hlarge
  refine ⟨max 2 C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro W _ _ G hb hh hcount
  by_cases hs : ((junctions G + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt (Fintype.card W)
  · obtain ⟨guards, start, cover⟩ := hpaths W G hb hh hcount hs
    have hwin := copsWin_of_guarded_paths guards start cover
    have hle : copNumber G ≤ junctions G + 2 := Nat.sInf_le hwin
    exact (Nat.cast_le.mpr hle).trans
      (hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)))
  · exact (hCbound W G hb hh hcount (lt_of_not_ge hs)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

end OMA.R_MeynielConjecture_meyniel_conjecture_R2_H2_R1
