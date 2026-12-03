import OMAStatements.S_mo_79644
import Mathlib

open OMA.S_mo_79644

private lemma window_of_global (G : Subgroup (Equiv.Perm ℕ))
    (r : ℕ → ℕ → Prop) (hord : StrictOrder r)
    (hinv : ∀ (g : G) x y, r x y ↔ r (g.val x) (g.val y)) (n : ℕ) :
    Window G n := by
  refine ⟨fun a b => r a.1 b.1, ⟨fun x => hord.1 x.1, fun x y z => hord.2.1 x.1 y.1 z.1,
    fun x y hne => hord.2.2 x.1 y.1 (fun h => hne (Fin.ext h))⟩, ?_⟩
  intro g a b c d hac hbd
  rw [← hac, ← hbd]
  exact hinv g a.1 b.1

private lemma global_of_windows (G : Subgroup (Equiv.Perm ℕ)) (hwin : ∀ n, Window G n) :
    ∃ r : ℕ → ℕ → Prop, StrictOrder r ∧ ∀ (g : G) x y, r x y ↔ r (g.val x) (g.val y) := by
  classical
  let C : ℕ → Set (ℕ × ℕ → Bool) := fun n =>
    {f : ℕ × ℕ → Bool |
      (∀ x : Fin n, f (x.1, x.1) = false) ∧
      (∀ x y z : Fin n, f (x.1, y.1) = true → f (y.1, z.1) = true → f (x.1, z.1) = true) ∧
      (∀ x y : Fin n, x ≠ y → f (x.1, y.1) = true ∨ f (y.1, x.1) = true) ∧
      (∀ (g : G) (a b c d : Fin n), g.val a.1 = c.1 → g.val b.1 = d.1 →
        f (a.1, b.1) = f (c.1, d.1))}
  have hclosed_eq : ∀ (p : ℕ × ℕ) (b : Bool), IsClosed {f : ℕ × ℕ → Bool | f p = b} :=
    fun p b => isClosed_eq (continuous_apply p) continuous_const
  have hclosed : ∀ n, IsClosed (C n) := by
    intro n
    have h1 : IsClosed {f : ℕ × ℕ → Bool | ∀ x : Fin n, f (x.1, x.1) = false} := by
      simpa only [Set.setOf_forall] using isClosed_iInter fun x : Fin n => hclosed_eq (x.1, x.1) false
    have h2 : IsClosed {f : ℕ × ℕ → Bool |
        ∀ x y z : Fin n, f (x.1, y.1) = true → f (y.1, z.1) = true → f (x.1, z.1) = true} := by
      simp only [Set.setOf_forall]
      refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z => ?_
      have heq : {f : ℕ × ℕ → Bool |
          f (x.1, y.1) = true → f (y.1, z.1) = true → f (x.1, z.1) = true} =
          ({f : ℕ × ℕ → Bool | f (x.1, y.1) = false} ∪
           {f : ℕ × ℕ → Bool | f (y.1, z.1) = false}) ∪
           {f : ℕ × ℕ → Bool | f (x.1, z.1) = true} := by
        ext f
        cases hxy : f (x.1, y.1) <;> cases hyz : f (y.1, z.1) <;> cases hxz : f (x.1, z.1) <;> simp
      rw [heq]
      exact ((hclosed_eq _ _).union (hclosed_eq _ _)).union (hclosed_eq _ _)
    have h3 : IsClosed {f : ℕ × ℕ → Bool |
        ∀ x y : Fin n, x ≠ y → f (x.1, y.1) = true ∨ f (y.1, x.1) = true} := by
      simp only [Set.setOf_forall]
      refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ => ?_
      have heq : {f : ℕ × ℕ → Bool | f (x.1, y.1) = true ∨ f (y.1, x.1) = true} =
          {f : ℕ × ℕ → Bool | f (x.1, y.1) = true} ∪ {f : ℕ × ℕ → Bool | f (y.1, x.1) = true} := rfl
      rw [heq]
      exact (hclosed_eq _ _).union (hclosed_eq _ _)
    have h4 : IsClosed {f : ℕ × ℕ → Bool |
        ∀ (g : G) (a b c d : Fin n), g.val a.1 = c.1 → g.val b.1 = d.1 →
          f (a.1, b.1) = f (c.1, d.1)} := by
      simp only [Set.setOf_forall]
      refine isClosed_iInter fun g => isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_iInter fun c => isClosed_iInter fun d => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => ?_
      exact isClosed_eq (continuous_apply (a.1, b.1)) (continuous_apply (c.1, d.1))
    exact h1.inter (h2.inter (h3.inter h4))
  have hanti : ∀ n, C (n + 1) ⊆ C n := by
    intro n f ⟨h1, h2, h3, h4⟩
    refine ⟨fun x => h1 x.castSucc,
      fun x y z => h2 x.castSucc y.castSucc z.castSucc,
      fun x y hne => h3 x.castSucc y.castSucc (fun h => hne (Fin.castSucc_inj.mp h)),
      fun g a b c d hac hbd => h4 g a.castSucc b.castSucc c.castSucc d.castSucc hac hbd⟩
  have hne : ∀ n, (C n).Nonempty := by
    intro n
    obtain ⟨r, ⟨hirr, htr, htot⟩, hinv⟩ := hwin n
    refine ⟨fun p => if h : p.1 < n ∧ p.2 < n then decide (r ⟨p.1, h.1⟩ ⟨p.2, h.2⟩) else false,
      ?_, ?_, ?_, ?_⟩
    · intro x
      simp only [x.2, and_self, ↓reduceDIte, decide_eq_false_iff_not]
      exact hirr x
    · intro x y z hxy hyz
      simp only [x.2, y.2, z.2, and_self, ↓reduceDIte, decide_eq_true_eq] at hxy hyz ⊢
      exact htr x y z hxy hyz
    · intro x y hxy
      simp only [x.2, y.2, and_self, ↓reduceDIte, decide_eq_true_eq]
      exact htot x y hxy
    · intro g a b c d hac hbd
      simp only [a.2, b.2, c.2, d.2, and_self, ↓reduceDIte]
      exact decide_eq_decide.mpr (hinv g a b c d hac hbd)
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hanti hne (fun n => (hclosed n).isCompact) hclosed
  rw [Set.mem_iInter] at hf
  refine ⟨fun x y => f (x, y) = true, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    have h0 := (hf (x + 1)).1 ⟨x, Nat.lt_succ_self x⟩
    simp [hx] at h0
  · intro x y z hxy hyz
    let n := max (max x y) z + 1
    exact (hf n).2.1 ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨z, by omega⟩ hxy hyz
  · intro x y hxy
    let n := max x y + 1
    exact (hf n).2.2.1 ⟨x, by omega⟩ ⟨y, by omega⟩ (fun h => hxy (congrArg Fin.val h))
  · intro g x y
    let n := max (max x y) (max (g.val x) (g.val y)) + 1
    have heq := (hf n).2.2.2 g ⟨x, by omega⟩ ⟨y, by omega⟩
      ⟨g.val x, by omega⟩ ⟨g.val y, by omega⟩ rfl rfl
    rw [heq]

theorem OMA.solution : type_of% @OMA.S_mo_79644.main := by
  intro G
  exact ⟨fun ⟨r, hord, hinv⟩ => window_of_global G r hord hinv, global_of_windows G⟩
