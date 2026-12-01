import OMAStatements.S_mo_309299
import Mathlib
open OMA.S_mo_309299
open scoped ENNReal
private theorem expandHop {V : Type} (w : Weight V) (k a b : V) (l : List V) :
    ∃ t : List V, cost w a t b ≤ cost (bypass w k) a l b := by
  induction l generalizing a with
  | nil =>
    by_cases h : w a b ≤ w a k + w k b
    · exact ⟨[], by simp [cost, bypass, min_eq_left h]⟩
    · exact ⟨[k], by simp [cost, bypass, min_eq_right (le_of_not_ge h)]⟩
  | cons x l ih =>
    obtain ⟨t, hb⟩ := ih x
    by_cases h : w a x ≤ w a k + w k x
    · exact ⟨x :: t, by simpa [cost, bypass, min_eq_left h] using add_le_add_right hb (w a x)⟩
    · exact ⟨k :: x :: t, by simpa [cost, bypass, min_eq_right (le_of_not_ge h), add_assoc] using add_le_add_right hb (w a k + w k x)⟩
private theorem shrink {V : Type} [DecidableEq V] (w : Weight V) (k a b : V) (l : List V) :
    cost (bypass w k) a (l.filter (· != k)) b ≤ cost w a l b ∧
    cost (bypass w k) a (l.filter (· != k)) b ≤ w a k + cost w k l b := by
  induction l generalizing a with
  | nil => exact ⟨min_le_left .., min_le_right ..⟩
  | cons x l ih =>
    by_cases h : x = k
    · subst x
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, cost]
      exact ⟨(ih a).2, (ih a).2.trans (add_le_add_right le_add_self _)⟩
    · have hf : ((x :: l).filter (· != k)) = x :: (l.filter (· != k)) := by simp [h]
      rw [hf]
      simp only [cost]
      constructor
      · exact add_le_add (min_le_left ..) (ih x).1
      · rw [← add_assoc]
        exact add_le_add (min_le_right ..) (ih x).1
private theorem paths {V : Type} [DecidableEq V] (w : Weight V) (r : List V) (a b : V) :
    (∀ l : List V, ∃ t : List V, (∀ x ∈ t, x ∈ l ∧ x ∉ r) ∧ cost (eliminate w r) a t b ≤ cost w a l b) ∧
    (∀ t : List V, ∃ l : List V, cost w a l b ≤ cost (eliminate w r) a t b) := by
  induction r generalizing w with
  | nil => exact ⟨fun l => ⟨l, by simp, le_rfl⟩, fun t => ⟨t, le_rfl⟩⟩
  | cons k r ih =>
    constructor
    · intro l
      obtain ⟨t, ht, hb⟩ := (ih (bypass w k)).1 (l.filter (· != k))
      refine ⟨t, ?_, hb.trans (shrink w k a b l).1⟩
      intro x hx
      specialize ht x hx
      simp_all
    · intro t
      obtain ⟨u,hu⟩ := (ih (bypass w k)).2 t
      obtain ⟨l,hl⟩ := expandHop w k a b u
      exact ⟨l, hl.trans hu⟩
private theorem mapped {V W : Type} (f : V → W) (w : Weight W) (a b : V) (l : List V) :
    cost (fun i j => w (f i) (f j)) a l b = cost w (f a) (l.map f) (f b) := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => simp [cost, ih]
theorem OMA.solution : type_of% @OMA.S_mo_309299.main := by
  classical
  intro V _ w hs hz S r hn hc a b
  obtain ⟨f,g⟩ := paths w r a.val b.val
  unfold distance
  apply le_antisymm
  · apply le_iInf
    intro l
    obtain ⟨t,ht,hb⟩ := f l
    let u : List S := t.attach.map (fun x => ⟨x.val, by simpa [hc] using (ht x.val x.property).2⟩)
    apply (iInf_le _ u).trans
    rw [mapped Subtype.val]
    simpa [u, List.map_map, Function.comp_def] using hb
  · apply le_iInf
    intro t
    rw [mapped Subtype.val]
    obtain ⟨l,hl⟩ := g (t.map Subtype.val)
    exact (iInf_le _ l).trans hl
