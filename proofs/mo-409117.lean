import OMAStatements.S_mo_409117
import Mathlib
namespace OMA.S_mo_409117
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m : ℕ}
private theorem masks_all {k : ℕ} (p : Fin k → Bool) : p ∈ masks k := by
  induction k with
  | zero => simp [masks, Subsingleton.elim p (fun _ => false)]
  | succ k ih =>
    apply List.mem_flatMap.mpr
    refine ⟨Fin.tail p, ih _, ?_⟩
    have h := Fin.cons_self_tail p
    cases he : p 0 <;> simp_all
private theorem reflA (v : Flow K m → K) (x) : atLeast v x x := ⟨le_rfl, fun _ => le_rfl⟩
private theorem transA {v : Flow K m → K} {x y z} (h : atLeast v x y) (i : atLeast v y z) : atLeast v x z := by
  refine ⟨i.1.trans h.1, fun e => ?_⟩
  have hy : v x = v y := le_antisymm (e ▸ i.1) h.1
  exact (h.2 hy).trans (i.2 (hy.symm.trans e))
private theorem best_spec (v : Flow K m → K) (P : Flow K m → Prop) (xs : List (Flow K m)) (f) (hf : P f) (hx : ∀ x ∈ xs, P x) :
    P (best v f xs) ∧ atLeast v (best v f xs) f ∧ ∀ x ∈ xs, atLeast v (best v f xs) x := by
  induction xs generalizing f with
  | nil => exact ⟨hf, reflA _ _, by simp⟩
  | cons g gs ih =>
    have ht : ∀ x ∈ gs, P x := fun x h => hx x (List.mem_cons_of_mem _ h)
    simp only [best]
    split_ifs with h
    · obtain ⟨hP, hg, hs⟩ := ih g (hx g (by simp)) ht
      have hh : atLeast v g f := by
        rcases h with h | ⟨h, i⟩
        · exact ⟨h.le, fun e => False.elim (h.ne e.symm)⟩
        · exact ⟨h.le, fun _ => i⟩
      exact ⟨hP, transA hg hh, fun x h => (List.mem_cons.mp h).elim (fun e => e ▸ hg) (hs x)⟩
    · obtain ⟨hP, hf', hs⟩ := ih f hf ht
      have hh : atLeast v f g := ⟨le_of_not_gt (fun i => h (Or.inl i)), fun e => le_of_not_gt (fun i => h (Or.inr ⟨e, i.le⟩))⟩
      exact ⟨hP, hf', fun x h => (List.mem_cons.mp h).elim (fun e => e ▸ transA hf' hh) (hs x)⟩
end OMA.S_mo_409117
open OMA.S_mo_409117 in
theorem OMA.solution : type_of% @OMA.S_mo_409117.main := by
  intro K _ _ _ n m a b s t hst c hc mf hm
  have hr (p : Fin m → Bool) (e) : 0 ≤ restrictCap c p e ∧ restrictCap c p e ≤ c e := by
    unfold restrictCap
    split <;> simp [hc]
  have hp (p : Fin m → Bool) := hm (restrictCap c p) (fun e => (hr p e).1)
  apply And.intro
  · apply (best_spec _ (feasible a b s t c) _ _ (hm c hc).1 ?_).1
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨fun e => ⟨((hp p).1.1 e).1, ((hp p).1.1 e).2.trans (hr p e).2⟩, (hp p).1.2⟩
  · intro g hg
    let p := fun e => decide (0 < g e)
    let f := mf (restrictCap c p)
    have hfg : feasible a b s t (restrictCap c p) g := by
      refine ⟨fun e => ⟨(hg.1 e).1, ?_⟩, hg.2⟩
      simp only [restrictCap, p, decide_eq_true_eq]
      split_ifs with h
      · exact (hg.1 e).2
      · exact le_of_not_gt h
    have hsub : support f ⊆ support g := by
      intro e he
      have hpos : 0 < f e := (Finset.mem_filter.mp he).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      by_contra hn
      have hh := ((hp p).1.1 e).2
      simp [restrictCap, p, hn] at hh
      exact (not_lt_of_ge hh) hpos
    have hb := best_spec (fun x => net a b x s) (fun _ => True) ((masks m).map fun q => mf (restrictCap c q)) (mf c) trivial (by simp)
    exact transA (hb.2.2 f (List.mem_map.mpr ⟨p, masks_all p, rfl⟩)) ⟨(hp p).2 g hfg, fun _ => Finset.card_le_card hsub⟩
