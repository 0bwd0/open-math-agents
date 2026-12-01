import OMAStatements.S_mo_86884
import Mathlib
open OMA.S_mo_86884
namespace WinnerAlgo
variable {n : ℕ}
def step (X : Finset (State n)) : Finset (State n) := Finset.univ.filter fun s => (s.1 = false ∧ s.2.2.2 = ∅) ∨ (s.1 = true ∧ (next s ∩ X).Nonempty) ∨ (s.1 = false ∧ s.2.2.2 ≠ ∅ ∧ next s ⊆ X)
def layer : ℕ → Finset (State n)
| 0 => ∅
| k+1 => layer k ∪ step (layer k)
def cap (n : ℕ) := Fintype.card (State n) + 1
lemma stable : layer (n:=n) (cap n+1) = layer (cap n) := by
  by_contra bad
  have strict : ∀ k ≤ cap n, layer (n:=n) k ⊂ layer (k+1) := by
    intro k hk
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
    intro eq
    have prop : ∀ j, layer (n:=n) (k+j) = layer (k+j+1) := by
      intro j; induction j with
      | zero => exact eq
      | succ j ih => exact congrArg (fun X => X ∪ step X) ih
    apply bad; symm; simpa [Nat.add_sub_of_le hk] using prop (cap n-k)
  have grow : ∀ k ≤ cap n, k ≤ (layer (n:=n) k).card := by
    intro k; induction k with
    | zero => simp
    | succ k ih => intro h; have := Finset.card_lt_card (strict k (by omega)); have := ih (by omega); omega
  have := grow (cap n) le_rfl
  have := Finset.card_le_univ (layer (n:=n) (cap n))
  unfold cap at *; omega
lemma closed {s : State n} (h : s ∈ step (layer (cap n))) : s ∈ layer (cap n) := by
  rw [← stable]; exact Finset.mem_union_right _ h
lemma complete {s : State n} (h : Wins s) : s ∈ layer (cap n) := by
  induction h with
  | done h => apply closed; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h⟩
  | play ht hu _ ih => apply closed; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl ⟨ht,_,Finset.mem_inter.mpr ⟨hu,ih⟩⟩)⟩
  | reply ht hb _ ih => apply closed; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨ht,hb,fun _ hu => ih _ hu⟩)⟩
lemma sound {s : State n} {k} (h : s ∈ layer k) : Wins s := by
  induction k generalizing s with
  | zero => simp [layer] at h
  | succ k ih =>
    rcases Finset.mem_union.mp h with h|h
    · exact ih h
    rcases (Finset.mem_filter.mp h).2 with h|⟨ht,u,hu⟩|⟨ht,hb,h⟩
    · exact .done h
    · exact .play ht (Finset.mem_inter.mp hu).1 (ih (Finset.mem_inter.mp hu).2)
    · exact .reply ht hb fun u hu => ih (h hu)
def levels (s : State n) := (Finset.range (cap n+1)).filter (fun k => s ∈ layer k)
def rank (s : State n) := if h : (levels s).Nonempty then (levels s).min' h else cap n+1
lemma rle {s : State n} {k} (hk : k ≤ cap n) (h : s ∈ layer k) : rank s ≤ k := by
  have hm : k ∈ levels s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩
  have hh : (levels s).Nonempty := ⟨k,hm⟩
  simp only [rank, dif_pos hh]; exact Finset.min'_le _ _ hm
lemma rmem {s : State n} (hs : Wins s) : s ∈ layer (rank s) := by
  have hm : cap n ∈ levels s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),complete hs⟩
  have hh : (levels s).Nonempty := ⟨_,hm⟩
  simp only [rank,dif_pos hh]; exact (Finset.mem_filter.mp (Finset.min'_mem (levels s) hh)).2
def pick (s : State n) (X : Finset (State n)) := let Y := X.image Encodable.encode; if h : Y.Nonempty then (Encodable.decode (Y.min' h)).getD s else s
lemma pick_mem (s : State n) (X : Finset (State n)) (hx : X.Nonempty) : pick s X ∈ X := by
  have h := hx.image (f := Encodable.encode)
  simp only [pick, dif_pos h]
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp (Finset.min'_mem _ h)
  simpa [← he] using hu
def move (s : State n) := pick s (next s ∩ layer (rank s - 1))
end WinnerAlgo
open WinnerAlgo
theorem OMA.solution : type_of% @OMA.S_mo_86884.main := by
  refine ⟨fun n s => (decide (s ∈ layer (cap n)), move s, rank s), ?_⟩
  intro n s; constructor
  · simpa only [decide_eq_true_eq] using (Iff.intro sound complete : s ∈ layer (cap n) ↔ Wins s)
  intro hw hg
  have hm := rmem hw
  have hc := rle le_rfl (complete hw)
  cases he : rank s with
  | zero => rw [he] at hm; simp [layer] at hm
  | succ k =>
    have hk : k ≤ cap n := by omega
    rw [he] at hm
    have hn : s ∉ layer k := fun h => by have := rle hk h; omega
    have hp := (Finset.mem_union.mp hm).resolve_left hn
    rcases (Finset.mem_filter.mp hp).2 with h|⟨ht,hex⟩|⟨ht,hb,hsub⟩
    · exact (hg h).elim
    · have hx : move s ∈ next s ∩ layer k := by simpa [move, he] using pick_mem s _ hex
      obtain ⟨hu,hl⟩ := Finset.mem_inter.mp hx
      constructor
      · intro _; exact ⟨hu,sound hl, lt_of_le_of_lt (rle hk hl) (by simp [he])⟩
      · simp [ht]
    · constructor
      · simp [ht]
      · intro _ u hu; exact ⟨sound (hsub hu),lt_of_le_of_lt (rle hk (hsub hu)) (by simp [he])⟩
