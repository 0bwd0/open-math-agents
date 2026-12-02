import OMAStatements.S_arxiv_2311_03234
import Mathlib

namespace OMA.W286

def negS (S : Finset (Finset ℤ)) (hs : ∀ s ∈ S, s.image Neg.neg ∈ S) (s : S) : S :=
  ⟨s.val.image Neg.neg, hs s.val s.property⟩

theorem negS_negS (S : Finset (Finset ℤ)) (hs : ∀ s ∈ S, s.image Neg.neg ∈ S) (s : S) :
    negS S hs (negS S hs s) = s := by
  apply Subtype.ext
  simp [negS, Finset.image_image]

def phi (S : Finset (Finset ℤ)) (hs : ∀ s ∈ S, s.image Neg.neg ∈ S) {n : ℕ}
    (w : Fin n → S) : Fin n → S :=
  fun i => negS S hs (w (Fin.rev i))

theorem phi_phi (S : Finset (Finset ℤ)) (hs : ∀ s ∈ S, s.image Neg.neg ∈ S) {n : ℕ}
    (w : Fin n → S) : phi S hs (phi S hs w) = w := by
  funext i
  simp [phi, negS_negS]

theorem exc_phi (S : Finset (Finset ℤ)) (hs : ∀ s ∈ S, s.image Neg.neg ∈ S) {n : ℕ}
    (w : Fin n → S) (hw : OMA.S_arxiv_2311_03234.IsExcursion w) :
    OMA.S_arxiv_2311_03234.IsExcursion (phi S hs w) := by
  obtain ⟨h, h0, hl, hnn, hstep⟩ := hw
  refine ⟨fun j => h (Fin.rev j), ?_, ?_, ?_, ?_⟩
  · simpa using hl
  · simpa using h0
  · intro i; exact hnn _
  · intro i
    have := hstep (Fin.rev i)
    show _ ∈ (w (Fin.rev i)).val.image Neg.neg
    refine Finset.mem_image.mpr ⟨_, this, ?_⟩
    dsimp only
    rw [Fin.rev_succ, Fin.rev_castSucc]; ring

end OMA.W286

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_03234.main := by
  intro S _ hs R _ p n
  classical
  unfold OMA.S_arxiv_2311_03234.excursionCoeff
  have hinv : Function.Involutive (OMA.W286.phi S hs (n := n)) := OMA.W286.phi_phi S hs
  have hiff : ∀ w : Fin n → S, OMA.S_arxiv_2311_03234.IsExcursion (OMA.W286.phi S hs w) ↔
      OMA.S_arxiv_2311_03234.IsExcursion w := by
    intro w
    constructor
    · intro h
      have := OMA.W286.exc_phi S hs _ h
      rwa [OMA.W286.phi_phi] at this
    · exact OMA.W286.exc_phi S hs w
  refine Fintype.sum_equiv hinv.toPerm _ _ ?_
  intro w
  split_ifs with h1 h2 h2
  · refine Fintype.prod_equiv Fin.revPerm _ _ ?_
    intro i
    congr 1
    apply Subtype.ext
    simp [OMA.W286.phi, OMA.W286.negS, Finset.image_image]
  · exact absurd ((hiff w).2 h1) h2
  · exact absurd ((hiff w).1 h2) h1
  · rfl
