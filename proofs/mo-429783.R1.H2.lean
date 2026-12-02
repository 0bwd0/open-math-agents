import OMAReductions.R_mo_429783_R1

/-!
Finite square-root-level bound for MathOverflow 429783, reduction R1.H2.
Statement credit: @jarrettbranch. Reduction credit: @willtucker42, merged PR #128643.
OpenAI Codex formalized the finite image bound for @follperson.
-/
namespace PrimeSquareLevels
open Finset

def primeSum (r : ℕ) : ℕ := ∑ p ∈ (range (r+1)).filter Nat.Prime, p

lemma squarePrimeSum_eq (x : ℕ) : OMA.S_mo_429783.S x = primeSum x.sqrt := by
  have he : (range (x+1)).filter (fun p => p.Prime ∧ p^2 ≤ x) =
      (range (x.sqrt+1)).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨_, hp, hp2⟩
      have := Nat.le_sqrt'.mpr hp2
      exact ⟨by omega, hp⟩
    · rintro ⟨hps, hp⟩
      have hpx := Nat.sqrt_le_self x
      exact ⟨by omega, hp, Nat.le_sqrt'.mp (by omega)⟩
  unfold OMA.S_mo_429783.S primeSum
  rw [he]

/-- Any equality set with a function of the integer square root has at most
`√n+1` distinct values of its other side. -/
theorem level_bound (n : ℕ) (f g : ℕ → ℕ) :
    (((Icc 1 n).filter fun x => f x.sqrt = g x).image g).card ≤ n.sqrt + 1 := by
  let hit := (Icc 1 n).filter fun x => f x.sqrt = g x
  have he : hit.image g = hit.image (fun x => f x.sqrt) := by
    apply image_congr
    intro x hx
    exact (mem_filter.mp hx).2.symm
  calc
    (hit.image g).card = (hit.image (fun x => f x.sqrt)).card := congrArg card he
    _ = ((hit.image Nat.sqrt).image f).card := by rw [image_image]; rfl
    _ ≤ (hit.image Nat.sqrt).card := card_image_le
    _ ≤ (range (n.sqrt+1)).card := by
      apply card_le_card
      intro r hr
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
      have hxn := (mem_Icc.mp (mem_filter.mp hx).1).2
      exact mem_range.mpr (by have := Nat.sqrt_le_sqrt hxn; omega)
    _ = n.sqrt+1 := card_range _

end PrimeSquareLevels

theorem OMA.solution : OMA.R_mo_429783_R1.H2 := by
  intro n
  simpa only [PrimeSquareLevels.squarePrimeSum_eq] using
    PrimeSquareLevels.level_bound n PrimeSquareLevels.primeSum Nat.primeCounting
