import OMAStatements.S_mo_222706
import Mathlib

open OMA.S_mo_222706

private theorem good (R : Type*) [Ring R] (hs : SplitPair R) : VeryGood R := by
  intro M _ _ _ _
  obtain ⟨a,b,p,q,hpa,hpb,hqa,hqb⟩ := hs
  apply Submodule.fg_induction (motive := fun N _ => ∃ z : M, Submodule.span R {z} = N) _ _ _ Module.Finite.fg_top
  · intro x
    exact ⟨x,rfl⟩
  · intro N L _ _ hN hL
    obtain ⟨x,rfl⟩ := hN
    obtain ⟨y,rfl⟩ := hL
    let z := a • x + b • y
    refine ⟨z, le_antisymm ?_ (sup_le ?_ ?_)⟩
    · apply (Submodule.span_singleton_le_iff_mem _ _).2
      apply Submodule.add_mem
      · exact (le_sup_left : Submodule.span R {x} ≤ Submodule.span R {x} ⊔ Submodule.span R {y}) (Submodule.mem_span_singleton.mpr ⟨a,rfl⟩)
      · exact (le_sup_right : Submodule.span R {y} ≤ Submodule.span R {x} ⊔ Submodule.span R {y}) (Submodule.mem_span_singleton.mpr ⟨b,rfl⟩)
    · apply (Submodule.span_singleton_le_iff_mem _ _).2
      exact Submodule.mem_span_singleton.mpr ⟨p, by simp [z,smul_add, ← mul_smul,hpa,hpb]⟩
    · apply (Submodule.span_singleton_le_iff_mem _ _).2
      exact Submodule.mem_span_singleton.mpr ⟨q, by simp [z,smul_add, ← mul_smul,hqa,hqb]⟩

private theorem examplePair (K : Type*) [CommRing K] : SplitPair (Module.End K (ℕ → K)) := by
  let i (d : ℕ) : Module.End K (ℕ → K) := LinearMap.pi (fun n => if n % 2 = d then LinearMap.proj (n / 2) else 0)
  let p (d : ℕ) : Module.End K (ℕ → K) := LinearMap.pi (fun n => LinearMap.proj (2*n+d))
  refine ⟨i 0,i 1,p 0,p 1, ?_, ?_, ?_, ?_⟩ <;> ext x n <;> simp [i,p,Module.End.mul_apply]
  congr 1 <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_222706.main := by
  constructor
  · intro R _ _ h
    exact good R h
  · intro K _ _
    exact ⟨examplePair K, good _ (examplePair K)⟩
