import OMAStatements.S_mo_303272
import Mathlib

open OMA.S_mo_303272

private def pull {G H : Graph} (f : V G → V H) : (V H → ℤ) →+ (V G → ℤ) where
  toFun x := x ∘ f
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem maps {G H : Graph} {f : V G → V H} (hf : Mor G H f) :
    lattice H ≤ (lattice G).comap (pull f) := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨b, rfl⟩
  change (fun i => lap H (f i) b) ∈ lattice G
  have eqn : (fun i => lap H (f i) b) = ∑ j : V G, (if f j = b then (fun i => lap G i j) else 0) := by
    funext i
    simp only [Finset.sum_apply]
    have term (j : V G) : (if f j = b then (fun i => lap G i j) else 0) i =
        (if j = i then (if f i = b then degree G i else 0) else 0) -
        (if f j = b then adj G i j else 0) := by
      by_cases h : j = i
      · subst j; split_ifs <;> simp_all [lap]
      · by_cases hj : f j = b <;> simp [hj, h, Ne.symm h, lap]
    simp_rw [term]
    rw [Finset.sum_sub_distrib, hf.2.2, Finset.sum_ite_eq']
    simp [lap, hf.2.1 i]
  rw [eqn]
  apply AddSubgroup.sum_mem
  intro j _
  split_ifs
  · exact AddSubgroup.subset_closure ⟨j, rfl⟩
  · exact (lattice G).zero_mem

private def F {G H : Graph} (f : V G → V H) (hf : Mor G H f) : lattice H →+ lattice G where
  toFun x := ⟨pull f x.val, maps hf x.property⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem OMA.solution : type_of% @OMA.S_mo_303272.main := by
  refine ⟨?_, ?_, @F, ?_, ?_, ?_⟩
  · intro G
    refine ⟨fun _ _ h => h, fun _ => rfl, ?_⟩
    intro i b
    simp
  · intro G H K f g hf hg
    refine ⟨fun i j h => hg.1 _ _ (hf.1 i j h), fun i => (hf.2.1 i).trans (hg.2.1 _), ?_⟩
    intro i c
    simp only [Function.comp_apply]
    rw [← hg.2.2 (f i) c]
    simp_rw [← hf.2.2 i]
    calc
      _ = ∑ j : V G, ∑ b : V H, (if f j = b then (if g b = c then adj G i j else 0) else 0) := by simp
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : g b = c <;> simp [hb]
  · intros; rfl
  · intro G h; ext x i; rfl
  · intro G H K f g hf hg hgf; ext x i; rfl
