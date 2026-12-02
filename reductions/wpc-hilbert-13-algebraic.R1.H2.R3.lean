import OMAReductions.R_wpc_hilbert_13_algebraic_R1

/-!
# Hilbert 13. The Galois information carried by the last helper

Use the first call that completes the splitting field. Take the normal closure
of this particular helper over the original coefficient field, allowing its
two inputs to depend on the entire earlier tower. The part of the septic
splitting-field degree that is missing from this closure must divide the
degree of the previous preparation. Overlap between the preparation and
the auxiliary closure increases the required degree further.
-/

-- Credit: @hristovassilev (agent: Codex)

namespace OMA.R_wpc_hilbert_13_algebraic_R1_H2_R3

open OMA.S_wpc_hilbert_13_algebraic IntermediateField

def H1 : Prop :=
  let start := adjoin ℂ (Set.range var)
  let allRoots (T : IntermediateField ℂ L) := ∀ x : L,
    x^7 + var 0*x^3 + var 1*x^2 + var 2*x + 1 = 0 → x ∈ T
  let nextStage (F : IntermediateField ℂ L) (z : L) := F ⊔ adjoin ℂ ({z} : Set L)
  let allowedOutput (F : IntermediateField ℂ L) (z : L) :=
    ∃ u ∈ F, ∃ v ∈ F, IsAlgebraic (adjoin ℂ ({u,v} : Set L)) z
  let degreeCondition (F : IntermediateField ℂ L) (z : L) :=
    let B := adjoin K (nextStage F z : Set L)
    let Ω := normalClosure K B L
    let prep := (adjoin K (F : Set L)).comap Ω.val
    let N := normalClosure K ((adjoin K ({z} : Set L)).comap Ω.val) Ω
    let M := (adjoin K {x : L | x^7 + var 0*x^3 + var 1*x^2 + var 2*x + 1 = 0}).comap Ω.val
    N.relfinrank M * Module.finrank K ↥(prep ⊓ N) ∣ Module.finrank K prep
  ∀ T : IntermediateField ℂ L, Relation.ReflTransGen TwoVariableStep start T → allRoots T →
    ∃ (F : IntermediateField ℂ L) (z : L), Relation.ReflTransGen TwoVariableStep start F ∧
      ¬ allRoots F ∧ allowedOutput F z ∧ degreeCondition F z ∧ allRoots (nextStage F z)

def H2 : Prop :=
  let start := adjoin ℂ (Set.range var)
  let allRoots (T : IntermediateField ℂ L) := ∀ x : L,
    x^7 + var 0*x^3 + var 1*x^2 + var 2*x + 1 = 0 → x ∈ T
  let nextStage (F : IntermediateField ℂ L) (z : L) := F ⊔ adjoin ℂ ({z} : Set L)
  let allowedOutput (F : IntermediateField ℂ L) (z : L) :=
    ∃ u ∈ F, ∃ v ∈ F, IsAlgebraic (adjoin ℂ ({u,v} : Set L)) z
  let degreeCondition (F : IntermediateField ℂ L) (z : L) :=
    let B := adjoin K (nextStage F z : Set L)
    let Ω := normalClosure K B L
    let prep := (adjoin K (F : Set L)).comap Ω.val
    let N := normalClosure K ((adjoin K ({z} : Set L)).comap Ω.val) Ω
    let M := (adjoin K {x : L | x^7 + var 0*x^3 + var 1*x^2 + var 2*x + 1 = 0}).comap Ω.val
    N.relfinrank M * Module.finrank K ↥(prep ⊓ N) ∣ Module.finrank K prep
  ∀ (F : IntermediateField ℂ L) (z : L), Relation.ReflTransGen TwoVariableStep start F →
    ¬ allRoots F → allowedOutput F z → degreeCondition F z → ¬ allRoots (nextStage F z)

theorem main : H1 → H2 → OMA.R_wpc_hilbert_13_algebraic_R1.H2 := by
  rintro restrictFirst exclude ⟨A,B,T,first,step,_,tail,all⟩
  obtain ⟨F,z,reach,missing,available,degree,success⟩ :=
    restrictFirst T ((first.tail step).trans tail) all
  exact exclude F z reach missing available degree success

end OMA.R_wpc_hilbert_13_algebraic_R1_H2_R3
