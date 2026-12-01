import OMAStatements.S_mo_154761
import Mathlib

open OMA.S_mo_154761 Matrix

private abbrev F := ZMod 3
private abbrev A : Mat F 2 := !![0, -1; 1, 0]
private def u : (Mat F 2)ˣ := ⟨A, -A, by decide, by decide⟩

private theorem rot {K : Type*} [Field K] (a b : K) :
    (!![0,-1;1,0] : Mat K 2).mulVec ![a,b] = ![-b,a] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem irrF : Irr (fun _ : Fin 1 => (u : Mat F 2)) := by
  intro W h
  by_cases hw : W = ⊥
  · exact Or.inl hw
  right
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hw
  have hr := h 0 v hv
  have gen : ∀ v : Fin 2 → F, v ≠ 0 → ∀ w : Fin 2 → F,
      ∃ a b : F, a • v + b • A.mulVec v = w := by decide
  apply Submodule.eq_top_iff'.2
  intro w
  obtain ⟨a,b,rfl⟩ := gen v hn w
  exact W.add_mem (W.smul_mem a hv) (W.smul_mem b hr)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_154761.main) := by
  intro hyp
  let g : Fin 1 → (Mat F 2)ˣ := fun _ => u
  have rangeg : Set.range g = {u} := by ext x; simp [g]
  have hcard : Nat.card (Subgroup.closure (Set.range g)) = 4 := by
    rw [rangeg, ← Subgroup.zpowers_eq_closure, Nat.card_zpowers]
    apply (orderOf_eq_iff (by decide : 0 < 4)).2
    constructor
    · decide
    · intro m hm hp; interval_cases m <;> decide
  have hp : ¬ ringChar F ∣ Nat.card (Subgroup.closure (Set.range g)) := by
    rw [hcard, ZMod.ringChar_zmod_n]; decide
  have hi := hyp F 2 1 (by decide) (by decide) g hp irrF
  let K := AlgebraicClosure F
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by decide : 0 < 2)
  let W : Submodule K (Fin 2 → K) := {
    carrier := {v | v 1 = t * v 0}
    zero_mem' := by simp
    add_mem' := by intro a b ha hb; change a 1 + b 1 = t * (a 0 + b 0); rw [mul_add, ha, hb]
    smul_mem' := by intro c a ha; change c * a 1 = t * (c * a 0); rw [show a 1 = t * a 0 from ha]; ring }
  have stable : ∀ (i : Fin 1) (v : Fin 2 → K), v ∈ W → ((g i : Mat F 2).map (algebraMap F K)).mulVec v ∈ W := by
    intro i v hv
    have he : (g i : Mat F 2).map (algebraMap F K) = !![0,-1;1,0] := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [g,u,A,Matrix.map]
    rw [he]
    have eta : v = ![v 0,v 1] := by ext j; fin_cases j <;> rfl
    rw [eta, rot]
    change v 0 = t * -v 1
    rw [show v 1 = t * v 0 from hv]
    linear_combination v 0 * ht
  rcases hi W stable with h | h
  · have hm : (![1,t] : Fin 2 → K) ∈ W := by change t = t * 1; simp
    rw [h, Submodule.mem_bot] at hm
    have := congrFun hm 0
    simpa using this
  · have hm : (![0,1] : Fin 2 → K) ∈ W := h ▸ Submodule.mem_top
    change (1 : K) = t * 0 at hm
    simpa using hm
