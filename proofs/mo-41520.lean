import OMAStatements.S_mo_41520
import Mathlib

open scoped BigOperators

namespace OMA.S_mo_41520

private lemma energy_disjoint {V W : Type*} [DecidableEq V] [DecidableEq W]
    (E : Finset (V × V)) (F : Finset (W × W)) (s : V ⊕ W → Bool) :
    energy (disjoint E F) s =
      energy E (fun v => s (Sum.inl v)) + energy F (fun w => s (Sum.inr w)) := by
  unfold energy disjoint
  have hdisj : Disjoint
      (E.map ((Function.Embedding.inl : V ↪ V ⊕ W).prodMap Function.Embedding.inl))
      (F.map ((Function.Embedding.inr : W ↪ V ⊕ W).prodMap Function.Embedding.inr)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Function.Embedding.prodMap_apply, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply] at hx1 hx2
    rcases hx1 with ⟨⟨v1, v2⟩, _, rfl⟩
    rcases hx2 with ⟨⟨w1, w2⟩, _, heq⟩
    cases heq
  convert Finset.sum_union hdisj using 1
  rw [Finset.sum_map, Finset.sum_map]
  rfl

private lemma magnetization_sum {V W : Type*} [Fintype V] [Fintype W] (s : V ⊕ W → Bool) :
    magnetization s =
      magnetization (fun v => s (Sum.inl v)) + magnetization (fun w => s (Sum.inr w)) := by
  unfold magnetization
  exact Fintype.sum_sum_type (fun x => spin (s x))

private lemma partition_disjoint {V W : Type*} [Fintype V] [Fintype W]
    (E : Finset (V × V)) (F : Finset (W × W)) (J h : ℝ) :
    partition (disjoint E F) J h = partition E J h * partition F J h := by
  classical
  unfold partition
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  let e : ((V → Bool) × (W → Bool)) ≃ (V ⊕ W → Bool) := Equiv.sumArrowEquivProdArrow V W Bool |>.symm
  refine (Fintype.sum_equiv e _ _ (fun p => ?_)).symm
  have hE : energy (disjoint E F) (e p) = energy E p.1 + energy F p.2 := by
    simpa [e] using energy_disjoint E F (e p)
  have hM : magnetization (e p) = magnetization p.1 + magnetization p.2 := by
    simpa [e] using magnetization_sum (e p)
  rw [hE, hM, ← Real.exp_add]
  congr 1
  ring

private lemma partition_unit (J h : ℝ) :
    partition (∅ : Finset (Unit × Unit)) J h = Real.exp h + Real.exp (-h) := by
  classical
  unfold partition
  let e : Bool ≃ (Unit → Bool) :=
    { toFun := fun b _ => b
      invFun := fun f => f ()
      left_inv := fun _ => rfl
      right_inv := fun f => by funext u; cases u; rfl }
  rw [← Fintype.sum_equiv e (fun b => Real.exp (J * energy (∅ : Finset (Unit × Unit)) (e b) +
      h * magnetization (e b))) _ (fun _ => rfl)]
  simp [e, Fintype.sum_bool, energy, magnetization, spin]

private lemma partition_oneEdge_gadget (J : ℝ) :
    partition ({(false, true)} : Finset (Bool × Bool)) J 0 =
      2 * Real.exp J + 2 * Real.exp (-J) := by
  classical
  unfold partition
  let e : (Bool × Bool) ≃ (Bool → Bool) :=
    { toFun := fun p b => if b then p.2 else p.1
      invFun := fun f => (f false, f true)
      left_inv := fun ⟨a, b⟩ => rfl
      right_inv := fun f => by funext b; cases b <;> rfl }
  rw [← Fintype.sum_equiv e
    (fun p => Real.exp (J * energy ({(false, true)} : Finset (Bool × Bool)) (e p) +
      0 * magnetization (e p))) _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [e, energy, Finset.sum_singleton, ite_false, ite_true, spin, zero_mul, add_zero]
  ring_nf

private lemma differentiableAt_partition_h {V : Type*} [Fintype V]
    (E : Finset (V × V)) (J h : ℝ) :
    DifferentiableAt ℝ (partition E J) h := by
  classical
  unfold partition
  refine DifferentiableAt.fun_sum (fun s _ => ?_)
  exact ((differentiableAt_const _).add (differentiableAt_id.mul (differentiableAt_const _))).exp

private lemma differentiableAt_partition_J {V : Type*} [Fintype V]
    (E : Finset (V × V)) (J : ℝ) :
    DifferentiableAt ℝ (fun x => partition E x 0) J := by
  classical
  unfold partition
  refine DifferentiableAt.fun_sum (fun s _ => ?_)
  exact ((differentiableAt_id.mul (differentiableAt_const _)).add (differentiableAt_const _)).exp

private theorem w_main : ∀ (V : Type) [Fintype V] (E : Finset (V × V)),
    (∀ J h : ℝ, h ≠ 0 →
      partition E J h =
        (deriv (partition (isolated E) J) h -
          (Real.exp h + Real.exp (-h)) * deriv (partition E J) h) /
        (Real.exp h - Real.exp (-h))) ∧
    (∀ J : ℝ, J ≠ 0 →
      partition E J 0 =
        (deriv (fun x => partition (oneEdge E) x 0) J -
          (2 * Real.exp J + 2 * Real.exp (-J)) * deriv (fun x => partition E x 0) J) /
        (2 * Real.exp J - 2 * Real.exp (-J))) ∧
    partition E 0 0 = 2 ^ Fintype.card V := by
  intro V _ E
  refine ⟨?_, ?_, ?_⟩
  · intro J h hh
    have hfun : partition (isolated E) J =
        fun x => (Real.exp x + Real.exp (-x)) * partition E J x := by
      ext x
      rw [isolated, partition_disjoint, partition_unit, mul_comm]
    have hd1 : HasDerivAt (fun x => Real.exp x + Real.exp (-x))
        (Real.exp h - Real.exp (-h)) h := by
      have hpos := Real.hasDerivAt_exp h
      have hneg : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-h)) h := by
        simpa using (Real.hasDerivAt_exp (-h)).comp h (hasDerivAt_neg h)
      simpa [sub_eq_add_neg] using hpos.add hneg
    have hd2 : HasDerivAt (partition E J) (deriv (partition E J) h) h :=
      (differentiableAt_partition_h E J h).hasDerivAt
    have hdprod := (hd1.mul hd2).deriv
    rw [← hfun] at hdprod
    have hden_ne : Real.exp h - Real.exp (-h) ≠ 0 := by
      intro h0
      have heq : Real.exp h = Real.exp (-h) := sub_eq_zero.1 h0
      have := Real.exp_injective heq
      linarith
    rw [hdprod]
    field_simp [hden_ne]
    ring
  · intro J hJ
    have hfun : (fun x => partition (oneEdge E) x 0) =
        fun x => (2 * Real.exp x + 2 * Real.exp (-x)) * partition E x 0 := by
      ext x
      rw [oneEdge, partition_disjoint, partition_oneEdge_gadget, mul_comm]
    have hd1 : HasDerivAt (fun x => 2 * Real.exp x + 2 * Real.exp (-x))
        (2 * Real.exp J - 2 * Real.exp (-J)) J := by
      have hpos := (Real.hasDerivAt_exp J).const_mul 2
      have hneg : HasDerivAt (fun x => 2 * Real.exp (-x)) (-(2 * Real.exp (-J))) J := by
        have := ((Real.hasDerivAt_exp (-J)).comp J (hasDerivAt_neg J)).const_mul 2
        simpa [mul_neg] using this
      simpa [sub_eq_add_neg] using hpos.add hneg
    have hd2 : HasDerivAt (fun x => partition E x 0) (deriv (fun x => partition E x 0) J) J :=
      (differentiableAt_partition_J E J).hasDerivAt
    have hdprod := (hd1.mul hd2).deriv
    rw [← hfun] at hdprod
    have hden_ne : 2 * Real.exp J - 2 * Real.exp (-J) ≠ 0 := by
      intro h0
      have heq : Real.exp J = Real.exp (-J) := by linarith
      have := Real.exp_injective heq
      linarith
    rw [hdprod]
    field_simp [hden_ne]
    ring
  · classical
    unfold partition
    simp

end OMA.S_mo_41520

theorem OMA.solution : type_of% @OMA.S_mo_41520.main := OMA.S_mo_41520.w_main
