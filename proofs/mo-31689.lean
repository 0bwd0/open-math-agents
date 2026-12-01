import OMAStatements.S_mo_31689
import Mathlib
open OMA.S_mo_31689
open scoped Pointwise
private theorem direction {R : Type*} [CommRing R] [IsDomain R] (I J : Ideal R) (hi : I ≠ ⊥) (hnj : J ≠ ⊥)
    (h : ∀ a : R, a ≠ 0 → Nonempty (Red I a ≃ₗ[R] Red J a)) : MultipliesTo I J := by
  classical
  obtain ⟨i, hi, hni⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  obtain ⟨k, hk, hnk⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnj
  let d := i*k
  have hd : d ∈ I := I.mul_mem_right k hi
  have hdj : d ∈ J := J.mul_mem_left i hk
  have hn : d ≠ 0 := mul_ne_zero hni hnk
  let D : I := ⟨d, hd⟩
  let a := d*d*d
  obtain ⟨f⟩ := h a (mul_ne_zero (mul_ne_zero hn hn) hn)
  let qi : I → Red I a := Submodule.Quotient.mk
  let qj : J → Red J a := Submodule.Quotient.mk
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (f (qi D))
  have rel (x : I) (j : J) (hj : qj j = f (qi x)) : ∃ t : J, (x:R)*(b:R) - d*(j:R) = d*d*d*(t:R) := by
    have e : (x:R) • D = d • x := by ext; exact mul_comm _ _
    have eq : qj ((x:R) • b) = qj (d • j) := by
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
      rw [Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, hb, show Submodule.Quotient.mk j = _ from hj, ← f.map_smul, ← f.map_smul]
      congr 1
      exact (Submodule.Quotient.mk_smul _ _ _).symm.trans ((congrArg qi e).trans (Submodule.Quotient.mk_smul _ _ _))
    have m := (Submodule.Quotient.eq _).mp eq
    obtain ⟨t, -, ht⟩ := (Submodule.mem_smul_pointwise_iff_exists _ a _).mp m
    exact ⟨t, (congrArg Subtype.val ht).symm⟩
  have back (j : J) : ∃ (x : I) (t : J), (x:R)*(b:R) - d*(j:R) = d*d*d*(t:R) := by
    obtain ⟨u,hu⟩ := f.surjective (qj j)
    obtain ⟨x,hx⟩ := Submodule.Quotient.mk_surjective _ u
    exact ⟨x,rel x j ((congrArg f hx).trans hu).symm⟩
  let L : Ideal R := Ideal.span {(b:R), d*d}
  have bl : (b:R) ∈ L := Ideal.subset_span (by simp)
  have dl : d*d ∈ L := Ideal.subset_span (by simp)
  refine ⟨d,hn,L,le_antisymm ?_ ?_, ?_⟩
  · rw [mul_comm, Ideal.mul_le]
    intro y hy x hx
    revert y
    change ∀ y ∈ Ideal.span _, y*x ∈ Ideal.span {d} * J
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      rcases (show z = (b:R) ∨ z = d*d by simpa using hz) with rfl|rfl
      · obtain ⟨j,hj⟩ := Submodule.Quotient.mk_surjective _ (f (qi ⟨x,hx⟩))
        obtain ⟨t,ht⟩ := rel ⟨x,hx⟩ j hj
        apply Ideal.mem_span_singleton_mul.mpr
        refine ⟨j+d*d*t, J.add_mem j.property (J.mul_mem_left _ t.property), ?_⟩
        change x*(b:R)-d*j=d*d*d*t at ht
        linear_combination -ht
      · exact Ideal.mem_span_singleton_mul.mpr ⟨d*x,J.mul_mem_right x hdj,by ring⟩
    | zero => simp
    | add u v _ _ hu hv => rw [add_mul]; exact Ideal.add_mem _ hu hv
    | smul r z _ hz => change r*z*x ∈ _; rw [mul_assoc]; exact Ideal.mul_mem_left _ _ hz
  · apply Ideal.span_singleton_mul_le_iff.mpr
    intro j hj
    obtain ⟨x,t,ht⟩ := back ⟨j,hj⟩
    have hm := (I*L).sub_mem (Ideal.mul_mem_mul x.property bl) (Ideal.mul_mem_mul (I.mul_mem_right (t:R) hd) dl)
    change (x:R)*(b:R)-d*j=d*d*d*t at ht
    convert hm using 1 <;> linear_combination -ht
  · obtain ⟨x,t,ht⟩ := back ⟨d,hdj⟩
    change (x:R)*(b:R)-d*d=d*d*d*t at ht
    let M := Ideal.span {(x:R),d*d}
    have xm : (x:R) ∈ M := Ideal.subset_span (by simp)
    have dm : d*d ∈ M := Ideal.subset_span (by simp)
    refine ⟨M,d*d,mul_ne_zero hn hn,le_antisymm ?_ ?_⟩
    · change Ideal.span _ * Ideal.span _ ≤ _
      rw [Ideal.span_mul_span, Ideal.span_le]
      rintro z ⟨p,hp,q,hq,rfl⟩
      rcases (show p = (b:R) ∨ p = d*d by simpa using hp) with rfl|rfl <;> rcases (show q = (x:R) ∨ q = d*d by simpa using hq) with rfl|rfl
      · apply Ideal.mem_span_singleton.mpr
        exact ⟨1+d*t, by linear_combination ht⟩
      all_goals apply Ideal.mem_span_singleton.mpr; first | exact dvd_mul_left .. | exact dvd_mul_right ..
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      have H := (L*M).add_mem ((L*M).mul_mem_left (1-d*t) (Ideal.mul_mem_mul bl xm)) ((L*M).mul_mem_left ((t:R)*(t:R)) (Ideal.mul_mem_mul dl dm))
      have heq : (1-d*(t:R))*((b:R)*(x:R)) + (t:R)*(t:R)*(d*d*(d*d)) = d*d := by
        linear_combination (1-d*(t:R))*ht
      rw [← heq]
      exact H

theorem OMA.solution : type_of% @OMA.S_mo_31689.main := by
  intro K _ _ R _ _ I J hi hj h
  exact ⟨direction I J hi hj h, direction J I hj hi fun a ha => (h a ha).map LinearEquiv.symm⟩
