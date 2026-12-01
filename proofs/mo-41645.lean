import OMAStatements.S_mo_41645
import Mathlib
open OMA.S_mo_41645
private theorem extractF {R : Type*} [Ring R] [IsDomain R] [IsNoetherianRing R]
    (S : Subring R) (refL : ∀ s : S, IsUnit (s : R) → IsUnit s) (r : R) (hr : r ≠ 0) :
    ∃ (a : S) (x : R), (a : R) * x = r ∧ Irred S x := by
  classical
  let P := fun x : R => Submodule.span R ({x} : Set R)
  suffices H : ∀ I : Submodule R R, ∀ z : R, P z = I → z ≠ 0 → ∃ (a : S) (x : R), (a : R) * x = z ∧ Irred S x by
    exact H _ r rfl hr
  intro I
  induction I using (IsNoetherian.wf (inferInstance : IsNoetherian R R)).induction with
  | h I ih =>
    rintro z rfl hz
    by_cases h : Irred S z
    · exact ⟨1,z,by simp,h⟩
    unfold Irred at h
    push Not at h
    obtain ⟨s,y,he,hn⟩ := h
    have hy : y ≠ 0 := by rintro rfl; simp_all
    have le : P z ≤ P y := (Submodule.span_singleton_le_iff_mem ..).2 (Submodule.mem_span_singleton.mpr ⟨(s : R),he⟩)
    have lt : P z < P y := lt_iff_le_not_ge.mpr ⟨le,by
      intro hle
      obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp ((Submodule.span_singleton_le_iff_mem y (P z)).mp hle)
      change k * z = y at hk
      have eq : k * (s : R) = 1 := mul_right_cancel₀ hy (by rw [mul_assoc,he,hk,one_mul])
      exact hn (refL s (isUnit_of_mul_isUnit_right (x := k) (by rw [eq]; exact isUnit_one)))⟩
    obtain ⟨b,x,hb,hx⟩ := ih (P y) lt y rfl hy
    exact ⟨s*b,x,by simpa [mul_assoc,hb] using he,hx⟩
theorem OMA.solution : type_of% @OMA.S_mo_41645.main := by
  classical
  intro R _ _ _ S _
  constructor
  · constructor
    · intro H
      constructor
      · intro s hs
        obtain ⟨a,x,_,hx,_⟩ := H 1 one_ne_zero
        obtain ⟨u,hu⟩ := hs
        exact hx s (↑u⁻¹ * x) (by simp [← hu,← mul_assoc])
      · intro a b r ha hb
        by_cases hr : r = 0
        · exact ⟨0,dvd_zero _,dvd_zero _,by simp [hr]⟩
        obtain ⟨x,ex⟩ := ha
        obtain ⟨y,ey⟩ := hb
        obtain ⟨c,z,ec,hz,uniq⟩ := H r hr
        have liftD : ∀ (p : S) (q : R), r = (p : R)*q → p ∣ c := by
          intro p q eq
          have hq : q ≠ 0 := by rintro rfl; simp_all
          obtain ⟨d,w,ed,hw,_⟩ := H q hq
          obtain ⟨u,eu,_⟩ := uniq (p*d) w (by simp [mul_assoc,ed,eq]) hw
          exact ⟨d * ↑u⁻¹,by rw [← mul_assoc,eu,mul_assoc]; simp⟩
        exact ⟨c,liftD a x ex,liftD b y ey,⟨z,ec.symm⟩⟩
    · rintro ⟨refL,ov⟩ r hr
      obtain ⟨a,x,ex,hx⟩ := extractF S refL r hr
      refine ⟨a,x,ex,hx,?_⟩
      intro b y ey hy
      obtain ⟨c,⟨d,ed⟩,⟨e,ee⟩,z,ez⟩ := ov a b r ⟨x,ex.symm⟩ ⟨y,ey.symm⟩
      have pull : ∀ (p k : S) (w : R), c = p*k → (p : R)*w = r → (k : R)*z = w := by
        intro p k w ep ew
        apply mul_left_cancel₀ (a := (p : R)) (by intro h; simp_all)
        simpa [← mul_assoc,ew,ep] using ez.symm.trans ew.symm
      have dx := pull a d x ed ex
      have ey' := pull b e y ee ey
      obtain ⟨u,hu⟩ := hx d z dx
      obtain ⟨v,hv⟩ := hy e z ey'
      subst d; subst e
      refine ⟨u*v⁻¹,?_,?_⟩
      · rw [Units.val_mul,← mul_assoc,← ed,ee,mul_assoc]; simp
      · rw [← dx,← ey']; simp [mul_assoc]; simp [← mul_assoc,← Subring.coe_mul]
  · constructor
    · intro H
      obtain ⟨a,x,ex,hx,U⟩ := H 0
      obtain ⟨b,y,ey,hy,_⟩ := H 1
      have hyS : y ∈ S := by
        have hbS : IsUnit b := hx b (y*x) (by simp [← mul_assoc,ey])
        obtain ⟨v,hv⟩ := hbS
        subst b
        have eq : y = ((↑v⁻¹ : S) : R) := by
          calc y = ((↑v⁻¹ : S) : R) * (((↑v : S) : R) * y) := by simp [← mul_assoc,← Subring.coe_mul]
               _ = _ := by rw [ey,mul_one]
        rw [eq]; exact (↑v⁻¹ : S).property
      obtain ⟨u,_,eu⟩ := U 0 y (by simp) hy
      have hxS : x ∈ S := eu ▸ S.mul_mem (↑u : S).property hyS
      apply top_unique
      intro r _
      obtain ⟨c,z,ec,hz,_⟩ := H r
      obtain ⟨v,_,ev⟩ := U 0 z (by simp) hz
      have ez : z = ((↑v⁻¹ : S) : R) * x := by rw [ev,← mul_assoc]; simp [← Subring.coe_mul]
      rw [← ec,ez]; exact S.mul_mem c.property (S.mul_mem (↑v⁻¹ : S).property hxS)
    · rintro rfl r
      let a : (⊤ : Subring R) := ⟨r,trivial⟩
      refine ⟨a,1,mul_one _,?_,?_⟩
      · intro s y eq
        exact isUnit_iff_exists_inv.mpr ⟨⟨y,trivial⟩,Subtype.ext eq⟩
      · intro b y eq hy
        let t : (⊤ : Subring R) := ⟨y,trivial⟩
        obtain ⟨u,hu⟩ := hy t 1 (mul_one _)
        refine ⟨u⁻¹,?_,?_⟩
        · have h : b * ↑u = a := Subtype.ext (by simpa [hu,t,a] using eq)
          rw [← h,mul_assoc]; simp
        · change 1 = ((↑u⁻¹ : (⊤ : Subring R)) : R) * (t : R)
          rw [← hu]; simp [← Subring.coe_mul]
