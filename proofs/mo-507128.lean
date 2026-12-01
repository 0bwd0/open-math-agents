import OMAStatements.S_mo_507128
import Mathlib

open Polynomial Filter
noncomputable section
private abbrev Z := {z : ℂ // z ≠ 2}
private instance : Nonempty Z := ⟨⟨0, by norm_num⟩⟩
private abbrev S := Z → ℕ → ℂ
private def E (p : ℂ[X]) : S := fun z _ => p.eval z.val
private def Fits (f : S) (p : ℂ[X]) : Prop := ∀ z : Z, ∀ᶠ n in atTop, f z n = p.eval z.val
private theorem fa {f g p q} (h : Fits f p) (k : Fits g q) : Fits (f+g) (p+q) := fun z => ((h z).and (k z)).mono (by rintro n ⟨b,c⟩; simp [Pi.add_apply,b,c])
private theorem fm {f g p q} (h : Fits f p) (k : Fits g q) : Fits (f*g) (p*q) := fun z => ((h z).and (k z)).mono (by rintro n ⟨b,c⟩; simp [Pi.mul_apply,b,c])
private theorem fe (p) : Fits (E p) p := fun _ => Eventually.of_forall fun _ => rfl
private theorem fu {f p q} (h : Fits f p) (k : Fits f q) : p = q := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (2 : ℂ))).mono
  rintro z ⟨_,hz⟩
  let w : Z := ⟨z,hz⟩
  obtain ⟨n,b,c⟩ := ((h w).and (k w)).exists
  exact b.symm.trans c
private def A : Subring S where
  carrier := {f | ∃ p : ℂ[X], Fits f p ∧ p.eval 0 = p.eval 1}
  one_mem' := ⟨1, fun _ => by simp, by simp⟩
  zero_mem' := ⟨0, fun _ => by simp, by simp⟩
  add_mem' := by
    rintro f g ⟨p,h,e⟩ ⟨q,k,d⟩
    exact ⟨p+q, fa h k, by simp [e,d]⟩
  neg_mem' := by
    rintro f ⟨p,h,e⟩
    exact ⟨-p, fun z => (h z).mono (by intro n b; simp [Pi.neg_apply,b]), by simp [e]⟩
  mul_mem' := by
    rintro f g ⟨p,h,e⟩ ⟨q,k,d⟩
    exact ⟨p*q, fm h k, by simp [e,d]⟩
private def d : S := E (X - C 2)
private def I : Ideal A where
  carrier := {a | ∃ p, Fits a.val ((X-C 2)*p) ∧ p.eval 1 = 2*p.eval 0}
  zero_mem' := ⟨0, by simp [Fits], by simp⟩
  add_mem' := by
    rintro a b ⟨p,h,e⟩ ⟨q,k,l⟩
    exact ⟨p+q, by simpa [mul_add] using fa h k, by simp [e,l,mul_add]⟩
  smul_mem' := by
    rintro a b ⟨q,k,l⟩
    obtain ⟨p,h,e⟩ := a.property
    exact ⟨p*q, by simpa [mul_left_comm] using fm h k, by simp [e,l]; ring⟩
private def J : Submodule A S where
  carrier := {b | ∃ q, Fits (d*b) q ∧ q.eval 0 = 2*q.eval 1}
  zero_mem' := ⟨0, by simp [Fits], by simp⟩
  add_mem' := by
    rintro a b ⟨p,h,e⟩ ⟨q,k,l⟩
    exact ⟨p+q, by simpa [mul_add] using fa h k, by simp [e,l,mul_add]⟩
  smul_mem' := by
    rintro a b ⟨q,k,l⟩
    obtain ⟨p,h,e⟩ := a.property
    exact ⟨p*q, by change Fits (d*(a.val*b)) _; simpa [mul_left_comm] using fm h k, by simp [e,l]; ring⟩
private abbrev P := Submodule.map (Algebra.linearMap A S) I * J
private theorem prodmem (p q : ℂ[X]) (hp : p.eval 1 = 2*p.eval 0) (hq : q.eval 0 = 2*q.eval 1) : E p * E q ∈ P := by
  let a := E ((X-C 2)*p)
  have ha : a ∈ A := ⟨_, fe _, by simp [hp]; ring⟩
  let b : S := fun z n => E q z n / (z.val-2)
  have hb : d*b = E q := by funext z n; change (eval z.val (X-C 2)) * (_ / _) = _; simp; field_simp [sub_ne_zero.mpr z.property]
  have h1 : a ∈ Submodule.map (Algebra.linearMap A S) I := ⟨⟨a,ha⟩, ⟨p,fe _,hp⟩,rfl⟩
  have h2 : b ∈ J := ⟨q, hb ▸ fe q,hq⟩
  have he : a*b = E p * E q := by funext z n; simp [a,b,E,Pi.mul_apply]; field_simp [sub_ne_zero.mpr z.property]
  exact he ▸ Submodule.mul_mem_mul h1 h2

theorem OMA.solution : type_of% @OMA.S_mo_507128.main := by
  classical
  refine ⟨A, inferInstance, inferInstance, ?_, I, ?_, S, inferInstance, inferInstance, Subtype.val_injective, J, le_antisymm ?_ ?_⟩
  · intro r hr
    obtain ⟨p,h,e⟩ := r.property
    have hn : ∀ z n, r.val z n ≠ 0 := by
      intro z n hz
      let s : S := fun w m => if w = z ∧ m = n then 1 else 0
      have hs : s ∈ A := by
        refine ⟨0, fun w => ?_, by simp⟩
        filter_upwards [eventually_gt_atTop n] with m hm
        simp [s,hm.ne']
      have he : (⟨s,hs⟩ : A) * r = 0 := by
        apply Subtype.ext; funext w m
        change (if w = z ∧ m = n then 1 else 0) * r.val w m = 0
        split <;> rename_i h'
        · obtain ⟨rfl,rfl⟩ := h'; simp [hz]
        · simp
      have h0 := (mem_nonZeroDivisors_iff.mp hr).2 _ he
      have hc := congrArg (fun a : A => a.val z n) h0
      simpa [s] using hc
    have hp : ∀ z : Z, p.eval z.val ≠ 0 := by
      intro z hz
      obtain ⟨n,hn'⟩ := (h z).exists
      exact hn z n (hn'.trans hz)
    have hc : ∃ c : ℂ, p = C c := by
      have hrts : p.roots = Multiset.replicate p.roots.card 2 := Multiset.eq_replicate_of_mem (by
        intro b hb; by_contra hh; exact hp ⟨b,hh⟩ (mem_roots'.mp hb).2)
      have hk := (IsAlgClosed.splits p).eq_prod_roots
      conv at hk => rhs; rw [hrts, Multiset.map_replicate, Multiset.prod_replicate]
      let k := p.roots.card
      change p = C p.leadingCoeff * (X-C 2)^k at hk
      have h0 : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by intro hh; exact hp ⟨0,by norm_num⟩ (by simp [hh]))
      have hh := e
      conv at hh => lhs; rw [hk, eval_mul,eval_pow,eval_sub,eval_X,eval_C,eval_C]
      conv at hh => rhs; rw [hk, eval_mul,eval_pow,eval_sub,eval_X,eval_C,eval_C]
      have hh' := congrArg (fun z : ℂ => ‖z‖) (mul_left_cancel₀ h0 hh)
      norm_num [norm_pow] at hh'
      have hk0 : k = 0 := by by_contra hh0; have := one_lt_pow₀ (by norm_num : (1:ℝ)<2) hh0; linarith
      exact ⟨_, by simpa [hk0] using hk⟩
    obtain ⟨c,rfl⟩ := hc
    let g : S := fun z n => (r.val z n)⁻¹
    have hg : g ∈ A := ⟨C c⁻¹, fun z => (h z).mono (by intro n b; simp [g,b]), by simp⟩
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨g,hg⟩, ?_⟩
    apply Subtype.ext; funext z n
    exact mul_inv_cancel₀ (hn z n)
  · intro ht
    obtain ⟨p,h,_⟩ := (Ideal.eq_top_iff_one I).mp ht
    have he := fu h (q := 1) (by simp [Fits])
    have := congrArg (eval (2:ℂ)) he
    simpa using this
  · apply Submodule.mul_le.mpr
    rintro _ ⟨a,⟨p,h,e⟩,rfl⟩ b ⟨q,k,l⟩
    apply Submodule.mem_one.mpr
    refine ⟨⟨a.val*b,p*q,?_,by simp [l,e];ring⟩,rfl⟩
    intro z
    filter_upwards [h z,k z] with n h1 h2
    change a.val z n * b z n = _
    change d z n * b z n = _ at h2
    simp [d,E] at h2
    simp [h1,← h2]; ring
  · apply Submodule.one_le.mpr
    have h := P.add_mem (prodmem (X+1) (C (1/6)*(X^2-4*X+6)) (by norm_num) (by norm_num)) (prodmem (X*(X-1)) (C (1/6)*(2-X)) (by norm_num) (by norm_num))
    convert h using 1
    funext z n
    simp [E,Pi.mul_apply,Pi.add_apply]; ring
