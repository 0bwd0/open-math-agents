import OMAStatements.S_mo_477539
import Mathlib
noncomputable section
open OMA.S_mo_477539
namespace Example477539
abbrev k := ZMod 2
abbrev r : R →+* k := PadicInt.toZMod
local instance : Module R k := Module.compHom k r
abbrev A := R × R × k
private def g : A →ₗ[R] A where
  toFun a := (a.1, -a.2.1, a.2.2 + r a.1 + r a.2.1)
  map_add' := by intro a b; ext <;> simp <;> ring
  map_smul' := by
    intro c a
    change (c*a.1, -(c*a.2.1), r c*a.2.2 + r (c*a.1) + r (c*a.2.1)) = (c*a.1, c*(-a.2.1), r c*(a.2.2+r a.1+r a.2.1))
    simp [mul_add]
private lemma twice (t : k) : t+t=0 := by fin_cases t <;> decide
private lemma liftk (t : k) : ∃ a : R, r a = t := by fin_cases t; exact ⟨0, map_zero _⟩; exact ⟨1, map_one _⟩
private lemma evenR {x : R} (h : r x = 0) : ∃ a : R, x = 2*a := by
  change x ∈ RingHom.ker PadicInt.toZMod at h
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p] at h
  exact Ideal.mem_span_singleton.mp h
private lemma tr {a : A} (h : Tor a) : a.1=0 ∧ a.2.1=0 := by
  obtain ⟨n,hn⟩ := h
  have h1 := congrArg Prod.fst hn
  have h2 := congrArg (fun x : A => x.2.1) hn
  change (2^n : ℕ) • a.1 = 0 at h1
  change (2^n : ℕ) • a.2.1 = 0 at h2
  simp [nsmul_eq_mul] at h1 h2
  exact ⟨h1,h2⟩
private def red : R →ₗ[R] k where
  toFun := r
  map_add' := map_add r
  map_smul' := map_mul r
private lemma invg : ∀ a, g (g a)=a := by
  rintro ⟨x,y,t⟩
  change (x,- -y,(t+r x+r y)+r x+r (-y)) = (x,y,t)
  rw [neg_neg,map_neg]
  congr 2
  calc
    _ = t+(r x+r x) := by abel
    _ = t := by rw [twice,add_zero]
private lemma cancel2 (x : R) (h : x+x=0) : x=0 := by
  rw [← two_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)
end Example477539
open Example477539
theorem OMA.solution : type_of% @OMA.S_mo_477539.main := by
  letI : Module R k := Module.compHom k r
  letI : Module.Finite R k := Module.Finite.of_surjective red liftk
  refine ⟨A, inferInstance, inferInstance, inferInstance, g, invg, ?_, ?_, ?_⟩
  · rintro ⟨x,y,t⟩
    constructor
    · intro h
      have hy := congrArg (fun a : A => a.2.1) h
      change -y=y at hy
      have Y : y=0 := cancel2 y (by linear_combination -hy)
      subst y
      have H := congrArg (fun a : A => a.2.2) h
      change t+r x+r 0=t at H
      simp at H
      obtain ⟨a,ha⟩ := evenR H
      obtain ⟨b,hb⟩ := liftk (t-r a)
      refine ⟨(a,b,0), ?_⟩
      change (a+a,b+ -b,0+(0+r a+r b))=(x,0,t)
      rw [ha,hb]; simp [two_mul]
    · rintro ⟨b,h⟩
      rw [← h, map_add,invg,add_comm]
  · rintro ⟨x,y,t⟩
    constructor
    · intro h
      have hx := congrArg (fun a : A => a.1) h
      change x+x=0 at hx
      have X := cancel2 x hx
      subst x
      have H := congrArg (fun a : A => a.2.2) h
      change t+(t+r 0+r y)=0 at H
      simp [← add_assoc, twice] at H
      obtain ⟨b,hb⟩ := evenR H
      obtain ⟨a,ha⟩ := liftk (t+r b)
      refine ⟨(a,-b,0), ?_⟩
      change (a-a,- -b- -b,(0+r a+r (-b))-0)=(0,y,t)
      simp [hb,ha,two_mul]
      rw [add_assoc, twice, add_zero]
    · rintro ⟨b,h⟩
      rw [← h,map_sub,invg]; abel
  · rintro ⟨e,he,ht,hg⟩
    let u : A := (1,0,0)
    let v : A := (0,0,1)
    have V : Tor v := ⟨1, by
      change (2^1:ℕ) • ((0:R), (0:R), (1:k))=0
      ext <;> norm_num [two_nsmul] <;> decide⟩
    have gu : g u = u+v := by change ((1:R),-(0:R),(0:k)+r 1+r 0)=_; ext <;> simp [u,v]
    obtain ⟨X,Y⟩ := tr (he u)
    have H := congrArg (fun a : A => a.2.2) (hg u)
    rw [gu,map_add,ht v V] at H
    change (e u).2.2+1=(e u).2.2+r (e u).1+r (e u).2.1 at H
    simp [X,Y] at H
