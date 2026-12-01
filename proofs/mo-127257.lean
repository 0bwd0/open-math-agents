import OMAStatements.S_mo_127257
import Mathlib
open OMA.S_mo_127257
namespace HdgProof
variable {n : ℕ}
private def mk (x y : R n) : C n := fun k => ⟨x k,y k⟩
private lemma extc {z w : C n} (a : re z = re w) (b : im z = im w) : z = w := funext fun k => Complex.ext (congrFun a k) (congrFun b k)
private def rp : C n →ₗ[ℝ] R n where
 toFun := re
 map_add' := by intros; rfl
 map_smul' := by intro a z; ext k; simp [re,Complex.real_smul]
private def ip : C n →ₗ[ℝ] R n where
 toFun := im
 map_add' := by intros; rfl
 map_smul' := by intro a z; ext k; simp [im,Complex.real_smul]
private abbrev CS (n) := {J : R n →ₗ[ℝ] R n // ∀ x, J (J x) = -x}
private def graph (J : CS n) : Submodule ℂ (C n) where
 carrier := {z | im z = -J.val (re z)}
 zero_mem' := by change 0 = -J.val 0; simp
 add_mem' := by intro a b ha hb; change im a + im b = -J.val (re a + re b); rw [ha,hb,map_add]; abel
 smul_mem' := by
  intro a z hz
  have hr : re (a • z) = a.re • re z - a.im • im z := rfl
  have hi : im (a • z) = a.re • im z + a.im • re z := by funext k; simp [im,re,Complex.mul_im,smul_eq_mul]
  change im z = -J.val (re z) at hz
  change im (a • z) = -J.val (re (a • z))
  rw [hr,hi,hz,map_sub,map_smul,map_smul,map_neg,J.property]; simp; abel
private lemma cmem (J : CS n) (z : C n) : z ∈ conjS (graph J) ↔ im z = J.val (re z) := by
 change -im z = -J.val (re z) ↔ _; simp
private lemma comp (J : CS n) : IsCompl (graph J) (conjS (graph J)) := by
 constructor
 · apply Submodule.disjoint_def.mpr
   intro z ha hb
   change im z = -J.val (re z) at ha
   rw [cmem] at hb
   have h : im z = 0 := by rw [← hb] at ha; ext k; have := congrFun ha k; change im z k = -im z k at this; change im z k = 0; linarith
   have t := congrArg J.val hb
   rw [h,map_zero,J.property] at t
   apply extc
   · change re z = 0
     simpa using (congrArg Neg.neg t).symm
   · exact h
 · apply codisjoint_iff.mpr; apply top_unique; intro z _
   let x := (2:ℝ)⁻¹ • (re z + J.val (im z))
   let y := (2:ℝ)⁻¹ • (re z - J.val (im z))
   apply Submodule.mem_sup.mpr
   refine ⟨mk x (-J.val x),rfl,mk y (J.val y),(cmem ..).mpr rfl,?_⟩
   apply extc
   · change x + y = re z; funext k; simp [x,y,smul_eq_mul]; ring
   · change -J.val x + J.val y = im z; simp [x,y,J.property]; funext k; simp [smul_eq_mul]; ring
private def f (J : CS n) : {P : Submodule ℂ (C n) // IsCompl P (conjS P)} := ⟨graph J,comp J⟩
end HdgProof
open HdgProof
theorem OMA.solution : type_of% @OMA.S_mo_127257.main := by
 intro n
 suffices h : Function.Bijective (@f n) from ⟨Equiv.ofBijective _ h,fun _ _ => Iff.rfl⟩
 constructor
 · intro A B h; apply Subtype.ext; apply LinearMap.ext; intro x
   have eq := congrArg Subtype.val h
   have mem : mk x (-A.val x) ∈ graph A := rfl
   change graph A = graph B at eq
   rw [eq] at mem
   exact neg_injective (show -A.val x = -B.val x from mem)
 · rintro ⟨P,hP⟩
   let L := (@rp n).comp (P.restrictScalars ℝ).subtype
   have inj : Function.Injective L := by
    apply (LinearMap.ker_eq_bot.mp _)
    apply le_antisymm _ bot_le
    intro z hz
    change re z.val = 0 at hz
    have eq : (fun k => star (z.val k)) = -z.val := by funext k; apply Complex.ext <;> simp; have := congrFun hz k; change (z.val k).re = 0 at this; simp [this]
    have hc : z.val ∈ conjS P := by change (fun k => star (z.val k)) ∈ P; rw [eq]; exact P.neg_mem z.property
    exact Subtype.ext (Submodule.disjoint_def.mp hP.disjoint _ z.property hc)
   have sur : Function.Surjective L := by
    intro x
    have hm : mk x 0 ∈ P ⊔ conjS P := by rw [codisjoint_iff.mp hP.codisjoint]; trivial
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hm
    refine ⟨⟨a + (fun k => star (b k)),P.add_mem ha hb⟩,?_⟩
    have e := congrArg re hab
    exact e
   let E := LinearEquiv.ofBijective L ⟨inj,sur⟩
   let J := -(ip.comp ((P.restrictScalars ℝ).subtype.comp E.symm.toLinearMap))
   have spec (z : C n) (hz : z ∈ P) : J (re z) = -im z := by
    change -im ((E.symm (E ⟨z,hz⟩)).val) = _; rw [E.symm_apply_apply]
   have sq (x) : J (J x) = -x := by
    let z := (E.symm x).val
    have hx : re z = x := E.apply_symm_apply x
    have hz := spec z (E.symm x).property
    have h := spec (Complex.I • z) (P.smul_mem _ (E.symm x).property)
    have hr : re (Complex.I • z) = -im z := by funext k; simp [re,im,Complex.I_mul,smul_eq_mul]
    have hi : im (Complex.I • z) = re z := by funext k; simp [re,im,Complex.I_mul,smul_eq_mul]
    rw [hr,hi,hx] at h; rw [hx] at hz; rwa [hz]
   refine ⟨⟨J,sq⟩,Subtype.ext ?_⟩
   ext z; change (im z = -J (re z)) ↔ z ∈ P
   constructor
   · intro hz; let w := E.symm (re z); have hr : re w.val = re z := E.apply_symm_apply _
     have hi := spec w.val w.property; rw [hr] at hi
     have eq : z = w.val := extc hr.symm (by rw [hz,hi,neg_neg]); rw [eq]; exact w.property
   · intro hz; rw [spec z hz,neg_neg]
