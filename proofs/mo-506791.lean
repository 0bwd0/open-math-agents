import OMAStatements.S_mo_506791
import Mathlib
open CategoryTheory CategoryTheory.Limits
namespace OMA.Counter
abbrev C := WithTop ℕ
private def W : MorphismProperty C := fun X Y _ => Y ≤ X + 1
private def detect : C →o Prop where
  toFun x := x = ⊤
  monotone' := by intro a b h ha; subst a; exact top_unique h
private abbrev test := detect.monotone.functor
private theorem hinv : W.IsInvertedBy test := by
  intro X Y f hf
  refine ⟨⟨homOfLE (show detect Y ≤ detect X from ?_), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  intro hy
  change Y = ⊤ at hy
  change X = ⊤
  subst Y
  change ⊤ ≤ X + 1 at hf
  cases X with
  | none => rfl
  | some n => exact False.elim (WithTop.coe_ne_top (a := n+1) (top_unique hf))
private def fam (n : ℕ) : C := n
private def co : Cofan fam := Cofan.mk ⊤ (fun _ => homOfLE le_top)
private def hc : IsColimit co := Cofan.IsColimit.mk _ (fun t => homOfLE (by
  change (⊤ : C) ≤ t.pt
  have h : ∀ n : ℕ, (n : C) ≤ t.pt := fun n => (t.inj n).le
  cases he : t.pt with
  | none => exact le_rfl
  | some k => specialize h (k+1); rw [he] at h; exact False.elim ((Nat.not_succ_le_self k) (WithTop.coe_le_coe.mp h)))) (by intros; apply Subsingleton.elim) (by intros; apply Subsingleton.elim)
private noncomputable def back (n : ℕ) : W.Q.obj (fam n) ⟶ W.Q.obj (fam 0) := by
  induction n with
  | zero => exact 𝟙 _
  | succ n ih =>
    let f : fam n ⟶ fam (n+1) := homOfLE (WithTop.coe_le_coe.mpr (Nat.le_succ n))
    have hf : W f := le_rfl
    haveI := Localization.inverts W.Q W f hf
    exact inv (W.Q.map f) ≫ ih
end OMA.Counter
open OMA.Counter in
theorem OMA.solution : type_of% @OMA.S_mo_506791.main := by
  classical
  refine ⟨C, W.Localization, inferInstance, inferInstance, inferInstance, W, W.Q, ⟨?_⟩, ?_, inferInstance, ?_⟩
  · intro X
    change X ≤ X + 1
    exact le_add_of_nonneg_right (by positivity)
  · intro I X Y f hf
    unfold W
    exact (Limits.Sigma.desc (f := Y) (fun i => homOfLE ((show Y i ≤ X i + 1 from hf i).trans (add_le_add_left (Limits.Sigma.ι X i).le 1)))).le
  · intro h
    let hc' := (Cofan.isColimitMapCoconeEquiv W.Q fam co) (isColimitOfPreserves W.Q hc)
    let d := Cofan.IsColimit.desc hc' back
    let F := Localization.lift test hinv W.Q
    let e := Localization.fac test hinv W.Q
    have z := (e.app (⊤ : C)).inv ≫ F.map d ≫ (e.app (fam 0)).hom
    exact WithTop.coe_ne_top (a := 0) ((show (⊤ : C) = ⊤ → fam 0 = ⊤ from z.le) rfl)
