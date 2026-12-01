import OMAStatements.S_mo_303066
import Mathlib

open OMA.S_mo_303066
namespace BranchExample
private abbrev D := DihedralGroup 4
private abbrev C := Multiplicative (ZMod 2)
private abbrev G := D × D
private abbrev H := D × C
private def refMap (c : C) : D := if c = 1 then 1 else .sr 0
private def inc : H →* G where
  toFun h := (h.1, refMap h.2)
  map_one' := by decide
  map_mul' := by
    intro x y
    exact Prod.ext rfl ((show ∀ c d : C, refMap (c*d) = refMap c * refMap d by decide) x.2 y.2)
private def rot (k : ZMod 4) : Matrix (Fin 2) (Fin 2) ℤ :=
  match k.val with
  | 0 => 1
  | 1 => !![0,-1;1,0]
  | 2 => -1
  | _ => !![0,1;-1,0]
private def mat : D → Matrix (Fin 2) (Fin 2) ℤ
  | .r k => rot k
  | .sr k => !![1,0;0,-1] * rot k
private def R : D →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := mat
  map_one' := by decide
  map_mul' := by decide
private def o (g : D) : ℤ := match g with | .r _ => 1 | .sr _ => -1
private def t (c : C) : ℤ := if c = 1 then 1 else -1
private def u (g : D) : ℤ := (mat g).trace
private def ss (g : G) := o g.1
private def rr (g : G) := u g.1 * u g.2
private def aa (h : H) := u h.1
private def bb (h : H) := u h.1 * t h.2
private theorem charInt {K I : Type} [Group K] [Fintype I] [DecidableEq I] (f : K →* Matrix I I ℤ) (v : K → ℤ) (hv : ∀ x, v x = (f x).trace) : Character (fun x => (v x : ℂ)) := by
  refine ⟨I, inferInstance, inferInstance, (Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp f, ?_⟩
  intro x
  change (v x : ℂ) = _
  rw [hv]
  change ((∑ i, f x i i : ℤ) : ℂ) = ∑ i, (f x i i : ℂ)
  simp
private def sm : G →* Matrix (Fin 1) (Fin 1) ℤ where
  toFun x := Matrix.of fun _ _ => ss x
  map_one' := by decide
  map_mul' := by intro x y; exact (show ∀ a b : D, (Matrix.of (fun (_ _ : Fin 1) => o (a*b))) = Matrix.of (fun _ _ => o a) * Matrix.of (fun _ _ => o b) by decide) x.1 y.1
private def rm : G →* Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ where
  toFun x := Matrix.kroneckerMap (· * ·) (R x.1) (R x.2)
  map_one' := by simp
  map_mul' x y := by simp [Matrix.mul_kronecker_mul]
private def bm : H →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun x := t x.2 • mat x.1
  map_one' := by decide
  map_mul' := by decide
private theorem chars : Character (fun x => (ss x : ℂ)) ∧ Character (fun x => (rr x : ℂ)) ∧ Character (fun x => (aa x : ℂ)) ∧ Character (fun x => (bb x : ℂ)) := by
  refine ⟨charInt sm _ (by decide), charInt rm _ (fun x => (Matrix.trace_kronecker _ _).symm), charInt (R.comp (MonoidHom.fst D C)) _ (fun _ => rfl), charInt bm _ (by decide)⟩
end BranchExample
open BranchExample
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303066.main) := by
  intro h
  obtain ⟨S,P,A,B⟩ := chars
  have inj : Function.Injective inc := by decide
  have SC : Character ((fun x => (ss x : ℂ)) ∘ inc) := by
    obtain ⟨n,ft,de,f,hf⟩ := S
    exact ⟨n, ft, de, f.comp inc, fun x => hf (inc x)⟩
  apply h G H inc inj (fun x => (ss x : ℂ)) (fun x => (rr x : ℂ)) (fun x => (aa x : ℂ)) (fun x => (bb x : ℂ))
  · refine ⟨S, ?_⟩
    change ∑ g : G, (ss g⁻¹ : ℂ) * (ss g : ℂ) = _
    exact_mod_cast (show ∑ g : G, ss g⁻¹ * ss g = (Fintype.card G : ℤ) by decide)
  · refine ⟨P, ?_⟩
    change ∑ g : G, (rr g⁻¹ : ℂ) * (rr g : ℂ) = _
    exact_mod_cast (show ∑ g : G, rr g⁻¹ * rr g = (Fintype.card G : ℤ) by decide)
  · refine ⟨SC, ?_⟩
    change ∑ x : H, (ss (inc x⁻¹) : ℂ) * (ss (inc x) : ℂ) = _
    exact_mod_cast (show ∑ x : H, ss (inc x⁻¹) * ss (inc x) = (Fintype.card H : ℤ) by decide)
  · refine ⟨A, ?_⟩
    change ∑ x : H, (aa x⁻¹ : ℂ) * (aa x : ℂ) = _
    exact_mod_cast (show ∑ x : H, aa x⁻¹ * aa x = (Fintype.card H : ℤ) by decide)
  · refine ⟨B, ?_⟩
    change ∑ x : H, (bb x⁻¹ : ℂ) * (bb x : ℂ) = _
    exact_mod_cast (show ∑ x : H, bb x⁻¹ * bb x = (Fintype.card H : ℤ) by decide)
  · intro x
    exact_mod_cast (show ∀ y : H, rr (inc y) = aa y + bb y by decide) x
  · exact_mod_cast (show (∑ x : G, ss x⁻¹ * (rr x ^ 2 - rr (x*x))) ≠ 0 by decide)
  · exact_mod_cast (show ∑ x : H, ss (inc x)⁻¹ * (aa x * bb x) = 0 by decide)
