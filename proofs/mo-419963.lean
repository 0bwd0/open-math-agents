import OMAStatements.S_mo_419963
import Mathlib

namespace Counter
variable (K : Type) [Field K]
abbrev V := Fin 2 → K
abbrev A := TrivSqZeroExt K (V K)
def M : Submodule (A K) (A K) where
  carrier := {x | x.fst = 0}
  zero_mem' := rfl
  add_mem' := by intro x y hx hy; change x.fst + y.fst = 0; rw [show x.fst = 0 from hx, show y.fst = 0 from hy, add_zero]
  smul_mem' := by intro a x hx; change a.fst * x.fst = 0; rw [show x.fst = 0 from hx, mul_zero]

def elt (v : V K) : M K := ⟨TrivSqZeroExt.inr v, rfl⟩
def coord (x : M K) : V K := x.val.snd
lemma extm {x y : M K} (h : coord K x = coord K y) : x = y :=
  Subtype.ext (TrivSqZeroExt.ext (x.property.trans y.property.symm) h)
lemma coord_smul (a : A K) (x : M K) : coord K (a • x) = a.fst • coord K x := by
  change (a*x.val).snd = _
  rw [TrivSqZeroExt.snd_mul, show x.val.fst = 0 from x.property]; simp [coord]

def vec (i : Fin 2) (c : K) : V K := fun j => if i = j then c else 0
noncomputable def proj (i : Fin 2) : Module.End (A K) (M K) where
  toFun x := elt K (vec K i (coord K x i))
  map_add' x y := by apply extm; funext j; by_cases h : i = j <;> simp [coord, elt, vec, h] <;> rfl
  map_smul' a x := by apply extm; simp only [RingHom.id_apply, coord_smul]; funext j; by_cases h : i = j <;> simp [coord, elt, vec, h]

lemma formula (i : Fin 2) (x : M K) : proj K i x = (TrivSqZeroExt.inl (coord K x i) : A K) • elt K (vec K i 1) := by
  apply extm; rw [coord_smul]; funext j; by_cases h : i = j <;> simp [proj,coord,vec,elt,h]
lemma pprim (i : Fin 2) : OMA.S_mo_419963.Primitive (proj K i) := by
  let p := proj K i
  let v := elt K (vec K i 1)
  have hvi : coord K v i = 1 := by simp [v,coord,elt,vec]
  have hv : p v = v := by change elt K (vec K i (coord K v i)) = v; rw [hvi]
  refine ⟨?_, ?_, ?_⟩
  · intro h; have := DFunLike.congr_fun h v; change p v = 0 at this; rw [hv] at this; have hh := congrArg (fun x => coord K x i) this; rw [hvi] at hh; exact one_ne_zero hh
  · apply LinearMap.ext; intro x; change elt K (vec K i (vec K i (coord K x i) i)) = _; simp [vec,proj]
  · intro q hq hpq hqp
    let t := coord K (q v) i
    have hval : q v = (TrivSqZeroExt.inl t : A K) • v := by
      calc q v = p (q v) := (DFunLike.congr_fun hpq v).symm
           _ = _ := formula K i (q v)
    have hh := DFunLike.congr_fun hq v
    change q (q v) = q v at hh
    rw [hval, map_smul] at hh
    have ht := congrArg (fun x => coord K x i) hh
    simp only [coord_smul, Pi.smul_apply, TrivSqZeroExt.fst_inl, smul_eq_mul, hvi, mul_one] at ht
    change t*t = t at ht
    have split : t = 0 ∨ t = 1 := by apply mul_eq_zero.mp (show t*(t-1)=0 by linear_combination ht) |>.imp id; exact sub_eq_zero.mp
    have qform (x : M K) : q x = (TrivSqZeroExt.inl (coord K x i) : A K) • q v := by
      calc q x = q (p x) := (DFunLike.congr_fun hqp x).symm
           _ = _ := by rw [show p x = _ from formula K i x, map_smul]
    rcases split with h|h
    · left; apply LinearMap.ext; intro x; rw [qform, hval,h]; simp
    · right; apply LinearMap.ext; intro x; rw [qform,hval,h,formula]; simp [v]
end Counter

open Counter in
theorem OMA.solution : type_of% @OMA.S_mo_419963.main := by
  intro K _ _
  classical
  letI : Finite (A K) := by change Finite (K × (Fin 2 → K)); infer_instance
  letI : FiniteDimensional K (A K) := Module.Finite.of_finite
  refine ⟨A K, inferInstance, inferInstance, inferInstance, M K, Module.Finite.of_finite, proj K, pprim K, ?_, ?_, ?_, ?_⟩
  · intro i j h; by_contra hn; have hh := DFunLike.congr_fun h (elt K (vec K i 1)); have hc := congrArg (fun x => coord K x i) hh; simp [proj,elt,coord,vec,hn,Ne.symm hn] at hc
  · intro i j hn; apply LinearMap.ext; intro x; apply extm; funext k; change vec K i (vec K j _ i) k = 0; simp [vec, Ne.symm hn]
  · rw [Fin.sum_univ_two]; apply LinearMap.ext; intro x; apply extm; funext j; change vec K 0 _ j + vec K 1 _ j = _; fin_cases j <;> simp [vec]
  · rintro ⟨e, he, hinj, _, _⟩
    have allone (i) : e i = 1 := by
      obtain ⟨hn, hi, _⟩ := he i
      have hf := congrArg TrivSqZeroExt.fst hi
      change (e i).fst * (e i).fst = (e i).fst at hf
      have hs := congrArg TrivSqZeroExt.snd hi
      simp only [TrivSqZeroExt.snd_mul] at hs
      rcases mul_eq_zero.mp (show (e i).fst*((e i).fst-1)=0 by linear_combination hf) with h|h
      · simp [h] at hs; exact (hn (TrivSqZeroExt.ext h hs.symm)).elim
      · have h' := sub_eq_zero.mp h; simp [h'] at hs; exact TrivSqZeroExt.ext h' hs
    have hh := hinj ((allone 0).trans (allone 1).symm); exact (by decide : (0 : Fin 2) ≠ 1) hh
