import OMAStatements.S_mo_297680
import Mathlib

open OMA.S_mo_297680
namespace Counter297680
abbrev R := ℕ → ℤ
def shift : R →+* R where
  toFun x n := x (n-1)
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

lemma power (k : ℕ) (x : R) (n : ℕ) : (shift ^ k) x n = x (n-k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [pow_succ']; change (shift ^ k) x (n-1) = _; rw [ih]; congr 1; omega

def ev (n : ℕ) : R →+* ℤ := Pi.evalRingHom _ n

noncomputable def path (a : ℕ → ℕ) (h : ∀ i j : ℕ, i ≤ j → a j - (j-i) = a i) : Lim shift →+* ℤ :=
  Ring.DirectLimit.lift _ _ _ (fun n => ev (a n)) (by intro i j hij x; change (shift ^ (j-i)) x (a j) = x (a i); rw [power,h i j hij])

lemma path_inc (a h) (i : ℕ) (x : R) : path a h (inc shift i x) = x (a i) :=
  Ring.DirectLimit.lift_of _ _ _ _ _

noncomputable abbrev p := path (fun _ => 0) (by intros; omega)
noncomputable abbrev q := path id (by intros; simp only [id_eq]; omega)
end Counter297680

open Counter297680

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297680.main) := by
  intro H
  obtain ⟨J,hJ⟩ := H R shift (RingHom.ker p)
  have h0 (x : R) (hx : x ∈ J) : x 0 = 0 := by
    have hx' : inc shift 0 ((shift ^ 0) x) ∈ RingHom.ker p := by
      rw [hJ]; exact (le_iSup (fun n : ℕ => Ideal.map (inc shift n) (Ideal.map (shift ^ n) J)) 0) (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx))
    change p (inc shift 0 ((shift ^ 0) x)) = 0 at hx'
    simpa only [p,path_inc,power,Nat.sub_zero] using hx'
  have hle : RingHom.ker p ≤ RingHom.ker q := by
    rw [hJ]; refine iSup_le fun n => Ideal.map_le_iff_le_comap.mpr (Ideal.map_le_iff_le_comap.mpr ?_)
    intro x hx
    change q (inc shift n ((shift ^ n) x)) = 0
    simpa only [q,path_inc,id_eq,power,Nat.sub_self] using h0 x hx
  let x : R := fun n => (n : ℤ)
  have hx : inc shift 1 x ∈ RingHom.ker p := by change p (inc shift 1 x) = 0; rw [p,path_inc]; rfl
  have hy := hle hx
  change q (inc shift 1 x) = 0 at hy
  rw [q,path_inc] at hy
  norm_num [x] at hy
