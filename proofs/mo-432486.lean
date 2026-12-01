import OMAStatements.S_mo_432486
import Mathlib

open OMA.S_mo_432486
namespace OMA.S_mo_432486
private def headVar : T → ℕ
  | .var i => i
  | .exp s _ => headVar s
  | _ => 0
private theorem projVal (A : Type) [CommRing A] (v : ℕ → A) (s : T) (h : Old s) : val (ringOps A) v s = v (headVar s) := by
  induction s with
  | var => rfl
  | exp s t ih jh => exact ih h.1
  | _ => contradiction
private theorem positive (v : ℕ → ℕ) (hv : ∀ i, 0 < v i) (s : T) (h : Old s) : 0 < val natOps v s := by
  induction s with
  | var i => exact hv i
  | exp s t ih jh => exact pow_pos (ih h.1) _
  | _ => contradiction
private theorem detect (v : ℕ → ℕ) (hv : ∀ i, 0 < v i) (s : T) (h : Old s) : val natOps v s = 1 ↔ v (headVar s) = 1 := by
  induction s with
  | var => rfl
  | exp s t ih jh =>
    change val natOps v s ^ val natOps v t = 1 ↔ _
    rw [pow_eq_one_iff, or_iff_left (Nat.ne_of_gt (positive v hv t h.2))]
    exact ih h.1
  | _ => contradiction
private theorem model (A : Type) [CommRing A] : EModel (ringOps A) := by
  intro s t hs ht h v
  rw [projVal A v s hs, projVal A v t ht]
  let u := fun i => if i = headVar s then 1 else 2
  have hu : ∀ i, 0 < u i := by intro i; dsimp [u]; split <;> decide
  have H := (detect u hu t ht).mp ((h u) ▸ ((detect u hu s hs).mpr (by simp [u])))
  by_contra hn
  have ne : headVar t ≠ headVar s := by intro e; exact hn (congrArg v e.symm)
  simp [u, ne] at H
private def shift : T → T
  | .var i => .var (i+1)
  | .zero => .zero
  | .one => .one
  | .neg s => .neg (shift s)
  | .add s t => .add (shift s) (shift t)
  | .mul s t => .mul (shift s) (shift t)
  | .exp s t => .exp (shift s) (shift t)
private theorem shifted {A} (d : Ops A) (v : ℕ → A) (s : T) : val d v (shift s) = val d (fun i => v (i+1)) s := by induction s <;> simp_all [shift,val]
end OMA.S_mo_432486

theorem OMA.solution : type_of% @OMA.S_mo_432486.main := by
  let X : Set (T × T) := {p | (∃ i, p.1 = T.var i) ∧ RingLaw p.1 p.2}
  refine ⟨X, ?_, ?_⟩
  · rintro p ⟨⟨i,hi⟩,h⟩; rw [hi]; trivial
  intro s t hs ht
  constructor
  · intro h A inst
    exact h A (ringOps A) (model A) (fun p hp => hp.2 A)
  · intro h A d hd hx v
    have useLaw (i : ℕ) (u : T) (hu : RingLaw (.var i) u) := hx ((.var i),u) ⟨⟨i,rfl⟩,hu⟩
    have leftId (b : A) : b = d.a d.z b := useLaw 0 (.add .zero (.var 0)) (by intro R _ w; simp [val,ringOps]) (fun _ => b)
    have undo (b c : A) : b = d.a (d.a b (d.n c)) c := by
      have hh := useLaw 0 (.add (.add (.var 0) (.neg (.var 1))) (.var 1)) (by intro R _ w; simp [val,ringOps]) (fun i => if i = 0 then b else c)
      simpa [val] using hh
    have key := useLaw 0 (.add (.add (.var 0) (shift s)) (.neg (shift t))) (by
      intro R _ w
      simp only [val,shifted]
      change w 0 = w 0 + val (ringOps R) (fun i => w (i+1)) s + -val (ringOps R) (fun i => w (i+1)) t
      rw [h R (fun i => w (i+1))]; abel) (fun i => Nat.casesOn i d.z v)
    simp only [val,shifted] at key
    change d.z = d.a (d.a d.z (val d v s)) (d.n (val d v t)) at key
    have hh := undo (d.a d.z (val d v s)) (val d v t)
    rw [← key] at hh
    exact (leftId _).trans (hh.trans (leftId _).symm)
