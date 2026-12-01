import OMAStatements.S_mo_284241
import Mathlib
open OMA.S_mo_284241
private def pairFlip {k : ℕ} (b : Fin k → Bool) : A k ≃ A k where
  toFun x := (x.1, xor x.2 (b x.1))
  invFun x := (x.1, xor x.2 (b x.1))
  left_inv := by rintro ⟨i,v⟩; cases v <;> cases h : b i <;> simp [h]
  right_inv := by rintro ⟨i,v⟩; cases v <;> cases h : b i <;> simp [h]
private theorem cycleInd {m : ℕ} {P : A (m+1) → Prop} (h : P (0,false))
    (s : ∀ x, P x → P (next x)) : ∀ x, P x := by
  have a : ∀ i : Fin (m+1), P (i,false) := by
    intro i
    induction i using Fin.induction with
    | zero => exact h
    | succ i ih =>
      have e : i.castSucc + 1 = i.succ := Fin.ext (by simp)
      simpa [next,e] using s _ (s _ ih)
  rintro ⟨i,b⟩; cases b
  · exact a i
  · exact s _ (a i)
private def extend {m : ℕ} (b : Fin m → Bool) : Fin (m+1) → Bool := Fin.cases false b
private theorem orient {k : ℕ} (f : A k → A k → A k) (p : A k ≃ Fin (k*2))
    (hp : Good f p) (r v w : A k) (d : v ≠ w)
    (hv : ∀ i, f r (i,false) = v) (hw : ∀ i, f r (i,true) = w) (i : Fin k) :
    (p (i,false) < p (i,true)) ↔ p v < p w := by
  have ne := p.injective.ne d
  constructor
  · intro h
    exact lt_of_le_of_ne (by simpa [hv,hw] using hp r _ _ h.le) ne
  · intro h
    by_contra! hn
    have := hp r _ _ hn
    simp only [hw,hv] at this
    exact (not_lt_of_ge this) h
private theorem bound (m : ℕ) (f : A (m+1) → A (m+1) → A (m+1))
    (r v w : A (m+1)) (d : v ≠ w) (hv : ∀ i, f r (i,false) = v)
    (hw : ∀ i, f r (i,true) = w) :
    Nat.card {p : A (m+1) ≃ Fin ((m+1)*2) // Good f p} * 2^m ≤ ((m+1)*2).factorial := by
  classical
  let C := {p : A (m+1) ≃ Fin ((m+1)*2) // Good f p}
  let F (x : C × (Fin m → Bool)) := (pairFlip (extend x.2)).trans x.1.val
  have inj : Function.Injective F := by
    rintro ⟨p,b⟩ ⟨q,c⟩ eq
    have eq' (i : Fin (m+1)) (z : Bool) : p.val (i,xor z (extend b i)) = q.val (i,xor z (extend c i)) := Equiv.congr_fun eq (i,z)
    have e0 (z : Bool) : p.val (0,z) = q.val (0,z) := by simpa [extend] using eq' 0 z
    have same (i : Fin (m+1)) : (p.val (i,false) < p.val (i,true)) ↔ (q.val (i,false) < q.val (i,true)) := by
      rw [orient f _ p.property r v w d hv hw, ← orient f _ p.property r v w d hv hw 0, e0, e0, orient f _ q.property r v w d hv hw, ← orient f _ q.property r v w d hv hw i]
    have bc : b = c := by
      funext j
      have u := eq' j.succ false
      have t := eq' j.succ true
      have s := same j.succ
      have ne : q.val (j.succ,false) ≠ q.val (j.succ,true) := q.val.injective.ne (by simp)
      cases hb : b j <;> cases hc : c j <;> simp [extend,hb,hc] at u t ⊢ <;> omega
    subst c
    congr 1
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨i,z⟩
    simpa [Bool.xor_assoc] using eq' i (xor z (extend b i))
  have h := Nat.card_le_card_of_injective F inj
  let e : A (m+1) ≃ Fin ((m+1)*2) := Fintype.equivFinOfCardEq (by simp [A])
  simpa [C,Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card,Fintype.card_equiv e,A] using h

theorem OMA.solution : type_of% @OMA.S_mo_284241.main := by
  intro n k _ hk f hf ld
  have hk2 : 2 ≤ k := by rw [hk,pow_succ]; have := Nat.two_pow_pos n; omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk2
  let t : A (m+2) := (Fin.last (m+1),true)
  let u : A (m+2) := (Fin.last (m+1),false)
  let r : A (m+2) := ((Fin.last m).castSucc,true)
  have nt : next t = (0,false) := by simp [t,next]
  have nu : next u = t := rfl
  have nr : next r = u := by simp [r,u,next]
  have step (x y) : f x (next y) = f (f x y) (next x) := by simpa only [hf] using ld x y (0,false)
  have ht : ∀ y, f t y = y := cycleInd (by rw [hf,nt]) (by intro x h; rw [step,h,nt,hf])
  have hu : ∀ y, f u y = t := cycleInd (by rw [hf,nu]) (by intro x h; rw [step,h,nu,ht])
  have hr : ∀ y : A (m+2), f r y = if y.2 then t else u := by
    apply cycleInd
    · simpa using (hf r).trans nr
    · rintro ⟨i,b⟩ h; rw [step,h,nr]; cases b <;> simp [next,ht,hu]
  exact bound (m+1) f r u t (by simp [u,t]) (fun i => hr (i,false)) (fun i => hr (i,true))
