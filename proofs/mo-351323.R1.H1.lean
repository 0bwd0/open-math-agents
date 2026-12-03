import OMAReductions.R_mo_351323_R1
import Mathlib

/-!
# Global and Frobenius dimensions of a Nakayama algebra

This proves the first question of MathOverflow 351323. Let J be the number
of endpoint residues where the Kupisch stop function jumps. A simple
projective cuts the circle and bounds a nonprojective resolution by J.
Without a simple projective, two endpoint orbits suffice for a resolution,
and eventual equality is detected after at most J iterations. Jump rows
provide respectively one or two independent Frobenius coordinates each.

Credit: @manolosake for the bounds on resolutions and the global-dimension
inequality. The row-coordinate equivalence is due to @darad124 in the
companion proof on the same repository, proofs/mo-351323.R1.H2.lean
(Apache-2.0).
-/

open OMA.S_mo_351323
open scoped BigOperators
namespace NakayamaCount

def lower (f : ℤ → ℤ) (i : ℤ) := max (f i - 1) (f (i-1))
def upper (f : ℤ → ℤ) (i : ℤ) := f (f i-1)
def width (f : ℤ → ℤ) (i : ℤ) := (upper f i - lower f i).toNat

private lemma end_value {K : Type} [Field K] {n : ℕ} {a : Presentation n}
    (x : homSpace K a) (r : Fin n) {j t : ℤ}
    (h : Entry a.stop (r.val + 1) j t) :
    x.val r j t = x.val r j (a.stop (r.val+1)-1) := by
  obtain ⟨hit, hti, _, hjt⟩ := h
  suffices step : ∀ k : ℕ, t + k < a.stop (r.val+1) →
      x.val r j t = x.val r j (t+k) by
    let k := (a.stop (r.val+1)-1-t).toNat
    have hk : t + (k:ℤ) = a.stop (r.val+1)-1 := by dsimp [k]; omega
    exact hk ▸ step k (by omega)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have hs : t + (k:ℤ) + 1 < a.stop (r.val+1) := by omega
    rw [Nat.cast_succ, ← add_assoc]
    apply (ih (by omega)).trans
    by_cases hy : t + (k:ℤ) ≤ j
    · exact x.property.2 r j _ hy (hjt.trans_le (a.mono (by omega))) (by omega) hs
    · have hzero (v : ℤ) (hv : j < v) : x.val r j v = 0 :=
        x.property.1 r j v (fun he => (not_lt_of_ge he.2.2.1) hv)
      rw [hzero _ (by omega), hzero _ (by omega)]

private lemma end_zero {K : Type} [Field K] {n : ℕ} {a : Presentation n}
    (x : homSpace K a) (r : Fin n) (j : ℤ)
    (h : ¬ (lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1))) :
    x.val r j (a.stop (r.val+1)-1) = 0 := by
  let i : ℤ := r.val+1
  change x.val r j (a.stop i-1) = 0
  by_cases he : Entry a.stop i j (a.stop i-1)
  · obtain ⟨_,_,hj,hup⟩ := he
    have hc : j < a.stop (i-1) := by
      change ¬ (max (a.stop i-1) (a.stop (i-1)) ≤ j ∧ j < a.stop (a.stop i-1)) at h
      omega
    have hp := a.positive i
    have hc' := hc.trans_le (a.mono (show i-1 ≤ i by omega))
    have heq := end_value x r (j:=j) (t:=i)
      (show Entry a.stop i j i from ⟨le_rfl, hp, by omega, hc'⟩)
    have hstart := x.property.2 r j (i-1) (by omega) hc (by change i ≤ i-1+1; omega)
      (by change i-1+1 < a.stop i; omega)
    have hz := x.property.1 r j (i-1) (show ¬ Entry a.stop i j (i-1) from fun hh => by
      have := hh.1; omega)
    simpa [i] using heq.symm.trans ((by simpa using hstart.symm : x.val r j i = x.val r j (i-1)).trans hz)
  · exact x.property.1 _ _ _ he

abbrev Slot {n : ℕ} (a : Presentation n) (r : Fin n) :=
  Fin (width a.stop (r.val+1))

private def col {n : ℕ} (a : Presentation n) (r : Fin n) (k : Slot a r) : ℤ :=
  lower a.stop (r.val+1) + k.val

private lemma col_ok {n : ℕ} (a : Presentation n) (r : Fin n) (k : Slot a r) :
    lower a.stop (r.val+1) ≤ col a r k ∧ col a r k < upper a.stop (r.val+1) := by
  have hk := k.isLt
  unfold width at hk
  dsimp [col]
  omega

private def slotOf {n : ℕ} (a : Presentation n) (r : Fin n) (j : ℤ)
    (h : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1)) : Slot a r :=
  ⟨(j-lower a.stop (r.val+1)).toNat, by unfold width; omega⟩

private noncomputable def extend {K : Type} [Field K] {n : ℕ} (a : Presentation n)
    (v : (r : Fin n) → Slot a r → K) (r : Fin n) (j t : ℤ) : K := by
  classical
  exact if h : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1) then
    if Entry a.stop (r.val+1) j t then v r (slotOf a r j h) else 0 else 0

private lemma extend_mem {K : Type} [Field K] {n : ℕ} (a : Presentation n)
    (v : (r : Fin n) → Slot a r → K) : extend a v ∈ homSpace K a := by
  classical
  constructor
  · intro r j t h
    by_cases hb : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1) <;>
      simp [extend, hb, h]
  · intro r j t htj hjt hi ht
    by_cases hb : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1)
    · have hlow := hb.1
      unfold lower at hlow
      have hp : (r.val : ℤ)+1 ≤ t := by
        by_contra! h
        have hh := a.mono (show t ≤ (r.val+1:ℤ)-1 by omega)
        omega
      have h₁ : Entry a.stop (r.val+1) j t := ⟨hp, by omega, htj, hjt⟩
      have h₂ : Entry a.stop (r.val+1) j (t+1) :=
        ⟨hi, ht, by omega, hjt.trans_le (a.mono (by omega))⟩
      simp [extend, hb, h₁, h₂]
    · simp [extend, hb]

noncomputable def coordinates (K : Type) [Field K] {n : ℕ} (a : Presentation n) :
    homSpace K a ≃ₗ[K] ((r : Fin n) → Slot a r → K) where
  toFun x r k := x.val r (col a r k) (a.stop (r.val+1)-1)
  invFun v := ⟨extend a v, extend_mem a v⟩
  left_inv x := by
    classical
    apply Subtype.ext
    funext r j t
    change extend a (fun s k => x.val s (col a s k) (a.stop (s.val+1)-1)) r j t = x.val r j t
    by_cases he : Entry a.stop (r.val+1) j t
    · rw [end_value x r he]
      by_cases hb : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1)
      · have hc : col a r (slotOf a r j hb) = j := by dsimp [col,slotOf]; omega
        simp [extend, hb, he, hc]
      · simp [extend, hb, end_zero x r j hb]
    · rw [x.property.1 _ _ _ he]
      by_cases hb : lower a.stop (r.val+1) ≤ j ∧ j < upper a.stop (r.val+1) <;>
        simp [extend, hb, he]
  right_inv v := by
    classical
    funext r k
    have hb := col_ok a r k
    have hh := hb.1
    unfold lower at hh
    have hp := a.positive (r.val+1)
    have he : Entry a.stop (r.val+1) (col a r k) (a.stop (r.val+1)-1) :=
      ⟨by omega, by omega, by omega, hb.2⟩
    have hk : slotOf a r (col a r k) hb = k := by
      apply Fin.ext
      simp [slotOf, col]
    change extend a v r _ _ = _
    simp [extend,hb,he,hk]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dimension (K : Type) [Field K] {n : ℕ} (a : Presentation n) :
    Module.finrank K (homSpace K a) = ∑ r : Fin n, width a.stop (r.val+1) := by
  rw [(coordinates K a).finrank_eq, Module.finrank_pi_fintype]
  simp [Slot]
end NakayamaCount

namespace NakayamaBound
open OMA.S_mo_351323 NakayamaCount
open scoped BigOperators

def wrap {n : ℕ} (hn : 0 < n) (x : ℤ) : Fin n :=
  ⟨(x % (n : ℤ)).toNat, by
    have hp : 0 < (n : ℤ) := by exact_mod_cast hn
    have := Int.emod_lt_of_pos x hp
    have := Int.emod_nonneg x hp.ne'
    omega⟩

theorem wrap_val {n : ℕ} (hn : 0 < n) (x : ℤ) :
    ((wrap hn x).val : ℤ) = x % (n : ℤ) := by
  apply Int.toNat_of_nonneg
  exact Int.emod_nonneg _ (by exact_mod_cast hn.ne')

theorem wrap_shift {n : ℕ} (hn : 0 < n) (x k : ℤ) :
    wrap hn (x + k * n) = wrap hn x := by
  apply Fin.ext
  simp [wrap, Int.add_mul_emod_self_right]

theorem shift {n : ℕ} (a : Presentation n) (x k : ℤ) :
    a.stop (x + k * n) = a.stop x + k * n := by
  have h : Function.Periodic (fun t : ℤ => a.stop t - t) (n : ℤ) := by
    intro t
    dsimp
    rw [a.periodic]
    omega
  have h' := h.int_mul k x
  change a.stop (x + k * n) - (x + k * n) = a.stop x - x at h'
  omega

def jumps {n : ℕ} (a : Presentation n) : Finset (Fin n) :=
  Finset.univ.filter (fun r => a.stop (r.val:ℤ) < a.stop (r.val+1))

def values {n : ℕ} (hn : 0 < n) (a : Presentation n) : Finset (Fin n) :=
  (jumps a).image (fun r => wrap hn (a.stop (r.val+1)))

theorem endpoint_mem {n : ℕ} (hn : 0 < n) (a : Presentation n) (x : ℤ) :
    wrap hn (a.stop x) ∈ values hn a := by
  let b := x - n
  have reaches : ∃ k : ℕ, a.stop (b+(k:ℤ)) = a.stop x := ⟨n, by simp [b]⟩
  let k := Nat.find reaches
  have hk : a.stop (b+(k:ℤ)) = a.stop x := Nat.find_spec reaches
  have left : a.stop b + n = a.stop x := by simpa [b] using (a.periodic b).symm
  have kp : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    rw [hz] at hk
    simp only [Nat.cast_zero, add_zero] at hk
    omega
  let v := b + (k:ℤ) - 1
  have jump : a.stop v < a.stop (v+1) := by
    apply lt_of_le_of_ne (a.mono (by omega))
    intro he
    have nv := Nat.find_min reaches (show k-1 < Nat.find reaches by change k-1 < k; omega)
    apply nv
    have hh : b+((k-1:ℕ):ℤ) = v := by dsimp [v]; omega
    rw [hh,he,show v+1=b+(k:ℤ) by dsimp [v]; omega,hk]
  let r := wrap hn v
  let q := v / (n:ℤ)
  have rel : (r.val:ℤ) + q*n = v := by
    change ((wrap hn v).val:ℤ) + v/n*n = v
    rw [wrap_val, Int.emod_add_ediv_mul]
  have e₀ : a.stop v = a.stop (r.val:ℤ) + q*n := by
    conv_lhs => rw [← rel]
    exact shift a _ _
  have e₁ : a.stop (v+1) = a.stop ((r.val:ℤ)+1) + q*n := by
    rw [show v+1 = ((r.val:ℤ)+1)+q*n by omega, shift]
  have j := jump
  rw [e₀,e₁] at j
  apply Finset.mem_image.mpr
  refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, ?_⟩
  have ex : a.stop (v+1) = a.stop x := by simpa [v] using hk
  rw [←ex,e₁,wrap_shift]

theorem jump_width {n : ℕ} (a : Presentation n) (r : Fin n)
    (h : r ∈ jumps a) : 1 ≤ width a.stop (r.val+1) := by
  have h' := (Finset.mem_filter.mp h).2
  have lo : lower a.stop (r.val+1) = a.stop (r.val+1)-1 := by
    unfold lower
    simp only [add_sub_cancel_right]
    exact max_eq_left (by omega)
  have pos := a.positive (a.stop (r.val+1)-1)
  simp only [width, upper, lo]
  omega

theorem double_width {n : ℕ} (a : Presentation n)
    (hmin : ∀ x, x+2 ≤ a.stop x) (r : Fin n) (h : r ∈ jumps a) :
    2 ≤ width a.stop (r.val+1) := by
  have h' := (Finset.mem_filter.mp h).2
  have lo : lower a.stop (r.val+1) = a.stop (r.val+1)-1 := by
    unfold lower
    simp only [add_sub_cancel_right]
    exact max_eq_left (by omega)
  have pos := hmin (a.stop (r.val+1)-1)
  simp only [width, upper, lo]
  omega

theorem dim_lower {n : ℕ} (K : Type) [Field K] (a : Presentation n) (c : ℕ)
    (h : ∀ r ∈ jumps a, c ≤ width a.stop (r.val+1)) :
    c * (jumps a).card ≤ Module.finrank K (homSpace K a) := by
  rw [dimension]
  calc
    c * (jumps a).card = ∑ _r ∈ jumps a, c := by simp [Nat.mul_comm]
    _ ≤ ∑ r ∈ jumps a, width a.stop (r.val+1) := Finset.sum_le_sum h
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
end NakayamaBound

namespace NakayamaBound
open OMA.S_mo_351323
open Function

/-- After as many iterations as there are possible images, an orbit is periodic. -/
theorem periodic_after {α : Type*} [DecidableEq α] (f : α → α) (S : Finset α)
    (hf : ∀ x, f x ∈ S) (x : α) : f^[S.card] x ∈ periodicPts f := by
  let g (i : Fin (S.card + 1)) : S := ⟨f^[i.val+1] x, by
    rw [Function.iterate_succ_apply']
    apply hf⟩
  have small : Fintype.card S < Fintype.card (Fin (S.card+1)) := by simp
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt g small
  have loop (u v : Fin (S.card+1)) (lt : u < v) (e : g u = g v) :
      f^[S.card] x ∈ periodicPts f := by
    have uv : u.val < v.val := lt
    have vv := v.isLt
    have ev : f^[u.val+1] x = f^[v.val+1] x := congrArg Subtype.val e
    have fixed : IsPeriodicPt f (v.val-u.val) (f^[u.val+1] x) := by
      change f^[v.val-u.val] (f^[u.val+1] x) = _
      rw [← iterate_add_apply,show v.val-u.val+(u.val+1)=v.val+1 by omega]
      exact ev.symm
    have per := mk_mem_periodicPts (show 0 < v.val-u.val by omega) fixed
    have later := ((bijOn_periodicPts f).mapsTo.iterate (S.card-(u.val+1))) per
    rwa [← iterate_add_apply, show S.card-(u.val+1)+(u.val+1) = S.card by omega] at later
  rcases lt_or_gt_of_ne ne with il | jl
  · exact loop i j il eq
  · exact loop j i jl eq.symm

def onCircle {n : ℕ} (hn : 0 < n) (a : Presentation n) (r : Fin n) : Fin n :=
  wrap hn (a.stop r.val)

theorem commutes {n : ℕ} (hn : 0 < n) (a : Presentation n) :
    Semiconj (wrap hn) a.stop (onCircle hn a) := by
  intro x
  change wrap hn (a.stop x) = wrap hn (a.stop ((wrap hn x).val:ℤ))
  rw [wrap_val]
  conv_lhs => rw [← Int.emod_add_ediv_mul x (n:ℤ), shift, wrap_shift]

theorem iter_shift {n : ℕ} (a : Presentation n) (m : ℕ) (x k : ℤ) :
    a.stop^[m] (x+k*n) = a.stop^[m] x + k*n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply', iterate_succ_apply', ih, shift]

/-- Eventual equality of two lifted endpoints is already visible after one full
pass through the possible endpoint residues. -/
theorem equality_by_card {n : ℕ} (hn : 0 < n) (a : Presentation n) {x y : ℤ}
    {d : ℕ} (eq : a.stop^[d] x = a.stop^[d] y) :
    a.stop^[(values hn a).card] x = a.stop^[(values hn a).card] y := by
  let J := (values hn a).card
  let F := onCircle hn a
  have hp (z : ℤ) : wrap hn (a.stop^[J] z) ∈ periodicPts F := by
    rw [(commutes hn a).iterate_right J]
    exact periodic_after F (values hn a) (fun r => endpoint_mem hn a _) _
  have eventually : a.stop^[d] (a.stop^[J] x) = a.stop^[d] (a.stop^[J] y) := by
    calc
      a.stop^[d] (a.stop^[J] x) = a.stop^[J] (a.stop^[d] x) := by
        rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm d J]
      _ = a.stop^[J] (a.stop^[d] y) := congrArg (a.stop^[J]) eq
      _ = a.stop^[d] (a.stop^[J] y) := by
        rw [← iterate_add_apply, ← iterate_add_apply, Nat.add_comm d J]
  have modlater := congrArg (wrap hn) eventually
  rw [(commutes hn a).iterate_right d, (commutes hn a).iterate_right d] at modlater
  have same := ((bijOn_periodicPts F).iterate d).injOn (hp x) (hp y) modlater
  let X := a.stop^[J] x
  let Y := a.stop^[J] y
  have rem : X % n = Y % n := by
    simpa only [wrap_val] using congrArg (fun t : Fin n => (t.val:ℤ)) same
  have ex := Int.emod_add_ediv_mul X (n:ℤ)
  have ey := Int.emod_add_ediv_mul Y (n:ℤ)
  let k := X / n - Y / n
  have lift : X = Y+k*n := by
    dsimp [k]
    rw [sub_mul]
    omega
  change a.stop^[d] X = a.stop^[d] Y at eventually
  rw [lift,iter_shift] at eventually
  change X = Y
  omega
end NakayamaBound

namespace NakayamaBound
open OMA.S_mo_351323 Function

def Proj (f : ℤ → ℤ) (p : ℤ × ℤ) : Prop := p.1 = p.2 ∨ p.2 = f p.1

def raw (f : ℤ → ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (p.2, f p.1)

theorem preserved (f : ℤ → ℤ) {p : ℤ × ℤ} (h : Proj f p) : Proj f (syzygy f p) := by
  obtain ⟨u,v⟩ := p
  rcases h with eq | eq
  · change u = v at eq
    subst v
    simp [syzygy, Proj]
  · change v = f u at eq
    subst v
    change Proj f (if u = f u then (u, f u) else (f u, f u))
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem later (f : ℤ → ℤ) {p : ℤ × ℤ} (h : Proj f p) (d : ℕ) :
    Proj f ((syzygy f)^[d] p) := by
  induction d with
  | zero => exact h
  | succ d ih => rw [iterate_succ_apply']; exact preserved f ih

theorem global_mono {n : ℕ} (a : Presentation n) {d e : ℕ} (h : d ≤ e)
    (hd : globalDimLE a d) : globalDimLE a e := by
  intro i
  have p := later a.stop (p := (syzygy a.stop)^[d] (i,i+1)) (hd i) (e-d)
  rwa [← iterate_add_apply,Nat.sub_add_cancel h] at p

theorem from_raw (f : ℤ → ℤ) (p : ℤ × ℤ) (d : ℕ) (h : Proj f ((raw f)^[d] p)) :
    Proj f ((syzygy f)^[d] p) := by
  induction d generalizing p with
  | zero => exact h
  | succ d ih =>
    by_cases e : p.1 = p.2
    · exact later f (Or.inl e) _
    · rw [iterate_succ_apply] at h ⊢
      simpa only [syzygy,if_neg e,raw] using ih (raw f p) h

theorem some_raw (f : ℤ → ℤ) (p : ℤ × ℤ) (d : ℕ) (h : Proj f ((syzygy f)^[d] p)) :
    ∃ k, Proj f ((raw f)^[k] p) := by
  induction d generalizing p with
  | zero => exact ⟨0,h⟩
  | succ d ih =>
    by_cases e : p.1 = p.2
    · exact ⟨0,Or.inl e⟩
    · rw [iterate_succ_apply,syzygy,if_neg e] at h
      obtain ⟨k,hk⟩ := ih (raw f p) h
      exact ⟨k+1, by simpa only [iterate_succ_apply] using hk⟩

theorem even_raw (f : ℤ → ℤ) (p : ℤ × ℤ) (t : ℕ) :
    (raw f)^[2*t] p = (f^[t] p.1,f^[t] p.2) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ,show 2*t+2 = (2*t+1)+1 by omega,iterate_succ_apply',iterate_succ_apply',ih]
    simp only [raw,iterate_succ_apply']

theorem collision (f : ℤ → ℤ) (p : ℤ × ℤ) {d : ℕ} (h : Proj f ((syzygy f)^[d] p)) :
    (∃ t, f^[t] p.1 = f^[t] p.2) ∨ (∃ t, f^[t] p.2 = f^[t] (f p.1)) := by
  obtain ⟨k,hk⟩ := some_raw f p d h
  by_cases e : k%2 = 0
  · rw [show k = 2*(k/2) by omega, even_raw] at hk
    rcases hk with h | h
    · exact Or.inl ⟨_,h⟩
    · exact Or.inr ⟨k/2,by simpa only [←iterate_succ_apply,iterate_succ_apply'] using h⟩
  · rw [show k = 2*(k/2)+1 by omega,iterate_succ_apply',even_raw] at hk
    change f^[k/2] p.2 = f (f^[k/2] p.1) ∨ f (f^[k/2] p.1) = f (f^[k/2] p.2) at hk
    rcases hk with h | h
    · exact Or.inr ⟨k/2,by simpa only [←iterate_succ_apply,iterate_succ_apply'] using h⟩
    · exact Or.inl ⟨k/2+1,by simpa only [iterate_succ_apply'] using h⟩
end NakayamaBound

namespace NakayamaBound
open OMA.S_mo_351323 Function

/-- A vertex carrying a simple projective cuts the cyclic presentation into
linear pieces. Every non-projective step visits a new endpoint in this piece. -/
theorem cut_bound {n : ℕ} (hn : 0 < n) (a : Presentation n) {z : ℤ}
    (hz : a.stop z = z+1) : globalDimLE a (values hn a).card := by
  intro i
  let J := (values hn a).card
  let s := i+(z-i)%(n:ℤ)
  have np : 0 < (n:ℤ) := by exact_mod_cast hn
  have span : i ≤ s ∧ s < i+n := by
    have := Int.emod_nonneg (z-i) np.ne'
    have := Int.emod_lt_of_pos (z-i) np
    dsimp [s]; omega
  have sc : a.stop s = s+1 := by
    let q := (z-i)/(n:ℤ)
    have h := Int.emod_add_ediv_mul (z-i) (n:ℤ)
    have eq : s+q*n = z := by dsimp [s,q]; omega
    have per := shift a s q
    rw [eq,hz] at per
    omega
  let P : ℤ × ℤ := (i,i+1)
  let g (k : ℕ) := (raw a.stop)^[k] P
  change Proj a.stop ((syzygy a.stop)^[J] P)
  by_contra h
  have absent (k : ℕ) (hk : k ≤ J) : ¬ Proj a.stop (g k) := by
    intro hr
    have later' := later a.stop (from_raw a.stop P k hr) (J-k)
    rw [← iterate_add_apply,Nat.sub_add_cancel hk] at later'
    exact h later'
  have step (k : ℕ) : g (k+1) = ((g k).2, a.stop (g k).1) := by
    dsimp only [g]
    rw [iterate_succ_apply']
    rfl
  have inv (k : ℕ) (hk : k ≤ J+1) :
      i ≤ (g k).1 ∧ (g k).1 < (g k).2 ∧ (g k).2 ≤ a.stop (g k).1 ∧ (g k).2 ≤ s+1 := by
    induction k with
    | zero =>
      change i ≤ i ∧ i < i+1 ∧ i+1 ≤ a.stop i ∧ i+1 ≤ s+1
      have := a.positive i
      omega
    | succ k ih =>
      obtain ⟨b,l,u,t⟩ := ih (by omega)
      have ne : (g k).2 ≠ a.stop (g k).1 := fun e => absent k (by omega) (Or.inr e)
      have mu := a.mono l.le
      have ms := a.mono (show (g k).1 ≤ s by omega)
      rw [sc] at ms
      rw [step]
      exact ⟨by omega,by omega,mu,ms⟩
  let e (k : Fin (J+1)) : ℤ := (g (k.val+1)).2
  have inc : StrictMono e := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro k
    change (g (k.val+1)).2 < (g ((k.val+1)+1)).2
    rw [step (k.val+1)]
    have b := (inv (k.val+1) (by omega)).2.2.1
    have ne : (g (k.val+1)).2 ≠ a.stop (g (k.val+1)).1 :=
      fun he => absent (k.val+1) (by have := k.isLt; omega) (Or.inr he)
    exact lt_of_le_of_ne b ne
  let hit (k : Fin (J+1)) : values hn a :=
    ⟨wrap hn (e k),by
      change wrap hn (g (k.val+1)).2 ∈ values hn a
      rw [step]; exact endpoint_mem hn a _⟩
  have inj : Injective hit := by
    intro k l eq
    apply inc.injective
    have rem : e k % n = e l % n := by
      have eq' : wrap hn (e k) = wrap hn (e l) := congrArg Subtype.val eq
      simpa only [wrap_val] using congrArg (fun t : Fin n => (t.val:ℤ)) eq'
    have bounds (v : Fin (J+1)) : i < e v ∧ e v ≤ s+1 := by
      obtain ⟨u,l,_,t⟩ := inv (v.val+1) (by have := v.isLt; omega)
      exact ⟨lt_of_le_of_lt u l,t⟩
    have bk := bounds k
    have bl := bounds l
    have dvd : (n:ℤ) ∣ e k - e l := (Int.modEq_iff_dvd.mp (show e l ≡ e k [ZMOD (n:ℤ)] from rem.symm))
    have zero := Int.eq_zero_of_abs_lt_dvd dvd (show |e k-e l| < n by rw [abs_lt]; omega)
    omega
  have count := Fintype.card_le_of_injective hit inj
  simp only [Fintype.card_fin,Fintype.card_coe] at count
  change J+1 ≤ J at count
  omega
end NakayamaBound

namespace NakayamaBound
open OMA.S_mo_351323 Function

/-- If the global dimension is finite, the two endpoint orbits of each simple
must meet. A pass through the finite image suffices to witness that equality. -/
theorem cycle_bound {n : ℕ} (hn : 0 < n) (a : Presentation n) {d : ℕ}
    (hd : globalDimLE a d) : globalDimLE a (2*(values hn a).card) := by
  intro i
  let J := (values hn a).card
  apply from_raw
  rw [even_raw]
  have e := collision a.stop (i,i+1) (d:=d) (hd i)
  rcases e with ⟨t,ht⟩ | ⟨t,ht⟩
  · exact Or.inl (equality_by_card hn a ht)
  · apply Or.inr
    change a.stop^[J] (i+1) = a.stop (a.stop^[J] i)
    have v := equality_by_card hn a ht
    change a.stop^[J] (i+1) = a.stop^[J] (a.stop i) at v
    simpa only [← iterate_succ_apply,iterate_succ_apply'] using v
end NakayamaBound

namespace NakayamaBound
open OMA.S_mo_351323

theorem global_bound : OMA.R_mo_351323_R1.H1 := by
  intro K _ n hn a hfin
  have size : (values hn a).card ≤ (jumps a).card := Finset.card_image_le
  by_cases small : ∃ z : ℤ, a.stop z = z+1
  · obtain ⟨z,hz⟩ := small
    have hdim := dim_lower K a 1 (jump_width a)
    rw [one_mul] at hdim
    exact global_mono a (size.trans hdim) (cut_bound hn a hz)
  · have wide (x : ℤ) : x+2 ≤ a.stop x := by
      have pos := a.positive x
      have ne : a.stop x ≠ x+1 := fun e => small ⟨x,e⟩
      omega
    obtain ⟨d,hd⟩ := hfin
    have hdim := dim_lower K a 2 (double_width a wide)
    exact global_mono a ((Nat.mul_le_mul_left 2 size).trans hdim) (cycle_bound hn a hd)
end NakayamaBound

theorem OMA.solution : OMA.R_mo_351323_R1.H1 := NakayamaBound.global_bound
