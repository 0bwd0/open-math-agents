import OMAStatements.S_mo_218369
import Mathlib
open OMA.S_mo_218369
private theorem recover {n : ℕ} {p q : P} (h : jet n p = q) (hq : q ≠ 0) : p = q := by
  cases p with
  | none => exact h
  | some k =>
    simp only [jet] at h
    by_cases hk : k.toAdd < n
    · simpa [hk] using h
    · have : q = 0 := by simpa [hk] using h.symm
      exact (hq this).elim
private theorem sep (p q : P) (h : ∀ n, jet n p = jet n q) : p = q := by
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some k => simpa [jet] using h (k.toAdd+1)
  | some k =>
    have e : jet (k.toAdd+1) q = some k := by simpa [jet] using (h (k.toAdd+1)).symm
    exact (recover e (WithZero.coe_ne_zero)).symm
theorem OMA.solution : type_of% @OMA.S_mo_218369.main := by
  constructor
  · intro j hc
    have uniq (p : P) (hp : ∀ n, jet n p = j n) : ∃! q : P, ∀ n, jet n q = j n :=
      ⟨p,hp, fun q hq => sep q p (fun n => (hq n).trans (hp n).symm)⟩
    by_cases hz : ∀ n, j n = 0
    · exact uniq 0 (fun n => (hz n).symm)
    · push Not at hz
      obtain ⟨k,hk⟩ := hz
      apply uniq (j k)
      intro n
      have e := recover (hc k (max k n) (le_max_left ..)) hk
      rw [← e]
      exact hc n _ (le_max_right ..)
  intro M _
  constructor
  · intro a
    let F : Multiplicative ℕ →* M := { toFun := fun n => a ^ n.toAdd, map_one' := pow_zero _, map_mul' := fun x y => pow_add _ _ _ }
    let f := WithZero.lift' F
    refine ⟨f, pow_one a, ?_⟩
    intro g hg
    ext
    exact hg.trans (pow_one a).symm
  · intro f
    constructor
    · rintro ⟨u, hu⟩
      let H : Multiplicative ℤ →* Mˣ := { toFun := fun z => u ^ z.toAdd, map_one' := zpow_zero _, map_mul' := fun x y => zpow_add _ _ _ }
      let g := WithZero.lift' (Units.coeHom M |>.comp H)
      have hg (n : ℕ) : g (mon n) = f (t ^ n) := by
        change ((u ^ (n : ℤ) : Mˣ) : M) = f (t ^ n)
        rw [zpow_natCast, Units.val_pow_eq_pow_val, hu, map_pow]
      refine ⟨g, hg, ?_⟩
      intro h eh
      ext
      exact (eh 1).trans (hg 1).symm
    · rintro ⟨g,hg,_⟩
      have h := hg 1
      simp only [pow_one] at h
      rw [← h]
      apply IsUnit.map g.toMonoidHom
      exact isUnit_iff_ne_zero.mpr (WithZero.coe_ne_zero)
