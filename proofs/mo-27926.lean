import OMAStatements.S_mo_27926
namespace OMA.StoneFields
open Polynomial
noncomputable section

abbrev P := MvPolynomial (Fin 2) (ZMod 2)
abbrev F := FractionRing P
abbrev Dual := TrivSqZeroExt F F
def t (i : Fin 2) : F := algebraMap P F (MvPolynomial.X i)
def incl : F →+* Dual := TrivSqZeroExt.inlHom F F
def proj : Dual →+* F := (TrivSqZeroExt.fstHom F F F).toRingHom

def base : ZMod 2 →+* Dual := incl.comp ((algebraMap P F).comp MvPolynomial.C)
def jet (i : Fin 2) : Dual := ⟨t i,if i = 1 then 1 else 0⟩
def perturb : P →+* Dual := MvPolynomial.eval₂Hom base jet

theorem perturb_C (r : ZMod 2) : perturb (MvPolynomial.C r) = base r :=
  MvPolynomial.eval₂Hom_C base jet r

theorem perturb_X (i : Fin 2) : perturb (MvPolynomial.X i) = jet i :=
  MvPolynomial.eval₂Hom_X' base jet i

theorem proj_perturb : proj.comp perturb = algebraMap P F := by
  apply MvPolynomial.ringHom_ext
  · intro r; change proj (perturb (MvPolynomial.C r)) = _; rw [perturb_C]; rfl
  · intro i; change proj (perturb (MvPolynomial.X i)) = _; rw [perturb_X]; rfl

theorem unit_perturb (q : nonZeroDivisors P) : IsUnit (perturb q) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  change IsUnit (proj (perturb q))
  rw [show proj (perturb q) = algebraMap P F q from RingHom.congr_fun proj_perturb q]
  exact IsLocalization.map_units F q

def shift : F →+* Dual := IsLocalization.lift unit_perturb

theorem shift_t (i : Fin 2) : shift (t i) = ⟨t i, if i = 1 then 1 else 0⟩ := by
  unfold t shift
  rw [IsLocalization.lift_eq]
  exact perturb_X i

theorem proj_shift : proj.comp shift = RingHom.id F := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors P)
  apply RingHom.ext
  intro p
  change proj (shift (algebraMap P F p)) = algebraMap P F p
  rw [shift, IsLocalization.lift_eq]
  exact RingHom.congr_fun proj_perturb p

theorem two_zero : (2 : F) = 0 := by
  simpa only [map_ofNat,map_zero] using congrArg ((algebraMap P F).comp (MvPolynomial.C (σ := Fin 2)))
    (show (2 : ZMod 2) = 0 by decide)

def B : Subfield F := shift.eqLocusField incl

theorem square_mem (u : F) : u^2 ∈ B := by
  change shift (u^2) = incl (u^2)
  rw [map_pow]
  apply TrivSqZeroExt.ext
  · change (shift u ^ 2).fst = u^2
    rw [TrivSqZeroExt.fst_pow]
    exact congrArg (·^2) (RingHom.congr_fun proj_shift u)
  · change (shift u ^ 2).snd = 0
    simp [nsmul_eq_mul, two_zero]

theorem x_mem : t 0 ∈ B := by
  change shift (t 0) = incl (t 0)
  rw [shift_t]; rfl

theorem y_not_mem : t 1 ∉ B := by
  intro h
  change shift (t 1) = incl (t 1) at h
  rw [shift_t] at h
  have := congrArg TrivSqZeroExt.snd h
  simpa [incl] using this

def permP : P ≃+* P := (MvPolynomial.renameEquiv (ZMod 2) (Equiv.swap (0 : Fin 2) 1)).toRingEquiv
def swap : F ≃+* F := IsFractionRing.ringEquivOfRingEquiv permP

theorem swap_t (i : Fin 2) : swap (t i) = t (Equiv.swap 0 1 i) := by
  unfold swap t
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  simp [permP, MvPolynomial.renameEquiv]

theorem swap_twice (u : F) : swap (swap u) = u := by
  suffices swap.toRingHom.comp swap.toRingHom = RingHom.id F from RingHom.congr_fun this u
  apply IsLocalization.ringHom_ext (nonZeroDivisors P)
  apply MvPolynomial.ringHom_ext
  · intro r; simp [swap,permP,IsFractionRing.ringEquivOfRingEquiv_algebraMap,MvPolynomial.renameEquiv]
  · intro i; change swap (swap (t i)) = t i; simp [swap_t]

def K : Subfield F := B ⊓ swap.toRingHom.eqLocusField (RingHom.id F)

local instance : Algebra K B := (Subfield.inclusion (show K ≤ B from inf_le_left)).toAlgebra
local instance : IsScalarTower K B F := by apply IsScalarTower.of_algebraMap_eq'; rfl

local instance : Algebra.IsAlgebraic K F := by
  constructor
  intro u
  let s : K := ⟨(u + swap u)^2, square_mem _, by change swap ((u + swap u)^2) = _; simp [swap_twice,add_comm]⟩
  let p : K := ⟨(u * swap u)^2, square_mem _, by change swap ((u * swap u)^2) = _; simp [swap_twice,mul_comm]⟩
  let q : K[X] := X^4 - C s * X^2 + C p
  refine ⟨q,?_,?_⟩
  · intro he
    have h4 := congrArg (fun f : K[X] => f.coeff 4) he
    norm_num [q,coeff_X_pow,coeff_C_mul,coeff_C] at h4
  · simp [q]
    change u^4 - (u+swap u)^2*u^2+(u*swap u)^2 = 0
    ring_nf
    norm_num <;> exact Or.inr two_zero

abbrev M := AlgebraicClosure F


local instance : Algebra.IsAlgebraic K M := Algebra.IsAlgebraic.trans K F M

def aut : F ≃ₐ[K] F := { swap with commutes' := fun x => x.property.2 }

def E : IntermediateField K M := (separableClosure B M).restrictScalars K

theorem sep_le : separableClosure K M ≤ E := fun x hx => IsSeparable.tower_top B hx

theorem in_E : algebraMap F M (t 0) ∈ E :=
  (separableClosure B M).algebraMap_mem ⟨t 0,x_mem⟩

theorem out_E : algebraMap F M (t 1) ∉ E := by
  intro h
  have hs : IsSeparable B (t 1) := IsSeparable.tower_bot (E := M) h
  have he := IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable B F hs 2
  have ht : t 1 ∈ IntermediateField.adjoin B ({t 1 ^ 2} : Set F) :=
    he ▸ IntermediateField.mem_adjoin_simple_self B (t 1)
  have hle : IntermediateField.adjoin B ({t 1 ^ 2} : Set F) ≤ ⊥ := by
    apply IntermediateField.adjoin_le_iff.mpr
    rw [Set.singleton_subset_iff]
    exact IntermediateField.mem_bot.mpr ⟨⟨_,square_mem _⟩,rfl⟩
  obtain ⟨v,hv⟩ := IntermediateField.mem_bot.mp (hle ht)
  apply y_not_mem
  rw [← hv]
  exact v.property

theorem obstruction : ¬ (type_of% @OMA.S_mo_27926.main) := by
  intro h
  letI : TopologicalSpace M := ⊥
  letI : DiscreteTopology M := ⟨rfl⟩
  let S : Unit → Set (ℕ → Bool) := fun _ => {x | x 0 = false}
  have hS (i : Unit) : IsClosed (S i) := isClosed_eq (continuous_apply 0) continuous_const
  let f : C(ℕ → Bool,M) := ContinuousMap.const _ (algebraMap F M (t 0))
  have hmap (i : Unit) : Set.MapsTo f (S i) E := fun _ _ => in_E
  have hg := (h K M (ℕ → Bool) Unit S hS (fun _ => E) (fun _ => sep_le) f hmap (aut.liftNormal M)).2 ()
    (show (fun _ : ℕ => false) ∈ S () from rfl)
  change aut.liftNormal M (algebraMap F M (t 0)) ∈ E at hg
  rw [AlgEquiv.liftNormal_commutes] at hg
  change algebraMap F M (swap (t 0)) ∈ E at hg
  rw [swap_t,Equiv.swap_apply_left] at hg
  exact out_E hg

end
end OMA.StoneFields

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_27926.main) := by
  exact OMA.StoneFields.obstruction
