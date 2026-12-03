import OMAStatements.S_mo_342233

namespace OMA.Mo342233

inductive F4 : Type
  | z0 | z1 | za | zb
  deriving DecidableEq

namespace F4

def toFin4 : F4 → Fin 4
  | z0 => 0
  | z1 => 1
  | za => 2
  | zb => 3

def ofFin4 : Fin 4 → F4
  | 0 => z0
  | 1 => z1
  | 2 => za
  | 3 => zb

def equivFin4 : F4 ≃ Fin 4 where
  toFun := toFin4
  invFun := ofFin4
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance : Fintype F4 := Fintype.ofEquiv (Fin 4) equivFin4.symm

def add : F4 → F4 → F4
  | z0, x => x
  | x, z0 => x
  | z1, z1 => z0
  | z1, za => zb
  | z1, zb => za
  | za, z1 => zb
  | za, za => z0
  | za, zb => z1
  | zb, z1 => za
  | zb, za => z1
  | zb, zb => z0

def mul : F4 → F4 → F4
  | z0, _ => z0
  | _, z0 => z0
  | z1, x => x
  | x, z1 => x
  | za, za => zb
  | za, zb => z1
  | zb, za => z1
  | zb, zb => za

def inv : F4 → F4
  | z0 => z0
  | z1 => z1
  | za => zb
  | zb => za

instance : Zero F4 := ⟨z0⟩
instance : One F4 := ⟨z1⟩
instance : Add F4 := ⟨add⟩
instance : Neg F4 := ⟨id⟩
instance : Sub F4 := ⟨add⟩
instance : Mul F4 := ⟨mul⟩
instance : Inv F4 := ⟨inv⟩
instance : Nontrivial F4 := ⟨⟨z0, z1, by decide⟩⟩

instance : CommRing F4 where
  add := add
  add_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero := z0
  zero_add := fun a => by cases a <;> rfl
  add_zero := fun a => by cases a <;> rfl
  nsmul := nsmulRec
  neg := id
  zsmul := zsmulRec
  sub := add
  sub_eq_add_neg := fun a b => by cases a <;> cases b <;> rfl
  neg_add_cancel := fun a => by cases a <;> rfl
  add_comm := fun a b => by cases a <;> cases b <;> rfl
  mul := mul
  left_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  right_distrib := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  zero_mul := fun a => by cases a <;> rfl
  mul_zero := fun a => by cases a <;> rfl
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one := z1
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  mul_comm := fun a b => by cases a <;> cases b <;> rfl
  natCast n := if n % 2 = 0 then z0 else z1
  natCast_zero := by decide
  natCast_succ n := by
    change (if (n + 1) % 2 = 0 then z0 else z1) =
      add (if n % 2 = 0 then z0 else z1) z1
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h, add]
  intCast n := if n % 2 = 0 then z0 else z1
  intCast_ofNat n := by
    change (if ((n : ℤ) % 2 = 0) then z0 else z1) = if n % 2 = 0 then z0 else z1
    norm_cast
  intCast_negSucc n := by
    change (if (-(n + 1 : ℤ)) % 2 = 0 then z0 else z1) =
      id (if ((n + 1 : ℕ) % 2 = 0) then z0 else z1)
    have hdiv : (2 : ℤ) ∣ -1 + -(n : ℤ) ↔ (n + 1) % 2 = 0 := by omega
    simp [hdiv]

instance : Field F4 where
  exists_pair_ne := ⟨z0, z1, by decide⟩
  inv := inv
  mul_inv_cancel := fun a ha => by cases a <;> first | exact absurd rfl ha | rfl
  inv_zero := rfl
  nnqsmul := _
  qsmul := _

def toF4Hom : ZMod 2 →+* F4 where
  toFun x := if x = 0 then z0 else z1
  map_one' := rfl
  map_mul' x y := by fin_cases x <;> fin_cases y <;> rfl
  map_zero' := rfl
  map_add' x y := by fin_cases x <;> fin_cases y <;> rfl

instance : Algebra (ZMod 2) F4 := toF4Hom.toAlgebra

def eFun : F4 → (Fin 4 → ZMod 2)
  | z0 => ![0, 0, 0, 0]
  | z1 => ![1, 1, 1, 1]
  | za => ![1, 1, 0, 0]
  | zb => ![0, 0, 1, 1]

def e : F4 →ₗ[ZMod 2] (Fin 4 → ZMod 2) where
  toFun := eFun
  map_add' x y := by cases x <;> cases y <;> decide
  map_smul' m x := by
    change eFun (toF4Hom m * x) = m • eFun x
    fin_cases m <;> cases x <;> decide

def w : F4 → ℤ
  | z0 => 0
  | z1 => 4
  | za => 2
  | zb => 2

end F4

end OMA.Mo342233

theorem OMA.solution : type_of% @OMA.S_mo_342233.main := by
  intro h
  have hcard : Fintype.card OMA.Mo342233.F4 = 4 := by
    rw [Fintype.card_congr OMA.Mo342233.F4.equivFin4, Fintype.card_fin]
  have hrank : Module.finrank (ZMod 2) OMA.Mo342233.F4 = 2 := by
    have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := OMA.Mo342233.F4)
    rw [hcard, ZMod.card] at hpow
    have h2 : (2 : ℕ) ^ 2 = 2 ^ Module.finrank (ZMod 2) OMA.Mo342233.F4 := by simpa using hpow
    exact (Nat.pow_right_injective (by norm_num) h2).symm
  have he : ∃ (m : ℕ) (e : OMA.Mo342233.F4 →ₗ[ZMod 2] (Fin m → ZMod 2)),
      Function.Injective e ∧
      (∀ x : OMA.Mo342233.F4, OMA.Mo342233.F4.w x =
        ((Finset.univ.filter (fun i : Fin m => e x i ≠ 0)).card : ℤ)) ∧
      (∀ x y : OMA.Mo342233.F4, (∑ i : Fin m, e x i * e y i) = 0) :=
    ⟨4, OMA.Mo342233.F4.e,
      fun x y hxy => by cases x <;> cases y <;> first | rfl | exact absurd hxy (by decide),
      fun x => by cases x <;> decide,
      fun x y => by cases x <;> cases y <;> decide⟩
  have hauto : ∀ (σ : OMA.Mo342233.F4 ≃+* OMA.Mo342233.F4) (x : OMA.Mo342233.F4),
      OMA.Mo342233.F4.w (σ x) = OMA.Mo342233.F4.w x := by
    intro σ x
    cases x with
    | z0 => change OMA.Mo342233.F4.w (σ 0) = _; rw [map_zero]; rfl
    | z1 => change OMA.Mo342233.F4.w (σ 1) = _; rw [map_one]; rfl
    | za =>
      have h0 : σ .za ≠ .z0 := fun h0 =>
        absurd (σ.injective (h0.trans (map_zero σ).symm)) (by decide)
      have h1 : σ .za ≠ .z1 := fun h1 =>
        absurd (σ.injective (h1.trans (map_one σ).symm)) (by decide)
      cases hσ : σ .za
      · exact absurd hσ h0
      · exact absurd hσ h1
      · rfl
      · rfl
    | zb =>
      have h0 : σ .zb ≠ .z0 := fun h0 =>
        absurd (σ.injective (h0.trans (map_zero σ).symm)) (by decide)
      have h1 : σ .zb ≠ .z1 := fun h1 =>
        absurd (σ.injective (h1.trans (map_one σ).symm)) (by decide)
      cases hσ : σ .zb
      · exact absurd hσ h0
      · exact absurd hσ h1
      · rfl
      · rfl
  obtain ⟨b, ⟨a, hrange⟩, hmul⟩ := h 2 (by decide) OMA.Mo342233.F4 hrank OMA.Mo342233.F4.w he hauto
  have hb0 : b 0 ∈ Set.range (fun σ : OMA.Mo342233.F4 ≃+* OMA.Mo342233.F4 => σ a) := by
    rw [← hrange]
    exact ⟨0, rfl⟩
  have hb1 : b 1 ∈ Set.range (fun σ : OMA.Mo342233.F4 ≃+* OMA.Mo342233.F4 => σ a) := by
    rw [← hrange]
    exact ⟨1, rfl⟩
  rcases hb0 with ⟨σ0, hσ0⟩
  rcases hb1 with ⟨σ1, hσ1⟩
  have ha_ne : a ≠ 0 ∧ a ≠ 1 := by
    constructor
    · intro ha0
      have : b 0 = b 1 := by
        rw [← hσ0, ← hσ1, show a = (0 : OMA.Mo342233.F4) from ha0]
        change σ0 0 = σ1 0
        rw [map_zero, map_zero]
      exact b.injective.ne (by decide) this
    · intro ha1
      have : b 0 = b 1 := by
        rw [← hσ0, ← hσ1, show a = (1 : OMA.Mo342233.F4) from ha1]
        change σ0 1 = σ1 1
        rw [map_one, map_one]
      exact b.injective.ne (by decide) this
  have hwa : OMA.Mo342233.F4.w a = 2 := by
    cases a with
    | z0 => exact absurd rfl ha_ne.1
    | z1 => exact absurd rfl ha_ne.2
    | za => rfl
    | zb => rfl
  have hwb0 : OMA.Mo342233.F4.w (b 0) = 2 := by
    rw [← hσ0, hauto σ0 a, hwa]
  have hwb0' : OMA.Mo342233.F4.w (b 0) = 4 := by
    have h01 := hmul 0 1
    rw [mul_one] at h01
    exact h01
  omega
