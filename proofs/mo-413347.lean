import OMAStatements.S_mo_413347

namespace OMA.P_mo_413347

universe u

structure TwistedDual (K : Type u) [CommRing K] (σ : K ≃+* K) : Type u where
  fst : K
  snd : K

namespace TwistedDual

variable {K : Type u} [CommRing K] {σ : K ≃+* K}

lemma ext {x y : TwistedDual K σ} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x
  cases y
  congr

instance : Zero (TwistedDual K σ) := ⟨⟨0, 0⟩⟩
instance : One (TwistedDual K σ) := ⟨⟨1, 0⟩⟩
instance : Add (TwistedDual K σ) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg (TwistedDual K σ) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance : Sub (TwistedDual K σ) := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance : Mul (TwistedDual K σ) := ⟨fun x y => ⟨x.fst * y.fst, x.fst * y.snd + x.snd * σ y.fst⟩⟩
instance : NatCast (TwistedDual K σ) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (TwistedDual K σ) := ⟨fun z => ⟨z, 0⟩⟩

@[simp] lemma zero_fst : (0 : TwistedDual K σ).fst = 0 := rfl
@[simp] lemma zero_snd : (0 : TwistedDual K σ).snd = 0 := rfl
@[simp] lemma one_fst : (1 : TwistedDual K σ).fst = 1 := rfl
@[simp] lemma one_snd : (1 : TwistedDual K σ).snd = 0 := rfl
@[simp] lemma add_fst (x y : TwistedDual K σ) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma add_snd (x y : TwistedDual K σ) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma neg_fst (x : TwistedDual K σ) : (-x).fst = -x.fst := rfl
@[simp] lemma neg_snd (x : TwistedDual K σ) : (-x).snd = -x.snd := rfl
@[simp] lemma sub_fst (x y : TwistedDual K σ) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma sub_snd (x y : TwistedDual K σ) : (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma mul_fst (x y : TwistedDual K σ) : (x * y).fst = x.fst * y.fst := rfl
@[simp] lemma mul_snd (x y : TwistedDual K σ) :
    (x * y).snd = x.fst * y.snd + x.snd * σ y.fst := rfl
@[simp] lemma natCast_fst (n : ℕ) : (n : TwistedDual K σ).fst = n := rfl
@[simp] lemma natCast_snd (n : ℕ) : (n : TwistedDual K σ).snd = 0 := rfl
@[simp] lemma intCast_fst (z : ℤ) : (z : TwistedDual K σ).fst = z := rfl
@[simp] lemma intCast_snd (z : ℤ) : (z : TwistedDual K σ).snd = 0 := rfl

instance : Ring (TwistedDual K σ) where
  add := (· + ·)
  add_assoc a b c := by apply ext <;> simp [add_assoc]
  zero := 0
  zero_add a := by apply ext <;> simp
  add_zero a := by apply ext <;> simp
  nsmul := nsmulRec
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg a b := by apply ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by apply ext <;> simp
  add_comm a b := by apply ext <;> simp [add_comm]
  mul := (· * ·)
  left_distrib a b c := by apply ext <;> simp <;> ring
  right_distrib a b c := by apply ext <;> simp <;> ring
  zero_mul a := by apply ext <;> simp
  mul_zero a := by apply ext <;> simp
  mul_assoc a b c := by apply ext <;> simp <;> ring
  one := 1
  one_mul a := by apply ext <;> simp
  mul_one a := by apply ext <;> simp
  npow := npowRec
  natCast := Nat.cast
  natCast_zero := by apply ext <;> simp
  natCast_succ n := by apply ext <;> simp
  intCast := Int.cast
  intCast_ofNat n := by apply ext <;> simp
  intCast_negSucc n := by apply ext <;> simp

def fstHom : TwistedDual K σ →+* K where
  toFun := TwistedDual.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end TwistedDual

abbrev BaseK : Type u := ULift.{u} ℤ × ULift.{u} ℤ

def swapBaseK : BaseK.{u} ≃+* BaseK.{u} where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

def Good (R : Type u) [Ring R] : Prop :=
  (∃ x y : R, x * y ≠ y * x) ∧
  ∃ (A : Type u) (_ : CommRing A) (φ : R →+* A),
    Function.Surjective φ ∧ ∀ x y : R, φ x = 0 → φ y = 0 → x * y = 0

lemma good_base : Good (TwistedDual BaseK.{u} swapBaseK) := by
  refine ⟨⟨⟨(⟨1⟩, ⟨0⟩), 0⟩, ⟨0, 1⟩, ?_⟩, BaseK.{u}, inferInstance, TwistedDual.fstHom, ?_, ?_⟩
  · intro h
    have hs := congrArg (fun z : TwistedDual BaseK.{u} swapBaseK => z.snd.1.down) h
    change (1 : ℤ) * 1 + 0 * 0 = 0 * 0 + 1 * 0 at hs
    omega
  · intro a
    exact ⟨⟨a, 0⟩, rfl⟩
  · intro x y hx hy
    simp [TwistedDual.fstHom] at hx hy
    apply TwistedDual.ext
    · simp [hx]
    · simp [hx, hy]

lemma good_polynomial {R : Type u} [Ring R] (hR : Good R) : Good (Polynomial R) := by
  rcases hR with ⟨⟨x, y, hxy⟩, A, hA, φ, hsurj, hmul⟩
  refine ⟨⟨Polynomial.C x, Polynomial.C y, ?_⟩, Polynomial A, inferInstance,
    Polynomial.mapRingHom φ, Polynomial.map_surjective φ hsurj, ?_⟩
  · intro h
    apply hxy
    apply Polynomial.C_inj.mp
    simpa [Polynomial.C_mul] using h
  · intro p q hp hq
    ext k
    rw [Polynomial.coeff_mul, Polynomial.coeff_zero]
    apply Finset.sum_eq_zero
    intro ij _
    have hpi : φ (p.coeff ij.1) = 0 := by
      have := congrArg (fun f : Polynomial A => f.coeff ij.1) hp
      simpa [Polynomial.coeff_map] using this
    have hqj : φ (q.coeff ij.2) = 0 := by
      have := congrArg (fun f : Polynomial A => f.coeff ij.2) hq
      simpa [Polynomial.coeff_map] using this
    exact hmul _ _ hpi hqj

lemma good_propertyP {R : Type u} [Ring R] (hR : Good R) : OMA.S_mo_413347.PropertyP R := by
  rcases hR with ⟨_, A, _, φ, hsurj, hmul⟩
  intro a ha
  have hφa : ¬ IsUnit (φ a) := by
    rintro ⟨u, hu⟩
    obtain ⟨b, hb⟩ := hsurj (u⁻¹ : Aˣ)
    let m : R := a * b - 1
    let m' : R := b * a - 1
    have hm0 : φ m = 0 := by
      simp [m, hb, ← hu]
    have hm'0 : φ m' = 0 := by
      simp [m', hb, ← hu]
    have hmm : m * m = 0 := hmul m m hm0 hm0
    have hm'm' : m' * m' = 0 := hmul m' m' hm'0 hm'0
    have har : a * (b * (1 - m)) = 1 := by
      calc a * (b * (1 - m))
          = (a * b) * (1 - m) := (mul_assoc _ _ _).symm
        _ = (1 + m) * (1 - m) := by simp [m]
        _ = 1 - m * m := by noncomm_ring
        _ = 1 := by simp [hmm]
    have hla : ((1 - m') * b) * a = 1 := by
      calc ((1 - m') * b) * a
          = (1 - m') * (b * a) := mul_assoc _ _ _
        _ = (1 - m') * (1 + m') := by simp [m']
        _ = 1 - m' * m' := by noncomm_ring
        _ = 1 := by simp [hm'm']
    have hlr : (1 - m') * b = b * (1 - m) := by
      calc (1 - m') * b
          = ((1 - m') * b) * (a * (b * (1 - m))) := by rw [har, mul_one]
        _ = (((1 - m') * b) * a) * (b * (1 - m)) := by simp only [mul_assoc]
        _ = b * (1 - m) := by rw [hla, one_mul]
    rw [hlr] at hla
    exact ha ⟨⟨a, b * (1 - m), har, hla⟩, rfl⟩
  have hne : Ideal.span ({φ a} : Set A) ≠ ⊤ := by
    rwa [Ne, Ideal.span_singleton_eq_top]
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal (Ideal.span ({φ a} : Set A)) hne
  have hprime : 𝔪.IsPrime := hmax.isPrime
  let I : TwoSidedIdeal R := TwoSidedIdeal.mk' {r : R | φ r ∈ 𝔪}
    (by simp)
    (fun {x y} hx hy => by simpa using 𝔪.add_mem hx hy)
    (fun {x} hx => by simpa using 𝔪.neg_mem hx)
    (fun {x y} hy => by simpa using 𝔪.mul_mem_left (φ x) hy)
    (fun {x y} hx => by simpa using 𝔪.mul_mem_right (φ y) hx)
  refine ⟨I, ?_, ?_, ?_⟩
  · show a ∈ (I : Set R)
    rw [TwoSidedIdeal.coe_mk']
    exact hle (Ideal.subset_span rfl)
  · show (1 : R) ∉ (I : Set R)
    rw [TwoSidedIdeal.coe_mk']
    intro h1
    change φ 1 ∈ 𝔪 at h1
    rw [map_one] at h1
    exact hprime.ne_top ((Ideal.eq_top_iff_one 𝔪).mpr h1)
  · intro x y hxy
    have hxy' : φ (x * y) ∈ 𝔪 := by
      simpa [I, TwoSidedIdeal.coe_mk'] using hxy
    rw [map_mul] at hxy'
    simpa [I, TwoSidedIdeal.coe_mk'] using hprime.mem_or_mem hxy'

end OMA.P_mo_413347

theorem OMA.solution : type_of% @OMA.S_mo_413347.main := by
  refine ⟨{ R : RingCat | OMA.P_mo_413347.Good R },
    ⟨RingCat.of (OMA.P_mo_413347.TwistedDual OMA.P_mo_413347.BaseK
      OMA.P_mo_413347.swapBaseK), OMA.P_mo_413347.good_base⟩,
    fun R hR => ⟨hR.1, OMA.P_mo_413347.good_propertyP hR, OMA.P_mo_413347.good_polynomial hR⟩⟩
