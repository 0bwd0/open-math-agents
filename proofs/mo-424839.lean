import OMAStatements.S_mo_424839
import Mathlib

noncomputable section

private structure DiffField where
  carrier : Type
  instField : Field carrier
  σ : carrier ≃+* carrier

local instance (D : DiffField) : Field D.carrier := D.instField

private abbrev StepPoly (F : Type) [Field F] := MvPolynomial {a : F // a ≠ 0} F

private abbrev StepField (F : Type) [Field F] := FractionRing (StepPoly F)

private def stepPolyFwd {F : Type} [Field F] (σ : F ≃+* F) : StepPoly F →+* StepPoly F :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp σ.toRingHom)
    (fun a => MvPolynomial.C a.1 * MvPolynomial.X a)

private def stepPolyBwd {F : Type} [Field F] (σ : F ≃+* F) : StepPoly F →+* StepPoly F :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp σ.symm.toRingHom)
    (fun a => MvPolynomial.C (σ.symm a.1)⁻¹ * MvPolynomial.X a)

private lemma stepPoly_left_inv {F : Type} [Field F] (σ : F ≃+* F) :
    (stepPolyBwd σ).comp (stepPolyFwd σ) = RingHom.id (StepPoly F) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [stepPolyFwd, stepPolyBwd]
  · intro a
    have ha : σ.symm a.1 ≠ 0 := by
      intro h
      apply a.2
      have := congrArg σ h
      simpa using this
    simp only [RingHom.comp_apply, RingHom.id_apply, stepPolyFwd, stepPolyBwd,
      MvPolynomial.eval₂Hom_X', map_mul, MvPolynomial.eval₂Hom_C, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom]
    rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ ha, map_one, one_mul]

private lemma stepPoly_right_inv {F : Type} [Field F] (σ : F ≃+* F) :
    (stepPolyFwd σ).comp (stepPolyBwd σ) = RingHom.id (StepPoly F) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [stepPolyFwd, stepPolyBwd]
  · intro a
    simp only [RingHom.comp_apply, RingHom.id_apply, stepPolyFwd, stepPolyBwd,
      MvPolynomial.eval₂Hom_X', map_mul, MvPolynomial.eval₂Hom_C, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, map_inv₀, RingEquiv.apply_symm_apply]
    rw [← mul_assoc, ← MvPolynomial.C_mul, inv_mul_cancel₀ a.2, map_one, one_mul]

private def stepPolyEquiv {F : Type} [Field F] (σ : F ≃+* F) : StepPoly F ≃+* StepPoly F :=
  RingEquiv.ofRingHom (stepPolyFwd σ) (stepPolyBwd σ)
    (stepPoly_right_inv σ) (stepPoly_left_inv σ)

private def stepEquiv {F : Type} [Field F] (σ : F ≃+* F) : StepField F ≃+* StepField F :=
  IsFractionRing.ringEquivOfRingEquiv (stepPolyEquiv σ)

private def stepEmbed (F : Type) [Field F] : F →+* StepField F :=
  (algebraMap (StepPoly F) (StepField F)).comp MvPolynomial.C

private lemma stepEquiv_stepEmbed {F : Type} [Field F] (σ : F ≃+* F) (r : F) :
    stepEquiv σ (stepEmbed F r) = stepEmbed F (σ r) := by
  simp [stepEquiv, stepEmbed, stepPolyEquiv, stepPolyFwd]

private lemma stepEquiv_exists_mul {F : Type} [Field F] (σ : F ≃+* F) {a : F} (ha : a ≠ 0) :
    ∃ x : StepField F, x ≠ 0 ∧ stepEquiv σ x = stepEmbed F a * x := by
  refine ⟨algebraMap (StepPoly F) (StepField F) (MvPolynomial.X ⟨a, ha⟩), ?_, ?_⟩
  · intro hx
    have hX : (MvPolynomial.X ⟨a, ha⟩ : StepPoly F) = 0 :=
      IsFractionRing.injective (StepPoly F) (StepField F) (by rw [map_zero]; exact hx)
    have h1 : (1 : F) = 0 := by
      have hc := congrArg (MvPolynomial.coeff (Finsupp.single ⟨a, ha⟩ 1)) hX
      simp at hc
    exact one_ne_zero h1
  · rw [stepEquiv, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    change algebraMap (StepPoly F) (StepField F) (stepPolyFwd σ (MvPolynomial.X ⟨a, ha⟩)) = _
    rw [stepPolyFwd, MvPolynomial.eval₂Hom_X', map_mul]
    rfl

private def stepDiffField (D : DiffField) : DiffField where
  carrier := StepField D.carrier
  instField := inferInstance
  σ := stepEquiv D.σ

private def tower : ℕ → DiffField
  | 0 => ⟨ℚ, inferInstance, RingEquiv.refl ℚ⟩
  | n + 1 => stepDiffField (tower n)

private def stepMap (n : ℕ) : (tower n).carrier →+* (tower (n + 1)).carrier :=
  stepEmbed (tower n).carrier

private lemma stepMap_σ (n : ℕ) (x : (tower n).carrier) :
    (tower (n + 1)).σ (stepMap n x) = stepMap n ((tower n).σ x) :=
  stepEquiv_stepEmbed (tower n).σ x

private def towerMap (i : ℕ) : ∀ (j : ℕ), i ≤ j → (tower i).carrier →+* (tower j).carrier
  | 0, h => by
      have hi : i = 0 := Nat.eq_zero_of_le_zero h
      subst hi
      exact RingHom.id _
  | j + 1, h =>
      if h' : i ≤ j then (stepMap j).comp (towerMap i j h')
      else by
        have hi : i = j + 1 := by omega
        subst hi
        exact RingHom.id _

private lemma towerMap_self (i : ℕ) (x : (tower i).carrier) :
    towerMap i i (le_refl i) x = x := by
  cases i with
  | zero => rfl
  | succ j =>
      simp [towerMap]

private lemma towerMap_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : (tower i).carrier) :
    towerMap j k hjk (towerMap i j hij x) = towerMap i k (hij.trans hjk) x := by
  induction k with
  | zero =>
      have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
      have hi : i = 0 := Nat.eq_zero_of_le_zero (hij.trans hjk)
      subst hi; subst hj; rfl
  | succ k ih =>
      by_cases hjk' : j ≤ k
      · have hik' : i ≤ k := hij.trans hjk'
        simp [towerMap, hjk', hik', ih hjk']
      · have hjeq : j = k + 1 := by omega
        subst hjeq
        simp [towerMap]

private lemma towerMap_step (n : ℕ) (x : (tower n).carrier) :
    towerMap n (n + 1) (Nat.le_succ n) x = stepMap n x := by
  simp [towerMap, towerMap_self]

private lemma towerMap_σ {i j : ℕ} (hij : i ≤ j) (x : (tower i).carrier) :
    (tower j).σ (towerMap i j hij x) = towerMap i j hij ((tower i).σ x) := by
  induction j with
  | zero =>
      have hi : i = 0 := Nat.eq_zero_of_le_zero hij
      subst hi; rfl
  | succ j ih =>
      by_cases h' : i ≤ j
      · simp [towerMap, h', stepMap_σ, ih h']
      · have hi : i = j + 1 := by omega
        subst hi
        simp [towerMap]

private lemma towerMap_σ_symm {i j : ℕ} (hij : i ≤ j) (x : (tower i).carrier) :
    (tower j).σ.symm (towerMap i j hij x) = towerMap i j hij ((tower i).σ.symm x) := by
  apply (tower j).σ.injective
  rw [RingEquiv.apply_symm_apply, towerMap_σ, RingEquiv.apply_symm_apply]

private abbrev LimCarrier :=
  Ring.DirectLimit (fun n : ℕ => (tower n).carrier) (fun i j h => (towerMap i j h : _ →+* _))

private local instance : DirectedSystem (fun n : ℕ => (tower n).carrier)
    (fun i j h => (towerMap i j h : (tower i).carrier → (tower j).carrier)) where
  map_self i x := towerMap_self i x
  map_map _ _ _ hij hjk x := towerMap_comp hij hjk x

private local instance : Field LimCarrier :=
  Field.DirectLimit.field (fun n : ℕ => (tower n).carrier) (fun i j h => towerMap i j h)

private abbrev limOf (i : ℕ) : (tower i).carrier →+* LimCarrier :=
  Ring.DirectLimit.of (fun n : ℕ => (tower n).carrier) (fun i j h => towerMap i j h) i

private local instance : CharZero LimCarrier := by
  have : CharZero (tower 0).carrier := inferInstanceAs (CharZero ℚ)
  exact charZero_of_injective_ringHom (limOf 0).injective

private def limFwd : LimCarrier →+* LimCarrier :=
  Ring.DirectLimit.lift (fun n : ℕ => (tower n).carrier) (fun i j h => towerMap i j h)
    LimCarrier
    (fun i => (limOf i).comp (tower i).σ.toRingHom)
    (fun i j hij x => by
      change limOf j ((tower j).σ (towerMap i j hij x)) = limOf i ((tower i).σ x)
      rw [towerMap_σ, Ring.DirectLimit.of_f])

private def limBwd : LimCarrier →+* LimCarrier :=
  Ring.DirectLimit.lift (fun n : ℕ => (tower n).carrier) (fun i j h => towerMap i j h)
    LimCarrier
    (fun i => (limOf i).comp (tower i).σ.symm.toRingHom)
    (fun i j hij x => by
      change limOf j ((tower j).σ.symm (towerMap i j hij x)) = limOf i ((tower i).σ.symm x)
      rw [towerMap_σ_symm, Ring.DirectLimit.of_f])

private def limEquiv : LimCarrier ≃+* LimCarrier :=
  RingEquiv.ofRingHom limFwd limBwd
    (by
      ext i x
      simp [limFwd, limBwd, Ring.DirectLimit.lift_of])
    (by
      ext i x
      simp [limFwd, limBwd, Ring.DirectLimit.lift_of])

private lemma limEquiv_exists_mul {a : LimCarrier} (ha : a ≠ 0) :
    ∃ x : LimCarrier, x ≠ 0 ∧ limEquiv x = a * x := by
  obtain ⟨n, a₀, rfl⟩ := Ring.DirectLimit.exists_of a
  have ha₀ : a₀ ≠ 0 := by
    intro h
    apply ha
    simp [h]
  obtain ⟨x₀, hx₀, hσx₀⟩ := stepEquiv_exists_mul (tower n).σ ha₀
  let x₁ : (tower (n + 1)).carrier := x₀
  have hx₁ : x₁ ≠ 0 := hx₀
  have hσx₁ : (tower (n + 1)).σ x₁ = stepMap n a₀ * x₁ := hσx₀
  refine ⟨limOf (n + 1) x₁, ?_, ?_⟩
  · intro hx
    apply hx₁
    exact (limOf (n + 1)).injective (by rw [map_zero]; exact hx)
  · have hlift : limEquiv (limOf (n + 1) x₁) = limOf (n + 1) ((tower (n + 1)).σ x₁) := by
      change limFwd (limOf (n + 1) x₁) = _
      simp [limFwd, Ring.DirectLimit.lift_of]
    have hof : limOf (n + 1) (stepMap n a₀) = limOf n a₀ := by
      rw [← towerMap_step n a₀]
      exact Ring.DirectLimit.of_f (G := fun n : ℕ => (tower n).carrier)
        (f := fun i j h => (towerMap i j h : _ →+* _)) (Nat.le_succ n) a₀
    rw [hlift, hσx₁, map_mul, hof]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424839.main) := by
  intro h
  obtain ⟨Γ₀, _, v, hv, hinv⟩ := h LimCarrier limEquiv
  obtain ⟨a, hva0, hva1⟩ := hv.exists_val_nontrivial
  have ha : a ≠ 0 := by
    intro h0
    subst h0
    exact hva0 v.map_zero
  obtain ⟨x, hx, hσx⟩ := limEquiv_exists_mul ha
  have : Nontrivial Γ₀ := hv.nontrivial_codomain
  have hvx : v x ≠ 0 := (Valuation.ne_zero_iff v).mpr hx
  have heq : v a * v x = 1 * v x := by
    calc v a * v x = v (a * x) := (v.map_mul a x).symm
      _ = v (limEquiv x) := by rw [hσx]
      _ = v x := hinv x
      _ = 1 * v x := (one_mul _).symm
  exact hva1 (mul_right_cancel₀ hvx heq)

end
