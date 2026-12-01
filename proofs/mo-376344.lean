import OMAStatements.S_mo_376344

open OMA.S_mo_376344 Finsupp

namespace OMA.P_mo_376344

/-- The quotient `UT₄(ℤ) / Z(UT₄(ℤ))` represented explicitly on `ℤ⁵`. -/
private structure G0 where
  x : ℤ
  y : ℤ
  z : ℤ
  u : ℤ
  v : ℤ

private lemma G0.ext {p q : G0} (hx : p.x = q.x) (hy : p.y = q.y) (hz : p.z = q.z)
    (hu : p.u = q.u) (hv : p.v = q.v) : p = q := by
  cases p; cases q; congr

private def G0.mul (p q : G0) : G0 :=
  ⟨p.x + q.x, p.y + q.y, p.z + q.z, p.u + q.u + p.x * q.y, p.v + q.v + p.y * q.z⟩

private def G0.one : G0 := ⟨0, 0, 0, 0, 0⟩

private def G0.inv (p : G0) : G0 :=
  ⟨-p.x, -p.y, -p.z, -p.u + p.x * p.y, -p.v + p.y * p.z⟩

private instance : Group G0 where
  one := G0.one
  mul := G0.mul
  inv := G0.inv
  mul_assoc p q r := by
    show G0.mul (G0.mul p q) r = G0.mul p (G0.mul q r)
    apply G0.ext <;> dsimp [G0.mul] <;> ring
  one_mul p := by
    show G0.mul G0.one p = p
    apply G0.ext <;> dsimp [G0.mul, G0.one] <;> ring
  mul_one p := by
    show G0.mul p G0.one = p
    apply G0.ext <;> dsimp [G0.mul, G0.one] <;> ring
  inv_mul_cancel p := by
    show G0.mul (G0.inv p) p = G0.one
    apply G0.ext <;> dsimp [G0.mul, G0.inv, G0.one] <;> ring

private def cocycle (p q : G0) : ℤ := p.x * q.v + p.u * q.z

private lemma cocycle_closed (p q r : G0) :
    cocycle q r - cocycle (p * q) r + cocycle p (q * r) - cocycle p q = 0 := by
  change (q.x * r.v + q.u * r.z) -
      ((p.x + q.x) * r.v + (p.u + q.u + p.x * q.y) * r.z) +
      (p.x * (q.v + r.v + q.y * r.z) + p.u * (q.z + r.z)) -
      (p.x * q.v + p.u * q.z) = 0
  ring

end OMA.P_mo_376344

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376344.main) := by
  intro hmain
  let G := ULift OMA.P_mo_376344.G0
  let K : Subgroup G :=
    { carrier := {p : G | p.down.x = 0 ∧ p.down.y = 0 ∧ p.down.z = 0 ∧ p.down.v = 0}
      one_mem' := ⟨rfl, rfl, rfl, rfl⟩
      mul_mem' := by
        rintro ⟨p⟩ ⟨q⟩ ⟨hpx, hpy, hpz, hpv⟩ ⟨hqx, hqy, hqz, hqv⟩
        dsimp at hpx hpy hpz hpv hqx hqy hqz hqv
        refine ⟨?_, ?_, ?_, ?_⟩
        · change p.x + q.x = 0; omega
        · change p.y + q.y = 0; omega
        · change p.z + q.z = 0; omega
        · change p.v + q.v + p.y * q.z = 0; simp [hpv, hqv, hpy]
      inv_mem' := by
        rintro ⟨p⟩ ⟨hpx, hpy, hpz, hpv⟩
        dsimp at hpx hpy hpz hpv
        refine ⟨?_, ?_, ?_, ?_⟩
        · change -p.x = 0; omega
        · change -p.y = 0; omega
        · change -p.z = 0; omega
        · change -p.v + p.y * p.z = 0; simp [hpv, hpy] }
  let g : G := ULift.up ⟨0, 0, 1, 0, 0⟩
  have hcomm : ∀ t ∈ K, g * t = t * g := by
    rintro ⟨t⟩ ⟨htx, hty, htz, htv⟩
    apply ULift.ext
    apply OMA.P_mo_376344.G0.ext
    · change 0 + t.x = t.x + 0; omega
    · change 0 + t.y = t.y + 0; omega
    · change 1 + t.z = t.z + 1; omega
    · change 0 + t.u + 0 * t.y = t.u + 0 + t.x * 0; ring
    · change 0 + t.v + 0 * t.z = t.v + 0 + t.y * 1
      rw [hty]; ring
  have htriv := (hmain G K g hcomm).2
  let a : G := ULift.up ⟨1, 0, 0, 0, 0⟩
  let b : G := ULift.up ⟨0, 1, 0, 0, 0⟩
  let k : G := ULift.up ⟨0, 0, 0, 1, 0⟩
  have hab_eq : a * b = b * a * k := by
    apply ULift.ext
    apply OMA.P_mo_376344.G0.ext <;> rfl
  let c : Chains G 2 :=
    Finsupp.single ![a, b] 1 - Finsupp.single ![b, a] 1 - Finsupp.single ![b * a, k] 1
  have hbd1 : ∀ u v : G,
      barBoundary G 1 (Finsupp.single ![u, v] 1) =
        Finsupp.single ![v] 1 - Finsupp.single ![u * v] 1 + Finsupp.single ![u] 1 := by
    intro u v
    rw [barBoundary, Finsupp.lsum_single, LinearMap.add_apply, LinearMap.sum_apply,
      Fin.sum_univ_two]
    simp only [LinearMap.smul_apply, Finsupp.lsingle_apply, Fin.val_zero, Fin.val_one]
    have hsucc : (fun i : Fin 1 => (![u, v] : Fin 2 → G) i.succ) = ![v] := by
      ext i; fin_cases i; rfl
    have hc0 : Fin.contractNth (0 : Fin 2) (· * ·) ![u, v] = ![u * v] := by
      ext i; fin_cases i
      simp [Fin.contractNth_apply_of_eq]
    have hc1 : Fin.contractNth (1 : Fin 2) (· * ·) ![u, v] = ![u] := by
      ext i; fin_cases i
      simp [Fin.contractNth_apply_of_lt]
    rw [hsucc, hc0, hc1]
    have h1 : ((-1 : ℤ) ^ (0 + 1)) = -1 := by norm_num
    have h2 : ((-1 : ℤ) ^ (1 + 1)) = 1 := by norm_num
    rw [h1, h2, neg_one_smul, one_smul]
    abel
  have hbc : barBoundary G 1 c = -(Finsupp.single ![k] (1 : ℤ)) := by
    dsimp [c]
    rw [map_sub, map_sub, hbd1 a b, hbd1 b a, hbd1 (b * a) k, ← hab_eq]
    abel
  have hkK : k ∈ K := ⟨rfl, rfl, rfl, rfl⟩
  have hcycle : barBoundary G 1 c ∈ subgroupChains K 1 := by
    rw [hbc]
    refine Submodule.neg_mem _ ?_
    rw [subgroupChains, Finsupp.mem_supported]
    intro w hw
    have hw' : w = ![k] := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
    subst hw'
    intro i
    fin_cases i
    exact hkK
  have hmem := htriv 1 c hcycle
  let Φ : Chains G 2 →ₗ[ℤ] ℤ :=
    Finsupp.lsum ℤ fun w => (OMA.P_mo_376344.cocycle (w 0).down (w 1).down) • LinearMap.id
  have hΦ_single : ∀ (w : Fin 2 → G) (r : ℤ),
      Φ (Finsupp.single w r) = OMA.P_mo_376344.cocycle (w 0).down (w 1).down * r := by
    intro w r
    simp [Φ]
  have hΦ_bd : ∀ x ∈ (barBoundary G 2).range, Φ x = 0 := by
    rintro _ ⟨y, rfl⟩
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | single w r =>
      have hbd2 : barBoundary G 2 (Finsupp.single w r) =
          Finsupp.single (fun i : Fin 2 => w i.succ) r -
          Finsupp.single (Fin.contractNth (0 : Fin 3) (· * ·) w) r +
          Finsupp.single (Fin.contractNth (1 : Fin 3) (· * ·) w) r -
          Finsupp.single (Fin.contractNth (2 : Fin 3) (· * ·) w) r := by
        rw [barBoundary, Finsupp.lsum_single, LinearMap.add_apply, LinearMap.sum_apply,
          Fin.sum_univ_three]
        simp only [LinearMap.smul_apply, Finsupp.lsingle_apply, Fin.val_zero, Fin.val_one,
          Fin.val_two]
        have h1 : ((-1 : ℤ) ^ (0 + 1)) = -1 := by norm_num
        have h2 : ((-1 : ℤ) ^ (1 + 1)) = 1 := by norm_num
        have h3 : ((-1 : ℤ) ^ (2 + 1)) = -1 := by norm_num
        rw [h1, h2, h3, neg_one_smul, one_smul]
        abel
      rw [hbd2, map_sub, map_add, map_sub, hΦ_single, hΦ_single, hΦ_single, hΦ_single]
      have h00 : Fin.contractNth (0 : Fin 3) (· * ·) w 0 = w 0 * w 1 := by
        simp [Fin.contractNth_apply_of_eq]
      have h01 : Fin.contractNth (0 : Fin 3) (· * ·) w 1 = w 2 := by
        simp [Fin.contractNth_apply_of_gt]
      have h10 : Fin.contractNth (1 : Fin 3) (· * ·) w 0 = w 0 := by
        simp [Fin.contractNth_apply_of_lt]
      have h11 : Fin.contractNth (1 : Fin 3) (· * ·) w 1 = w 1 * w 2 := by
        simp [Fin.contractNth_apply_of_eq]
      have h20 : Fin.contractNth (2 : Fin 3) (· * ·) w 0 = w 0 := by
        simp [Fin.contractNth_apply_of_lt]
      have h21 : Fin.contractNth (2 : Fin 3) (· * ·) w 1 = w 1 := by
        simp [Fin.contractNth_apply_of_lt]
      rw [h00, h01, h10, h11, h20, h21]
      have hcl := OMA.P_mo_376344.cocycle_closed (w 0).down (w 1).down (w 2).down
      change (OMA.P_mo_376344.cocycle (w 1).down (w 2).down * r -
        OMA.P_mo_376344.cocycle ((w 0).down * (w 1).down) (w 2).down * r +
        OMA.P_mo_376344.cocycle (w 0).down ((w 1).down * (w 2).down) * r -
        OMA.P_mo_376344.cocycle (w 0).down (w 1).down * r) = 0
      linear_combination hcl * r
  have hΦ_K : ∀ x ∈ subgroupChains K 2, Φ x = 0 := by
    intro x hx
    rw [subgroupChains, Finsupp.mem_supported] at hx
    dsimp [Φ]
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun w hw => ?_
    have hwK : ∀ i : Fin 2, w i ∈ K := hx hw
    have h0x : (w 0).down.x = 0 := (hwK 0).1
    have h1z : (w 1).down.z = 0 := (hwK 1).2.2.1
    simp [OMA.P_mo_376344.cocycle, h0x, h1z]
  have hΦ_zero : Φ (conjugation g 2 c - c) = 0 := by
    rw [Submodule.mem_sup] at hmem
    obtain ⟨y, hy, z, hz, hyz⟩ := hmem
    rw [← hyz, map_add, hΦ_bd y hy, hΦ_K z hz, add_zero]
  have hconj_single : ∀ u v : G,
      conjugation g 2 (Finsupp.single ![u, v] 1) =
        Finsupp.single ![g * u * g⁻¹, g * v * g⁻¹] 1 := by
    intro u v
    simp only [conjugation, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1
    ext i
    fin_cases i <;> rfl
  have hΦ_val : Φ (conjugation g 2 c - c) = -1 := by
    dsimp [c]
    simp only [map_sub, hconj_single, hΦ_single, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rfl
  omega
