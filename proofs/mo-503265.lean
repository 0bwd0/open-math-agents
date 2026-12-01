import OMAStatements.S_mo_503265

namespace OMA.P_mo_503265

open Matrix Equiv OMA.S_mo_503265

abbrev G := Perm (Fin 4)

/-- The three sign vectors spanning the sum-zero subspace of `ℤ^4`. -/
def hv : Fin 3 → Fin 4 → ℤ := ![![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]

/-- The standard 3-dimensional representation of `S_4` as signed permutation matrices. -/
def MZ (g : G) : Matrix (Fin 3) (Fin 3) ℤ := fun j i => (∑ a, hv j (g a) * hv i a) / 4

/-- The standard representation twisted by the sign. -/
def NZ (g : G) : Matrix (Fin 3) (Fin 3) ℤ := fun j i => (Perm.sign g : ℤ) * MZ g j i

def FZ (i : Fin 2) : G → Matrix (Fin 3) (Fin 3) ℤ := if i = 0 then MZ else NZ

theorem FZ_one : ∀ i, FZ i 1 = 1 := by decide +kernel
theorem FZ_mul : ∀ i g h, FZ i (g * h) = FZ i g * FZ i h := by decide +kernel
theorem FZ_orth : ∀ i g, FZ i g * (FZ i g)ᵀ = 1 := by decide +kernel

def k1 : G := swap 0 1 * swap 2 3
def k2 : G := swap 0 2 * swap 1 3
def c3 : G := swap 1 2 * swap 2 3

theorem FZ_k1 : ∀ i, FZ i k1 = !![1, 0, 0; 0, -1, 0; 0, 0, -1] := by decide +kernel
theorem FZ_k2 : ∀ i, FZ i k2 = !![-1, 0, 0; 0, 1, 0; 0, 0, -1] := by decide +kernel
theorem FZ_c3 : ∀ i, FZ i c3 = !![0, 0, 1; 1, 0, 0; 0, 1, 0] := by decide +kernel

/-- The complex unitary representations. -/
noncomputable def rep (i : Fin 2) : G →* unitaryGroup (Fin 3) ℂ where
  toFun g := ⟨(FZ i g).map (Int.castRingHom ℂ), by
    rw [mem_unitaryGroup_iff]
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ => M.map (Int.castRingHom ℂ)) (FZ_orth i g)
    simp only [Matrix.map_mul] at h
    rw [show star ((FZ i g).map (Int.castRingHom ℂ)) = ((FZ i g)ᵀ).map (Int.castRingHom ℂ) from by
      ext a b; simp [Matrix.star_apply], h]
    ext a b; simp [Matrix.one_apply]⟩
  map_one' := by
    apply Subtype.ext
    simp only [FZ_one]
    ext a b; simp [Matrix.one_apply]
  map_mul' g h := by
    apply Subtype.ext
    simp only [FZ_mul, Matrix.map_mul]
    rfl

theorem rep_val (i : Fin 2) (g : G) : (rep i g).1 = (FZ i g).map (Int.castRingHom ℂ) := rfl

theorem rep_irr (i : Fin 2) : IsIrreducible (rep i) := by
  refine ⟨by norm_num, fun W hW => ?_⟩
  by_cases hb : W = ⊥
  · exact Or.inl hb
  right
  obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have a1 := hW k1 v hvW
  have a2 := hW k2 v hvW
  rw [rep_val, FZ_k1] at a1
  rw [rep_val, FZ_k2] at a2
  have hc : ∀ w ∈ W, ![w 2, w 0, w 1] ∈ W := fun w hw => by
    have h := hW c3 w hw
    rw [rep_val, FZ_c3] at h
    convert h using 1
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have u0 : ![v 0, 0, 0] ∈ W := by
    have h := W.smul_mem (2 : ℂ)⁻¹ (W.add_mem hvW a1)
    convert h using 1
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have u1 : ![0, v 1, 0] ∈ W := by
    have h := W.smul_mem (2 : ℂ)⁻¹ (W.add_mem hvW a2)
    convert h using 1
    ext j
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  have u2 : ![0, 0, v 2] ∈ W := by
    have h := W.sub_mem (W.sub_mem hvW u0) u1
    convert h using 1
    ext j
    fin_cases j <;> simp [Matrix.vecHead, Matrix.vecTail]
  have key : ∃ t : ℂ, t ≠ 0 ∧ ![t, 0, 0] ∈ W := by
    by_cases h0 : v 0 = 0
    · by_cases h1 : v 1 = 0
      · by_cases h2 : v 2 = 0
        · exfalso
          apply hv0
          ext j
          fin_cases j <;> simp [h0, h1, h2]
        · exact ⟨v 2, h2, by simpa using hc _ u2⟩
      · exact ⟨v 1, h1, by simpa using hc _ (hc _ u1)⟩
    · exact ⟨v 0, h0, u0⟩
  obtain ⟨t, ht, htW⟩ := key
  have e0 : ![(1 : ℂ), 0, 0] ∈ W := by
    have h := W.smul_mem t⁻¹ htW
    convert h using 1
    ext j
    fin_cases j <;> simp [ht]
  have e1 : ![(0 : ℂ), 1, 0] ∈ W := by simpa using hc _ e0
  have e2 : ![(0 : ℂ), 0, 1] ∈ W := by simpa using hc _ e1
  rw [Submodule.eq_top_iff']
  intro w
  have h := W.add_mem (W.add_mem (W.smul_mem (w 0) e0) (W.smul_mem (w 1) e1)) (W.smul_mem (w 2) e2)
  convert h using 1
  ext j
  fin_cases j <;> simp

/-- The support of the counterexample. -/
def S : Finset G := {swap 1 2, c3, c3⁻¹, swap 0 1 * swap 1 2, (swap 0 1 * swap 1 2)⁻¹}

def kronZ (M : Fin 2 → Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℤ :=
  fun a b => ∏ i, M i (a i) (b i)

def AZ : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℤ := kronZ (fun i => ∑ x ∈ S, (FZ i x)ᵀ)
def BZ : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℤ := ∑ x ∈ S, (kronZ (fun i => FZ i x))ᵀ

theorem T_neg : trace ((AZ * BZ) * (AZ * BZ)) < 0 := by decide +kernel

theorem S_inv : ∀ x : G, x⁻¹ ∈ S ↔ x ∈ S := by decide +kernel

noncomputable def f : G → ℂ := fun x => if x ∈ S then 1 else 0

theorem fourier_eq {ι : Type} (N : G → Matrix ι ι ℤ) :
    fourier f (fun x => (N x).map (Int.castRingHom ℂ)) =
      (24 : ℂ)⁻¹ • (∑ x ∈ S, (N x)ᵀ).map (Int.castRingHom ℂ) := by
  unfold OMA.S_mo_503265.fourier f
  have hcard : (Fintype.card G : ℂ) = 24 := by
    rw [Fintype.card_perm, Fintype.card_fin]
    norm_num [Nat.factorial]
  rw [hcard]
  congr 1
  rw [show (∑ x : G, (if x ∈ S then (1 : ℂ) else 0) • ((N x).map (Int.castRingHom ℂ))ᴴ) =
      ∑ x ∈ S, ((N x).map (Int.castRingHom ℂ))ᴴ from by
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]]
  ext a b
  simp [Matrix.sum_apply]

theorem kron_eq (P : Fin 2 → Matrix (Fin 3) (Fin 3) ℤ) (c : ℂ) :
    kron (d := fun _ : Fin 2 => 3) (fun i => c • (P i).map (Int.castRingHom ℂ)) =
      (c ^ 2) • (kronZ P).map (Int.castRingHom ℂ) := by
  ext a b
  simp [kron, kronZ, Fin.prod_univ_two]
  ring

theorem trace_eq : trace ((kron (d := fun _ : Fin 2 => 3) (fun i => fourier f (fun x => (rep i x).1)) *
      fourier f (fun x => kron (d := fun _ : Fin 2 => 3) (fun i => (rep i x).1))) ^ 2) =
    (((24 : ℝ)⁻¹ ^ 6 * ((trace ((AZ * BZ) * (AZ * BZ)) : ℤ) : ℝ) : ℝ) : ℂ) := by
  have e2 : (fun x : G => kron (d := fun _ : Fin 2 => 3) (fun i => (rep i x).1)) =
      fun x => (kronZ (fun i => FZ i x)).map (Int.castRingHom ℂ) := by
    funext x
    have h := kron_eq (fun i => FZ i x) 1
    simpa [rep_val] using h
  have e1 : ∀ i, fourier f (fun x => (rep i x).1) =
      (24 : ℂ)⁻¹ • (∑ x ∈ S, (FZ i x)ᵀ).map (Int.castRingHom ℂ) := fun i => fourier_eq (FZ i)
  simp only [e1]
  rw [kron_eq, e2, fourier_eq, pow_two]
  change Matrix.trace ((((24 : ℂ)⁻¹ ^ 2) • AZ.map (Int.castRingHom ℂ) *
    (24 : ℂ)⁻¹ • BZ.map (Int.castRingHom ℂ)) * (((24 : ℂ)⁻¹ ^ 2) • AZ.map (Int.castRingHom ℂ) *
    (24 : ℂ)⁻¹ • BZ.map (Int.castRingHom ℂ))) = _
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.map_mul, Matrix.trace_smul]
  have ht : ∀ M : Matrix (Fin 2 → Fin 3) (Fin 2 → Fin 3) ℤ,
      Matrix.trace (M.map (Int.castRingHom ℂ)) = ((Matrix.trace M : ℤ) : ℂ) := by
    intro M
    simp [Matrix.trace]
  rw [ht]
  push_cast
  simp only [smul_eq_mul]
  ring

end OMA.P_mo_503265

open OMA.P_mo_503265 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503265.main) := by
  intro h
  have h1 := h 4 2 (fun _ => 3) rep rep_irr f
    (fun x => by unfold f; split_ifs <;> simp)
    (fun x => by unfold f; simp only [S_inv])
  rw [trace_eq, Complex.ofReal_re] at h1
  have h2 : ((Matrix.trace ((AZ * BZ) * (AZ * BZ)) : ℤ) : ℝ) < 0 := by exact_mod_cast T_neg
  have h3 : (0 : ℝ) < (24 : ℝ)⁻¹ ^ 6 := by positivity
  have h4 := mul_neg_of_pos_of_neg h3 h2
  linarith
