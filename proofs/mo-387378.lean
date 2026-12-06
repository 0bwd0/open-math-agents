import OMAStatements.S_mo_387378
import Mathlib

/-!
# Proof for mo-387378: Harmonic representatives for a quotient complex

In each degree `i`, finite-dimensionality gives `(W i)ᗮᗮ = W i`, so the orthogonal projection onto
`(W i)ᗮ` induces `φ i : (V i ⧸ W i) ≃ₗ[ℂ] (W i)ᗮ` with inverse `y ↦ (W i).mkQ (y : V i)`.
Invariance `Q i (W i) ⊆ W (i + 1)` implies `(Q i).adjoint ((W (i + 1))ᗮ) ⊆ (W i)ᗮ`, so the
adjoint of `compressedDiff Q W i` agrees with `(Q i).adjoint` on `(W (i + 1))ᗮ`, and
`compressedDiff Q W i ∘ₗ incomingDiff Q W i = 0`. Finally, for any cocycle `x ∈ ker d`, its
orthogonal projection `y = x - P_{range p} x` onto `(range p)ᗮ` is the unique harmonic representative
in `x + range p`.
-/

open scoped InnerProductSpace
open OMA.S_mo_387378 (compressedDiff incomingDiff laplacian)

private lemma sub_orthoProj_mem_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (K : Submodule ℂ E) (x : E) :
    x - ((Kᗮ).orthogonalProjectionOnto x : E) ∈ K := by
  have h1 : x - (Kᗮ).starProjection x ∈ (Kᗮ)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
  rw [Submodule.orthogonal_orthogonal] at h1
  exact h1

private lemma orthoProj_apply_eq_zero_of_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (K : Submodule ℂ E) {x : E} (hx : x ∈ K) :
    (Kᗮ).orthogonalProjectionOnto x = 0 := by
  rw [← Submodule.orthogonal_orthogonal K] at hx
  exact Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hx

private lemma orthoProj_apply_mem_eq_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (K : Submodule ℂ E) (y : K) :
    K.orthogonalProjectionOnto (y : E) = y := by
  ext
  change K.starProjection (y : E) = (y : E)
  exact Submodule.starProjection_eq_self_iff.mpr y.2

theorem OMA.solution : type_of% @OMA.S_mo_387378.main := by
  intro V _ _ _ Q W hQ hW
  let φ : ∀ i, (V i ⧸ W i) ≃ₗ[ℂ] (W i)ᗮ := fun i =>
    { toFun := (W i).liftQ ((W i)ᗮ).orthogonalProjectionOnto.toLinearMap
        (fun w hw => orthoProj_apply_eq_zero_of_mem (W i) hw)
      invFun := fun y => (W i).mkQ (y : V i)
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp
      left_inv := fun q => by
        obtain ⟨x, rfl⟩ := (W i).mkQ_surjective q
        change (W i).mkQ (((W i)ᗮ).orthogonalProjectionOnto x : V i) = (W i).mkQ x
        have hker : x - (((W i)ᗮ).orthogonalProjectionOnto x : V i) ∈ LinearMap.ker (W i).mkQ := by
          rw [Submodule.ker_mkQ]
          exact sub_orthoProj_mem_left (W i) x
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hker
        exact hker.symm
      right_inv := fun y => by
        change ((W i)ᗮ).orthogonalProjectionOnto (y : V i) = y
        exact orthoProj_apply_mem_eq_self (W i)ᗮ y }
  have hφ_mk : ∀ i x, φ i ((W i).mkQ x) = ((W i)ᗮ).orthogonalProjectionOnto x := fun i x => rfl
  have hφ_mapQ : ∀ i x, φ (i + 1) ((W i).mapQ (W (i + 1)) (Q i) (hW i) x) =
      compressedDiff Q W i (φ i x) := by
    intro i x
    obtain ⟨v, rfl⟩ := (W i).mkQ_surjective x
    have hm : ((W i).mapQ (W (i + 1)) (Q i) (hW i)) ((W i).mkQ v) = (W (i + 1)).mkQ (Q i v) := by
      simp only [Submodule.mkQ_apply, Submodule.mapQ_apply]
    rw [hm, hφ_mk, hφ_mk]
    dsimp [compressedDiff]
    rw [← sub_eq_zero, ← ContinuousLinearMap.map_sub, ← map_sub]
    exact orthoProj_apply_eq_zero_of_mem (W (i + 1)) (hW i (sub_orthoProj_mem_left (W i) v))
  have hadj : ∀ (i : ℕ) (y : (W (i + 1))ᗮ),
      ((compressedDiff Q W i).adjoint y : V i) = (Q i).adjoint (y : V (i + 1)) := by
    intro i y
    have hmem : (Q i).adjoint (y : V (i + 1)) ∈ (W i)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      rw [LinearMap.adjoint_inner_right]
      exact (Submodule.mem_orthogonal _ _).mp y.2 (Q i w) (hW i hw)
    let rhs : (W i)ᗮ := ⟨(Q i).adjoint (y : V (i + 1)), hmem⟩
    have heq : (compressedDiff Q W i).adjoint y = rhs := by
      set d : (W i)ᗮ := (compressedDiff Q W i).adjoint y - rhs
      have hd0 : ⟪d, d⟫_ℂ = 0 := by
        have hinner : ∀ u : (W i)ᗮ, ⟪u, (compressedDiff Q W i).adjoint y⟫_ℂ = ⟪u, rhs⟫_ℂ := by
          intro u
          rw [LinearMap.adjoint_inner_right]
          change ⟪(((W (i + 1))ᗮ).orthogonalProjectionOnto (Q i (u : V i)) : V (i + 1)),
            (y : V (i + 1))⟫_ℂ = ⟪(u : V i), (Q i).adjoint (y : V (i + 1))⟫_ℂ
          rw [LinearMap.adjoint_inner_right]
          have hsub : Q i (u : V i) -
              (((W (i + 1))ᗮ).orthogonalProjectionOnto (Q i (u : V i)) : V (i + 1)) ∈ W (i + 1) :=
            sub_orthoProj_mem_left (W (i + 1)) (Q i (u : V i))
          have hperp : ⟪Q i (u : V i) -
              (((W (i + 1))ᗮ).orthogonalProjectionOnto (Q i (u : V i)) : V (i + 1)),
              (y : V (i + 1))⟫_ℂ = 0 :=
            (Submodule.mem_orthogonal _ _).mp y.2 _ hsub
          rw [inner_sub_left, sub_eq_zero] at hperp
          exact hperp.symm
        calc
          ⟪d, d⟫_ℂ = ⟪d, (compressedDiff Q W i).adjoint y⟫_ℂ - ⟪d, rhs⟫_ℂ := inner_sub_right _ _ _
          _ = 0 := sub_eq_zero.mpr (hinner d)
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hd0)
    exact congrArg Subtype.val heq
  have hcomp : ∀ i, compressedDiff Q W i ∘ₗ incomingDiff Q W i = 0 := by
    intro i
    cases i with
    | zero =>
      simp [incomingDiff]
    | succ j =>
      ext u
      dsimp [incomingDiff, compressedDiff]
      let uj : (W j)ᗮ := u
      let vj : V j := uj.1
      have hQ0 : Q (j + 1) (Q j vj) = 0 :=
        LinearMap.congr_fun (hQ j) vj
      have hsub : Q j vj -
          (((W (j + 1))ᗮ).orthogonalProjectionOnto (Q j vj) : V (j + 1)) ∈ W (j + 1) :=
        sub_orthoProj_mem_left (W (j + 1)) (Q j vj)
      have hdiff_mem : Q (j + 1) (Q j vj) -
          Q (j + 1) (((W (j + 1))ᗮ).orthogonalProjectionOnto (Q j vj) : V (j + 1)) ∈
          W (j + 2) := by
        rw [← map_sub]
        exact hW (j + 1) hsub
      rw [hQ0, zero_sub, Submodule.neg_mem_iff] at hdiff_mem
      exact congrArg Subtype.val (orthoProj_apply_eq_zero_of_mem (W (j + 2)) hdiff_mem)
  refine ⟨φ, hφ_mk, hφ_mapQ, hadj, hcomp, ?_⟩
  intro i x hx
  let d := compressedDiff Q W i
  let p := incomingDiff Q W i
  let U : Submodule ℂ (W i)ᗮ := p.range
  let y : (W i)ᗮ := x - (U.orthogonalProjectionOnto x : (W i)ᗮ)
  have hxy : x - y ∈ U := by
    have heq : x - y = (U.orthogonalProjectionOnto x : (W i)ᗮ) := by dsimp [y]; abel
    rw [heq]
    exact (U.orthogonalProjectionOnto x).2
  have hlap_iff : ∀ v : (W i)ᗮ, laplacian Q W i v = 0 ↔ d v = 0 ∧ p.adjoint v = 0 := by
    intro v
    constructor
    · intro hv
      have h0 : ⟪d.adjoint (d v) + p (p.adjoint v), v⟫_ℂ = 0 := by
        change ⟪laplacian Q W i v, v⟫_ℂ = 0
        rw [hv, inner_zero_left]
      rw [inner_add_left, LinearMap.adjoint_inner_left,
        ← LinearMap.adjoint_inner_right p (p.adjoint v) v] at h0
      have hre := congrArg Complex.re h0
      have h1 : ‖d v‖ ^ 2 = (⟪d v, d v⟫_ℂ).re := by simpa using norm_sq_eq_re_inner (𝕜 := ℂ) (d v)
      have h2 : ‖p.adjoint v‖ ^ 2 = (⟪p.adjoint v, p.adjoint v⟫_ℂ).re := by
        simpa using norm_sq_eq_re_inner (𝕜 := ℂ) (p.adjoint v)
      rw [Complex.add_re, ← h1, ← h2, Complex.zero_re] at hre
      have hn1 : ‖d v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖d v‖, sq_nonneg ‖p.adjoint v‖]
      have hn2 : ‖p.adjoint v‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖d v‖, sq_nonneg ‖p.adjoint v‖]
      exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hn1), norm_eq_zero.mp (sq_eq_zero_iff.mp hn2)⟩
    · rintro ⟨hdv, hpv⟩
      dsimp [laplacian]
      change d.adjoint (d v) + p (p.adjoint v) = 0
      rw [hdv, hpv, map_zero, map_zero, add_zero]
  have hy_mem_orth : y ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hpy : p.adjoint y = 0 := by
    have h0 : ⟪p (p.adjoint y), y⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hy_mem_orth (p (p.adjoint y)) ⟨p.adjoint y, rfl⟩
    rw [← LinearMap.adjoint_inner_right] at h0
    exact inner_self_eq_zero.mp h0
  have hdy : d y = 0 := by
    obtain ⟨z, hz⟩ := (U.orthogonalProjectionOnto x).2
    have hy_def : y = x - (U.orthogonalProjectionOnto x : (W i)ᗮ) := rfl
    rw [hy_def, map_sub, hx, zero_sub, neg_eq_zero, ← hz]
    exact LinearMap.congr_fun (hcomp i) z
  have hlap_y : laplacian Q W i y = 0 := (hlap_iff y).mpr ⟨hdy, hpy⟩
  refine ⟨y, ⟨hlap_y, hxy⟩, ?_⟩
  rintro y' ⟨hlap_y', hxy'⟩
  have hpy' : p.adjoint y' = 0 := ((hlap_iff y').mp hlap_y').2
  have hyy'_rng : y' - y ∈ p.range := by
    have heq : y' - y = (x - y) - (x - y') := by abel
    rw [heq]
    exact U.sub_mem hxy hxy'
  obtain ⟨z, hz⟩ := hyy'_rng
  have h0 : ⟪y' - y, y' - y⟫_ℂ = 0 := by
    calc
      ⟪y' - y, y' - y⟫_ℂ = ⟪p z, y' - y⟫_ℂ := by rw [hz]
      _ = ⟪z, p.adjoint (y' - y)⟫_ℂ := (LinearMap.adjoint_inner_right p z (y' - y)).symm
      _ = ⟪z, 0⟫_ℂ := by rw [map_sub, hpy', hpy, sub_self]
      _ = 0 := inner_zero_right z
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
