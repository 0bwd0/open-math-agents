import OMAStatements.S_mo_278985

/- Crux. For every field 𝕜, every finite-dimensional 𝕜-vector space V, every
   alternating bilinear form ω on V, every subspace W on which ω restricts
   nondegenerately, and every linear endomorphism f preserving ω and carrying
   W into W, there is a finite product g of maps x ↦ x + (t * ω v x) • v
   with v ∈ W and t ∈ 𝕜 such that ∀ x ∈ W, g (f x) = x.
   The induction fixes a symplectic pair and recurses on its orthogonal
   complement in W, using centers in that complement to preserve the pair. -/

noncomputable section

open Function Set

namespace OMA.Mo278985

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

private def Preserves (ω : LinearMap.BilinForm 𝕜 V) (f : Module.End 𝕜 V) : Prop :=
  ∀ x y, ω (f x) (f y) = ω x y

private def transv (ω : LinearMap.BilinForm 𝕜 V) (v : V) (t : 𝕜) : Module.End 𝕜 V :=
  1 + (t • ω v).smulRight v

private theorem transv_apply (ω : LinearMap.BilinForm 𝕜 V) (v : V) (t : 𝕜) (x : V) :
    transv ω v t x = x + (t * ω v x) • v := by
  simp [transv, smul_eq_mul]

private theorem transv_preserves {ω : LinearMap.BilinForm 𝕜 V} (ha : ω.IsAlt)
    (v : V) (t : 𝕜) : Preserves ω (transv ω v t) := by
  intro x y
  simp only [transv_apply, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, ha.self_eq_zero, mul_zero, add_zero, ← ha.neg_eq v x]
  ring

private def moves (ω : LinearMap.BilinForm 𝕜 V) (W : Submodule 𝕜 V) :
    Submonoid (Module.End 𝕜 V) :=
  Submonoid.closure {f | ∃ v ∈ W, ∃ t, transv ω v t = f}

private theorem transv_mem (ω : LinearMap.BilinForm 𝕜 V) {W : Submodule 𝕜 V}
    {v : V} (hv : v ∈ W) (t : 𝕜) : transv ω v t ∈ moves ω W :=
  Submonoid.subset_closure ⟨v, hv, t, rfl⟩

private theorem moves_mono (ω : LinearMap.BilinForm 𝕜 V) {W W' : Submodule 𝕜 V}
    (h : W' ≤ W) : moves ω W' ≤ moves ω W :=
  Submonoid.closure_mono fun _ ⟨v, hv, t, ht⟩ ↦ ⟨v, h hv, t, ht⟩

private theorem moves_preserves {ω : LinearMap.BilinForm 𝕜 V} (ha : ω.IsAlt)
    {W : Submodule 𝕜 V} {f : Module.End 𝕜 V} (hf : f ∈ moves ω W) :
    Preserves ω f := by
  induction hf using Submonoid.closure_induction with
  | mem f hf =>
    obtain ⟨v, _, t, rfl⟩ := hf
    exact transv_preserves ha v t
  | one => exact fun _ _ ↦ rfl
  | mul f g _ _ hf hg => exact fun x y ↦ (hf (g x) (g y)).trans (hg x y)

private theorem moves_maps {ω : LinearMap.BilinForm 𝕜 V}
    {W : Submodule 𝕜 V} {f : Module.End 𝕜 V} (hf : f ∈ moves ω W) :
    ∀ x ∈ W, f x ∈ W := by
  induction hf using Submonoid.closure_induction with
  | mem f hf =>
    obtain ⟨v, hv, t, rfl⟩ := hf
    intro x hx
    rw [transv_apply]
    exact W.add_mem hx (W.smul_mem _ hv)
  | one => exact fun _ hx ↦ hx
  | mul f g _ _ hf hg => exact fun x hx ↦ hf (g x) (hg x hx)

private theorem moves_fix {ω : LinearMap.BilinForm 𝕜 V} {W : Submodule 𝕜 V}
    {f : Module.End 𝕜 V} (hf : f ∈ moves ω W) {x : V}
    (hx : ∀ v ∈ W, ω v x = 0) : f x = x := by
  induction hf using Submonoid.closure_induction with
  | mem f hf =>
    obtain ⟨v, hv, t, rfl⟩ := hf
    simp [transv_apply, hx v hv]
  | one => rfl
  | mul f g _ _ hf hg =>
    change f (g x) = x
    rw [hg, hf]

private theorem transv_between {ω : LinearMap.BilinForm 𝕜 V} (ha : ω.IsAlt)
    {x y : V} (h : ω y x ≠ 0) : transv ω (y - x) (ω y x)⁻¹ x = y := by
  rw [transv_apply]
  simp [map_sub, LinearMap.sub_apply, ha.self_eq_zero, h]

private theorem moves_between {ω : LinearMap.BilinForm 𝕜 V} (ha : ω.IsAlt)
    {W : Submodule 𝕜 V}
    (hW : ∀ x ∈ W, (∀ y ∈ W, ω x y = 0) → x = 0)
    {x y : V} (hx : x ∈ W) (hy : y ∈ W) (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) :
    ∃ g ∈ moves ω W, g x = y := by
  classical
  by_cases h : ω y x = 0
  · have find : ∀ z ∈ W, z ≠ 0 → ∃ w ∈ W, ω z w ≠ 0 := by
      intro z hz hz₀
      by_contra! hn
      exact hz₀ (hW z hz hn)
    obtain ⟨u, hu, hxu⟩ := find x hx hx₀
    obtain ⟨v, hv, hyv⟩ := find y hy hy₀
    have hux : ω u x ≠ 0 := fun hh ↦ hxu (ha.eq_iff.mp hh)
    have hz : ∃ z ∈ W, ω z x ≠ 0 ∧ ω y z ≠ 0 := by
      by_cases hyu : ω y u = 0
      · by_cases hvx : ω v x = 0
        · refine ⟨u + v, W.add_mem hu hv, ?_, ?_⟩
          · simpa [hvx] using hux
          · simpa [hyu] using hyv
        · exact ⟨v, hv, hvx, hyv⟩
      · exact ⟨u, hu, hux, hyu⟩
    obtain ⟨z, hz, hzx, hyz⟩ := hz
    refine ⟨transv ω (y - z) (ω y z)⁻¹ * transv ω (z - x) (ω z x)⁻¹,
      (moves ω W).mul_mem (transv_mem ω (W.sub_mem hy hz) _)
        (transv_mem ω (W.sub_mem hz hx) _), ?_⟩
    change transv ω (y - z) (ω y z)⁻¹ (transv ω (z - x) (ω z x)⁻¹ x) = y
    rw [transv_between ha hzx, transv_between ha hyz]
  · exact ⟨_, transv_mem ω (W.sub_mem hy hx) _, transv_between ha h⟩

private theorem moves_between_fixed {ω : LinearMap.BilinForm 𝕜 V} (ha : ω.IsAlt)
    {W : Submodule 𝕜 V} {e x y : V} (he : e ∈ W) (hx : x ∈ W) (hy : y ∈ W)
    (hex : ω e x = 1) (hey : ω e y = 1) :
    ∃ g ∈ moves ω (W ⊓ LinearMap.ker (ω e)), g x = y := by
  have step : ∀ a ∈ W, ∀ b ∈ W, ω e a = 1 → ω e b = 1 → ω b a ≠ 0 →
      ∃ g ∈ moves ω (W ⊓ LinearMap.ker (ω e)), g a = b := by
    intro a haW b hbW hea heb hba
    have hv : b - a ∈ W ⊓ LinearMap.ker (ω e) :=
      ⟨W.sub_mem hbW haW, by simp [heb, hea]⟩
    exact ⟨_, transv_mem ω hv _, transv_between ha hba⟩
  by_cases h : ω y x = 0
  · let z := x + e
    have hz : z ∈ W := W.add_mem hx he
    have hez : ω e z = 1 := by simp [z, hex, ha.self_eq_zero]
    have hzx : ω z x ≠ 0 := by simp [z, hex, ha.self_eq_zero]
    have hyz : ω y z ≠ 0 := by simp [z, h, ← ha.neg_eq e y, hey]
    obtain ⟨g, hg, hga⟩ := step x hx z hz hex hez hzx
    obtain ⟨i, hi, hib⟩ := step z hz y hy hez hey hyz
    exact ⟨i * g, (moves ω _).mul_mem hi hg, (congrArg i hga).trans hib⟩
  · exact step x hx y hy hex hey h

private def planeRest (ω : LinearMap.BilinForm 𝕜 V) (W : Submodule 𝕜 V)
    (e d : V) : Submodule 𝕜 V :=
  W ⊓ (LinearMap.ker (ω e) ⊓ LinearMap.ker (ω d))

private def residual (ω : LinearMap.BilinForm 𝕜 V) (e d x : V) : V :=
  x - ω x d • e - ω e x • d

private theorem residual_mem {ω : LinearMap.BilinForm 𝕜 V} (ha : ω.IsAlt)
    {W : Submodule 𝕜 V} {e d x : V} (he : e ∈ W) (hd : d ∈ W)
    (hed : ω e d = 1) (hx : x ∈ W) :
    residual ω e d x ∈ planeRest ω W e d := by
  have hde : ω d e = -1 := by rw [← ha.neg_eq, hed]
  have hdx : ω d x = -ω x d := (ha.neg_eq x d).symm
  refine ⟨W.sub_mem (W.sub_mem hx (W.smul_mem _ he)) (W.smul_mem _ hd), ?_, ?_⟩
  · change ω e (residual ω e d x) = 0
    simp [residual, ha.self_eq_zero, hed]
  · change ω d (residual ω e d x) = 0
    simp [residual, ha.self_eq_zero, hde, hdx]

private theorem planeRest_nondegenerate {ω : LinearMap.BilinForm 𝕜 V} (ha : ω.IsAlt)
    {W : Submodule 𝕜 V}
    (hW : ∀ x ∈ W, (∀ y ∈ W, ω x y = 0) → x = 0)
    {e d : V} (he : e ∈ W) (hd : d ∈ W) (hed : ω e d = 1) :
    ∀ x ∈ planeRest ω W e d, (∀ y ∈ planeRest ω W e d, ω x y = 0) → x = 0 := by
  intro x hx h
  apply hW x hx.1
  intro y hy
  have hxe : ω x e = 0 := ha.eq_iff.mp hx.2.1
  have hxd : ω x d = 0 := ha.eq_iff.mp hx.2.2
  simpa [residual, hxe, hxd] using h _ (residual_mem ha he hd hed hy)

private theorem correction [FiniteDimensional 𝕜 V] {ω : LinearMap.BilinForm 𝕜 V}
    (ha : ω.IsAlt) (W : Submodule 𝕜 V)
    (hW : ∀ x ∈ W, (∀ y ∈ W, ω x y = 0) → x = 0)
    (f : Module.End 𝕜 V) (hf : Preserves ω f) (hfW : ∀ x ∈ W, f x ∈ W) :
    ∃ g ∈ moves ω W, ∀ x ∈ W, g (f x) = x := by
  classical
  induction hdim : Module.finrank 𝕜 W using Nat.strong_induction_on generalizing W f with
  | h k ih =>
    by_cases hbot : W = ⊥
    · subst W
      exact ⟨1, (moves ω ⊥).one_mem, fun x hx ↦ by
        have hz : x = 0 := by simpa using hx
        simp [hz]⟩
    obtain ⟨e, he, he₀⟩ : ∃ e ∈ W, e ≠ 0 := by
      by_contra! h
      exact hbot (le_bot_iff.mp fun x hx ↦ by simp [h x hx])
    obtain ⟨d₀, hd₀, hed₀⟩ : ∃ d ∈ W, ω e d ≠ 0 := by
      by_contra! h
      exact he₀ (hW e he h)
    let d := (ω e d₀)⁻¹ • d₀
    have hd : d ∈ W := W.smul_mem _ hd₀
    have hed : ω e d = 1 := by simp [d, hed₀]
    have hfe : f e ≠ 0 := by
      intro hz
      have := hf e d
      simp [hz, hed] at this
    obtain ⟨g, hg, hge⟩ := moves_between ha hW (hfW e he) he hfe he₀
    let f₁ := g * f
    have hf₁ : Preserves ω f₁ := fun x y ↦
      (moves_preserves ha hg (f x) (f y)).trans (hf x y)
    have hf₁W : ∀ x ∈ W, f₁ x ∈ W := fun x hx ↦ moves_maps hg _ (hfW x hx)
    have hf₁e : f₁ e = e := hge
    have hef₁d : ω e (f₁ d) = 1 := by rw [← hf₁e, hf₁ e d, hed]
    obtain ⟨i, hi, hid⟩ := moves_between_fixed ha he (hf₁W d hd) hd hef₁d hed
    have hie : i e = e :=
      moves_fix hi fun v hv ↦ ha.eq_iff.mp hv.2
    have hiW : i ∈ moves ω W := moves_mono ω inf_le_left hi
    let f₂ := i * f₁
    have hf₂ : Preserves ω f₂ := fun x y ↦
      (moves_preserves ha hiW (f₁ x) (f₁ y)).trans (hf₁ x y)
    have hf₂e : f₂ e = e := (congrArg i hf₁e).trans hie
    have hf₂d : f₂ d = d := hid
    let U := planeRest ω W e d
    have hUW : U ≤ W := inf_le_left
    have hUlt : U < W := lt_of_le_of_ne hUW (by
      intro hEq
      have hx : d ∈ U := hEq ▸ hd
      have hz : ω e d = 0 := hx.2.1
      simp [hed] at hz)
    have hf₂U : ∀ x ∈ U, f₂ x ∈ U := by
      intro x hx
      refine ⟨moves_maps hiW _ (hf₁W x hx.1), ?_, ?_⟩
      · change ω e (f₂ x) = 0
        rw [← hf₂e, hf₂]
        exact hx.2.1
      · change ω d (f₂ x) = 0
        rw [← hf₂d, hf₂]
        exact hx.2.2
    obtain ⟨j, hj, hjU⟩ := ih (Module.finrank 𝕜 U)
      (hdim ▸ Submodule.finrank_lt_finrank_of_lt hUlt) U
      (planeRest_nondegenerate ha hW he hd hed) f₂ hf₂ hf₂U rfl
    have hje : j e = e := moves_fix hj fun v hv ↦ ha.eq_iff.mp hv.2.1
    have hjd : j d = d := moves_fix hj fun v hv ↦ ha.eq_iff.mp hv.2.2
    refine ⟨j * i * g, (moves ω W).mul_mem ((moves ω W).mul_mem
      (moves_mono ω hUW hj) hiW) hg, ?_⟩
    intro x hx
    change j (f₂ x) = x
    have h := hjU _ (residual_mem ha he hd hed hx)
    simp only [residual, map_sub, map_smul, hf₂e, hf₂d, hje, hjd] at h
    exact sub_left_inj.mp (sub_left_inj.mp h)

private theorem preserves_injective {ω : LinearMap.BilinForm 𝕜 V}
    (hn : ω.Nondegenerate) {f : Module.End 𝕜 V} (hf : Preserves ω f) :
    Injective f := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  have hx₀ := LinearMap.mem_ker.mp hx
  have hz : x = 0 := hn.1 x fun y ↦ by rw [← hf x y, hx₀]; simp
  simpa using hz

private theorem preserves_mem_moves [FiniteDimensional 𝕜 V]
    {ω : LinearMap.BilinForm 𝕜 V} (ha : ω.IsAlt) (hn : ω.Nondegenerate)
    {f : Module.End 𝕜 V} (hf : Preserves ω f) : f ∈ moves ω ⊤ := by
  let e := LinearEquiv.ofInjectiveEndo f (preserves_injective hn hf)
  have he : Preserves ω e.symm.toLinearMap := by
    intro x y
    have h := (hf (e.symm x) (e.symm y)).symm
    change ω (e.symm x) (e.symm y) = ω (e (e.symm x)) (e (e.symm y)) at h
    simpa using h
  obtain ⟨g, hg, hgf⟩ := correction ha ⊤ (fun x _ hx ↦ hn.1 x fun y ↦ hx y trivial)
    e.symm.toLinearMap he (fun _ _ ↦ trivial)
  have h : g = f := by
    apply LinearMap.ext
    intro x
    have h := hgf (e x) trivial
    change g (e.symm (e x)) = e x at h
    rw [e.symm_apply_apply] at h
    exact h
  rwa [h] at hg

end OMA.Mo278985

namespace OMA.Mo278985

open scoped unitInterval

variable {𝕜 : Type*} [RCLike 𝕜]

local instance homTopology {A B : Type*} [AddCommGroup A] [Module 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B] : TopologicalSpace (A →ₗ[𝕜] B) :=
  moduleTopology 𝕜 _

local instance homIsModuleTopology {A B : Type*} [AddCommGroup A] [Module 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B] : IsModuleTopology 𝕜 (A →ₗ[𝕜] B) :=
  ⟨rfl⟩

private theorem linearContinuous {A B : Type*} [AddCommGroup A] [Module 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B] [TopologicalSpace A] [TopologicalSpace B]
    [IsModuleTopology 𝕜 A] [IsModuleTopology 𝕜 B] (f : A →ₗ[𝕜] B) : Continuous f := by
  have : ContinuousAdd B := IsModuleTopology.toContinuousAdd 𝕜 B
  exact IsModuleTopology.continuous_of_linearMap f

private theorem evalContinuous {A B : Type*} [AddCommGroup A] [Module 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B] [TopologicalSpace B] [IsModuleTopology 𝕜 B]
    (x : A) : Continuous (fun f : A →ₗ[𝕜] B ↦ f x) :=
  linearContinuous (LinearMap.applyₗ (R := 𝕜) x)

private theorem compContinuous {A B C : Type*} [AddCommGroup A] [Module 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B] [AddCommGroup C] [Module 𝕜 C]
    [FiniteDimensional 𝕜 B] [FiniteDimensional 𝕜 C] :
    Continuous (fun p : (B →ₗ[𝕜] C) × (A →ₗ[𝕜] B) ↦ p.1.comp p.2) :=
  IsModuleTopology.continuous_bilinear_of_finite_left (LinearMap.llcomp 𝕜 A B C)

private theorem vectorPathConnected (A : Type*) [AddCommGroup A] [Module 𝕜 A]
    [TopologicalSpace A] [IsModuleTopology 𝕜 A] : PathConnectedSpace A := by
  have : ContinuousSMul 𝕜 A := IsModuleTopology.toContinuousSMul 𝕜 A
  have : ContinuousAdd A := IsModuleTopology.toContinuousAdd 𝕜 A
  rw [pathConnectedSpace_iff_univ, isPathConnected_iff]
  refine ⟨⟨0, trivial⟩, ?_⟩
  intro x _ y _
  have h : Continuous (fun t : ℝ ↦ x + (RCLike.ofReal t : 𝕜) • (y - x)) :=
    continuous_const.add (RCLike.continuous_ofReal.smul continuous_const)
  exact JoinedIn.ofLine h.continuousOn (by simp) (by simp) (fun _ _ ↦ trivial)

private theorem isPathConnected_preserves {A : Type*} [AddCommGroup A] [Module 𝕜 A]
    [FiniteDimensional 𝕜 A] {α : LinearMap.BilinForm 𝕜 A}
    (ha : α.IsAlt) (hn : α.Nondegenerate) :
    IsPathConnected {f : Module.End 𝕜 A | Preserves α f} := by
  let S : Set (Module.End 𝕜 A) := {f | Preserves α f}
  have hone : (1 : Module.End 𝕜 A) ∈ S := fun _ _ ↦ rfl
  refine ⟨1, hone, fun f hf ↦ ?_⟩
  have hm := preserves_mem_moves ha hn hf
  clear hf
  induction hm using Submonoid.closure_induction with
  | mem f hgen =>
    obtain ⟨v, _, t, rfl⟩ := hgen
    have : ContinuousSMul 𝕜 (Module.End 𝕜 A) := IsModuleTopology.toContinuousSMul 𝕜 _
    have : ContinuousAdd (Module.End 𝕜 A) := IsModuleTopology.toContinuousAdd 𝕜 _
    have ht : Continuous fun s : ℝ ↦ transv α v (RCLike.ofReal s * t) := by
      have h : ∀ s : ℝ, transv α v (RCLike.ofReal s * t) =
          1 + (RCLike.ofReal s * t) • (α v).smulRight v := by
        intro s
        ext x
        simp [transv_apply, mul_smul]
      simp_rw [h]
      have hscalar : Continuous (fun s : ℝ ↦ (RCLike.ofReal s : 𝕜) * t) :=
        RCLike.continuous_ofReal.mul continuous_const
      exact continuous_const.add (hscalar.smul continuous_const)
    exact JoinedIn.ofLine ht.continuousOn (by ext x; simp [transv_apply])
      (by simp) (by rintro _ ⟨s, _, rfl⟩; exact transv_preserves ha _ _)
  | one => exact JoinedIn.refl hone
  | mul f g hfm hgm hfp hgp =>
    have hc : Continuous (fun z : Module.End 𝕜 A ↦ f * z) :=
      compContinuous.comp (continuous_const.prodMk continuous_id)
    have hsub : (fun z : Module.End 𝕜 A ↦ f * z) '' S ⊆ S := by
      rintro _ ⟨z, hz, rfl⟩
      exact fun x y ↦
        (moves_preserves ha hfm (z x) (z y)).trans (hz x y)
    exact hfp.trans (by simpa using (hgp.map hc).mono hsub)

private def Anti {A B : Type*} [AddCommGroup A] [Module 𝕜 A] [AddCommGroup B] [Module 𝕜 B]
    (α : LinearMap.BilinForm 𝕜 A) (β : LinearMap.BilinForm 𝕜 B) :
    Set (B →ₗ[𝕜] A) :=
  {p | ∀ x y, α (p x) (p y) = -β x y}

private theorem antiPathConnected {A B : Type*} [AddCommGroup A] [Module 𝕜 A]
    [AddCommGroup B] [Module 𝕜 B] [FiniteDimensional 𝕜 A]
    {α : LinearMap.BilinForm 𝕜 A} {β : LinearMap.BilinForm 𝕜 B}
    (ha : α.IsAlt) (hn : α.Nondegenerate) (e : B ≃ₗ[𝕜] A)
    (he : e.toLinearMap ∈ Anti α β) : PathConnectedSpace (Anti α β) := by
  rw [← isPathConnected_iff_pathConnectedSpace]
  have hc : Continuous (fun f : Module.End 𝕜 A ↦ f.comp e.toLinearMap) :=
    compContinuous.comp (continuous_id.prodMk continuous_const)
  convert (isPathConnected_preserves ha hn).image hc using 1
  ext p
  constructor
  · intro hp
    refine ⟨p.comp e.symm.toLinearMap, ?_, by ext x; simp⟩
    intro x y
    change α (p (e.symm x)) (p (e.symm y)) = α x y
    exact (hp (e.symm x) (e.symm y)).trans (by simpa using (he (e.symm x) (e.symm y)).symm)
  · rintro ⟨f, hf, rfl⟩ x y
    exact (hf (e x) (e y)).trans (he x y)

section Graph

variable {U A B D V : Type*} [AddCommGroup U] [Module 𝕜 U]
  [AddCommGroup A] [Module 𝕜 A] [AddCommGroup B] [Module 𝕜 B]
  [AddCommGroup D] [Module 𝕜 D] [AddCommGroup V] [Module 𝕜 V]

private def graphInclusion (e : ((U × A) × (B × D)) ≃ₗ[𝕜] V)
    (F : (B × D) →ₗ[𝕜] (U × A)) : (B × D) →ₗ[𝕜] V :=
  e.toLinearMap.comp (F.prod LinearMap.id)

private theorem graphInclusion_apply (e : ((U × A) × (B × D)) ≃ₗ[𝕜] V)
    (F : (B × D) →ₗ[𝕜] (U × A)) (x : B × D) :
    graphInclusion e F x = e (F x, x) := rfl

private theorem graphInclusion_injective (e : ((U × A) × (B × D)) ≃ₗ[𝕜] V)
    (F : (B × D) →ₗ[𝕜] (U × A)) : Injective (graphInclusion e F) :=
  fun _ _ h ↦ congrArg Prod.snd (e.injective h)

private def blockForm (α : LinearMap.BilinForm 𝕜 A) (β : LinearMap.BilinForm 𝕜 B)
    (δ : LinearMap.BilinForm 𝕜 D) (j : U ≃ₗ[𝕜] Module.Dual 𝕜 D)
    (x y : (U × A) × (B × D)) : 𝕜 :=
  α x.1.2 y.1.2 + β x.2.1 y.2.1 + δ x.2.2 y.2.2 + j x.1.1 y.2.2 - j y.1.1 x.2.2

private def graphMap (α : LinearMap.BilinForm 𝕜 A) (δ : LinearMap.BilinForm 𝕜 D)
    (j : U ≃ₗ[𝕜] Module.Dual 𝕜 D) (p : B →ₗ[𝕜] A) (q : D →ₗ[𝕜] A)
    (s : LinearMap.BilinForm 𝕜 D) : (B × D) →ₗ[𝕜] (U × A) :=
  (j.symm.toLinearMap.comp ((-(α.compl₁₂ p q)).coprod
    ((2 : 𝕜)⁻¹ • (s + LinearMap.BilinForm.flipHom s - (α.compl₁₂ q q + δ))))).prod (p.coprod q)

private theorem graphMap_apply (α : LinearMap.BilinForm 𝕜 A) (δ : LinearMap.BilinForm 𝕜 D)
    (j : U ≃ₗ[𝕜] Module.Dual 𝕜 D) (p : B →ₗ[𝕜] A) (q : D →ₗ[𝕜] A)
    (s : LinearMap.BilinForm 𝕜 D) (x : B × D) :
    graphMap α δ j p q s x =
    (j.symm (-(α (p x.1)).comp q + (2 : 𝕜)⁻¹ •
      (s x.2 + LinearMap.BilinForm.flipHom s x.2 - ((α (q x.2)).comp q + δ x.2))),
      p x.1 + q x.2) := rfl

private theorem graphMap_isotropic {α : LinearMap.BilinForm 𝕜 A} {β : LinearMap.BilinForm 𝕜 B}
    {δ : LinearMap.BilinForm 𝕜 D} (j : U ≃ₗ[𝕜] Module.Dual 𝕜 D)
    (ha : α.IsAlt) (hd : δ.IsAlt) {p : B →ₗ[𝕜] A} (hp : p ∈ Anti α β)
    (q : D →ₗ[𝕜] A) (s : LinearMap.BilinForm 𝕜 D) (x y : B × D) :
    blockForm α β δ j (graphMap α δ j p q s x, x) (graphMap α δ j p q s y, y) = 0 := by
  simp only [blockForm, graphMap_apply, LinearEquiv.apply_symm_apply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, LinearMap.BilinForm.flip_apply, smul_eq_mul, map_add,
    hp x.1 y.1, ← ha.neg_eq (p y.1) (q x.2),
    ← ha.neg_eq (q x.2) (q y.2), ← hd.neg_eq x.2 y.2]
  ring

private theorem graphMap_covers {α : LinearMap.BilinForm 𝕜 A} {β : LinearMap.BilinForm 𝕜 B}
    {δ : LinearMap.BilinForm 𝕜 D} (j : U ≃ₗ[𝕜] Module.Dual 𝕜 D)
    (F : (B × D) →ₗ[𝕜] (U × A))
    (hF : ∀ x y, blockForm α β δ j (F x, x) (F y, y) = 0) :
    ∃ (p : B →ₗ[𝕜] A) (q : D →ₗ[𝕜] A) (s : LinearMap.BilinForm 𝕜 D),
      p ∈ Anti α β ∧ graphMap α δ j p q s = F := by
  let X := (LinearMap.fst 𝕜 U A).comp (F.comp (LinearMap.inl 𝕜 B D))
  let Y := (LinearMap.fst 𝕜 U A).comp (F.comp (LinearMap.inr 𝕜 B D))
  let p := (LinearMap.snd 𝕜 U A).comp (F.comp (LinearMap.inl 𝕜 B D))
  let q := (LinearMap.snd 𝕜 U A).comp (F.comp (LinearMap.inr 𝕜 B D))
  let H := α.compl₁₂ q q + δ
  let s := j.toLinearMap.comp Y + (2 : 𝕜)⁻¹ • H
  have hF₀ : ∀ x : B × D, F x = (X x.1 + Y x.2, p x.1 + q x.2) := by
    intro ⟨b, d⟩
    have h : (b, d) = (b, (0 : D)) + ((0 : B), d) := by simp
    rw [h, map_add]
    simp [X, Y, p, q]
    rfl
  have hp : p ∈ Anti α β := by
    intro b b'
    simpa [blockForm, hF₀, eq_neg_iff_add_eq_zero] using hF (b, 0) (b', 0)
  have hX : ∀ b d, j (X b) d = -α (p b) (q d) := by
    intro b d
    have hh := hF (b, 0) (0, d)
    simp [blockForm, hF₀] at hh
    linear_combination hh
  have hY : ∀ d d', H d d' + j (Y d) d' - j (Y d') d = 0 := by
    intro d d'
    simpa [H, blockForm, hF₀] using hF (0, d) (0, d')
  have hs : ∀ d d', s d d' + s d' d - H d d' = 2 * j (Y d) d' := by
    intro d d'
    change j (Y d) d' + (2 : 𝕜)⁻¹ * H d d' +
      (j (Y d') d + (2 : 𝕜)⁻¹ * H d' d) - H d d' = 2 * j (Y d) d'
    linear_combination -(1 / 2 : 𝕜) * hY d d' + (1 / 2 : 𝕜) * hY d' d
  refine ⟨p, q, s, hp, ?_⟩
  apply LinearMap.ext
  intro x
  rw [hF₀, graphMap_apply]
  congr 1
  apply j.injective
  apply LinearMap.ext
  intro d
  simp only [LinearEquiv.apply_symm_apply, map_add, LinearMap.add_apply, LinearMap.neg_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.BilinForm.flip_apply,
    smul_eq_mul, hX]
  change -α (p x.1) (q d) + (2 : 𝕜)⁻¹ * (s x.2 d + s d x.2 - H x.2 d) =
     -α (p x.1) (q d) + j (Y x.2) d
  rw [hs]
  ring

private theorem range_eq_span_basis {C : Type*} [AddCommGroup C] [Module 𝕜 C]
    {n : ℕ} (b : Module.Basis (Fin n) 𝕜 C) (f : C →ₗ[𝕜] V) :
    Submodule.span 𝕜 (Set.range (f ∘ b)) = LinearMap.range f := by
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq, LinearMap.range_eq_map]

open OMA.S_mo_278985 in
private theorem connected_of_graph_family [TopologicalSpace V]
    {C T : Type*} [AddCommGroup C] [Module 𝕜 C] [TopologicalSpace T] [PathConnectedSpace T]
    {n : ℕ} (b : Module.Basis (Fin n) 𝕜 C) {ω : LinearMap.BilinForm 𝕜 V}
    (K : Submodule 𝕜 V) (f : T → C →ₗ[𝕜] V)
    (hinj : ∀ t, Injective (f t)) (hcont : ∀ x, Continuous fun t ↦ f t x)
    (hiso : ∀ t x y, ω (f t x) (f t y) = 0)
    (htrans : ∀ t, LinearMap.range (f t) ⊓ K = ⊥)
    (hsurj : ∀ L : LagrangianGrassmannian n ω, L.val.val ⊓ K = ⊥ →
      ∃ t, LinearMap.range (f t) = L.val.val) :
    IsConnected ({L : LagrangianGrassmannian n ω | L.val.val ⊓ K ≠ ⊥}ᶜ) := by
  let frame (t : T) : {v : Fin n → V // LinearIndependent 𝕜 v} :=
    ⟨f t ∘ b, b.linearIndependent.map' (f t) (LinearMap.ker_eq_bot.mpr (hinj t))⟩
  have heq (t : T) : (spanOfFrame n (frame t)).val = LinearMap.range (f t) :=
    range_eq_span_basis b (f t)
  let plane (t : T) : LagrangianGrassmannian n ω :=
    ⟨spanOfFrame n (frame t), by
      rw [heq]
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      exact hiso t x y⟩
  have hc : Continuous plane := by
    apply continuous_induced_rng.mpr
    have hf : Continuous frame := continuous_induced_rng.mpr (continuous_pi fun i ↦ hcont (b i))
    have hs : Continuous (spanOfFrame (𝕜 := 𝕜) (V := V) n) := continuous_coinduced_rng
    exact hs.comp hf
  have hr : Set.range plane = ({L : LagrangianGrassmannian n ω | L.val.val ⊓ K ≠ ⊥}ᶜ) := by
    ext L
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    constructor
    · rintro ⟨t, rfl⟩
      change (spanOfFrame n (frame t)).val ⊓ K = ⊥
      rw [heq, htrans]
    · intro hL
      obtain ⟨t, ht⟩ := hsurj L hL
      refine ⟨t, Subtype.ext (Subtype.ext ?_)⟩
      exact (heq t).trans ht
  rw [← hr]
  exact (isPathConnected_range hc).isConnected

private theorem range_graph_transverse (e : ((U × A) × (B × D)) ≃ₗ[𝕜] V)
    (K : Submodule 𝕜 V) (hK : ∀ x, e x ∈ K ↔ x.2 = 0)
    (F : (B × D) →ₗ[𝕜] (U × A)) :
    LinearMap.range (graphInclusion e F) ⊓ K = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨y, rfl⟩ := hx.1
  have hz : y = 0 := (hK (F y, y)).mp hx.2
  simp [hz]

private theorem exists_graph [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 B]
    [FiniteDimensional 𝕜 D] (e : ((U × A) × (B × D)) ≃ₗ[𝕜] V)
    (K : Submodule 𝕜 V) (hK : ∀ x, e x ∈ K ↔ x.2 = 0)
    (L : Submodule 𝕜 V) (hL : L ⊓ K = ⊥)
    (hdim : Module.finrank 𝕜 L = Module.finrank 𝕜 (B × D)) :
    ∃ F : (B × D) →ₗ[𝕜] (U × A), LinearMap.range (graphInclusion e F) = L := by
  let proj := (LinearMap.snd 𝕜 (U × A) (B × D)).comp (e.symm.toLinearMap.comp L.subtype)
  have hi : Injective proj := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    have hxK : (x : V) ∈ K := by
      rw [← e.apply_symm_apply (x : V), hK]
      exact LinearMap.mem_ker.mp hx
    have hx₀ : (x : V) ∈ (⊥ : Submodule 𝕜 V) :=
      hL ▸ (show (x : V) ∈ L ⊓ K from ⟨x.property, hxK⟩)
    simpa using hx₀
  let E := LinearEquiv.ofInjectiveOfFinrankEq proj hi hdim
  let F := (LinearMap.fst 𝕜 (U × A) (B × D)).comp
    (e.symm.toLinearMap.comp (L.subtype.comp E.symm.toLinearMap))
  have hF (c : B × D) : graphInclusion e F c = (E.symm c : V) := by
    rw [graphInclusion_apply, ← e.apply_symm_apply (E.symm c : V)]
    apply congrArg e
    refine Prod.ext rfl ?_
    change c = E (E.symm c)
    simp
  refine ⟨F, ?_⟩
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    rw [hF]
    exact (E.symm c).property
  · intro hx
    exact ⟨E ⟨x, hx⟩, by rw [hF, E.symm_apply_apply]⟩

open OMA.S_mo_278985 in
private theorem connected_in_coordinates [TopologicalSpace V] [T2Space V]
    [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [FiniteDimensional 𝕜 V]
    [FiniteDimensional 𝕜 U] [FiniteDimensional 𝕜 A] [FiniteDimensional 𝕜 B]
    [FiniteDimensional 𝕜 D]
    {n : ℕ} {ω : LinearMap.BilinForm 𝕜 V} (K : Submodule 𝕜 V)
    (e : ((U × A) × (B × D)) ≃ₗ[𝕜] V) (hK : ∀ x, e x ∈ K ↔ x.2 = 0)
    (α : LinearMap.BilinForm 𝕜 A) (β : LinearMap.BilinForm 𝕜 B)
    (δ : LinearMap.BilinForm 𝕜 D) (j : U ≃ₗ[𝕜] Module.Dual 𝕜 D)
    (hω : ∀ x y, ω (e x) (e y) = blockForm α β δ j x y)
    (ha : α.IsAlt) (hn : α.Nondegenerate) (hd : δ.IsAlt)
    (anti : B ≃ₗ[𝕜] A) (hanti : anti.toLinearMap ∈ Anti α β)
    (hdim : Module.finrank 𝕜 (B × D) = n) :
    IsConnected ({L : LagrangianGrassmannian n ω | L.val.val ⊓ K ≠ ⊥}ᶜ) := by
  let : TopologicalSpace U := moduleTopology 𝕜 U
  let : TopologicalSpace A := moduleTopology 𝕜 A
  let : TopologicalSpace B := moduleTopology 𝕜 B
  let : TopologicalSpace D := moduleTopology 𝕜 D
  let : IsModuleTopology 𝕜 V := isModuleTopologyOfFiniteDimensional
  let Q := D →ₗ[𝕜] A
  let S := LinearMap.BilinForm 𝕜 D
  let T := Anti α β × Q × S
  let : PathConnectedSpace (Anti α β) := antiPathConnected ha hn anti hanti
  let : PathConnectedSpace Q := vectorPathConnected (𝕜 := 𝕜) Q
  let : PathConnectedSpace S := vectorPathConnected (𝕜 := 𝕜) S
  let E := graphInclusion e
  let f (t : T) := E (graphMap α δ j t.1.val t.2.1 t.2.2)
  refine connected_of_graph_family K f (b := Module.finBasisOfFinrankEq 𝕜 (B × D) hdim)
    (fun _ ↦ graphInclusion_injective _ _) ?_ ?_ (fun _ ↦ range_graph_transverse e K hK _) ?_
  · intro x
    have hp : Continuous (fun t : T ↦ t.1.val x.1) :=
      (evalContinuous x.1).comp (continuous_subtype_val.comp continuous_fst)
    have hq : Continuous (fun t : T ↦ t.2.1 x.2) :=
      (evalContinuous x.2).comp (continuous_fst.comp continuous_snd)
    have hs : Continuous (fun t : T ↦ t.2.2 x.2) :=
      (evalContinuous x.2).comp (continuous_snd.comp continuous_snd)
    let flipMap : S →ₗ[𝕜] S := (LinearMap.BilinForm.flipHom (R := 𝕜) (M := D)).toLinearMap
    have hflip := linearContinuous (𝕜 := 𝕜) (A := S) (B := S) flipMap
    have hsf : Continuous (fun t : T ↦ LinearMap.BilinForm.flipHom t.2.2 x.2) :=
      (evalContinuous x.2).comp (hflip.comp (continuous_snd.comp continuous_snd))
    have h₁ : Continuous (fun t : T ↦ (α (t.1.val x.1)).comp t.2.1) :=
      compContinuous.comp (((linearContinuous α).comp hp).prodMk
        (continuous_fst.comp continuous_snd))
    have h₂ : Continuous (fun t : T ↦ (α (t.2.1 x.2)).comp t.2.1) :=
      compContinuous.comp (((linearContinuous α).comp hq).prodMk
        (continuous_fst.comp continuous_snd))
    have : ContinuousAdd A := IsModuleTopology.toContinuousAdd 𝕜 A
    have : IsTopologicalAddGroup (Module.Dual 𝕜 D) := IsModuleTopology.topologicalAddGroup 𝕜 _
    have hu := (linearContinuous j.symm.toLinearMap).comp
      (h₁.neg.add ((continuous_const (y := (2 : 𝕜)⁻¹)).smul
        ((hs.add hsf).sub (h₂.add (continuous_const (y := δ x.2))))))
    simpa only [f, E, graphInclusion_apply, graphMap_apply, Function.comp_def,
      LinearEquiv.coe_coe, Pi.neg_apply, Pi.add_apply, Pi.smul_apply', Pi.sub_apply] using
      (linearContinuous e.toLinearMap).comp ((hu.prodMk (hp.add hq)).prodMk
        (continuous_const (y := x)))
  · intro t x y
    rw [show f t x = e (graphMap α δ j t.1.val t.2.1 t.2.2 x, x) from rfl,
        show f t y = e (graphMap α δ j t.1.val t.2.1 t.2.2 y, y) from rfl, hω]
    exact graphMap_isotropic j ha hd t.1.property _ _ _ _
  · intro L hL
    obtain ⟨F, hF⟩ := exists_graph e K hK L.val.val hL (L.val.property.trans hdim.symm)
    have hFω : ∀ x y, blockForm α β δ j (F x, x) (F y, y) = 0 := by
      intro x y
      rw [← hω]
      apply L.property
      · exact hF ▸ (show graphInclusion e F x ∈ LinearMap.range (graphInclusion e F) from ⟨x, rfl⟩)
      · exact hF ▸ (show graphInclusion e F y ∈ LinearMap.range (graphInclusion e F) from ⟨y, rfl⟩)
    obtain ⟨p, q, s, hp, heq⟩ := graphMap_covers j F hFω
    refine ⟨(⟨p, hp⟩, q, s), ?_⟩
    change LinearMap.range (graphInclusion e (graphMap α δ j p q s)) = _
    rwa [heq]

end Graph

section SymplecticForms

variable {V V' : Type*} [AddCommGroup V] [Module 𝕜 V]
  [AddCommGroup V'] [Module 𝕜 V']

private theorem nd_of_alt {ω : LinearMap.BilinForm 𝕜 V} (ha : ω.IsAlt)
    (h : ∀ x, (∀ y, ω x y = 0) → x = 0) : ω.Nondegenerate :=
  ⟨h, fun x hx ↦ h x fun y ↦ ha.eq_iff.mp (hx y)⟩

private theorem exists_pair {ω : LinearMap.BilinForm 𝕜 V} {W : Submodule 𝕜 V}
    (hW : ∀ x ∈ W, (∀ y ∈ W, ω x y = 0) → x = 0) (hbot : W ≠ ⊥) :
    ∃ e ∈ W, ∃ d ∈ W, ω e d = 1 := by
  classical
  obtain ⟨e, he, he₀⟩ : ∃ e ∈ W, e ≠ 0 := by
    by_contra! h
    exact hbot (bot_unique (fun x hx ↦ by simp [h x hx]))
  obtain ⟨d, hd, hed⟩ : ∃ d ∈ W, ω e d ≠ 0 := by
    by_contra! h
    exact he₀ (hW e he h)
  exact ⟨e, he, (ω e d)⁻¹ • d, W.smul_mem _ hd, by simp [hed]⟩

private def pairFill {ω : LinearMap.BilinForm 𝕜 V} {W : Submodule 𝕜 V}
    {e d : V} (he : e ∈ W) (hd : d ∈ W) :
    (𝕜 × 𝕜 × planeRest ω W e d) →ₗ[𝕜] W :=
  ((LinearMap.id : 𝕜 →ₗ[𝕜] 𝕜).smulRight ⟨e, he⟩).coprod
    (((LinearMap.id : 𝕜 →ₗ[𝕜] 𝕜).smulRight ⟨d, hd⟩).coprod
      (Submodule.inclusion inf_le_left))

private theorem pairFill_val {ω : LinearMap.BilinForm 𝕜 V} {W : Submodule 𝕜 V}
    {e d : V} (he : e ∈ W) (hd : d ∈ W) (x : 𝕜 × 𝕜 × planeRest ω W e d) :
    (pairFill he hd x : V) = x.1 • e + (x.2.1 • d + x.2.2) := rfl

private def pairEquiv {ω : LinearMap.BilinForm 𝕜 V} (ha : ω.IsAlt)
    {W : Submodule 𝕜 V} {e d : V} (he : e ∈ W) (hd : d ∈ W) (hed : ω e d = 1) :
    (𝕜 × 𝕜 × planeRest ω W e d) ≃ₗ[𝕜] W := by
  have hde : ω d e = -1 := by rw [← ha.neg_eq, hed]
  refine LinearEquiv.ofBijective (pairFill he hd) ⟨?_, ?_⟩
  · rintro ⟨s, t, z⟩ ⟨s', t', z'⟩ h
    have hz₁ : ω e z = 0 := z.property.2.1
    have hz₂ : ω z d = 0 := ha.eq_iff.mp z.property.2.2
    have hz₁' : ω e z' = 0 := z'.property.2.1
    have hz₂' : ω z' d = 0 := ha.eq_iff.mp z'.property.2.2
    have hv := congrArg (fun v : W ↦ (v : V)) h
    rw [pairFill_val, pairFill_val] at hv
    have hs := congrArg (fun v ↦ ω v d) hv
    have ht := congrArg (ω e) hv
    simp [hed, ha.self_eq_zero, hz₂, hz₂'] at hs
    simp [hed, ha.self_eq_zero, hz₁, hz₁'] at ht
    subst s'
    subst t'
    exact congrArg (fun z : planeRest ω W e d ↦ (s, t, z))
      (Subtype.ext (add_left_cancel (add_left_cancel hv)))
  · intro x
    refine ⟨(ω x d, ω e x, ⟨residual ω e d x, residual_mem ha he hd hed x.property⟩), ?_⟩
    apply Subtype.ext
    rw [pairFill_val]
    dsimp [residual]
    abel

private theorem pairEquiv_form {ω : LinearMap.BilinForm 𝕜 V} (ha : ω.IsAlt)
    {W : Submodule 𝕜 V} {e d : V} (he : e ∈ W) (hd : d ∈ W) (hed : ω e d = 1)
    (x y : 𝕜 × 𝕜 × planeRest ω W e d) :
    ω (pairEquiv ha he hd hed x) (pairEquiv ha he hd hed y) =
      x.1 * y.2.1 - x.2.1 * y.1 + ω x.2.2 y.2.2 := by
  have hde : ω d e = -1 := by rw [← ha.neg_eq, hed]
  have hxₑ : ω (x.2.2 : V) e = 0 := ha.eq_iff.mp x.2.2.property.2.1
  have hx_d : ω (x.2.2 : V) d = 0 := ha.eq_iff.mp x.2.2.property.2.2
  have hyₑ : ω e (y.2.2 : V) = 0 := y.2.2.property.2.1
  have hy_d : ω d (y.2.2 : V) = 0 := y.2.2.property.2.2
  change ω (pairFill he hd x) (pairFill he hd y) = _
  rw [pairFill_val, pairFill_val]
  simp [map_add, map_smul, ha.self_eq_zero, hde, hed, hxₑ, hx_d, hyₑ, hy_d]
  ring

private theorem subspace_isometry [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 V']
    {ω : LinearMap.BilinForm 𝕜 V} {ω' : LinearMap.BilinForm 𝕜 V'}
    (ha : ω.IsAlt) (ha' : ω'.IsAlt)
    (W : Submodule 𝕜 V) (W' : Submodule 𝕜 V')
    (hW : ∀ x ∈ W, (∀ y ∈ W, ω x y = 0) → x = 0)
    (hW' : ∀ x ∈ W', (∀ y ∈ W', ω' x y = 0) → x = 0)
    (hdim : Module.finrank 𝕜 W = Module.finrank 𝕜 W') :
    ∃ e : W ≃ₗ[𝕜] W', ∀ x y : W, ω' (e x) (e y) = ω x y := by
  classical
  induction hk : Module.finrank 𝕜 W using Nat.strong_induction_on generalizing W W' with
  | h k ih =>
    by_cases hbot : W = ⊥
    · subst W
      refine ⟨LinearEquiv.ofFinrankEq _ _ hdim, ?_⟩
      have hz : ∀ x : (⊥ : Submodule 𝕜 V), x = 0 := by
        intro x
        apply Subtype.ext
        exact x.property
      intro x y
      rw [hz x]
      simp
    have hbot' : W' ≠ ⊥ := by
      intro h
      apply hbot
      apply Submodule.finrank_eq_zero.mp
      rw [hdim, h, finrank_bot]
    obtain ⟨e, he, d, hd, hed⟩ := exists_pair hW hbot
    obtain ⟨e', he', d', hd', hed'⟩ := exists_pair hW' hbot'
    let U := planeRest ω W e d
    let U' := planeRest ω' W' e' d'
    let c : (𝕜 × 𝕜 × U) ≃ₗ[𝕜] W := pairEquiv ha he hd hed
    let c' : (𝕜 × 𝕜 × U') ≃ₗ[𝕜] W' := pairEquiv ha' he' hd' hed'
    have hc := c.finrank_eq
    have hc' := c'.finrank_eq
    simp only [Module.finrank_prod, Module.finrank_self] at hc hc'
    obtain ⟨f, hf⟩ := ih (Module.finrank 𝕜 U) (by omega)
      U U' (planeRest_nondegenerate ha hW he hd hed)
      (planeRest_nondegenerate ha' hW' he' hd' hed') (by omega) rfl
    let g := (LinearEquiv.refl 𝕜 𝕜).prodCongr ((LinearEquiv.refl 𝕜 𝕜).prodCongr f)
    refine ⟨c.symm.trans (g.trans c'), ?_⟩
    intro x y
    obtain ⟨a, rfl⟩ := c.surjective x
    obtain ⟨b, rfl⟩ := c.surjective y
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    change ω' (pairEquiv ha' he' hd' hed' (g a)) (pairEquiv ha' he' hd' hed' (g b)) =
      ω (pairEquiv ha he hd hed a) (pairEquiv ha he hd hed b)
    rw [pairEquiv_form, pairEquiv_form]
    change a.1 * b.2.1 - a.2.1 * b.1 + ω' (f a.2.2) (f b.2.2) =
      a.1 * b.2.1 - a.2.1 * b.1 + ω a.2.2 b.2.2
    rw [hf]

private theorem exists_anti [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 V']
    {α : LinearMap.BilinForm 𝕜 V} {β : LinearMap.BilinForm 𝕜 V'}
    (ha : α.IsAlt) (hb : β.IsAlt) (hna : α.Nondegenerate) (hnb : β.Nondegenerate)
    (h : Module.finrank 𝕜 V = Module.finrank 𝕜 V') :
    ∃ e : V' ≃ₗ[𝕜] V, e.toLinearMap ∈ Anti α β := by
  have hn : (-α).Nondegenerate := nd_of_alt ha.neg fun x hx ↦
    hna.1 x fun y ↦ by simpa using hx y
  obtain ⟨f, hf⟩ := subspace_isometry hb ha.neg ⊤ ⊤
    (fun x _ hx ↦ hnb.1 x fun y ↦ hx y trivial)
    (fun x _ hx ↦ hn.1 x fun y ↦ hx y trivial) (by simpa using h.symm)
  refine ⟨(Submodule.topEquiv : (⊤ : Submodule 𝕜 V') ≃ₗ[𝕜] V').symm.trans
    (f.trans Submodule.topEquiv), ?_⟩
  intro x y
  have hxy := hf ⟨x, trivial⟩ ⟨y, trivial⟩
  exact neg_eq_iff_eq_neg.mp hxy

end SymplecticForms

section AdaptedCoordinates

variable {V E : Type*} [AddCommGroup V] [Module 𝕜 V] [AddCommGroup E] [Module 𝕜 E]

private theorem orthogonal_split [FiniteDimensional 𝕜 E]
    {ω : LinearMap.BilinForm 𝕜 V} (ha : ω.IsAlt) (i : E →ₗ[𝕜] V)
    (hn : (ω.compl₁₂ i i).Nondegenerate) :
    ∃ (B : Submodule 𝕜 V) (f : (E × ↥B) ≃ₗ[𝕜] V),
      (∀ x : E × ↥B, f.toLinearMap x = i x.1 + x.2) ∧
      (∀ x : E, ∀ b : B, ω (i x) b = 0) := by
  let τ : LinearMap.BilinForm 𝕜 E := ω.compl₁₂ i i
  let p := (τ.toDual hn).symm.toLinearMap.comp (ω.compl₁₂ LinearMap.id i)
  have hp (x : E) : p (i x) = x := by
    apply (τ.toDual hn).injective
    change (τ.toDual hn) ((τ.toDual hn).symm (τ x)) = (τ.toDual hn) x
    exact (τ.toDual hn).apply_symm_apply _
  let B := LinearMap.ker p
  have hB (b : B) : p b = 0 := b.property
  let f := i.coprod B.subtype
  have hf (x : E × B) : f x = i x.1 + x.2 := rfl
  let e := LinearEquiv.ofBijective f ⟨by
    rintro ⟨x, b⟩ ⟨y, c⟩ h
    have hxy := congrArg p h
    simp only [hf, map_add, hp, hB, add_zero] at hxy
    subst y
    refine Prod.ext rfl (Subtype.ext ?_)
    exact add_left_cancel h
    , by
    intro v
    have hv : v - i (p v) ∈ B := by
      change p (v - i (p v)) = 0
      simp [hp]
    exact ⟨(p v, ⟨v - i (p v), hv⟩), by rw [hf]; dsimp; abel⟩⟩
  refine ⟨B, e, hf, fun x b ↦ ha.eq_iff.mp ?_⟩
  have h := congrArg (fun z ↦ (τ.toDual hn) z x) (hB b)
  change (τ.toDual hn) ((τ.toDual hn).symm ((ω.compl₁₂ LinearMap.id i) b)) x =
    (τ.toDual hn) 0 x at h
  simpa using h

open OMA.S_mo_278985 in
private theorem connected_transverse [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
    [ContinuousSMul 𝕜 V] [FiniteDimensional 𝕜 V]
    (n : ℕ) (ω : LinearMap.BilinForm 𝕜 V) (hV : Module.finrank 𝕜 V = 2 * n)
    (ha : ω.IsAlt) (hn : ω.Nondegenerate) (K : Submodule 𝕜 V)
    (hnK : Module.finrank 𝕜 K = n) :
    IsConnected ({L : LagrangianGrassmannian n ω | L.val.val ⊓ K ≠ ⊥}ᶜ) := by
  classical
  let U := (ω.restrict K).ker
  obtain ⟨A, hA⟩ := U.exists_isCompl
  obtain ⟨C, hC⟩ := K.exists_isCompl
  let eK := Submodule.prodEquivOfIsCompl U A hA
  let iu := K.subtype.comp U.subtype
  let ia := K.subtype.comp A.subtype
  let α : LinearMap.BilinForm 𝕜 A := ω.compl₁₂ ia ia
  have hαa : α.IsAlt := fun a ↦ ha.self_eq_zero (ia a)
  have huK (u : U) (k : K) : ω (iu u) k = 0 :=
    LinearMap.congr_fun (LinearMap.mem_ker.mp u.property) k
  have hαn : α.Nondegenerate := by
    apply nd_of_alt hαa
    intro a h
    have hr : (a : K) ∈ U := by
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro k
      obtain ⟨⟨u, a'⟩, rfl⟩ := eK.surjective k
      change ω (ia a) ((eK (u, a') : K) : V) = 0
      have he : ((eK (u, a') : K) : V) = iu u + ia a' := rfl
      have hau : ω (ia a) (iu u) = 0 := ha.eq_iff.mp (huK u a)
      rw [he, map_add, hau]
      exact zero_add _ |>.trans (h a')
    have hz : (a : K) ∈ (⊥ : Submodule 𝕜 K) :=
      hA.inf_eq_bot ▸ (show (a : K) ∈ U ⊓ A from ⟨hr, a.property⟩)
    apply Subtype.ext
    exact hz
  let D := Module.Dual 𝕜 U
  let j : U ≃ₗ[𝕜] Module.Dual 𝕜 D := Module.evalEquiv 𝕜 U
  let proj := (U.projectionOnto A hA).comp (K.projectionOnto C hC)
  let id := (ω.flip.toDual hn.flip).symm.toLinearMap.comp proj.dualMap
  have hid (d : D) (v : V) : ω v (id d) = d (proj v) := by
    change (ω.flip.toDual hn.flip) ((ω.flip.toDual hn.flip).symm (d.comp proj)) v = _
    rw [LinearEquiv.apply_symm_apply]
    rfl
  have hUD (u : U) (d : D) : ω (iu u) (id d) = d u := by
    rw [hid]
    change d (U.projectionOnto A hA (K.projectionOnto C hC ((u : K) : V))) = _
    simp only [Submodule.projectionOnto_apply_left]
  have hAD (a : A) (d : D) : ω (ia a) (id d) = 0 := by
    rw [hid]
    change d (U.projectionOnto A hA (K.projectionOnto C hC ((a : K) : V))) = 0
    rw [Submodule.projectionOnto_apply_left, Submodule.projectionOnto_apply_right, map_zero]
  let δ : LinearMap.BilinForm 𝕜 D := ω.compl₁₂ id id
  have hδa : δ.IsAlt := fun d ↦ ha.self_eq_zero (id d)
  let T := (U × A) × D
  let i : T →ₗ[𝕜] V := (iu.coprod ia).coprod id
  have hi (x : T) : i x = iu x.1.1 + ia x.1.2 + id x.2 := rfl
  have hUU (u v : U) : ω (iu u) (iu v) = 0 := huK u v
  have hUA (u : U) (a : A) : ω (iu u) (ia a) = 0 := huK u a
  have hAU (a : A) (u : U) : ω (ia a) (iu u) = 0 := ha.eq_iff.mp (hUA u a)
  have hDA (d : D) (a : A) : ω (id d) (ia a) = 0 := ha.eq_iff.mp (hAD a d)
  have hDU (d : D) (u : U) : ω (id d) (iu u) = -d u := by
    rw [← ha.neg_eq, hUD]
  have hT (x y : T) : ω (i x) (i y) =
      α x.1.2 y.1.2 + δ x.2 y.2 + y.2 x.1.1 - x.2 y.1.1 := by
    rw [hi, hi]
    simp only [map_add, LinearMap.add_apply, hUU, hUA, hAU, hAD, hDA, hUD, hDU,
      zero_add, add_zero]
    change -x.2 y.1.1 + α x.1.2 y.1.2 + (y.2 x.1.1 + δ x.2 y.2) = _
    ring
  have hTn : (ω.compl₁₂ i i).Nondegenerate := by
    apply nd_of_alt (fun x ↦ ha.self_eq_zero (i x))
    rintro ⟨⟨u, a⟩, d⟩ h
    simp only [LinearMap.compl₁₂_apply, hT] at h
    have hd₀ (v : U) : (0 : D) v = 0 := rfl
    have hdz : d = 0 := by
      apply LinearMap.ext
      intro v
      simpa [hd₀] using h ((v, 0), 0)
    have haz : a = 0 := hαn.1 a fun a' ↦ by simpa [hd₀] using h ((0, a'), 0)
    have huz : u = 0 := by
      apply j.injective
      apply LinearMap.ext
      intro d'
      change d' u = d' 0
      simpa [hdz] using h ((0, 0), d')
    rw [huz, haz, hdz]
    rfl
  obtain ⟨B, eT, heT, hTB⟩ := orthogonal_split ha i hTn
  let β := ω.restrict B
  have hβa : β.IsAlt := fun b ↦ ha.self_eq_zero (b : V)
  have hβn : β.Nondegenerate := by
    apply nd_of_alt hβa
    intro b h
    apply Subtype.ext
    apply hn.1
    intro v
    obtain ⟨⟨t, b'⟩, rfl⟩ := eT.surjective v
    change ω (b : V) (eT.toLinearMap (t, b')) = 0
    rw [heT, map_add, ha.eq_iff.mp (hTB t b)]
    exact zero_add _ |>.trans (h b')
  let e : ((U × A) × (B × D)) ≃ₗ[𝕜] V :=
    ((LinearEquiv.refl 𝕜 (U × A)).prodCongr (LinearEquiv.prodComm 𝕜 B D)).trans
      ((LinearEquiv.prodAssoc 𝕜 (U × A) D B).symm.trans eT)
  have he (x : (U × A) × (B × D)) :
      e x = i (x.1, x.2.2) + x.2.1 := heT _
  have heω (x y : (U × A) × (B × D)) :
      ω (e x) (e y) = blockForm α β δ j x y := by
    rw [he, he]
    simp only [map_add, LinearMap.add_apply, hTB, ha.eq_iff.mp (hTB (y.1, y.2.2) x.2.1),
      add_zero, zero_add, hT, blockForm]
    change (α x.1.2 y.1.2 + δ x.2.2 y.2.2 + y.2.2 x.1.1 - x.2.2 y.1.1) +
      β x.2.1 y.2.1 = _
    change _ = α x.1.2 y.1.2 + β x.2.1 y.2.1 + δ x.2.2 y.2.2 +
      y.2.2 x.1.1 - x.2.2 y.1.1
    ring
  have he₀ (x : U × A) : e (x, 0) = (eK x : V) := by
    rw [he, hi]
    change iu x.1 + ia x.2 + id 0 + ((0 : B) : V) = _
    simp only [map_zero, Submodule.coe_zero, add_zero]
    rfl
  have heK (x : (U × A) × (B × D)) : e x ∈ K ↔ x.2 = 0 := by
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := eK.surjective ⟨e x, hx⟩
      have h : e (y, 0) = e x := (he₀ y).trans (congrArg Subtype.val hy)
      exact (congrArg Prod.snd (e.injective h)).symm
    · intro hx
      rw [show x = (x.1, 0) from Prod.ext rfl hx, he₀]
      exact (eK x.1).property
  have hD : Module.finrank 𝕜 D = Module.finrank 𝕜 U := Subspace.dual_finrank_eq
  have hK' := eK.finrank_eq.trans hnK
  have hV' := e.finrank_eq.trans hV
  simp only [Module.finrank_prod] at hK' hV'
  have hAB : Module.finrank 𝕜 A = Module.finrank 𝕜 B := by omega
  have hdim : Module.finrank 𝕜 (B × D) = n := by
    rw [Module.finrank_prod]
    omega
  obtain ⟨a, haa⟩ := exists_anti hαa hβa hαn hβn hAB
  exact connected_in_coordinates K e heK α β δ j heω hαa hαn hδa a haa hdim

end AdaptedCoordinates

end OMA.Mo278985

theorem OMA.solution : type_of% @OMA.S_mo_278985.main := by
  intros
  apply OMA.Mo278985.connected_transverse <;> assumption
