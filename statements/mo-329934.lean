import Mathlib

/-!
# direct limit in locally convex modules and continuous map
[Source](https://mathoverflow.net/questions/329934)
-/

namespace OMA.S_mo_329934

noncomputable section

/-- The `ℝ`-module structure on `Module.DirectLimit G t` induced by `algebraMap ℝ A`. -/
def directLimitRealModule {A : Type} [Ring A] [Algebra ℝ A]
    {ι : Type} [Preorder ι] [DecidableEq ι]
    {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    (t : ∀ i j, i ≤ j → G i →ₗ[A] G j) :
    Module ℝ (Module.DirectLimit G t) :=
  Module.compHom (Module.DirectLimit G t) (algebraMap ℝ A)

/-- The TVS inductive limit topology on `Module.DirectLimit G t`: the finest
topological vector space topology over `ℝ` making all canonical maps
`Module.DirectLimit.of A ι G t i` continuous. -/
def tvsInductiveLimitTopology {A : Type} [Ring A] [Algebra ℝ A]
    {ι : Type} [Preorder ι] [DecidableEq ι]
    {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ i, TopologicalSpace (G i)]
    (t : ∀ i j, i ≤ j → G i →ₗ[A] G j) :
    TopologicalSpace (Module.DirectLimit G t) :=
  letI : Module ℝ (Module.DirectLimit G t) := directLimitRealModule t
  sInf {τ : TopologicalSpace (Module.DirectLimit G t) |
    @IsTopologicalAddGroup (Module.DirectLimit G t) τ _ ∧
    @ContinuousSMul ℝ (Module.DirectLimit G t) _ _ τ ∧
    ∀ i, @Continuous (G i) (Module.DirectLimit G t) _ τ (Module.DirectLimit.of A ι G t i)}

/-- The locally convex inductive limit topology on `Module.DirectLimit G t`: the finest
locally convex topological vector space topology over `ℝ` making all canonical maps
`Module.DirectLimit.of A ι G t i` continuous. -/
def lcInductiveLimitTopology {A : Type} [Ring A] [Algebra ℝ A]
    {ι : Type} [Preorder ι] [DecidableEq ι]
    {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ i, TopologicalSpace (G i)]
    (t : ∀ i j, i ≤ j → G i →ₗ[A] G j) :
    TopologicalSpace (Module.DirectLimit G t) :=
  letI : Module ℝ (Module.DirectLimit G t) := directLimitRealModule t
  sInf {τ : TopologicalSpace (Module.DirectLimit G t) |
    @IsTopologicalAddGroup (Module.DirectLimit G t) τ _ ∧
    @ContinuousSMul ℝ (Module.DirectLimit G t) _ _ τ ∧
    @LocallyConvexSpace ℝ (Module.DirectLimit G t) _ _ _ _ τ ∧
    ∀ i, @Continuous (G i) (Module.DirectLimit G t) _ τ (Module.DirectLimit.of A ι G t i)}

/-- The locally convex `A`-module inductive limit topology on `Module.DirectLimit G t`:
the finest locally convex `A`-module topology making all canonical maps
`Module.DirectLimit.of A ι G t i` continuous. -/
def lcmInductiveLimitTopology {A : Type} [Ring A] [Algebra ℝ A] [TopologicalSpace A]
    {ι : Type} [Preorder ι] [DecidableEq ι]
    {G : ι → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    [∀ i, TopologicalSpace (G i)]
    (t : ∀ i j, i ≤ j → G i →ₗ[A] G j) :
    TopologicalSpace (Module.DirectLimit G t) :=
  letI : Module ℝ (Module.DirectLimit G t) := directLimitRealModule t
  sInf {τ : TopologicalSpace (Module.DirectLimit G t) |
    @IsTopologicalAddGroup (Module.DirectLimit G t) τ _ ∧
    @ContinuousSMul ℝ (Module.DirectLimit G t) _ _ τ ∧
    @ContinuousSMul A (Module.DirectLimit G t) _ _ τ ∧
    @LocallyConvexSpace ℝ (Module.DirectLimit G t) _ _ _ _ τ ∧
    ∀ i, @Continuous (G i) (Module.DirectLimit G t) _ τ (Module.DirectLimit.of A ι G t i)}

theorem main :
    ∀ (A : Type) [Ring A] [Algebra ℝ A] [TopologicalSpace A] [IsTopologicalRing A]
      [ContinuousSMul ℝ A] [LocallyConvexSpace ℝ A]
      (ι : Type) [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] [DecidableEq ι]
      (B C D : ι → Type)
      [∀ i, AddCommGroup (B i)] [∀ i, Module A (B i)]
      [∀ i, Module ℝ (B i)] [∀ i, IsScalarTower ℝ A (B i)]
      [∀ i, TopologicalSpace (B i)] [∀ i, IsTopologicalAddGroup (B i)]
      [∀ i, ContinuousSMul ℝ (B i)] [∀ i, ContinuousSMul A (B i)]
      [∀ i, LocallyConvexSpace ℝ (B i)]
      [∀ i, AddCommGroup (C i)] [∀ i, Module A (C i)]
      [∀ i, Module ℝ (C i)] [∀ i, IsScalarTower ℝ A (C i)]
      [∀ i, TopologicalSpace (C i)] [∀ i, IsTopologicalAddGroup (C i)]
      [∀ i, ContinuousSMul ℝ (C i)] [∀ i, ContinuousSMul A (C i)]
      [∀ i, LocallyConvexSpace ℝ (C i)]
      [∀ i, AddCommGroup (D i)] [∀ i, Module A (D i)]
      [∀ i, Module ℝ (D i)] [∀ i, IsScalarTower ℝ A (D i)]
      [∀ i, TopologicalSpace (D i)] [∀ i, IsTopologicalAddGroup (D i)]
      [∀ i, ContinuousSMul ℝ (D i)] [∀ i, ContinuousSMul A (D i)]
      [∀ i, LocallyConvexSpace ℝ (D i)]
      (tB : ∀ i j, i ≤ j → B i →ₗ[A] B j)
      (tC : ∀ i j, i ≤ j → C i →ₗ[A] C j)
      (tD : ∀ i j, i ≤ j → D i →ₗ[A] D j)
      [DirectedSystem B (fun i j h => tB i j h)]
      [DirectedSystem C (fun i j h => tC i j h)]
      [DirectedSystem D (fun i j h => tD i j h)]
      (_htB_cont : ∀ i j h, Continuous (tB i j h))
      (_htC_cont : ∀ i j h, Continuous (tC i j h))
      (_htD_cont : ∀ i j h, Continuous (tD i j h))
      (f : ∀ i, B i →ₗ[A] C i) (g : ∀ i, C i →ₗ[A] D i)
      (_hf_cont : ∀ i, Continuous (f i)) (_hg_cont : ∀ i, Continuous (g i))
      (hf_comm : ∀ i j h, f j ∘ₗ tB i j h = tC i j h ∘ₗ f i)
      (hg_comm : ∀ i j h, g j ∘ₗ tC i j h = tD i j h ∘ₗ g i)
      (_hf_inj : ∀ i, Function.Injective (f i))
      (_hfg_exact : ∀ i, Function.Exact (f i) (g i))
      (_hg_surj : ∀ i, Function.Surjective (g i)),
      let f_lim := Module.DirectLimit.map f hf_comm
      let g_lim := Module.DirectLimit.map g hg_comm
      (Function.Injective f_lim ∧ Function.Exact f_lim g_lim ∧ Function.Surjective g_lim) ∧
      (@Continuous _ _ (tvsInductiveLimitTopology tB) (tvsInductiveLimitTopology tC) f_lim ∧
       @Continuous _ _ (tvsInductiveLimitTopology tC) (tvsInductiveLimitTopology tD) g_lim) ∧
      (@Continuous _ _ (lcInductiveLimitTopology tB) (lcInductiveLimitTopology tC) f_lim ∧
       @Continuous _ _ (lcInductiveLimitTopology tC) (lcInductiveLimitTopology tD) g_lim) ∧
      (@Continuous _ _ (lcmInductiveLimitTopology tB) (lcmInductiveLimitTopology tC) f_lim ∧
       @Continuous _ _ (lcmInductiveLimitTopology tC) (lcmInductiveLimitTopology tD) g_lim) := by
  sorry

end

end OMA.S_mo_329934
