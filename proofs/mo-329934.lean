import OMAStatements.S_mo_329934
import Mathlib

open OMA.S_mo_329934

private noncomputable def directLimitRealLinearMap {A : Type} [Ring A] [Algebra ℝ A]
    {ι : Type} [Preorder ι] [DecidableEq ι]
    {B C : ι → Type} [∀ i, AddCommGroup (B i)] [∀ i, Module A (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module A (C i)]
    {tB : ∀ i j, i ≤ j → B i →ₗ[A] B j}
    {tC : ∀ i j, i ≤ j → C i →ₗ[A] C j}
    (φ : Module.DirectLimit B tB →ₗ[A] Module.DirectLimit C tC) :
    @LinearMap ℝ ℝ _ _ (RingHom.id ℝ)
      (Module.DirectLimit B tB) (Module.DirectLimit C tC) _ _
      (directLimitRealModule tB) (directLimitRealModule tC) :=
  letI : Module ℝ (Module.DirectLimit B tB) := directLimitRealModule tB
  letI : Module ℝ (Module.DirectLimit C tC) := directLimitRealModule tC
  { toFun := φ
    map_add' := φ.map_add
    map_smul' := fun r x => φ.map_smul (algebraMap ℝ A r) x }

private lemma continuous_of_sInf {X Y : Type} [tX : TopologicalSpace X]
    {S : Set (TopologicalSpace Y)} {f : X → Y}
    (hS : ∀ τ ∈ S, @Continuous X Y tX τ f) :
    @Continuous X Y tX (sInf S) f := by
  rw [continuous_iff_coinduced_le]
  exact le_sInf fun τ hτ => (continuous_iff_coinduced_le).mp (hS τ hτ)

private lemma continuous_map_tvs {A : Type} [Ring A] [Algebra ℝ A]
    {ι : Type} [Preorder ι] [DecidableEq ι]
    {B C : ι → Type}
    [∀ i, AddCommGroup (B i)] [∀ i, Module A (B i)] [∀ i, TopologicalSpace (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module A (C i)] [∀ i, TopologicalSpace (C i)]
    {tB : ∀ i j, i ≤ j → B i →ₗ[A] B j}
    {tC : ∀ i j, i ≤ j → C i →ₗ[A] C j}
    (f : ∀ i, B i →ₗ[A] C i)
    (hf_cont : ∀ i, Continuous (f i))
    (hf_comm : ∀ i j h, f j ∘ₗ tB i j h = tC i j h ∘ₗ f i) :
    @Continuous _ _ (tvsInductiveLimitTopology tB) (tvsInductiveLimitTopology tC)
      (Module.DirectLimit.map f hf_comm) := by
  let _ : Module ℝ (Module.DirectLimit B tB) := directLimitRealModule tB
  let _ : Module ℝ (Module.DirectLimit C tC) := directLimitRealModule tC
  let _ : TopologicalSpace (Module.DirectLimit C tC) := tvsInductiveLimitTopology tC
  let f_lim := Module.DirectLimit.map f hf_comm
  have _ : IsTopologicalAddGroup (Module.DirectLimit C tC) :=
    topologicalAddGroup_sInf (fun τ hτ => hτ.1)
  have _ : ContinuousSMul ℝ (Module.DirectLimit C tC) :=
    continuousSMul_sInf (fun τ hτ => hτ.2.1)
  have hC_of : ∀ i, Continuous (Module.DirectLimit.of A ι C tC i) :=
    fun i => continuous_of_sInf (fun τ hτ => hτ.2.2 i)
  rw [continuous_iff_le_induced]
  refine sInf_le ⟨?_, ?_, ?_⟩
  · exact topologicalAddGroup_induced f_lim
  · exact ContinuousSMul.induced (directLimitRealLinearMap f_lim)
  · intro i
    rw [continuous_induced_rng]
    have hcomp : (f_lim ∘ Module.DirectLimit.of A ι B tB i) =
        (Module.DirectLimit.of A ι C tC i ∘ f i) := by
      funext x
      exact Module.DirectLimit.map_apply_of f hf_comm x
    rw [hcomp]
    exact (hC_of i).comp (hf_cont i)

private lemma continuous_map_lc {A : Type} [Ring A] [Algebra ℝ A]
    {ι : Type} [Preorder ι] [DecidableEq ι]
    {B C : ι → Type}
    [∀ i, AddCommGroup (B i)] [∀ i, Module A (B i)] [∀ i, TopologicalSpace (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module A (C i)] [∀ i, TopologicalSpace (C i)]
    {tB : ∀ i j, i ≤ j → B i →ₗ[A] B j}
    {tC : ∀ i j, i ≤ j → C i →ₗ[A] C j}
    (f : ∀ i, B i →ₗ[A] C i)
    (hf_cont : ∀ i, Continuous (f i))
    (hf_comm : ∀ i j h, f j ∘ₗ tB i j h = tC i j h ∘ₗ f i) :
    @Continuous _ _ (lcInductiveLimitTopology tB) (lcInductiveLimitTopology tC)
      (Module.DirectLimit.map f hf_comm) := by
  let _ : Module ℝ (Module.DirectLimit B tB) := directLimitRealModule tB
  let _ : Module ℝ (Module.DirectLimit C tC) := directLimitRealModule tC
  let _ : TopologicalSpace (Module.DirectLimit C tC) := lcInductiveLimitTopology tC
  let f_lim := Module.DirectLimit.map f hf_comm
  have _ : IsTopologicalAddGroup (Module.DirectLimit C tC) :=
    topologicalAddGroup_sInf (fun τ hτ => hτ.1)
  have _ : ContinuousSMul ℝ (Module.DirectLimit C tC) :=
    continuousSMul_sInf (fun τ hτ => hτ.2.1)
  have _ : LocallyConvexSpace ℝ (Module.DirectLimit C tC) :=
    LocallyConvexSpace.sInf (fun τ hτ => hτ.2.2.1)
  have hC_of : ∀ i, Continuous (Module.DirectLimit.of A ι C tC i) :=
    fun i => continuous_of_sInf (fun τ hτ => hτ.2.2.2 i)
  rw [continuous_iff_le_induced]
  refine sInf_le ⟨?_, ?_, ?_, ?_⟩
  · exact topologicalAddGroup_induced f_lim
  · exact ContinuousSMul.induced (directLimitRealLinearMap f_lim)
  · exact LocallyConvexSpace.induced (directLimitRealLinearMap f_lim)
  · intro i
    rw [continuous_induced_rng]
    have hcomp : (f_lim ∘ Module.DirectLimit.of A ι B tB i) =
        (Module.DirectLimit.of A ι C tC i ∘ f i) := by
      funext x
      exact Module.DirectLimit.map_apply_of f hf_comm x
    rw [hcomp]
    exact (hC_of i).comp (hf_cont i)

private lemma continuous_map_lcm {A : Type} [Ring A] [Algebra ℝ A] [TopologicalSpace A]
    {ι : Type} [Preorder ι] [DecidableEq ι]
    {B C : ι → Type}
    [∀ i, AddCommGroup (B i)] [∀ i, Module A (B i)] [∀ i, TopologicalSpace (B i)]
    [∀ i, AddCommGroup (C i)] [∀ i, Module A (C i)] [∀ i, TopologicalSpace (C i)]
    {tB : ∀ i j, i ≤ j → B i →ₗ[A] B j}
    {tC : ∀ i j, i ≤ j → C i →ₗ[A] C j}
    (f : ∀ i, B i →ₗ[A] C i)
    (hf_cont : ∀ i, Continuous (f i))
    (hf_comm : ∀ i j h, f j ∘ₗ tB i j h = tC i j h ∘ₗ f i) :
    @Continuous _ _ (lcmInductiveLimitTopology tB) (lcmInductiveLimitTopology tC)
      (Module.DirectLimit.map f hf_comm) := by
  let _ : Module ℝ (Module.DirectLimit B tB) := directLimitRealModule tB
  let _ : Module ℝ (Module.DirectLimit C tC) := directLimitRealModule tC
  let _ : TopologicalSpace (Module.DirectLimit C tC) := lcmInductiveLimitTopology tC
  let f_lim := Module.DirectLimit.map f hf_comm
  have _ : IsTopologicalAddGroup (Module.DirectLimit C tC) :=
    topologicalAddGroup_sInf (fun τ hτ => hτ.1)
  have _ : ContinuousSMul ℝ (Module.DirectLimit C tC) :=
    continuousSMul_sInf (fun τ hτ => hτ.2.1)
  have _ : ContinuousSMul A (Module.DirectLimit C tC) :=
    continuousSMul_sInf (fun τ hτ => hτ.2.2.1)
  have _ : LocallyConvexSpace ℝ (Module.DirectLimit C tC) :=
    LocallyConvexSpace.sInf (fun τ hτ => hτ.2.2.2.1)
  have hC_of : ∀ i, Continuous (Module.DirectLimit.of A ι C tC i) :=
    fun i => continuous_of_sInf (fun τ hτ => hτ.2.2.2.2 i)
  rw [continuous_iff_le_induced]
  refine sInf_le ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact topologicalAddGroup_induced f_lim
  · exact ContinuousSMul.induced (directLimitRealLinearMap f_lim)
  · exact ContinuousSMul.induced f_lim
  · exact LocallyConvexSpace.induced (directLimitRealLinearMap f_lim)
  · intro i
    rw [continuous_induced_rng]
    have hcomp : (f_lim ∘ Module.DirectLimit.of A ι B tB i) =
        (Module.DirectLimit.of A ι C tC i ∘ f i) := by
      funext x
      exact Module.DirectLimit.map_apply_of f hf_comm x
    rw [hcomp]
    exact (hC_of i).comp (hf_cont i)

theorem OMA.solution : type_of% @OMA.S_mo_329934.main := by
  intro A _ _ _ _ _ _ ι _ _ _ _ B C D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    tB tC tD _ _ _ _htB_cont _htC_cont _htD_cont f g hf_cont hg_cont hf_comm hg_comm
    hf_inj hfg_exact hg_surj
  dsimp only
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨i, b, rfl⟩ := Module.DirectLimit.exists_of x
    rw [Module.DirectLimit.map_apply_of] at hx
    obtain ⟨j, hij, h0⟩ := Module.DirectLimit.of.zero_exact hx
    have hcomm : f j (tB i j hij b) = tC i j hij (f i b) :=
      LinearMap.congr_fun (hf_comm i j hij) b
    have hb0 : tB i j hij b = 0 := hf_inj j (by rw [hcomm, h0, map_zero])
    rw [← Module.DirectLimit.of_f (hij := hij), hb0, map_zero]
  · intro c
    constructor
    · intro hc
      obtain ⟨i, ci, rfl⟩ := Module.DirectLimit.exists_of c
      rw [Module.DirectLimit.map_apply_of] at hc
      obtain ⟨j, hij, h0⟩ := Module.DirectLimit.of.zero_exact hc
      have hcomm : g j (tC i j hij ci) = tD i j hij (g i ci) :=
        LinearMap.congr_fun (hg_comm i j hij) ci
      have hgj : g j (tC i j hij ci) = 0 := by rw [hcomm, h0]
      obtain ⟨bj, hbj⟩ := (hfg_exact j (tC i j hij ci)).mp hgj
      exact ⟨Module.DirectLimit.of A ι B tB j bj, by
        rw [Module.DirectLimit.map_apply_of, hbj, Module.DirectLimit.of_f]⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨i, bi, rfl⟩ := Module.DirectLimit.exists_of b
      rw [Module.DirectLimit.map_apply_of, Module.DirectLimit.map_apply_of]
      have h0 : g i (f i bi) = 0 := (hfg_exact i (f i bi)).mpr ⟨bi, rfl⟩
      rw [h0, map_zero]
  · intro d
    obtain ⟨i, di, rfl⟩ := Module.DirectLimit.exists_of d
    obtain ⟨ci, hci⟩ := hg_surj i di
    exact ⟨Module.DirectLimit.of A ι C tC i ci, by
      rw [Module.DirectLimit.map_apply_of, hci]⟩
  · exact continuous_map_tvs f hf_cont hf_comm
  · exact continuous_map_tvs g hg_cont hg_comm
  · exact continuous_map_lc f hf_cont hf_comm
  · exact continuous_map_lc g hg_cont hg_comm
  · exact continuous_map_lcm f hf_cont hf_comm
  · exact continuous_map_lcm g hg_cont hg_comm
