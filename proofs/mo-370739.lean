import OMAStatements.S_mo_370739
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.TensorProduct
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Flat.Localization

open OMA.S_mo_370739

section Orders

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private theorem project_le_project {c : A} {L D : Submodule R A} (h : L ≤ D) :
    project c L ≤ project c D :=
  Submodule.map_mono h

private theorem complement_idempotent {c : A} (hc : IsCentralIdempotent c) :
    IsCentralIdempotent (1 - c) := by
  constructor
  · change (1 - c) * (1 - c) = 1 - c
    simp [sub_mul, mul_sub, hc.1.eq]
  · intro x
    show (1 - c) * x = x * (1 - c)
    rw [sub_mul, one_mul, mul_sub, mul_one, (hc.2 x).eq]

variable [Algebra ℚ A]

private theorem component_one : component (1 : A) = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro x
  exact ⟨x, one_mul x⟩

private theorem mem_component_iff {c x : A} (hc : IsIdempotentElem c) :
    x ∈ component c ↔ c * x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    change c * (c * y) = c * y
    rw [← mul_assoc, hc.eq]
  · intro hx
    exact ⟨x, hx⟩

private theorem project_span (c : A) (L : Submodule R A) :
    Submodule.span ℚ (project c L : Set A) =
      (Submodule.span ℚ (L : Set A)).map (LinearMap.mulLeft ℚ c) := by
  rw [Submodule.map_span]
  rfl

private theorem project_order {c : A} (hc : IsCentralIdempotent c)
    {D : Submodule R A} (hD : IsOrderIn 1 D) : IsOrderIn c (project c D) := by
  refine ⟨⟨1, hD.unit_mem, mul_one c⟩, ?_, hD.fg.map _, ?_⟩
  · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    refine ⟨x * y, hD.mul_mem hx hy, ?_⟩
    change c * (x * y) = (c * x) * (c * y)
    calc
      c * (x * y) = ((c * c) * x) * y := by rw [hc.1.eq, mul_assoc]
      _ = (c * (c * x)) * y := by rw [mul_assoc c c x]
      _ = (c * (x * c)) * y := congrArg (fun t => (c * t) * y) (hc.2 x).eq
      _ = (c * x) * (c * y) := by simp only [mul_assoc]
  · rw [project_span, hD.span_eq, component_one, Submodule.map_top]
    rfl

private theorem enlarge_order {c : A} (hc : IsCentralIdempotent c)
    {D L : Submodule R A} (hD : IsOrderIn 1 D) (hL : IsOrderIn c L)
    (hle : project c D ≤ L) :
    IsOrderIn 1 (L ⊔ project (1 - c) D) ∧ D ≤ L ⊔ project (1 - c) D := by
  have hcomp := project_order (complement_idempotent hc) hD
  have hDE : D ≤ L ⊔ project (1 - c) D := by
    intro x hx
    refine Submodule.mem_sup.mpr ⟨c * x, hle ⟨x, hx, rfl⟩, (1 - c) * x, ⟨x, hx, rfl⟩, ?_⟩
    rw [sub_mul, one_mul, add_sub_cancel]
  have fixed {x : A} (hx : x ∈ L) : c * x = x :=
    (mem_component_iff hc.1).mp (hL.span_eq ▸ Submodule.subset_span hx)
  have zero_left {x y : A} (hx : x ∈ L) (hy : y ∈ project (1 - c) D) : x * y = 0 := by
    obtain ⟨z, _, rfl⟩ := hy
    change x * ((1 - c) * z) = 0
    have hz : x * (1 - c) = 0 := by
      rw [mul_sub, mul_one, ← (hc.2 x).eq, fixed hx, sub_self]
    rw [← mul_assoc, hz, zero_mul]
  have zero_right {x y : A} (hx : x ∈ L) (hy : y ∈ project (1 - c) D) : y * x = 0 := by
    obtain ⟨z, _, rfl⟩ := hy
    change ((1 - c) * z) * x = 0
    have hz : (1 - c) * x = 0 := by
      rw [sub_mul, one_mul, fixed hx, sub_self]
    rw [((complement_idempotent hc).2 z).eq, mul_assoc, hz, mul_zero]
  refine ⟨⟨hDE hD.unit_mem, ?_, hL.fg.sup hcomp.fg, ?_⟩, hDE⟩
  · intro a b ha hb
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hb
    refine Submodule.mem_sup.mpr ⟨x * u, hL.mul_mem hx hu, y * v, hcomp.mul_mem hy hv, ?_⟩
    simp only [add_mul, mul_add, zero_left hx hv, zero_right hu hy, add_zero, zero_add]
  · rw [component_one]
    apply top_unique
    rw [← component_one (A := A), ← hD.span_eq]
    exact Submodule.span_mono hDE

private theorem maximal_iff_no_enlargement {c : A} (hc : IsCentralIdempotent c)
    {B : Submodule R A} (hB : IsOrderIn 1 B) :
    IsMaximalOrderIn c (project c B) ↔
      ∀ D : Submodule R A, IsOrderIn 1 D → B ≤ D → project c D ≤ project c B := by
  constructor
  · intro h D hD hBD
    exact h.2 _ (project_order hc hD) (project_le_project hBD)
  · intro h
    refine ⟨project_order hc hB, ?_⟩
    intro M hM hle
    obtain ⟨hE, hBE⟩ := enlarge_order hc hB hM hle
    intro x hx
    have hfix : c * x = x :=
      (mem_component_iff hc.1).mp (hM.span_eq ▸ Submodule.subset_span hx)
    exact h _ hE hBE ⟨x, Submodule.mem_sup_left hx, hfix⟩

private theorem maximal_project_iff {c : A} (hc : IsCentralIdempotent c)
    {B D : Submodule R A} (hD : IsMaximalOrderIn 1 D) (hBD : B ≤ D) :
    IsMaximalOrderIn c (project c B) ↔ project c B = project c D := by
  have hprojD := project_order hc hD.1
  constructor
  · intro h
    have hle := project_le_project (c := c) hBD
    exact le_antisymm hle (h.2 _ hprojD hle)
  · intro heq
    rw [heq]
    refine ⟨hprojD, ?_⟩
    intro M hM hle
    obtain ⟨hE, hDE⟩ := enlarge_order hc hD.1 hM hle
    have hED := hD.2 _ hE hDE
    intro x hx
    have hxD : x ∈ D := hED (Submodule.mem_sup_left hx)
    have hfix : c * x = x :=
      (mem_component_iff hc.1).mp (hM.span_eq ▸ Submodule.subset_span hx)
    exact ⟨x, hxD, hfix⟩

private theorem project_whole_iff {c : A} (hc : IsCentralIdempotent c)
    {B : Submodule R A} (hB : IsOrderIn 1 B) :
    IsOrderIn 1 (project c B) ↔ c = 1 := by
  constructor
  · intro h
    obtain ⟨x, _, hx⟩ := h.unit_mem
    have hmem : (1 : A) ∈ component c := ⟨x, hx⟩
    simpa only [mul_one] using (mem_component_iff hc.1).mp hmem
  · rintro rfl
    have hOne : IsCentralIdempotent (1 : A) :=
      ⟨by simp [IsIdempotentElem], fun x => Commute.one_left x⟩
    exact project_order hOne hB

end Orders

private theorem localizedGroupRing_order (Γ : Type*) [Group Γ] [Finite Γ]
    (p : ℕ) [Fact p.Prime] : IsOrderIn 1 (localizedGroupRing p Γ) := by
  classical
  refine ⟨Submodule.subset_span ⟨1, rfl⟩, ?_, Submodule.fg_span (Set.finite_range _), ?_⟩
  · intro x y hx hy
    unfold localizedGroupRing at hx hy ⊢
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem x y hx hy =>
      obtain ⟨g, rfl⟩ := hx
      obtain ⟨h, rfl⟩ := hy
      rw [MonoidAlgebra.single_mul_single, one_mul]
      exact Submodule.subset_span (Set.mem_range_self (g * h))
    | zero_left y hy => rw [zero_mul]; exact Submodule.zero_mem _
    | zero_right x hx => rw [mul_zero]; exact Submodule.zero_mem _
    | add_left x y z hx hy hz ihx ihy => rw [add_mul]; exact Submodule.add_mem _ ihx ihy
    | add_right x y z hx hy hz ihy ihz => rw [mul_add]; exact Submodule.add_mem _ ihy ihz
    | smul_left r x y hx hy ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ih
    | smul_right r x y hx hy ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih
  · rw [component_one, localizedGroupRing, Submodule.span_span_of_tower]
    exact (MonoidAlgebra.basis Γ ℚ).span_eq

theorem OMA.solution : type_of% @OMA.S_mo_370739.main := by
  intro Γ _ _ p _ e c _ hc
  dsimp only
  let R := ↥(localIntegers p)
  let A := MonoidAlgebra ℚ Γ
  let B := localizedGroupRing p Γ
  let L := project c B
  have : Module.Flat R ℚ := IsLocalization.flat ℚ (nonZeroDivisors R)
  have hB : IsOrderIn 1 B := localizedGroupRing_order Γ p
  have hL : IsOrderIn c L := project_order hc.2.1 hB
  let equiv := (L.tensorEquivSpan ℚ).trans (LinearEquiv.ofEq _ _ hL.span_eq)
  refine ⟨hL, ⟨equiv⟩, ?_, project_whole_iff hc.2.1 hB,
    maximal_iff_no_enlargement hc.2.1 hB, ?_⟩
  · have hdim : Module.finrank ℚ A = Nat.card Γ :=
      Module.finrank_eq_nat_card_basis (MonoidAlgebra.basis Γ ℚ)
    rw [equiv.finrank_eq, ← hdim]
    have : FiniteDimensional ℚ A :=
      Module.Finite.of_basis (MonoidAlgebra.basis Γ ℚ)
    constructor
    · intro h h1
      subst c
      rw [component_one, finrank_top] at h
      exact (lt_irrefl _ h)
    · intro h
      apply Submodule.finrank_lt
      intro htop
      have hmem : (1 : A) ∈ component c := htop ▸ Submodule.mem_top
      exact h (by simpa only [mul_one] using (mem_component_iff hc.2.1.1).mp hmem)
  · intro D hD hBD
    exact maximal_project_iff hc.2.1 hD hBD
