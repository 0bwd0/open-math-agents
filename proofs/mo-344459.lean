import OMAStatements.S_mo_344459
import Mathlib

open Set Function

namespace OMA.S_mo_344459

theorem w292_approx {X : Type*} [MetricSpace X] (S' : Set (X → X)) (K : NNReal) (hK : K < 1)
    (hL : ∀ f ∈ S', LipschitzWith K f) (D : Set X) (hDb : Bornology.IsBounded D)
    (hD : D ⊆ advance S' D) (E : ℕ → Set X) (hE0 : (E 0).Nonempty)
    (hE : ∀ n, ∀ f ∈ S', f '' E n ⊆ E (n+1)) : D ⊆ closure (⋃ n, E n) := by
  obtain ⟨a0, ha0⟩ := hE0
  obtain ⟨M, hM⟩ := hDb.subset_closedBall a0
  have key : ∀ n : ℕ, ∀ x ∈ D, ∃ a ∈ E n, dist x a ≤ (K:ℝ)^n * M := by
    intro n
    induction n with
    | zero => intro x hx; exact ⟨a0, ha0, by simpa using hM hx⟩
    | succ n ih =>
      intro x hx
      have hx' := hD hx
      simp only [advance, Set.mem_iUnion, Set.mem_image] at hx'
      obtain ⟨f, hf, y, hy, rfl⟩ := hx'
      obtain ⟨a, ha, hya⟩ := ih y hy
      refine ⟨f a, hE n f hf ⟨a, ha, rfl⟩, ?_⟩
      calc dist (f y) (f a) ≤ K * dist y a := (hL f hf).dist_le_mul y a
        _ ≤ K * ((K:ℝ)^n * M) := mul_le_mul_of_nonneg_left hya K.2
        _ = (K:ℝ)^(n+1) * M := by ring
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  have ht : Filter.Tendsto (fun n : ℕ => (K:ℝ)^n * M) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one K.2 (by exact_mod_cast hK)).mul_const M
    simpa using this
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  obtain ⟨a, ha, hxa⟩ := key n x hx
  exact ⟨a, Set.mem_iUnion.2 ⟨n, ha⟩, lt_of_le_of_lt hxa hn⟩

theorem w292_unifK {X : Type*} [MetricSpace X] (U : Set (X → X)) (hU : U.Finite)
    (h : ∀ f ∈ U, ∃ k : NNReal, ContractingWith k f) :
    ∃ K : NNReal, K < 1 ∧ ∀ f ∈ U, LipschitzWith K f := by
  classical
  choose! k hk using h
  refine ⟨hU.toFinset.sup k, ?_, ?_⟩
  · rw [Finset.sup_lt_iff (by norm_num)]
    intro f hf
    exact (hk f (hU.mem_toFinset.1 hf)).1
  · intro f hf
    exact (hk f hf).2.weaken (Finset.le_sup (f := k) (hU.mem_toFinset.2 hf))

theorem w292_mem_adv {X : Type*} (S : Set (X → X)) (K : Set X) (f : X → X) (hf : f ∈ S) :
    f '' K ⊆ advance S K := by
  intro y hy
  simp only [advance, Set.mem_iUnion]
  exact ⟨f, hf, hy⟩

theorem w292_mono {X : Type*} (S : Set (X → X)) (K L : Set X) (h : K ⊆ L) :
    advance S K ⊆ advance S L := by
  intro y hy
  simp only [advance, Set.mem_iUnion] at hy ⊢
  obtain ⟨f, hf, hy⟩ := hy
  exact ⟨f, hf, Set.image_mono h hy⟩

theorem w292_sub {X : Type*} [MetricSpace X] (S' U : Set (X → X)) (hsub : S' ⊆ U)
    (K : NNReal) (hK : K < 1) (hL : ∀ f ∈ U, LipschitzWith K f) (D A : Set X)
    (hD : IsAttractor S' D) (hA : IsAttractor U A) : D ⊆ A := by
  have := w292_approx S' K hK (fun f hf => hL f (hsub hf)) D hD.2.1.isBounded hD.2.2.symm.subset
    (fun _ => A) hA.1 (fun n f hf => by
      have h1 := w292_mem_adv U A f (hsub hf)
      rw [hA.2.2] at h1
      exact h1)
  rw [Set.iUnion_const, hA.2.1.isClosed.closure_eq] at this
  exact this

end OMA.S_mo_344459

theorem OMA.solution : type_of% @OMA.S_mo_344459.main := by
  intro X _ _ S T A B C hS hT hc hA hB hC
  obtain ⟨K, hK, hL⟩ := OMA.S_mo_344459.w292_unifK (S ∪ T) (hS.union hT) hc
  have hAC := OMA.S_mo_344459.w292_sub S (S ∪ T) Set.subset_union_left K hK hL A C hA hC
  have hBC := OMA.S_mo_344459.w292_sub T (S ∪ T) Set.subset_union_right K hK hL B C hB hC
  have hLS : ∀ f ∈ S, LipschitzWith K f := fun f hf => hL f (Or.inl hf)
  have hLT : ∀ f ∈ T, LipschitzWith K f := fun f hf => hL f (Or.inr hf)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · apply OMA.S_mo_344459.w292_approx (S ∪ T) K hK hL C hC.2.1.isBounded hC.2.2.symm.subset
      · exact hA.1.mono Set.subset_union_left
      · intro n f hf
        rw [Function.iterate_succ_apply']
        exact OMA.S_mo_344459.w292_mem_adv _ _ f hf
    · apply closure_minimal _ hC.2.1.isClosed
      apply Set.iUnion_subset
      intro n
      induction n with
      | zero => exact Set.union_subset hAC hBC
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact (OMA.S_mo_344459.w292_mono _ _ _ ih).trans hC.2.2.subset
  · intro D hD
    exact Set.subset_inter
      (OMA.S_mo_344459.w292_sub (S ∩ T) S Set.inter_subset_left K hK hLS D A hD hA)
      (OMA.S_mo_344459.w292_sub (S ∩ T) T Set.inter_subset_right K hK hLT D B hD hB)
  · intro D hD
    exact OMA.S_mo_344459.w292_sub (S \ T) S Set.sdiff_subset K hK hLS D A hD hA
  · intro D hD
    exact OMA.S_mo_344459.w292_sub (T \ S) T Set.sdiff_subset K hK hLT D B hD hB
