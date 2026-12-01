import OMAStatements.S_mo_468328
import Mathlib

open OMA.S_mo_468328
open scoped InnerProductSpace

section Helpers

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V] {N : ℕ} (A : Fin N → Module.End 𝕜 V)

private noncomputable def prodAdj (l : List (Fin N)) : Module.End 𝕜 V :=
  (l.map (fun i => LinearMap.adjoint (A i))).prod

omit [FiniteDimensional 𝕜 V] in
private lemma op_mul_self_eq_zero
    (hAA : ∀ i j, A i * A j + A j * A i = 0) (i : Fin N) :
    A i * A i = 0 := by
  have h := hAA i i
  have h2 : ((2 : 𝕜) • (A i * A i)) = 0 := by
    rw [two_smul]
    exact h
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma mul_prodAdj_of_not_mem
    (hCAR : ∀ i j, A i * LinearMap.adjoint (A j) + LinearMap.adjoint (A j) * A i =
      if i = j then 1 else 0)
    {i : Fin N} {l : List (Fin N)} (hi : i ∉ l) :
    A i * prodAdj A l = ((-1 : 𝕜) ^ l.length) • (prodAdj A l * A i) := by
  induction l with
  | nil =>
    simp [prodAdj]
  | cons j t ih =>
    have hij : i ≠ j := by
      intro heq
      exact hi (heq ▸ List.mem_cons_self)
    have hit : i ∉ t := fun h => hi (List.mem_cons_of_mem j h)
    have hcomm : A i * LinearMap.adjoint (A j) = -(LinearMap.adjoint (A j) * A i) := by
      have h := hCAR i j
      rw [if_neg hij] at h
      exact eq_neg_of_add_eq_zero_left h
    simp only [prodAdj, List.map_cons, List.prod_cons, List.length_cons] at ih ⊢
    calc
      A i * (LinearMap.adjoint (A j) * (t.map (fun i => LinearMap.adjoint (A i))).prod)
          = (A i * LinearMap.adjoint (A j)) * (t.map (fun i => LinearMap.adjoint (A i))).prod := by
            rw [mul_assoc]
      _ = -(LinearMap.adjoint (A j) * A i) * (t.map (fun i => LinearMap.adjoint (A i))).prod := by
            rw [hcomm]
      _ = -(LinearMap.adjoint (A j) * (A i * (t.map (fun i => LinearMap.adjoint (A i))).prod)) := by
            rw [neg_mul, mul_assoc]
      _ = -(LinearMap.adjoint (A j) *
            (((-1 : 𝕜) ^ t.length) •
              ((t.map (fun i => LinearMap.adjoint (A i))).prod * A i))) := by
            rw [ih hit]
      _ = ((-1 : 𝕜) ^ (t.length + 1)) •
            ((LinearMap.adjoint (A j) * (t.map (fun i => LinearMap.adjoint (A i))).prod) * A i) := by
            rw [mul_smul_comm, pow_succ', neg_one_mul, neg_smul, mul_assoc]

private lemma apply_prodAdj_eq_zero_of_not_mem
    (hCAR : ∀ i j, A i * LinearMap.adjoint (A j) + LinearMap.adjoint (A j) * A i =
      if i = j then 1 else 0)
    {i : Fin N} {l : List (Fin N)} (hi : i ∉ l) {x : V} (hx : A i x = 0) :
    A i (prodAdj A l x) = 0 := by
  have h := mul_prodAdj_of_not_mem A hCAR hi
  have h' : (A i * prodAdj A l) x = (((-1 : 𝕜) ^ l.length) • (prodAdj A l * A i)) x := by
    rw [h]
  simpa [Module.End.mul_apply, hx] using h'

private lemma inner_prodAdj_eq_ite
    (hCAR : ∀ i j, A i * LinearMap.adjoint (A j) + LinearMap.adjoint (A j) * A i =
      if i = j then 1 else 0)
    {l₁ l₂ : List (Fin N)} (hl₁ : l₁.Pairwise (· < ·)) (hl₂ : l₂.Pairwise (· < ·))
    {x y : V} (hx : x ∈ vacuumSubspace A) (hy : y ∈ vacuumSubspace A) :
    ⟪prodAdj A l₁ x, prodAdj A l₂ y⟫_𝕜 = if l₁ = l₂ then ⟪x, y⟫_𝕜 else 0 := by
  have hx0 : ∀ k, A k x = 0 := fun k => by
    have := (Submodule.mem_iInf _).mp hx k
    exact LinearMap.mem_ker.mp this
  have hy0 : ∀ k, A k y = 0 := fun k => by
    have := (Submodule.mem_iInf _).mp hy k
    exact LinearMap.mem_ker.mp this
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      simp [prodAdj]
    | cons j t =>
      simp only [prodAdj, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons,
        Module.End.one_apply, Module.End.mul_apply, reduceCtorEq, ↓reduceIte]
      rw [LinearMap.adjoint_inner_right, hx0 j, inner_zero_left]
  | cons i s ih =>
    cases l₂ with
    | nil =>
      simp only [prodAdj, List.map_nil, List.prod_nil, List.map_cons, List.prod_cons,
        Module.End.one_apply, Module.End.mul_apply, reduceCtorEq, ↓reduceIte]
      rw [LinearMap.adjoint_inner_left, hy0 i, inner_zero_right]
    | cons j t =>
      rcases List.pairwise_cons.mp hl₁ with ⟨hi_lt, hs⟩
      rcases List.pairwise_cons.mp hl₂ with ⟨hj_lt, ht⟩
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hi_not_mem : i ∉ j :: t := by
          intro hm
          rcases List.mem_cons.mp hm with rfl | hmt
          · exact lt_irrefl i hij
          · exact lt_irrefl i (lt_trans hij (hj_lt _ hmt))
        have hne : (i :: s) ≠ (j :: t) := fun h => ne_of_lt hij (List.cons.inj h).1
        rw [if_neg hne]
        change ⟪LinearMap.adjoint (A i) (prodAdj A s x), prodAdj A (j :: t) y⟫_𝕜 = 0
        rw [LinearMap.adjoint_inner_left,
          apply_prodAdj_eq_zero_of_not_mem A hCAR hi_not_mem (hy0 i), inner_zero_right]
      · have hi_not_t : i ∉ t := fun hmt => lt_irrefl i (hj_lt i hmt)
        change ⟪LinearMap.adjoint (A i) (prodAdj A s x),
          LinearMap.adjoint (A i) (prodAdj A t y)⟫_𝕜 =
          if i :: s = i :: t then ⟪x, y⟫_𝕜 else 0
        rw [LinearMap.adjoint_inner_left]
        have hcar_ii : A i * LinearMap.adjoint (A i) + LinearMap.adjoint (A i) * A i = 1 := by
          simpa using hCAR i i
        have hstep : A i (LinearMap.adjoint (A i) (prodAdj A t y)) = prodAdj A t y := by
          have happ : (A i * LinearMap.adjoint (A i) + LinearMap.adjoint (A i) * A i)
              (prodAdj A t y) = prodAdj A t y := by
            rw [hcar_ii]
            rfl
          simp only [LinearMap.add_apply, Module.End.mul_apply,
            apply_prodAdj_eq_zero_of_not_mem A hCAR hi_not_t (hy0 i), map_zero, add_zero] at happ
          exact happ
        rw [hstep, ih hs ht]
        simp
      · have hj_not_mem : j ∉ i :: s := by
          intro hm
          rcases List.mem_cons.mp hm with rfl | hms
          · exact lt_irrefl j hji
          · exact lt_irrefl j (lt_trans hji (hi_lt _ hms))
        have hne : (i :: s) ≠ (j :: t) := fun h => ne_of_gt hji (List.cons.inj h).1
        rw [if_neg hne]
        change ⟪prodAdj A (i :: s) x, LinearMap.adjoint (A j) (prodAdj A t y)⟫_𝕜 = 0
        rw [LinearMap.adjoint_inner_right,
          apply_prodAdj_eq_zero_of_not_mem A hCAR hj_not_mem (hx0 j), inner_zero_left]

private lemma inner_creationOp_eq_ite
    (hCAR : ∀ i j, A i * LinearMap.adjoint (A j) + LinearMap.adjoint (A j) * A i =
      if i = j then 1 else 0)
    (S T : Finset (Fin N)) {x y : V}
    (hx : x ∈ vacuumSubspace A) (hy : y ∈ vacuumSubspace A) :
    ⟪creationOp A S x, creationOp A T y⟫_𝕜 = if S = T then ⟪x, y⟫_𝕜 else 0 := by
  have hS : (S.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  have hT : (T.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort T).pairwise
  have h := inner_prodAdj_eq_ite A hCAR hS hT hx hy
  have heq : S.sort (· ≤ ·) = T.sort (· ≤ ·) ↔ S = T := by
    constructor
    · intro hst
      have := congrArg List.toFinset hst
      simpa [Finset.sort_toFinset] using this
    · rintro rfl; rfl
  simpa [creationOp, prodAdj, heq] using h

private lemma comm_P_mul_A
    (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (hCAR : ∀ i j, A i * LinearMap.adjoint (A j) + LinearMap.adjoint (A j) * A i =
      if i = j then 1 else 0)
    {i j : Fin N} (hij : i ≠ j) :
    (A i * LinearMap.adjoint (A i)) * A j = A j * (A i * LinearMap.adjoint (A i)) := by
  have h1 : A i * A j = -(A j * A i) := eq_neg_of_add_eq_zero_left (hAA i j)
  have h2 : LinearMap.adjoint (A i) * A j = -(A j * LinearMap.adjoint (A i)) := by
    have h := hCAR j i
    rw [if_neg (Ne.symm hij)] at h
    exact eq_neg_of_add_eq_zero_right h
  calc
    (A i * LinearMap.adjoint (A i)) * A j
        = A i * (LinearMap.adjoint (A i) * A j) := mul_assoc _ _ _
    _ = A i * (-(A j * LinearMap.adjoint (A i))) := by rw [h2]
    _ = -((A i * A j) * LinearMap.adjoint (A i)) := by rw [mul_neg, mul_assoc]
    _ = -((-(A j * A i)) * LinearMap.adjoint (A i)) := by rw [h1]
    _ = A j * (A i * LinearMap.adjoint (A i)) := by rw [neg_mul, neg_neg, mul_assoc]

private lemma comm_P_mul_adj
    (hAdj : ∀ i j, LinearMap.adjoint (A i) * LinearMap.adjoint (A j) +
      LinearMap.adjoint (A j) * LinearMap.adjoint (A i) = 0)
    (hCAR : ∀ i j, A i * LinearMap.adjoint (A j) + LinearMap.adjoint (A j) * A i =
      if i = j then 1 else 0)
    {i j : Fin N} (hij : i ≠ j) :
    (A i * LinearMap.adjoint (A i)) * LinearMap.adjoint (A j) =
      LinearMap.adjoint (A j) * (A i * LinearMap.adjoint (A i)) := by
  have h1 : LinearMap.adjoint (A i) * LinearMap.adjoint (A j) =
      -(LinearMap.adjoint (A j) * LinearMap.adjoint (A i)) :=
    eq_neg_of_add_eq_zero_left (hAdj i j)
  have h2 : A i * LinearMap.adjoint (A j) = -(LinearMap.adjoint (A j) * A i) := by
    have h := hCAR i j
    rw [if_neg hij] at h
    exact eq_neg_of_add_eq_zero_left h
  calc
    (A i * LinearMap.adjoint (A i)) * LinearMap.adjoint (A j)
        = A i * (LinearMap.adjoint (A i) * LinearMap.adjoint (A j)) := mul_assoc _ _ _
    _ = A i * (-(LinearMap.adjoint (A j) * LinearMap.adjoint (A i))) := by rw [h1]
    _ = -((A i * LinearMap.adjoint (A j)) * LinearMap.adjoint (A i)) := by rw [mul_neg, mul_assoc]
    _ = -((-(LinearMap.adjoint (A j) * A i)) * LinearMap.adjoint (A i)) := by rw [h2]
    _ = LinearMap.adjoint (A j) * (A i * LinearMap.adjoint (A i)) := by
      rw [neg_mul, neg_neg, mul_assoc]

private lemma comm_P_prodAdj
    (hAdj : ∀ i j, LinearMap.adjoint (A i) * LinearMap.adjoint (A j) +
      LinearMap.adjoint (A j) * LinearMap.adjoint (A i) = 0)
    (hCAR : ∀ i j, A i * LinearMap.adjoint (A j) + LinearMap.adjoint (A j) * A i =
      if i = j then 1 else 0)
    {i : Fin N} {s : List (Fin N)} (hi : i ∉ s) :
    (A i * LinearMap.adjoint (A i)) * prodAdj A s =
      prodAdj A s * (A i * LinearMap.adjoint (A i)) := by
  induction s with
  | nil =>
    simp [prodAdj]
  | cons j t ih =>
    have hij : i ≠ j := fun h => hi (h ▸ List.mem_cons_self)
    have hit : i ∉ t := fun h => hi (List.mem_cons_of_mem j h)
    simp only [prodAdj, List.map_cons, List.prod_cons] at ih ⊢
    rw [← mul_assoc, comm_P_mul_adj A hAdj hCAR hij, mul_assoc, ih hit, ← mul_assoc]

private lemma mem_span_prodAdj_list
    (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (hAdj : ∀ i j, LinearMap.adjoint (A i) * LinearMap.adjoint (A j) +
      LinearMap.adjoint (A j) * LinearMap.adjoint (A i) = 0)
    (hCAR : ∀ i j, A i * LinearMap.adjoint (A j) + LinearMap.adjoint (A j) * A i =
      if i = j then 1 else 0)
    (l : List (Fin N)) (hl : l.Pairwise (· < ·)) (v : V) :
    v ∈ Submodule.span 𝕜
      {w : V | ∃ s : List (Fin N), s.Sublist l ∧
        ∃ x : V, (∀ j ∈ l, A j x = 0) ∧ w = prodAdj A s x} := by
  induction l generalizing v with
  | nil =>
    apply Submodule.subset_span
    refine ⟨[], List.Sublist.slnil, v, ?_, ?_⟩
    · intro j hj; cases hj
    · simp [prodAdj]
  | cons i t ih =>
    rcases List.pairwise_cons.mp hl with ⟨hi_lt, ht⟩
    set P : Module.End 𝕜 V := A i * LinearMap.adjoint (A i)
    set target : Submodule 𝕜 V := Submodule.span 𝕜
      {w : V | ∃ s : List (Fin N), s.Sublist (i :: t) ∧
        ∃ x : V, (∀ j ∈ i :: t, A j x = 0) ∧ w = prodAdj A s x}
    have hP_ann : ∀ u : V, A i (P u) = 0 := fun u => by
      have hsq := op_mul_self_eq_zero A hAA i
      change (A i * (A i * LinearMap.adjoint (A i))) u = 0
      rw [← mul_assoc, hsq, zero_mul, LinearMap.zero_apply]
    have hP_fix : ∀ u : V, A i u = 0 → P u = u := fun u hu => by
      have hcar := hCAR i i
      simp only [↓reduceIte] at hcar
      have happ : (A i * LinearMap.adjoint (A i) + LinearMap.adjoint (A i) * A i) u = u := by
        rw [hcar]; rfl
      simp only [LinearMap.add_apply, Module.End.mul_apply, hu, map_zero, add_zero] at happ
      exact happ
    -- Helper: if u is in the span for t, then P u is in `target` (using sublists of t),
    -- and A i† (P u) is in `target` (using sublists i :: s).
    have hmapP : ∀ u ∈ Submodule.span 𝕜
        {w : V | ∃ s : List (Fin N), s.Sublist t ∧
          ∃ x : V, (∀ j ∈ t, A j x = 0) ∧ w = prodAdj A s x},
        P u ∈ target := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro w ⟨s, hs, x, hx, rfl⟩
        have hi_not_s : i ∉ s := fun hms => lt_irrefl i (hi_lt i (hs.subset hms))
        apply Submodule.subset_span
        refine ⟨s, hs.cons i, P x, ?_, ?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hjt
          · exact hP_ann x
          · have hij : i ≠ j := ne_of_lt (hi_lt j hjt)
            change (A j * P) x = 0
            rw [← comm_P_mul_A A hAA hCAR hij, Module.End.mul_apply, hx j hjt, map_zero]
        · change (P * prodAdj A s) x = (prodAdj A s * P) x
          rw [comm_P_prodAdj A hAdj hCAR hi_not_s]
      · simp
      · intro a b _ _ ha hb
        rw [map_add]
        exact target.add_mem ha hb
      · intro c a _ ha
        rw [map_smul]
        exact target.smul_mem c ha
    have hmapAdjP : ∀ u ∈ Submodule.span 𝕜
        {w : V | ∃ s : List (Fin N), s.Sublist t ∧
          ∃ x : V, (∀ j ∈ t, A j x = 0) ∧ w = prodAdj A s x},
        LinearMap.adjoint (A i) (P u) ∈ target := by
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro w ⟨s, hs, x, hx, rfl⟩
        have hi_not_s : i ∉ s := fun hms => lt_irrefl i (hi_lt i (hs.subset hms))
        apply Submodule.subset_span
        refine ⟨i :: s, hs.cons_cons i, P x, ?_, ?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with rfl | hjt
          · exact hP_ann x
          · have hij : i ≠ j := ne_of_lt (hi_lt j hjt)
            change (A j * P) x = 0
            rw [← comm_P_mul_A A hAA hCAR hij, Module.End.mul_apply, hx j hjt, map_zero]
        · have hcomm := comm_P_prodAdj A hAdj hCAR hi_not_s
          have happ : (P * prodAdj A s) x = (prodAdj A s * P) x := by rw [hcomm]
          simp only [prodAdj, List.map_cons, List.prod_cons, Module.End.mul_apply] at happ ⊢
          rw [happ]
      · simp
      · intro a b _ _ ha hb
        rw [map_add, map_add]
        exact target.add_mem ha hb
      · intro c a _ ha
        rw [map_smul, map_smul]
        exact target.smul_mem c ha
    have hdecomp : v = P (P v) + LinearMap.adjoint (A i) (P (A i v)) := by
      have h1 : P (P v) = P v := hP_fix (P v) (hP_ann v)
      have h2 : P (A i v) = A i v := by
        apply hP_fix
        change (A i * A i) v = 0
        rw [op_mul_self_eq_zero A hAA i, LinearMap.zero_apply]
      rw [h1, h2]
      have hcar := hCAR i i
      simp only [↓reduceIte] at hcar
      have happ : (A i * LinearMap.adjoint (A i) + LinearMap.adjoint (A i) * A i) v = v := by
        rw [hcar]; rfl
      exact happ.symm
    rw [hdecomp]
    exact target.add_mem (hmapP (P v) (ih ht (P v))) (hmapAdjP (A i v) (ih ht (A i v)))

private lemma basis_of_vacuum_basis
    (hAA : ∀ i j, A i * A j + A j * A i = 0)
    (hAdj : ∀ i j, LinearMap.adjoint (A i) * LinearMap.adjoint (A j) +
      LinearMap.adjoint (A j) * LinearMap.adjoint (A i) = 0)
    (hCAR : ∀ i j, A i * LinearMap.adjoint (A j) + LinearMap.adjoint (A j) * A i =
      if i = j then 1 else 0)
    {ι : Type*} (b : Module.Basis ι 𝕜 (vacuumSubspace A)) :
    LinearIndependent 𝕜 (fun p : Finset (Fin N) × ι => creationOp A p.1 (b p.2 : V)) ∧
    Submodule.span 𝕜 (Set.range (fun p : Finset (Fin N) × ι => creationOp A p.1 (b p.2 : V))) = ⊤ ∧
    (Orthonormal 𝕜 (fun α => (b α : V)) →
      Orthonormal 𝕜 (fun p : Finset (Fin N) × ι => creationOp A p.1 (b p.2 : V))) := by
  set v : Finset (Fin N) × ι → V := fun p => creationOp A p.1 (b p.2 : V)
  have hli : LinearIndependent 𝕜 v := by
    rw [linearIndependent_iff']
    intro s g hsum p hp
    classical
    let S₀ := p.1
    let x : Finset (Fin N) → V := fun S =>
      ∑ q ∈ s with q.1 = S, g q • (b q.2 : V)
    have hx_mem : ∀ S, x S ∈ vacuumSubspace A := fun S => by
      refine Submodule.sum_mem _ fun q _ => ?_
      exact Submodule.smul_mem _ _ (b q.2).2
    have hsum_eq : ∑ S ∈ s.image Prod.fst, creationOp A S (x S) = 0 := by
      have h1 : ∑ S ∈ s.image Prod.fst, creationOp A S (x S) =
          ∑ S ∈ s.image Prod.fst, ∑ q ∈ s with q.1 = S, g q • v q := by
        refine Finset.sum_congr rfl fun S _ => ?_
        simp only [x, map_sum, map_smul, v]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hqS : q.1 = S := (Finset.mem_filter.mp hq).2
        rw [hqS]
      rw [h1, Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem Prod.fst hq)]
      exact hsum
    have hinner : ⟪creationOp A S₀ (x S₀), ∑ S ∈ s.image Prod.fst, creationOp A S (x S)⟫_𝕜 = 0 := by
      rw [hsum_eq, inner_zero_right]
    rw [inner_sum] at hinner
    have hS₀_mem : S₀ ∈ s.image Prod.fst := Finset.mem_image_of_mem Prod.fst hp
    have hinner_eval :
        ∑ S ∈ s.image Prod.fst, ⟪creationOp A S₀ (x S₀), creationOp A S (x S)⟫_𝕜 =
          ⟪x S₀, x S₀⟫_𝕜 := by
      rw [Finset.sum_eq_single S₀]
      · rw [inner_creationOp_eq_ite A hCAR S₀ S₀ (hx_mem S₀) (hx_mem S₀), if_pos rfl]
      · intro S _ hne
        rw [inner_creationOp_eq_ite A hCAR S₀ S (hx_mem S₀) (hx_mem S), if_neg (Ne.symm hne)]
      · intro hnot; exact absurd hS₀_mem hnot
    rw [hinner_eval] at hinner
    have hx0 : x S₀ = 0 := inner_self_eq_zero.mp hinner
    have hb_li : LinearIndependent 𝕜 (fun α : ι => (b α : V)) :=
      b.linearIndependent.map' (vacuumSubspace A).subtype (Submodule.ker_subtype _)
    have hsum_b : ∑ α ∈ (s.filter (fun q => q.1 = S₀)).image Prod.snd,
        g (S₀, α) • (b α : V) = 0 := by
      rw [← hx0]
      simp only [x]
      symm
      refine Finset.sum_nbij Prod.snd ?_ ?_ ?_ ?_
      · intro q hq
        exact Finset.mem_image_of_mem Prod.snd hq
      · intro q₁ hq₁ q₂ hq₂ hEq
        have h1 : q₁.1 = S₀ := (Finset.mem_filter.mp hq₁).2
        have h2 : q₂.1 = S₀ := (Finset.mem_filter.mp hq₂).2
        exact Prod.ext (h1.trans h2.symm) hEq
      · intro α hα
        rcases Finset.mem_image.mp hα with ⟨q, hq, rfl⟩
        exact ⟨q, hq, rfl⟩
      · intro q hq
        have h1 : q.1 = S₀ := (Finset.mem_filter.mp hq).2
        rw [← h1]
    have hp_filt : p ∈ s.filter (fun q => q.1 = S₀) := Finset.mem_filter.mpr ⟨hp, rfl⟩
    have hp2 : p.2 ∈ (s.filter (fun q => q.1 = S₀)).image Prod.snd :=
      Finset.mem_image_of_mem Prod.snd hp_filt
    have hg0 := (linearIndependent_iff'.mp hb_li) _ (fun α => g (S₀, α)) hsum_b p.2 hp2
    simpa [S₀] using hg0
  have hsp : Submodule.span 𝕜 (Set.range v) = ⊤ := by
    rw [eq_top_iff]
    intro u _
    let l : List (Fin N) := (Finset.univ : Finset (Fin N)).sort (· ≤ ·)
    have hl : l.Pairwise (· < ·) := (Finset.sortedLT_sort (Finset.univ : Finset (Fin N))).pairwise
    have hu := mem_span_prodAdj_list A hAA hAdj hCAR l hl u
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro w ⟨s, hs, x, hx, rfl⟩
      have hs_lt : s.Pairwise (· < ·) := hl.sublist hs
      have hs_nodup : s.Nodup := hs_lt.imp (fun h => ne_of_lt h)
      have hs_le : s.Pairwise (· ≤ ·) := hs_lt.imp (fun h => le_of_lt h)
      have hs_sort : s.toFinset.sort (· ≤ ·) = s :=
        (List.toFinset_sort (· ≤ ·) hs_nodup).mpr hs_le
      have hprod : prodAdj A s x = creationOp A s.toFinset x := by
        simp [creationOp, prodAdj, hs_sort]
      rw [hprod]
      have hx_vac : x ∈ vacuumSubspace A := by
        rw [vacuumSubspace, Submodule.mem_iInf]
        intro j
        rw [LinearMap.mem_ker]
        apply hx j
        exact (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ j)
      have hx_span : (⟨x, hx_vac⟩ : vacuumSubspace A) ∈
          Submodule.span 𝕜 (Set.range b) := by
        rw [b.span_eq]
        trivial
      have hx_map : x ∈ Submodule.span 𝕜 (Set.range (fun α => (b α : V))) := by
        have h := Submodule.apply_mem_span_image_of_mem_span (vacuumSubspace A).subtype hx_span
        simpa [← Set.range_comp, Function.comp_def] using h
      have hC_map := Submodule.apply_mem_span_image_of_mem_span (creationOp A s.toFinset) hx_map
      refine Submodule.span_mono ?_ hC_map
      rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩
      exact ⟨(s.toFinset, α), rfl⟩
    · exact Submodule.zero_mem _
    · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; exact Submodule.smul_mem _ c ha
  have horth : Orthonormal 𝕜 (fun α => (b α : V)) → Orthonormal 𝕜 v := by
    classical
    intro hb_orth
    rw [orthonormal_iff_ite] at hb_orth ⊢
    rintro ⟨S, α⟩ ⟨T, β⟩
    dsimp only [v]
    rw [inner_creationOp_eq_ite A hCAR S T (b α).2 (b β).2, hb_orth α β]
    by_cases hST : S = T
    · subst hST
      by_cases hαβ : α = β
      · subst hαβ; simp
      · simp [hαβ]
    · simp [hST]
  exact ⟨hli, hsp, horth⟩

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_468328.main := by
  intro 𝕜 V _ _ _ _ N A hAA hAdj hCAR
  refine ⟨?_, fun {ι} b => basis_of_vacuum_basis A hAA hAdj hCAR b⟩
  let b := Module.finBasis 𝕜 (vacuumSubspace A)
  rcases basis_of_vacuum_basis A hAA hAdj hCAR b with ⟨hli, hsp, _⟩
  let B : Module.Basis (Finset (Fin N) × Fin (Module.finrank 𝕜 (vacuumSubspace A))) 𝕜 V :=
    Module.Basis.mk hli (le_of_eq hsp.symm)
  rw [Module.finrank_eq_card_basis B, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
    Fintype.card_fin]
