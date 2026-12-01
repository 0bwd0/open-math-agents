import OMAStatements.S_mo_415983
import Mathlib
open Set OMA.S_mo_415983
private lemma selectCoords {n : ℕ} (D : Submodule ℝ (Fin n → ℝ)) (A : Finset (Fin n))
    (h : ∀ v ∈ D, (∀ i ∈ A, v i = 0) → v = 0) :
    ∃ S : Finset (Fin n), S ⊆ A ∧ S.card ≤ Module.finrank ℝ D ∧
      ∀ v ∈ D, (∀ i ∈ S, v i = 0) → v = 0 := by
  classical
  by_cases hz : ∀ v ∈ D, v = 0
  · exact ⟨∅, by simp, by simp, fun v hv _ => hz v hv⟩
  push Not at hz
  obtain ⟨w, hw, hw'⟩ := hz
  obtain ⟨i, hi, hwi⟩ : ∃ i ∈ A, w i ≠ 0 := by by_contra! hn; exact hw' (h w hw hn)
  let E := D ⊓ LinearMap.ker (LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ)
  have he : E < D := lt_of_le_of_ne inf_le_left (by intro eq; have hm : w ∈ E := eq.symm ▸ hw; exact hwi hm.2)
  have hd := Submodule.finrank_lt_finrank_of_lt he
  obtain ⟨S, hS, hc, hs⟩ := selectCoords E A (fun v hv => h v hv.1)
  refine ⟨insert i S, Finset.insert_subset hi hS, (Finset.card_insert_le ..).trans (by omega), ?_⟩
  intro v hv ha
  exact hs v ⟨hv, ha i (Finset.mem_insert_self ..)⟩ (fun j hj => ha j (Finset.mem_insert_of_mem hj))
termination_by Module.finrank ℝ D

private abbrev B {n : ℕ} (s : Finset (Fin n)) := {f : s → Bool // (∃ i, f i = true) ∧ ∃ i, f i = false}
private abbrev K (n m : ℕ) := Σ s : {s : Finset (Fin n) // s.card = m}, B s.val
private lemma cardK {n m : ℕ} (hm : 0 < m) : Fintype.card (K n m) = n.choose m * (2^m-2) := by
  classical
  have hc (s : {s : Finset (Fin n) // s.card = m}) : Fintype.card (B s.val) = 2 ^ m - 2 := by
    haveI : Nonempty s.val := (Finset.card_pos.mp (s.property.symm ▸ hm)).to_subtype
    let bad : Finset (s.val → Bool) := {fun _ => true, fun _ => false}
    have eq : Fintype.card (B s.val) = badᶜ.card := by
      apply Fintype.card_of_subtype
      intro f
      simp [bad,funext_iff,not_forall, and_comm]
    rw [eq, Finset.card_compl]
    simp [bad,s.property,funext_iff]
  simp only [K,Fintype.card_sigma,hc,Finset.sum_const,Finset.card_univ,Fintype.card_finset_len,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]

theorem OMA.solution : type_of% @OMA.S_mo_415983.main := by
  classical
  intro n m hm hmn L hdim h0 h1 V
  let C := (L : Set (Fin n → ℝ)) ∩ cube n
  let W := V \ ({0,1} : Set (Fin n → ℝ))
  have cert (x : W) : ∃ S : Finset (Fin n), S.card = m ∧
      (∀ i ∈ S, x.val i = 0 ∨ x.val i = 1) ∧
      ∀ y ∈ L, (∀ i ∈ S, y i = x.val i) → y = x.val := by
    have hx := mem_extremePoints.mp x.property.1
    let A := Finset.univ.filter (fun i => x.val i = 0 ∨ x.val i = 1)
    have ha : ∀ v ∈ L.direction, (∀ i ∈ A, v i = 0) → v = 0 := by
      intro v hv hh
      have localB (i : Fin n) : ∀ᶠ t : ℝ in nhds 0, 0 ≤ x.val i + t * v i ∧ x.val i + t * v i ≤ 1 := by
        by_cases hi : i ∈ A
        · filter_upwards [] with t
          simpa [hh i hi] using And.intro (hx.1.2.1 i) (hx.1.2.2 i)
        have hn : x.val i ≠ 0 ∧ x.val i ≠ 1 := by simpa [A, not_or] using hi
        have hxi : x.val i + 0 * v i ∈ Ioo (0:ℝ) 1 := by
          constructor
          · simpa using lt_of_le_of_ne (hx.1.2.1 i) (Ne.symm hn.1)
          · simpa using lt_of_le_of_ne (hx.1.2.2 i) hn.2
        have hc : Continuous (fun t : ℝ => x.val i + t * v i) := by fun_prop
        filter_upwards [hc.continuousAt.eventually (isOpen_Ioo.mem_nhds hxi)] with t ht using ⟨ht.1.le, ht.2.le⟩
      have ev := Filter.eventually_all.mpr localB
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp ev
      let t := ε / 2
      have memC (s : ℝ) (hs : dist s 0 < ε) : s • v + x.val ∈ C := by
        have hb := hball hs
        exact ⟨L.vadd_mem_of_mem_direction (L.direction.smul_mem s hv) hx.1.1, fun i => by simpa [add_comm] using (hb i).1, fun i => by simpa [add_comm] using (hb i).2⟩
      have ht : 0 < t := by dsimp [t]; linarith
      have hp := memC t (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; dsimp [t]; linarith)
      have hn := memC (-t) (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht]; dsimp [t]; linarith)
      have hs : x.val ∈ openSegment ℝ (t • v + x.val) ((-t) • v + x.val) := by
        refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
        ext i; simp; ring
      have eq := (hx.2 _ hp _ hn hs).1
      ext i
      have ei := congrFun eq i
      simp at ei
      exact ei.resolve_left ht.ne'
    obtain ⟨S, hS, hc, hs⟩ := selectCoords L.direction A ha
    have hmA : m ≤ A.card := by
      let f : L.direction →ₗ[ℝ] (A → ℝ) := { toFun := fun v i => v.val i, map_add' := by intros; rfl, map_smul' := by intros; rfl }
      have hf : Function.Injective f := (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by intro v hv; apply Subtype.ext; apply ha _ v.2; intro i hi; exact congrFun hv ⟨i,hi⟩)))
      simpa [hdim] using LinearMap.finrank_le_finrank_of_injective hf
    obtain ⟨T, hST, hTA, hT⟩ := Finset.exists_subsuperset_card_eq hS (hdim ▸ hc) hmA
    refine ⟨T,hT,fun i hi => (Finset.mem_filter.mp (hTA hi)).2,?_⟩
    intro y hy he
    have eq := hs (y - x.val) (L.vsub_mem_direction hy hx.1.1) (fun i hi => sub_eq_zero.mpr (he i (hST hi)))
    exact sub_eq_zero.mp eq
  choose S hcard hbit huniq using cert
  let enc (x : W) : K n m := ⟨⟨S x, hcard _⟩, ⟨fun i => decide (x.val i = 1), by
    have hn := x.property.2
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hn
    constructor
    · by_contra! hh
      apply hn.1
      symm; apply huniq _ 0 h0
      intro i hi; rcases hbit x i hi with h|h
      · exact h.symm
      · simpa [h] using hh ⟨i,hi⟩
    · by_contra! hh
      apply hn.2
      symm; apply huniq _ 1 h1
      intro i hi
      exact Eq.symm (by simpa using hh ⟨i,hi⟩)⟩⟩
  have inj : Function.Injective enc := by
    intro x y eq
    have hs : S x = S y := congrArg (fun z : K n m => z.1.val) eq
    apply Subtype.ext
    apply huniq y _ (mem_extremePoints.mp x.property.1).1.1
    intro i hi
    let get (z : K n m) := if h : i ∈ z.1.val then z.2.val ⟨i,h⟩ else false
    have he := congrArg get eq
    have hi' : i ∈ S x := hs.symm ▸ hi
    simp [get,enc,hi,hi'] at he
    rcases hbit x i hi' with a|a <;> rcases hbit y i hi with b|b <;> simp_all
  haveI : Finite W := Finite.of_injective enc inj
  letI := Fintype.ofFinite W
  have hw := Fintype.card_le_of_injective enc inj
  rw [cardK hm, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at hw
  have hs : V ⊆ ({0,1} : Set (Fin n → ℝ)) ∪ W := by
    intro x hx
    by_cases h : x ∈ ({0,1} : Set (Fin n → ℝ))
    · exact Or.inl h
    · exact Or.inr ⟨hx,h⟩
  have hf := (Set.toFinite ({0,1} : Set (Fin n → ℝ))).union (Set.toFinite W)
  refine ⟨hf.subset hs, (Set.ncard_le_ncard hs hf).trans ?_⟩
  have hu := Set.ncard_union_le ({0,1} : Set (Fin n → ℝ)) W
  have hp := Set.ncard_insert_le (0 : Fin n → ℝ) ({1} : Set _)
  rw [Set.ncard_singleton] at hp
  omega
