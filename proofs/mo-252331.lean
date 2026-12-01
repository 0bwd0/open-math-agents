import OMAStatements.S_mo_252331

open scoped TensorProduct

namespace OMA.P_mo_252331

open OMA.S_mo_252331

section Setup

variable (K : Type*) (V : Type*) [Field K] [AddCommGroup V] [Module K V]

/-- the operator `() + (12) - (13) - (132)` on the third tensor power -/
noncomputable def Cmap : ⨂[K]^3 V →ₗ[K] ⨂[K]^3 V :=
  LinearMap.id
    + (PiTensorProduct.reindex K (fun _ : Fin 3 => V) (Equiv.swap 0 1)).toLinearMap
    - (PiTensorProduct.reindex K (fun _ : Fin 3 => V) (Equiv.swap 0 2)).toLinearMap
    - (PiTensorProduct.reindex K (fun _ : Fin 3 => V) (Equiv.swap 0 1 * Equiv.swap 1 2)).toLinearMap

theorem Cmap_tprod (v₁ v₂ v₃ : V) :
    Cmap K V (PiTensorProduct.tprod K ![v₁, v₂, v₃]) = youngTensor K v₁ v₂ v₃ := by
  simp only [Cmap, youngTensor, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
  have e1 : (fun i => (![v₁, v₂, v₃] : Fin 3 → V) ((Equiv.swap (0 : Fin 3) 1).symm i)) = ![v₂, v₁, v₃] := by
    funext i; fin_cases i <;> rfl
  have e2 : (fun i => (![v₁, v₂, v₃] : Fin 3 → V) ((Equiv.swap (0 : Fin 3) 2).symm i)) = ![v₃, v₂, v₁] := by
    funext i; fin_cases i <;> rfl
  have e3 : (fun i => (![v₁, v₂, v₃] : Fin 3 → V) ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm i)) = ![v₃, v₁, v₂] := by
    funext i; fin_cases i <;> rfl
  rw [e1, e2, e3]

variable {K V}

theorem youngSpace_eq_range : youngSpace K V = LinearMap.range (Cmap K V) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro w ⟨v₁, v₂, v₃, rfl⟩
    exact ⟨_, Cmap_tprod K V v₁ v₂ v₃⟩
  · rintro _ ⟨w, rfl⟩
    induction w using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      have hf : f = ![f 0, f 1, f 2] := by
        funext i; fin_cases i <;> rfl
      rw [map_smul, hf, Cmap_tprod]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, _, rfl⟩)
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy


end Setup

section Rel

variable {K : Type*} {V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem yt_symm (a b c : V) : youngTensor K a b c = youngTensor K b a c := by
  unfold youngTensor; abel

theorem yt_cyc (a b c : V) :
    youngTensor K a b c = -(youngTensor K b c a + youngTensor K c a b) := by
  unfold youngTensor; abel

theorem yt_aac (a c : V) :
    youngTensor K a a c = -(youngTensor K a c a + youngTensor K a c a) := by
  unfold youngTensor; abel

theorem yt_aaa (a : V) : youngTensor K a a a = 0 := by
  unfold youngTensor; abel

/-- the index set of the basis: triples `(x, y, z)` with `x < y` and `x ≤ z` -/
def T (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter (fun t => t.1 < t.2.1 ∧ t.1 ≤ t.2.2)

variable {n : ℕ} (bV : Module.Basis (Fin n) K V)

/-- the Young tensor of a triple of basis vectors -/
noncomputable def Y (t : Fin n × Fin n × Fin n) : ⨂[K]^3 V :=
  youngTensor K (bV t.1) (bV t.2.1) (bV t.2.2)

theorem mem_span (i j k : Fin n) : youngTensor K (bV i) (bV j) (bV k) ∈
    Submodule.span K (Set.range (fun t : T n => Y bV t.1)) := by
  set S := Submodule.span K (Set.range (fun t : T n => Y bV t.1)) with hS
  have hT : ∀ i j k : Fin n, i < j → i ≤ k → youngTensor K (bV i) (bV j) (bV k) ∈ S := by
    intro i j k h1 h2
    exact Submodule.subset_span ⟨⟨(i, j, k), by simp [T, h1, h2]⟩, rfl⟩
  have hiki : ∀ i k : Fin n, youngTensor K (bV i) (bV k) (bV i) ∈ S := by
    intro i k
    rcases lt_trichotomy i k with h | h | h
    · exact hT i k i h le_rfl
    · subst h; rw [yt_aaa]; exact S.zero_mem
    · rw [yt_symm]; exact hT k i i h h.le
  have hle : ∀ i j k : Fin n, i ≤ j → youngTensor K (bV i) (bV j) (bV k) ∈ S := by
    intro i j k hij
    rcases hij.eq_or_lt with h | h
    · subst h; rw [yt_aac]; exact S.neg_mem (S.add_mem (hiki i k) (hiki i k))
    · rcases le_or_gt i k with h2 | h2
      · exact hT i j k h h2
      · rw [yt_cyc, yt_symm (bV j) (bV k) (bV i)]
        exact S.neg_mem (S.add_mem (hT k j i (h2.trans h) h2.le) (hT k i j h2 (h2.trans h).le))
  rcases le_total i j with h | h
  · exact hle i j k h
  · rw [yt_symm]; exact hle j i k h

theorem youngSpace_eq :
    youngSpace K V = Submodule.span K (Set.range (fun t : T n => Y bV t.1)) := by
  apply le_antisymm
  · rw [youngSpace_eq_range, LinearMap.range_eq_map,
      ← (Basis.piTensorProduct (fun _ : Fin 3 => bV)).span_eq, Submodule.map_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    rw [Basis.piTensorProduct_apply]
    have hp : (fun i => bV (p i)) = ![bV (p 0), bV (p 1), bV (p 2)] := by
      funext i; fin_cases i <;> rfl
    rw [hp, Cmap_tprod]
    exact mem_span bV _ _ _
  · apply Submodule.span_le.mpr
    rintro _ ⟨t, rfl⟩
    exact Submodule.subset_span ⟨_, _, _, rfl⟩

theorem coef_e (a b c : Fin n) (p : Fin 3 → Fin n) :
    (Basis.piTensorProduct (fun _ : Fin 3 => bV)).repr
      (PiTensorProduct.tprod K ![bV a, bV b, bV c]) p =
      if a = p 0 ∧ b = p 1 ∧ c = p 2 then 1 else 0 := by
  rw [Basis.piTensorProduct_repr_tprod_apply, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs <;> simp_all

/-- the dual index of a triple -/
def q (t : Fin n × Fin n × Fin n) : Fin 3 → Fin n :=
  if t.2.2 = t.1 then ![t.2.1, t.1, t.1] else ![t.1, t.2.1, t.2.2]

theorem delta (t u : T n) :
    (Basis.piTensorProduct (fun _ : Fin 3 => bV)).repr (Y bV u.1) (q t.1) =
      if t = u then 1 else 0 := by
  obtain ⟨⟨x, y, z⟩, ht⟩ := t
  obtain ⟨⟨x', y', z'⟩, hu⟩ := u
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at ht hu
  simp only [Y, youngTensor, map_add, map_sub, Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply,
    Pi.sub_apply, coef_e, Subtype.mk.injEq, Prod.mk.injEq]
  by_cases hz : z = x
  · simp only [q, hz, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at *
    split_ifs <;> first | (exfalso; omega) | simp
  · simp only [q, hz, if_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at *
    split_ifs <;> first | (exfalso; omega) | simp

theorem li : LinearIndependent K (fun t : T n => Y bV t.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg t
  have h := congrArg
    (fun w => (Basis.piTensorProduct (fun _ : Fin 3 => bV)).repr w (q t.1)) hg
  simpa [delta] using h

theorem finrank_eq (b : Module.Basis (Fin n) K V) :
    Module.finrank K (youngSpace K V) = (T n).card := by
  rw [youngSpace_eq b, finrank_span_eq_card (li b), Fintype.card_coe]

end Rel

theorem sum_aux (n : ℕ) : 3 * ∑ m ∈ Finset.range n, m * (m + 1) + n = n ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linear_combination ih

theorem card_T (n : ℕ) : 3 * (T n).card + n = n ^ 3 := by
  have h1 : (T n).card = ∑ x : Fin n, (n - 1 - (x : ℕ)) * (n - (x : ℕ)) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h : (T n).filter (fun t => t.1 = x) =
        ({x} : Finset (Fin n)) ×ˢ (Finset.Ioi x ×ˢ Finset.Ici x) := by
      ext ⟨a, b, c⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, Finset.mem_Ioi, Finset.mem_Ici]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨rfl, h1, h2⟩
      · rintro ⟨rfl, h1, h2⟩; exact ⟨⟨h1, h2⟩, rfl⟩
    rw [h, Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul,
      Fin.card_Ioi, Fin.card_Ici]
  rw [h1, Fin.sum_univ_eq_sum_range (fun x => (n - 1 - x) * (n - x)) n, ← sum_aux n]
  congr 2
  refine (Finset.sum_congr rfl fun x hx => ?_).trans
    (Finset.sum_range_reflect (fun m => m * (m + 1)) n)
  have := Finset.mem_range.mp hx
  congr 1
  omega

end OMA.P_mo_252331

theorem OMA.solution : type_of% @OMA.S_mo_252331.main := by
  intro K _ V _ _ _
  have hc := OMA.P_mo_252331.card_T (Module.finrank K V)
  have hc' : (3 * ((OMA.P_mo_252331.T (Module.finrank K V)).card : ℚ) + Module.finrank K V
      = (Module.finrank K V : ℚ) ^ 3) := by exact_mod_cast hc
  rw [OMA.P_mo_252331.finrank_eq (Module.finBasis K V)]
  linear_combination hc' / 3
