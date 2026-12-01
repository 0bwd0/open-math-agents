import OMAStatements.S_oeis_a007837
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Ring.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Gauss congruences for OEIS A007837

Rotate each of the disjoint cycles of length p^k by one position. The full cycles of
this induced permutation of partitions contribute multiples of p^k. The remaining
partitions are fixed by the stride p^(k-1). As their blocks have distinct sizes,
this stride fixes each block, so these partitions are exactly lifts from the quotient.
-/

namespace GaussA007837

/-- A partition with pairwise distinct block sizes. -/
def Good {α : Type*} [Fintype α] [DecidableEq α] (P : Finset (Finset α)) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧
  (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
  (P.biUnion id = Finset.univ) ∧
  (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁.card = B₂.card → B₁ = B₂)

noncomputable instance {α : Type*} [Fintype α] [DecidableEq α] (P : Finset (Finset α)) :
    Decidable (Good P) := Classical.propDecidable _

abbrev Part (α : Type*) [Fintype α] [DecidableEq α] :=
  {P : Finset (Finset α) // Good P}

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem good_map (e : α ≃ β) {P : Finset (Finset α)} (h : Good P) :
    Good (e.finsetCongr.finsetCongr P) := by
  obtain ⟨hne, hdisj, hcov, hsize⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC
    obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hC
    exact Finset.map_nonempty.mpr (hne B hB)
  · intro C hC D hD hCD
    obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hC
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hD
    exact (Finset.disjoint_map _).mpr (hdisj B hB A hA (fun hBA => hCD (congrArg _ hBA)))
  · refine Finset.eq_univ_iff_forall.mpr fun y => ?_
    have hy : e.symm y ∈ P.biUnion id := by rw [hcov]; exact Finset.mem_univ _
    obtain ⟨B, hB, hx⟩ := Finset.mem_biUnion.mp hy
    refine Finset.mem_biUnion.mpr ⟨e.finsetCongr B, Finset.mem_map_of_mem _ hB, ?_⟩
    exact Finset.mem_map_equiv.mpr hx
  · intro C hC D hD hCD
    obtain ⟨B, hB, rfl⟩ := Finset.mem_map.mp hC
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.mp hD
    have hs : B.card = A.card := by
      change (B.map e.toEmbedding).card = (A.map e.toEmbedding).card at hCD
      simpa only [Finset.card_map] using hCD
    exact congrArg _ (hsize B hB A hA hs)

def partEquiv (e : α ≃ β) : Part α ≃ Part β :=
  e.finsetCongr.finsetCongr.subtypeEquiv fun P =>
    ⟨good_map e, fun h => by
      have h' := good_map e.symm h
      change Good (e.finsetCongr.finsetCongr.symm (e.finsetCongr.finsetCongr P)) at h'
      simpa only [Equiv.symm_apply_apply] using h'⟩

theorem partEquiv_val (e : α ≃ β) (P : Part α) :
    (partEquiv e P).1 = P.1.map e.finsetCongr.toEmbedding := rfl

@[simp] theorem mem_partEquiv (e : α ≃ β) (P : Part α) (B : Finset α) :
    e.finsetCongr B ∈ (partEquiv e P).1 ↔ B ∈ P.1 := by
  rw [partEquiv_val, Finset.mem_map_equiv, Equiv.symm_apply_apply]

@[simp] theorem partEquiv_refl : partEquiv (Equiv.refl α) = Equiv.refl _ := by
  ext P : 1
  apply Subtype.ext
  change (Equiv.refl α).finsetCongr.finsetCongr P.1 = P.1
  rw [Equiv.finsetCongr_refl, Equiv.finsetCongr_refl, Equiv.refl_apply]

theorem partEquiv_trans (e : α ≃ β) (f : β ≃ γ) :
    (partEquiv e).trans (partEquiv f) = partEquiv (e.trans f) := by
  ext P : 1
  apply Subtype.ext
  change (e.finsetCongr.finsetCongr.trans f.finsetCongr.finsetCongr) P.1 =
    (e.trans f).finsetCongr.finsetCongr P.1
  rw [Equiv.finsetCongr_trans, Equiv.finsetCongr_trans]

abbrev partPerm (e : Equiv.Perm α) : Equiv.Perm (Part α) := partEquiv e

@[simp] theorem partPerm_one : partPerm (1 : Equiv.Perm α) = 1 := partEquiv_refl

theorem partPerm_mul (e f : Equiv.Perm α) : partPerm (e * f) = partPerm e * partPerm f :=
  (partEquiv_trans f e).symm

theorem partPerm_pow (e : Equiv.Perm α) (k : ℕ) : partPerm (e ^ k) = partPerm e ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, partPerm_one]
  | succ k ih => rw [pow_succ, pow_succ, partPerm_mul, ih]

end GaussA007837

namespace GaussA007837

/-- Replace every block by its full inverse image under the first projection. -/
def liftBlocks {α : Type*} [DecidableEq α] (β : Type*) [Fintype β] [DecidableEq β]
    (Q : Finset (Finset α)) : Finset (Finset (α × β)) :=
  Q.image (fun B => B ×ˢ (Finset.univ : Finset β))

theorem mem_liftBlocks {α β : Type*} [DecidableEq α] [Fintype β] [DecidableEq β]
    {Q : Finset (Finset α)} {C : Finset (α × β)} :
    C ∈ liftBlocks β Q ↔ ∃ B ∈ Q, B ×ˢ (Finset.univ : Finset β) = C :=
  Finset.mem_image

theorem cylinder_injective (α β : Type*) [DecidableEq α] [Fintype β] [Nonempty β] :
    Function.Injective (fun B : Finset α => B ×ˢ (Finset.univ : Finset β)) := by
  intro B C h
  simpa only [Finset.product_image_fst Finset.univ_nonempty] using
    congrArg (fun S : Finset (α × β) => S.image Prod.fst) h

theorem liftBlocks_injective (α β : Type*) [DecidableEq α] [DecidableEq β] [Fintype β]
    [Nonempty β] : Function.Injective (liftBlocks β (α := α)) :=
  Finset.image_injective (cylinder_injective α β)

private theorem liftBlocks_union {α : Type*} [DecidableEq α] (β : Type*) [Fintype β]
    [DecidableEq β] (Q : Finset (Finset α)) :
    (liftBlocks β Q).biUnion id = Q.biUnion id ×ˢ (Finset.univ : Finset β) := by
  ext x
  simp [liftBlocks, Finset.image_biUnion]

/-- With a nonempty fibre the cylinder operation preserves and reflects the four conditions. -/
theorem good_liftBlocks_iff {α : Type*} [Fintype α] [DecidableEq α] (β : Type*)
    [Fintype β] [DecidableEq β] [Nonempty β] (Q : Finset (Finset α)) :
    Good (liftBlocks β Q) ↔ Good Q := by
  have inj := cylinder_injective α β
  have mem {B : Finset α} (hB : B ∈ Q) :
      B ×ˢ (Finset.univ : Finset β) ∈ liftBlocks β Q :=
    Finset.mem_image.mpr ⟨B, hB, rfl⟩
  constructor
  · rintro ⟨hne, hd, hc, hs⟩
    refine ⟨fun B hB => (hne _ (mem hB)).fst, ?_, ?_, ?_⟩
    · intro B hB C hC hBC
      have h := hd _ (mem hB) _ (mem hC) (fun e => hBC (inj e))
      exact (Finset.disjoint_product.mp h).resolve_right fun hself =>
        Finset.univ_nonempty.ne_empty ((Finset.disjoint_self_iff_empty _).mp hself)
    · apply inj
      simpa only [← liftBlocks_union, Finset.univ_product_univ] using hc
    · intro B hB C hC hcard
      exact inj (hs _ (mem hB) _ (mem hC) (by simp [hcard]))
  · rintro ⟨hne, hd, hc, hs⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro C hC
      obtain ⟨B, hB, rfl⟩ := mem_liftBlocks.mp hC
      exact (hne _ hB).product Finset.univ_nonempty
    · intro C hC D hD hCD
      obtain ⟨B, hB, rfl⟩ := mem_liftBlocks.mp hC
      obtain ⟨E, hE, rfl⟩ := mem_liftBlocks.mp hD
      exact Finset.disjoint_product.mpr (.inl (hd _ hB _ hE (fun e => hCD (e ▸ rfl))))
    · simp [liftBlocks_union, hc]
    · intro C hC D hD hcard
      obtain ⟨B, hB, rfl⟩ := mem_liftBlocks.mp hC
      obtain ⟨E, hE, rfl⟩ := mem_liftBlocks.mp hD
      have hmul : B.card * Fintype.card β = E.card * Fintype.card β := by
        simpa only [Finset.card_product, Finset.card_univ] using hcard
      rw [hs _ hB _ hE (Nat.eq_of_mul_eq_mul_right Fintype.card_pos hmul)]

end GaussA007837

namespace GaussA007837

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

private theorem fixed_block {X : Type*} [Fintype X] [DecidableEq X]
    (g : Equiv.Perm X) (P : Part X) (hP : partPerm g P = P)
    {S : Finset X} (hS : S ∈ P.1) : g.finsetCongr S = S := by
  have h : g.finsetCongr S ∈ (partPerm g P).1 := (mem_partEquiv g P S).2 hS
  rw [hP] at h
  exact P.2.2.2.2 _ h _ hS (Finset.card_map _)

private theorem mem_block_pow {X : Type*} (g : Equiv.Perm X) {S : Finset X}
    (hS : g.finsetCongr S = S) {z : X} (hz : z ∈ S) (j : ℕ) :
    (g ^ j) z ∈ S := by
  induction j with
  | zero => simpa using hz
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ← hS]
    exact Finset.mem_map.mpr ⟨(g ^ j) z, ih, rfl⟩

omit [Fintype α] [DecidableEq β] in
private theorem block_eq_cylinder (g : Equiv.Perm (α × β))
    (horb : ∀ (a : α) (x y : β), ∃ j : ℕ, (g ^ j) (a, x) = (a, y))
    {S : Finset (α × β)} (hS : g.finsetCongr S = S) :
    S = S.image Prod.fst ×ˢ (Finset.univ : Finset β) := by
  ext ⟨a, b⟩
  constructor
  · intro h
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨(a, b), h, rfl⟩, Finset.mem_univ _⟩
  · intro h
    obtain ⟨⟨u, v⟩, huv, hu⟩ := Finset.mem_image.mp (Finset.mem_product.mp h).1
    change u = a at hu
    subst u
    obtain ⟨j, hj⟩ := horb a v b
    simpa only [hj] using mem_block_pow g hS huv j

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
private theorem cylinder_invariant (g : Equiv.Perm (α × β))
    (hfst : ∀ z : α × β, (g z).1 = z.1) (U : Finset α) :
    g.finsetCongr (U ×ˢ (Finset.univ : Finset β)) = U ×ˢ (Finset.univ : Finset β) := by
  ext z
  have hz : z.1 = (g.symm z).1 := by simpa only [Equiv.apply_symm_apply] using hfst (g.symm z)
  change z ∈ (U ×ˢ (Finset.univ : Finset β)).map g.toEmbedding ↔ _
  simp only [Finset.mem_map_equiv, Finset.mem_product, Finset.mem_univ, and_true]
  rw [hz]

private theorem fixed_of_blocks {X : Type*} [Fintype X] [DecidableEq X]
    (g : Equiv.Perm X) (P : Part X) (h : ∀ S ∈ P.1, g.finsetCongr S = S) :
    partPerm g P = P := by
  apply Subtype.ext
  change P.1.map g.finsetCongr.toEmbedding = P.1
  ext S
  constructor
  · intro hS
    obtain ⟨T, hT, ht⟩ := Finset.mem_map.mp hS
    change g.finsetCongr T = S at ht
    rw [h T hT] at ht
    exact ht ▸ hT
  · intro hS
    exact Finset.mem_map.mpr ⟨S, hS, h S hS⟩

private theorem lift_project_fixed (g : Equiv.Perm (α × β))
    (horb : ∀ (a : α) (x y : β), ∃ j : ℕ, (g ^ j) (a, x) = (a, y))
    (P : Part (α × β)) (hP : partPerm g P = P) :
    liftBlocks β (P.1.image (fun S => S.image Prod.fst)) = P.1 := by
  have hblock (S : Finset (α × β)) (hS : S ∈ P.1) :=
    block_eq_cylinder g horb (fixed_block g P hP hS)
  ext S
  constructor
  · intro hS
    obtain ⟨U, hU, hu⟩ := Finset.mem_image.mp hS
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hU
    change (T.image Prod.fst ×ˢ (Finset.univ : Finset β)) = S at hu
    exact ((hblock T hT).trans hu) ▸ hT
  · intro hS
    exact Finset.mem_image.mpr ⟨S.image Prod.fst,
      Finset.mem_image.mpr ⟨S, hS, rfl⟩, (hblock S hS).symm⟩

/-- A permutation acting transitively within each fiber fixes exactly the lifted partitions. -/
noncomputable def fixedPartCylinderEquiv [Nonempty β] (g : Equiv.Perm (α × β))
    (hfst : ∀ z : α × β, (g z).1 = z.1)
    (horb : ∀ (a : α) (x y : β), ∃ j : ℕ, (g ^ j) (a, x) = (a, y)) :
    {P : Part (α × β) // partPerm g P = P} ≃ Part α := by
  let f (Q : Part α) : {P : Part (α × β) // partPerm g P = P} :=
    ⟨⟨liftBlocks β Q.1, (good_liftBlocks_iff β Q.1).2 Q.2⟩, by
      apply fixed_of_blocks
      intro S hS
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hS
      exact cylinder_invariant g hfst U⟩
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · intro Q R heq
    apply Subtype.ext
    apply liftBlocks_injective α β
    exact congrArg (fun P : {P : Part (α × β) // partPerm g P = P} => P.1.1) heq
  · intro P
    let Q := P.1.1.image (fun S => S.image Prod.fst)
    have h : liftBlocks β Q = P.1.1 := lift_project_fixed g horb P.1 P.2
    have hQ : Good Q := (good_liftBlocks_iff β Q).1 (h.symm ▸ P.1.2)
    exact ⟨⟨Q, hQ⟩, Subtype.ext (Subtype.ext h)⟩

end GaussA007837

namespace GaussA007837

open Fin.NatCast

/-- Simultaneous unit rotation in all index fibres. -/
def rotation (B : Type*) (m : ℕ) : Equiv.Perm (B × Fin m) :=
  (Equiv.refl B).prodCongr (finRotate m)

theorem rotation_fst (B : Type*) (m : ℕ) (x : B × Fin m) :
    (rotation B m x).1 = x.1 := rfl

theorem rotation_pow_apply (B : Type*) {m : ℕ} [NeZero m] (k : ℕ) (a : B) (i : Fin m) :
    (rotation B m ^ k) (a, i) = (a, i + (k : Fin m)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    simp [rotation, finRotate_apply, Nat.cast_succ, add_assoc]

theorem rotation_pow_card (B : Type*) (m : ℕ) : rotation B m ^ m = 1 := by
  ext ⟨a, i⟩ : 1
  have := i.neZero
  simp [rotation_pow_apply]

/-- The last two digits `(r,q)` are packed as `r + t*q`. -/
def packIndex (B : Type*) (t p : ℕ) : (B × Fin t) × Fin p ≃ B × Fin (t * p) :=
  (Equiv.prodAssoc B (Fin t) (Fin p)).trans <|
    (Equiv.refl B).prodCongr <|
      ((Equiv.prodComm (Fin t) (Fin p)).trans finProdFinEquiv).trans (finCongr (Nat.mul_comm p t))

private theorem pack_add_stride {t p r q : ℕ} (hr : r < t) (hq : q < p) :
    (r + t * q + t) % (t * p) = r + t * ((q + 1) % p) := by
  have ht : t ≤ t * p := by
    simpa using Nat.mul_le_mul_left t (show 1 ≤ p by omega)
  by_cases heq : q + 1 = p
  · have hh : r + t * q + t = r + t * p := by rw [← heq]; ring
    rw [heq, hh, Nat.mod_self, Nat.mul_zero, Nat.add_zero, Nat.add_mod_right,
      Nat.mod_eq_of_lt (hr.trans_le ht)]
  · have hlt : q + 1 < p := by omega
    have hbound := Nat.mul_le_mul_left t (show q + 2 ≤ p by omega)
    have hinside : r + t * q + t < t * p := by nlinarith
    rw [Nat.mod_eq_of_lt hinside, Nat.mod_eq_of_lt hlt]
    ring

theorem rotation_pow_pack (B : Type*) (t p : ℕ) (x : (B × Fin t) × Fin p) :
    (rotation B (t * p) ^ t) (packIndex B t p x) =
      packIndex B t p (rotation (B × Fin t) p x) := by
  obtain ⟨⟨a, r⟩, q⟩ := x
  have := r.neZero
  have := q.neZero
  change (rotation B (t * p) ^ t) (a, _) = (a, _)
  rw [rotation_pow_apply]
  congr 1
  apply Fin.ext
  rw [Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]
  change (r.val + t * q.val + t) % (t * p) = r.val + t * (finRotate p q).val
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  exact pack_add_stride r.isLt q.isLt

theorem rotation_pow_conj (B : Type*) (t p : ℕ) :
    (packIndex B t p).permCongr (rotation (B × Fin t) p) = rotation B (t * p) ^ t := by
  ext x : 1
  obtain ⟨x, rfl⟩ := (packIndex B t p).surjective x
  simpa using (rotation_pow_pack B t p x).symm

theorem rotation_transitive (B : Type*) {m : ℕ} (a : B) (i j : Fin m) :
    ∃ k : ℕ, (rotation B m ^ k) (a, i) = (a, j) := by
  have := i.neZero
  refine ⟨(j - i).val, ?_⟩
  rw [rotation_pow_apply]
  simp

end GaussA007837

namespace GaussA007837

private theorem full_cycles_dvd_support {X : Type*} [Fintype X] [DecidableEq X]
    (g : Equiv.Perm X) {p l : ℕ} (hp : p.Prime) :
    g ^ (p ^ (l + 1)) = 1 → p ^ (l + 1) ∣ (g ^ (p ^ l)).support.card := by
  induction g using Equiv.Perm.cycle_induction_on with
  | base_one => simp
  | base_cycles g hg =>
    intro h
    obtain ⟨e, he, ho⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one h)
    by_cases hsmall : e ≤ l
    · have hd : orderOf g ∣ p ^ l := ho ▸ pow_dvd_pow p hsmall
      simp [(orderOf_dvd_iff_pow_eq_one.mp hd)]
    · have heq : e = l + 1 := by omega
      rw [heq] at ho
      have hlt : p ^ l < orderOf g := ho ▸ pow_lt_pow_right₀ hp.one_lt (Nat.lt_succ_self l)
      rw [hg.support_pow_of_pos_of_lt_orderOf (pow_pos hp.pos _) hlt, ← hg.orderOf, ho]
  | induction_disjoint a b disj _ ha hb =>
    intro h
    rw [disj.commute.mul_pow] at h
    obtain ⟨pa, pb⟩ := (disj.pow_disjoint_pow _ _).mul_eq_one_iff.mp h
    rw [disj.commute.mul_pow, (disj.pow_disjoint_pow _ _).card_support_mul]
    exact dvd_add (ha pa) (hb pb)

/-- Only cycles of full length contribute to the complement of the fixed points. -/
theorem card_modEq_card_fixed {X : Type*} [Fintype X] [DecidableEq X]
    (g : Equiv.Perm X) {p l : ℕ} (hp : p.Prime) (h : g ^ (p ^ (l + 1)) = 1) :
    Fintype.card X ≡ Fintype.card {x : X // (g ^ (p ^ l)) x = x} [MOD p ^ (l + 1)] := by
  change Fintype.card X ≡ Fintype.card (Function.fixedPoints (g ^ (p ^ l))) [MOD p ^ (l + 1)]
  rw [Equiv.Perm.card_fixedPoints, Equiv.Perm.sum_cycleType]
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' (Nat.sub_le _ _), Nat.sub_sub_self (Finset.card_le_univ _)]
  exact full_cycles_dvd_support g hp h

end GaussA007837

namespace GaussA007837

open OMA.S_oeis_a007837

/-- The catalogue sequence counts precisely the partitions of any product of this size. -/
theorem sequence_on_product (n m : ℕ) :
    a007837 (n * m) = Fintype.card (Part (Fin n × Fin m)) := by
  classical
  have h : Fintype.card (Part (Fin (n * m))) = a007837 (n * m) := by
    unfold a007837
    apply Fintype.card_of_subtype
    intro S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  exact h.symm.trans (Fintype.card_congr (partEquiv finProdFinEquiv.symm))

/-- Reindexing the rotation by its residue and quotient identifies its fixed partitions. -/
theorem fixed_stride_card (B : Type*) [Fintype B] [DecidableEq B] (t p : ℕ) [NeZero p] :
    Fintype.card {P : Part (B × Fin (t * p)) // partPerm (rotation B (t * p) ^ t) P = P} =
      Fintype.card (Part (B × Fin t)) := by
  let e := packIndex B t p
  let s := rotation (B × Fin t) p
  let g := rotation B (t * p) ^ t
  have he : s.trans e = e.trans g := Equiv.ext fun x => (rotation_pow_pack B t p x).symm
  have he' : (partPerm s).trans (partEquiv e) = (partEquiv e).trans (partPerm g) := by
    exact (partEquiv_trans s e).trans ((congrArg partEquiv he).trans (partEquiv_trans e g).symm)
  have hcomm (Q : Part ((B × Fin t) × Fin p)) :
      partEquiv e (partPerm s Q) = partPerm g (partEquiv e Q) :=
    Equiv.congr_fun he' Q
  let regroup := (partEquiv e).subtypeEquiv (p := fun Q => partPerm s Q = Q)
    (q := fun P => partPerm g P = P) (fun Q => by
      constructor
      · intro h
        rw [← hcomm, h]
      · intro h
        apply (partEquiv e).injective
        rw [hcomm, h])
  exact (Fintype.card_congr regroup).symm.trans (Fintype.card_congr
    (fixedPartCylinderEquiv s (rotation_fst _ _) (rotation_transitive _)))

end GaussA007837

open GaussA007837 OMA.S_oeis_a007837

theorem OMA.solution : type_of% @OMA.S_oeis_a007837.main := by
  intro p n k hp _ hk
  cases k with
  | zero => omega
  | succ l =>
    let : NeZero p := ⟨hp.ne_zero⟩
    change a007837 (n * p ^ (l + 1)) ≡ a007837 (n * p ^ l) [MOD p ^ (l + 1)]
    let g := rotation (Fin n) (p ^ l * p)
    have hpow : partPerm g ^ (p ^ (l + 1)) = 1 := by
      rw [pow_succ, ← partPerm_pow, rotation_pow_card, partPerm_one]
    have h := card_modEq_card_fixed (partPerm g) hp hpow
    dsimp only [g] at h
    rw [← partPerm_pow, fixed_stride_card, ← sequence_on_product, ← sequence_on_product] at h
    simpa only [pow_succ p l] using h
