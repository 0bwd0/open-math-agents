import FormalConjectures.ErdosProblems.«723»
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
A cyclic perfect difference set and an obstruction for the remaining incidence codes.
The first step is the prime power conjecture for cyclic perfect difference sets.
See S. Peluse, An asymptotic version of the prime power conjecture for perfect
difference sets, arXiv:2003.04929. The second step concerns intrinsic supports
of a linear code over the least prime dividing the proposed order.

The bridge reconstructs the lines of any given plane from its incidence code.
Their indicators are precisely the zero-one words of weight n+1. Such a word
meets every line by the modular Gram identity. A blocking set of size n+1 is a
line, by looking at the pencil through an exterior point. This recovers both the
number of distinct supports and the size of every pencil. Finally a cyclic
labelling gives a perfect difference set by uniqueness of the line through two
points. Neither conjectural step assumes a result about this particular plane.
-/

namespace OMA.R_Erdos723_erdos_723_R2
open Configuration Matrix

open Configuration
namespace PlaneBlocking

/-- A blocking set of the size of a line in a finite projective plane is a line.
An exterior point sees the set once on each ray, so a secant has no exterior points. -/
theorem block {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (S : Finset P) (hcard : S.card = pp.order + 1)
    (hit : ∀ l : L, ∃ x ∈ S, x ∈ l) : ∃ l : L, ∀ x : P, x ∈ S ↔ x ∈ l := by
  classical
  let _ : ProjectivePlane P L := pp
  have htwo := ProjectivePlane.one_lt_order P L
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  let l : L := HasLines.mkLine hab
  obtain ⟨haL, hbL⟩ := HasLines.mkLine_ax (L := L) hab
  let points := Finset.univ.filter fun x : P => x ∈ l
  have lineSub : points ⊆ S := by
    intro x hx
    have hxL : x ∈ l := (Finset.mem_filter.mp hx).2
    by_contra hxS
    have distinct (z : S) : x ≠ (z : P) := fun e => hxS (e ▸ z.property)
    let ray (z : S) : {k : L // x ∈ k} :=
      ⟨HasLines.mkLine (distinct z), (HasLines.mkLine_ax (L := L) (distinct z)).1⟩
    have ray_eq (z : S) (k : L) (hxk : x ∈ k) (hzk : (z : P) ∈ k) :
        (ray z).val = k :=
      (Nondegenerate.eq_or_eq (ray z).property
        (HasLines.mkLine_ax (L := L) (distinct z)).2 hxk hzk).resolve_left (distinct z)
    have onto : Function.Surjective ray := by
      rintro ⟨k, hxk⟩
      obtain ⟨z, hzS, hzk⟩ := hit k
      exact ⟨⟨z, hzS⟩, Subtype.ext (ray_eq _ k hxk hzk)⟩
    have pencilCard : Fintype.card {k : L // x ∈ k} = pp.order + 1 := by
      simpa [lineCount, Nat.card_eq_fintype_card] using ProjectivePlane.lineCount_eq L x
    have inj := ((Fintype.bijective_iff_surjective_and_card ray).2
      ⟨onto, by simpa [pencilCard] using hcard⟩).1
    have eqRay : ray ⟨a, ha⟩ = ray ⟨b, hb⟩ := Subtype.ext
      ((ray_eq _ l hxL haL).trans (ray_eq _ l hxL hbL).symm)
    exact hab (congrArg Subtype.val (inj eqRay))
  have size : points.card = pp.order + 1 := by
    rw [show points.card = Fintype.card {x : P // x ∈ l} by rw [Fintype.card_subtype]]
    simpa [pointCount, Nat.card_eq_fintype_card] using ProjectivePlane.pointCount_eq P l
  have eq := Finset.eq_of_subset_of_card_le lineSub (by omega)
  refine ⟨l, fun x => ?_⟩
  rw [← eq]
  simp [points]

end PlaneBlocking

open Configuration
namespace PlaneBlocking

/-- Any intrinsic recognition of line supports labels all lines uniquely and preserves pencils. -/
theorem line_blocks {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (Q : Finset P → Prop)
    (recogn : ∀ S, Q S ↔ ∃ l : L, ∀ x : P, x ∈ S ↔ x ∈ l) :
    ∃ e : L ≃ {S : Finset P // Q S},
      (∀ l x, x ∈ (e l).val ↔ x ∈ l) ∧
      Nat.card {S : Finset P // Q S} = pp.order^2 + pp.order + 1 ∧
      ∀ x : P, Nat.card {b : {S : Finset P // Q S} // x ∈ b.val} = pp.order + 1 := by
  classical
  let _ : ProjectivePlane P L := pp
  let support (l : L) : Finset P := Finset.univ.filter (fun x => x ∈ l)
  have hs (l : L) (x : P) : x ∈ support l ↔ x ∈ l := by simp [support]
  let f (l : L) : {S : Finset P // Q S} := ⟨support l, (recogn _).2 ⟨l, hs l⟩⟩
  have inj : Function.Injective f := by
    intro l k h
    have hsize : (support l).card = pp.order + 1 := by
      rw [show (support l).card = Fintype.card {x : P // x ∈ l} by rw [Fintype.card_subtype]]
      simpa [pointCount, Nat.card_eq_fintype_card] using ProjectivePlane.pointCount_eq P l
    have htwo := ProjectivePlane.one_lt_order P L
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < (support l).card by omega)
    have same : support l = support k := congrArg Subtype.val h
    exact (Nondegenerate.eq_or_eq ((hs l a).1 ha) ((hs l b).1 hb)
      ((hs k a).1 (same ▸ ha)) ((hs k b).1 (same ▸ hb))).resolve_left hab
  have surj : Function.Surjective f := by
    rintro ⟨S, hS⟩
    obtain ⟨l, hl⟩ := (recogn S).1 hS
    exact ⟨l, Subtype.ext (Finset.ext (fun x => (hs l x).trans (hl x).symm))⟩
  let e := Equiv.ofBijective f ⟨inj, surj⟩
  refine ⟨e, hs, ?_, ?_⟩
  · rw [← Nat.card_congr e, Nat.card_eq_fintype_card, ProjectivePlane.card_lines P L]
  · intro x
    let pencil : {l : L // x ∈ l} ≃ {b : {S : Finset P // Q S} // x ∈ b.val} :=
      e.subtypeEquiv (fun l => (hs l x).symm)
    rw [← Nat.card_congr pencil]
    exact ProjectivePlane.lineCount_eq L x

end PlaneBlocking

namespace PlaneCodeHelpers
open Configuration Matrix
variable {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
  [pp : ProjectivePlane P L] [DecidableRel (fun (x:P) (l:L) ↦ x ∈ l)]
  (p : ℕ) [Fact p.Prime] (M : Matrix L P (ZMod p))

theorem row_gram (hM : ∀ l x, M l x = if x ∈ l then 1 else 0) (hp : p ∣ pp.order) (l m : L) : dotProduct (M l) (M m) = 1 := by
  classical
  simp only [dotProduct, hM, ite_mul, one_mul, zero_mul, ← ite_and]
  by_cases e : l = m
  · subst m
    simp only [and_self, Finset.sum_boole]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    change (pointCount P l : ZMod p) = 1
    rw [ProjectivePlane.pointCount_eq P l, Nat.cast_add, Nat.cast_one,
      (ZMod.natCast_eq_zero_iff _ _).mpr hp, zero_add]
  · obtain ⟨a, ha, hu⟩ := HasPoints.existsUnique_point P L l m e
    have h (x : P) : (x ∈ l ∧ x ∈ m) ↔ x = a := ⟨hu x, fun ex => ex ▸ ha⟩
    simp [h]

theorem row_sum (hM : ∀ l x, M l x = if x ∈ l then 1 else 0) (hp : p ∣ pp.order) (l : L) : ∑ x : P, M l x = 1 := by
  classical
  simp only [hM, Finset.sum_boole]
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  change (pointCount P l : ZMod p) = 1
  rw [ProjectivePlane.pointCount_eq P l, Nat.cast_add, Nat.cast_one,
    (ZMod.natCast_eq_zero_iff _ _).mpr hp, zero_add]

theorem line_dot_sum (hM : ∀ l x, M l x = if x ∈ l then 1 else 0) (hp : p ∣ pp.order) {w : P → ZMod p}
    (hw : w ∈ Submodule.span (ZMod p) (Set.range M)) (l : L) :
    dotProduct w (M l) = ∑ x, w x := by
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨m,rfl⟩ := h
    rw [row_gram p M hM hp, row_sum p M hM hp]
  | zero => simp
  | add _ _ _ _ hx hy => simp [add_dotProduct, Finset.sum_add_distrib, hx, hy]
  | smul _ _ _ hx => simp [smul_dotProduct, hx, Finset.mul_sum]

theorem code_gram (hM : ∀ l x, M l x = if x ∈ l then 1 else 0) (hp : p ∣ pp.order) {u v : P → ZMod p}
    (hu : u ∈ Submodule.span (ZMod p) (Set.range M))
    (hv : v ∈ Submodule.span (ZMod p) (Set.range M)) :
    dotProduct u v = (∑ x, u x) * (∑ x, v x) := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨m,rfl⟩ := h
    rw [line_dot_sum p M hM hp hu, row_sum p M hM hp, mul_one]
  | zero => simp
  | add _ _ _ _ hx hy => simp [dotProduct_add, Finset.sum_add_distrib, mul_add, hx, hy]
  | smul a w _ hw => simp [dotProduct_smul, hw, Finset.mul_sum, mul_left_comm]

theorem code_finrank_bound (hM : ∀ l x, M l x = if x ∈ l then 1 else 0) (hp : p ∣ pp.order) :
    2 * Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range M)) ≤
      Fintype.card P + 1 := by
  classical
  let U : Matrix L (Option P) (ZMod p) := fun l i ↦ i.elim 1 (M l)
  let V : Matrix (Option P) L (ZMod p) := fun i l ↦ i.elim (-1) (M l)
  have hUV : U * V = 0 := by
    ext l m
    have h := row_gram p M hM hp l m
    change (∑ x : P, M l x * M m x) = 1 at h
    change (∑ i : Option P, U l i * V i m) = 0
    simp [U, V, Fintype.sum_option, h]
  have hu : M.rank ≤ U.rank := U.rank_submatrix_le id some
  have hv : M.transpose.rank ≤ V.rank := V.rank_submatrix_le some id
  rw [Matrix.rank_transpose] at hv
  have ht := Matrix.rank_add_rank_le_card_of_mul_eq_zero hUV
  rw [Fintype.card_option] at ht
  have h : 2 * M.rank ≤ Fintype.card P + 1 := by omega
  rwa [Matrix.rank_eq_finrank_span_row] at h

theorem line_recognition [DecidableEq P] (hM : ∀ l x, M l x = if x ∈ l then 1 else 0) (hp : p ∣ pp.order)
    (block : ∀ S : Finset P, S.card = pp.order + 1 →
      (∀ l : L, ∃ x ∈ S, x ∈ l) → ∃ l : L, ∀ x : P, x ∈ S ↔ x ∈ l)
    (S : Finset P) (hcard : S.card = pp.order + 1) :
    (fun x ↦ if x ∈ S then (1 : ZMod p) else 0) ∈ Submodule.span (ZMod p) (Set.range M) ↔
      ∃ l : L, ∀ x : P, x ∈ S ↔ x ∈ l := by
  classical
  constructor
  · intro hS
    apply block S hcard
    intro l
    by_contra! hn
    have heq := line_dot_sum p M hM hp hS l
    have hzero : dotProduct (fun x ↦ if x ∈ S then (1 : ZMod p) else 0) (M l) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      by_cases hx : x ∈ S
      · simp [hM, hx, hn x hx]
      · simp [hx]
    have hsum : (∑ x : P, if x ∈ S then (1 : ZMod p) else 0) = 1 := by
      simp [hcard, (ZMod.natCast_eq_zero_iff _ _).mpr hp]
    exact zero_ne_one (hzero.symm.trans (heq.trans hsum))
  · rintro ⟨l, h⟩
    apply Submodule.subset_span
    exact ⟨l, funext fun x => by simp [hM, h]⟩

end PlaneCodeHelpers

/-
The cyclic perfect difference set formulation and its conjectural prime-power
conclusion are discussed in Sarah Peluse, *An asymptotic version of the prime
power conjecture for perfect difference sets*, https://arxiv.org/abs/2003.04929.
The incidence-to-differences implication below also works for abelian labels.
-/

namespace PlaneSinger

open Configuration

/-- The lines of an abelian development are all translates of one set. The
unique line through two prescribed points supplies their unique difference
representation, with line size determined by the order of the plane. -/
theorem difference_set_of_development
    {P L A : Type*} [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] [AddCommGroup A] (e : P ≃ A) (f : L ≃ A)
    (D : Finset A) (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x - f l ∈ D) :
    D.card = ProjectivePlane.order P L + 1 ∧
      ∀ g : A, g ≠ 0 → ∃! ab : A × A, ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = g := by
  classical
  constructor
  · let l := f.symm 0
    let E : {x : P // x ∈ l} ≃ D := e.subtypeEquiv (fun x => by
      simpa [l] using inc x l)
    have card := Fintype.card_congr E
    rw [Fintype.card_coe] at card
    rw [← card, ← Nat.card_eq_fintype_card]
    exact ProjectivePlane.pointCount_eq P l
  · intro g hg
    let p := e.symm g
    let q := e.symm 0
    have pq : p ≠ q := fun h => hg (e.symm.injective h)
    obtain ⟨l, ⟨pl, ql⟩, only⟩ := HasLines.existsUnique_line P L p q pq
    have left_mem : g - f l ∈ D := by simpa [p] using (inc p l).mp pl
    have right_mem : -f l ∈ D := by simpa [q] using (inc q l).mp ql
    refine ⟨(g - f l, -f l), ⟨left_mem, right_mem, by simp⟩, ?_⟩
    rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
    change u - v = g at huv
    let m := f.symm (-v)
    have fm : f m = -v := f.apply_symm_apply _
    have pm : p ∈ m := (inc p m).mpr (by simpa [p, fm, ← huv] using hu)
    have qm : q ∈ m := (inc q m).mpr (by simpa [q, fm] using hv)
    have eq_line : m = l := only m ⟨pm, qm⟩
    have fl : f l = -v := eq_line ▸ fm
    apply Prod.ext
    · change u = g - f l
      simp [fl, ← huv]
    · change v = -f l
      simp [fl]

end PlaneSinger

/-- The cyclic perfect difference set conjecture. Each nonzero residue has a unique
ordered representation as a difference. The cardinality of the generating set
is one more than the proposed order. -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 < n → ∀ D : Finset (ZMod (n^2 + n + 1)),
    D.card = n + 1 →
    (∀ g : ZMod (n^2 + n + 1), g ≠ 0 →
      ∃! ab : ZMod (n^2 + n + 1) × ZMod (n^2 + n + 1),
        ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = g) →
    IsPrimePow n

/-- The remaining obstruction is expressed in coordinates of a linear code.
At a mixed-prime order, exclude a system of balanced low-weight supports with
the indicated Gram form that does not have a cyclic development. The supports
are read directly from the code, with no given point-line geometry. -/
def H2 : Prop :=
  ∀ (n : ℕ), 1 < n → ¬ IsPrimePow n →
    ∀ (p : ℕ) [Fact p.Prime], p = n.minFac →
    ∀ (P : Type) [Fintype P] [DecidableEq P], Fintype.card P = n^2 + n + 1 →
    ∀ C : Submodule (ZMod p) (P → ZMod p),
    2 * Module.finrank (ZMod p) C ≤ Fintype.card P + 1 →
    (∀ u ∈ C, ∀ v ∈ C, dotProduct u v = (∑ x, u x) * (∑ x, v x)) →
    let B := {S : Finset P // S.card = n+1 ∧ (fun x => if x ∈ S then (1 : ZMod p) else 0) ∈ C}
    Nat.card B = n^2+n+1 →
    (∀ x : P, Nat.card {b : B // x ∈ b.val} = n+1) →
    ∃ (e : P ≃ ZMod (n^2+n+1)) (f : B ≃ ZMod (n^2+n+1)) (D : Finset (ZMod (n^2+n+1))),
      ∀ (x : P) (b : B), x ∈ b.val ↔ e x - f b ∈ D

theorem main : H1 → H2 → type_of% @Erdos723.erdos_723 := by
  intro cyclic codes P L mem fp fl pp
  classical
  let _ : ProjectivePlane P L := pp
  let n := pp.order
  have hn : 1 < n := ProjectivePlane.one_lt_order P L
  by_contra hmix
  let p := n.minFac
  have : Fact p.Prime := ⟨Nat.minFac_prime (by omega)⟩
  have hp : p ∣ pp.order := Nat.minFac_dvd n
  let M : Matrix L P (ZMod p) := fun l x => if x ∈ l then 1 else 0
  have hM (l : L) (x : P) : M l x = if x ∈ l then 1 else 0 := rfl
  let C := Submodule.span (ZMod p) (Set.range M)
  let Q (S : Finset P) := S.card = n+1 ∧
    (fun x => if x ∈ S then (1 : ZMod p) else 0) ∈ C
  have recognize (S : Finset P) : Q S ↔ ∃ l : L, ∀ x : P, x ∈ S ↔ x ∈ l := by
    have step := PlaneCodeHelpers.line_recognition p M hM hp (PlaneBlocking.block pp) S
    constructor
    · rintro ⟨hc, hw⟩
      exact (step hc).1 hw
    · rintro ⟨l, hl⟩
      have hc : S.card = n + 1 := by
        have he : S = Finset.univ.filter (fun x : P => x ∈ l) := by ext x; simp [hl]
        rw [he, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact ProjectivePlane.pointCount_eq P l
      exact ⟨hc, (step hc).2 ⟨l, hl⟩⟩
  obtain ⟨fromLines, visits, num, pencil⟩ := PlaneBlocking.line_blocks pp Q recognize
  obtain ⟨e,f,D,hD⟩ := codes n hn hmix p rfl P (ProjectivePlane.card_points P L) C
    (PlaneCodeHelpers.code_finrank_bound p M hM hp)
    (fun _ hu _ hv => PlaneCodeHelpers.code_gram p M hM hp hu hv) num pencil
  have develop (x : P) (l : L) : x ∈ l ↔ e x - (fromLines.trans f) l ∈ D :=
    (visits l x).symm.trans (hD x (fromLines l))
  obtain ⟨size, diffs⟩ := PlaneSinger.difference_set_of_development e (fromLines.trans f) D develop
  exact hmix (cyclic n hn D size diffs)

end OMA.R_Erdos723_erdos_723_R2
