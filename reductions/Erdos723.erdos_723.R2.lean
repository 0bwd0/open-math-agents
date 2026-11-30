import FormalConjectures.ErdosProblems.«723»
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Defs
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
number of distinct supports and the size of every pencil. An abelian translation
chart forces prime-power order by the spread of subgroups through its origin
(the classical translation-plane theorem). Finally a cyclic
labelling gives a perfect difference set by uniqueness of the line through two
points. A Frobenius calculation on the complement of the difference set
excludes a cyclic plane when a prime dividing n has a power congruent to
minus one modulo n²+n+1. This rules out cyclic order 12. Neither step
assumes a symmetry of an arbitrary plane.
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

namespace PlaneCyclic
open Finset

/-- The translate of a perfect difference set meets the original in exactly one
point unless the translation is zero. Inclusion-exclusion now counts ordered
differences of the complementary set. -/
theorem complement_overlap {A : Type*} [Fintype A] [DecidableEq A] [AddCommGroup A]
    (n : ℕ) (D : Finset A) (hA : Fintype.card A = n^2+n+1) (hD : D.card = n+1)
    (huniq : ∀ g : A, g ≠ 0 → ∃! ab : A × A, ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g)
    (g : A) :
    (Dᶜ.filter (fun x => x-g ∈ Dᶜ)).card = if g = 0 then n^2 else n^2-n := by
  classical
  by_cases hg : g = 0
  · subst g
    have eq : Dᶜ.filter (fun x => x-0 ∈ Dᶜ) = Dᶜ := by ext x; simp
    rw [eq, card_compl, hA, hD, if_pos rfl]
    omega
  rw [if_neg hg]
  let T := D.map (Equiv.addRight g).toEmbedding
  have memT (x : A) : x ∈ T ↔ x-g ∈ D := by
    simp [T, Finset.mem_map_equiv, sub_eq_add_neg]
  have Tcard : T.card = n+1 := by simpa [T] using hD
  obtain ⟨⟨u,v⟩, ⟨hu,hv,huv⟩, only⟩ := huniq g hg
  change u-v=g at huv
  have one : (D ∩ T).card=1 := by
    apply card_eq_one.mpr
    refine ⟨u, ?_⟩
    ext x
    rw [mem_inter, memT, mem_singleton]
    constructor
    · rintro ⟨hx, hx'⟩
      have h := only (x,x-g) ⟨hx,hx',by dsimp; abel⟩
      exact congrArg Prod.fst h
    · rintro rfl
      exact ⟨hu, (show x-g=v by rw [←huv]; abel) ▸ hv⟩
  have compl_eq : Dᶜ.filter (fun x => x-g ∈ Dᶜ) = (D ∪ T)ᶜ := by
    ext x
    simp [memT]
  rw [compl_eq, card_compl, hA]
  have eq := card_union_add_card_inter D T
  rw [one,hD,Tcard] at eq
  omega

/-- The coefficient at g of the group-algebra autocorrelation is the number
of ordered pairs of elements of B with difference g. -/
theorem autocorrelation_coeff {A R : Type*} [AddCommGroup A] [DecidableEq A] [Semiring R]
    (B : Finset A) (g : A) :
    (((∑ a ∈ B, AddMonoidAlgebra.single a (1:R)) *
      (∑ b ∈ B, AddMonoidAlgebra.single (-b) (1:R))).coeff g) =
        ((B.filter (fun a => a-g ∈ B)).card : R) := by
  classical
  simp only [Finset.sum_mul, Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  have iff (a b : A) : a + -b = g ↔ b = a-g := by
    constructor <;> intro h
    · rw [←h]; abel
    · rw [h]; abel
  rw [Finset.sum_comm]
  simp_rw [iff]
  simp only [Finset.sum_ite_eq', Finset.sum_boole]

theorem complement_autocorrelation_zero {A : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup A] (n p : ℕ) (hp : p ∣ n) (D : Finset A)
    (hA : Fintype.card A = n^2+n+1) (hD : D.card = n+1)
    (huniq : ∀ g : A, g ≠ 0 → ∃! ab : A × A, ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) :
    (∑ a ∈ Dᶜ, AddMonoidAlgebra.single a (1 : ZMod p)) *
    (∑ b ∈ Dᶜ, AddMonoidAlgebra.single (-b) (1 : ZMod p)) = 0 := by
  classical
  apply AddMonoidAlgebra.ext
  ext g
  change _ = (0 : ZMod p)
  rw [autocorrelation_coeff, complement_overlap n D hA hD huniq, ZMod.natCast_eq_zero_iff]
  have hpow : p ∣ n^2 := by rw [pow_two]; exact dvd_mul_of_dvd_left hp n
  split_ifs
  · exact hpow
  · exact Nat.dvd_sub hpow hp

end PlaneCyclic

namespace PlaneCyclicFrobenius

open AddMonoidAlgebra

/-- Inversion of the cyclic exponents is a Frobenius power when p^j = -1 mod v. -/
theorem twist {p v j : ℕ} [Fact p.Prime] (hm : (p : ZMod v)^j = -1)
    {ι : Type*} (B : Finset ι) (g : ι → ZMod v) :
    (∑ a ∈ B, single (g a) (1 : ZMod p)) ^ (p^j) =
      ∑ a ∈ B, single (-g a) (1 : ZMod p) := by
  let : CharP (AddMonoidAlgebra (ZMod p) (ZMod v)) p :=
    ⟨fun n ↦ by rw [natCast_def, single_eq_zero, ZMod.natCast_eq_zero_iff]⟩
  rw [sum_pow_char_pow p j]
  simp [single_pow, nsmul_eq_mul, hm]

theorem zero_of_reciprocal_powers {R : Type*} [CommRing R] {X Y : R} {q : ℕ}
    (hq : 1 < q) (hX : X^q = Y) (hY : Y^q = X) (hXY : X*Y = 0) : X = 0 := by
  have h : X^(q+1) = 0 := by rw [pow_succ', hX, hXY]
  have hle : q+1 ≤ q*q := by nlinarith
  calc
    X = X^(q*q) := by rw [pow_mul, hX, hY]
    _ = 0 := by
      rw [← Nat.add_sub_of_le hle, pow_add, h, zero_mul]

theorem nonempty_obstruction {p v j : ℕ} [Fact p.Prime] (hm : (p : ZMod v)^j = -1)
    (hq : 1 < p^j) {B : Finset (ZMod v)} (hB : B.Nonempty)
    (hzero : (∑ a ∈ B, single a (1 : ZMod p)) * (∑ a ∈ B, single (-a) (1 : ZMod p)) = 0) :
    False := by
  classical
  have h1 := twist hm B id
  have h2 := twist hm B (fun x ↦ -x)
  simp only [id_eq] at h1
  simp only [neg_neg] at h2
  have hz := zero_of_reciprocal_powers hq h1 h2 hzero
  obtain ⟨a,ha⟩ := hB
  have h := congrArg (fun w : AddMonoidAlgebra (ZMod p) (ZMod v) ↦ w.coeff a) hz
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply, ha] at h

end PlaneCyclicFrobenius

namespace PlaneCyclic

theorem sieve (n : ℕ) (hn : 1 < n) (D : Finset (ZMod (n^2+n+1))) (hD : D.card = n+1)
    (huniq : ∀ g : ZMod (n^2+n+1), g ≠ 0 →
      ∃! ab : ZMod (n^2+n+1) × ZMod (n^2+n+1),
        ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g)
    (p : ℕ) (hprime : p.Prime) (hp : p ∣ n) (j : ℕ) (hj : 0 < j) :
    (p : ZMod (n^2+n+1))^j ≠ -1 := by
  classical
  let : Fact p.Prime := ⟨hprime⟩
  intro hm
  have hA := ZMod.card (n^2+n+1)
  have hn2 : 0 < n^2 := by positivity
  have hB : Dᶜ.Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_compl, hA, hD]
    omega
  have hq : 1 < p^j := Nat.one_lt_pow hj.ne' hprime.one_lt
  exact PlaneCyclicFrobenius.nonempty_obstruction hm hq hB
    (complement_autocorrelation_zero n p hp D hA hD huniq)

theorem no_order_twelve_cyclic (D : Finset (ZMod 157)) (hD : D.card = 13)
    (huniq : ∀ g : ZMod 157, g ≠ 0 → ∃! ab : ZMod 157 × ZMod 157,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) : False := by
  exact sieve 12 (by decide) D hD huniq 2 (by decide) (by decide) 26 (by decide) (by decide)

end PlaneCyclic

namespace PlaneSpread

/-- In an abelian group covered by subgroups intersecting only at zero, two distinct
components with a common prime divisor force the whole group to have exponent dividing it. -/
theorem prime_nsmul_eq_zero_of_spread
    {G ι : Type*} [AddCommGroup G] [Finite G] {p : ℕ} [Fact p.Prime]
    (H : ι → AddSubgroup G)
    (cover : ∀ x : G, ∃ i, x ∈ H i)
    (unique : ∀ {i j : ι} {x : G}, x ≠ 0 → x ∈ H i → x ∈ H j → i = j)
    {a b : ι} (hab : a ≠ b) (ha : p ∣ Nat.card (H a)) (hb : p ∣ Nat.card (H b))
    (x : G) : p • x = 0 := by
  obtain ⟨i, hi⟩ := cover x
  have other : ∃ j, i ≠ j ∧ p ∣ Nat.card (H j) := by
    by_cases h : i = a
    · exact ⟨b, h ▸ hab, hb⟩
    · exact ⟨a, h, ha⟩
  obtain ⟨j, hij, hj⟩ := other
  obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' (G := H j) p hj
  have order_y : addOrderOf (y : G) = p := (AddSubgroup.addOrderOf_coe y).trans hy
  have y_ne : (y : G) ≠ 0 := by
    intro h
    rw [h, addOrderOf_zero] at order_y
    exact (Fact.out : p.Prime).ne_one order_y.symm
  have py : p • (y : G) = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (order_y ▸ dvd_refl p)
  obtain ⟨k, hk⟩ := cover (x + y)
  by_contra hx
  have hpx : p • x ∈ H k := by
    simpa only [nsmul_add, py, add_zero] using (H k).nsmul_mem hk p
  have hik := unique hx ((H i).nsmul_mem hi p) hpx
  subst k
  have hyi : (y : G) ∈ H i := by simpa using (H i).sub_mem hk hi
  exact hij (unique y_ne hyi y.property)

/-- An abelian spread with at least two equal-size components of order at least two
has prime-power component order. The other components may even have a different size. -/
theorem primePower_of_spread
    {G ι : Type*} [AddCommGroup G] [Finite G] {n : ℕ} (hn : 2 ≤ n)
    (H : ι → AddSubgroup G)
    (cover : ∀ x : G, ∃ i, x ∈ H i)
    (unique : ∀ {i j : ι} {x : G}, x ≠ 0 → x ∈ H i → x ∈ H j → i = j)
    {a b : ι} (hab : a ≠ b) (ha : Nat.card (H a) = n) (hb : Nat.card (H b) = n) :
    IsPrimePow n := by
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let : Fact p.Prime := ⟨hp⟩
  have hpn : p ∣ n := Nat.minFac_dvd n
  apply isPrimePow_iff_unique_prime_dvd.mpr
  refine ⟨p, ⟨hp, hpn⟩, ?_⟩
  rintro q ⟨hq, hqn⟩
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card' (G := H a) q (ha ▸ hqn)
  have hx := prime_nsmul_eq_zero_of_spread H cover unique hab (ha ▸ hpn) (hb ▸ hpn) (y : G)
  have hqp := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx
  rw [AddSubgroup.addOrderOf_coe, hy] at hqp
  exact (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one

open Configuration

/-- An affine chart labelled by a finite abelian group in which each group translation
takes every affine line into a line with the same point at infinity has prime-power order. -/
theorem primePower_of_translation_chart
    {P L G : Type*} [Membership P L] [Fintype P] [Fintype L] [pp : ProjectivePlane P L]
    [AddCommGroup G] [Finite G] (horizon : L) (e : G ≃ {p : P // p ∉ horizon})
    (translate : ∀ (g : G) (l : L) (d : P), d ∈ horizon → d ∈ l →
      ∃ m : L, d ∈ m ∧ ∀ x : G, (e x).val ∈ l → (e (x + g)).val ∈ m) :
    IsPrimePow (ProjectivePlane.order P L) := by
  classical
  let O := (e 0).val
  let Pencil := {l : L // O ∈ l}
  have Oh : O ∉ horizon := (e 0).property
  have not_horizon (l : Pencil) : l.val ≠ horizon := fun t => Oh (t ▸ l.property)
  have infinity (l : Pencil) := HasPoints.existsUnique_point P L l.val horizon (not_horizon l)
  let H (l : Pencil) : AddSubgroup G := AddSubgroup.ofSub
    {x : G | (e x).val ∈ l.val} ⟨0, l.property⟩ (by
      intro x hx y hy
      obtain ⟨d, ⟨dl, dh⟩, _⟩ := infinity l
      obtain ⟨m, dm, hm⟩ := translate (-y) l d dh dl
      have Om : O ∈ m := by simpa [O] using hm y hy
      have apart : O ≠ d := fun h => Oh (h ▸ dh)
      have same := (Nondegenerate.eq_or_eq l.property dl Om dm).resolve_left apart
      exact same ▸ hm x hx)
  have pencil_size : Fintype.card Pencil = ProjectivePlane.order P L + 1 := by
    simpa [Pencil, lineCount, Nat.card_eq_fintype_card] using ProjectivePlane.lineCount_eq L O
  have hn := ProjectivePlane.one_lt_order P L
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := Pencil) (by omega)
  have cover (x : G) : ∃ l, x ∈ H l := by
    by_cases hx : (e x).val = O
    · exact ⟨a, show (e x).val ∈ a.val from (congrArg (· ∈ a.val) hx).mpr a.property⟩
    · exact ⟨⟨HasLines.mkLine (L := L) hx, (HasLines.mkLine_ax (L := L) hx).2⟩,
        (HasLines.mkLine_ax (L := L) hx).1⟩
  have unique {i j : Pencil} {x : G} (hx : x ≠ 0) (hi : x ∈ H i) (hj : x ∈ H j) : i = j := by
    have apart : (e x).val ≠ O := fun t => hx (e.injective (Subtype.ext t))
    change (e x).val ∈ i.val at hi
    change (e x).val ∈ j.val at hj
    exact Subtype.ext ((Nondegenerate.eq_or_eq hi i.property hj j.property).resolve_left apart)
  have card (l : Pencil) : Nat.card (H l) = ProjectivePlane.order P L := by
    obtain ⟨d, ⟨dl, dh⟩, only⟩ := infinity l
    let d' : {p : P // p ∈ l.val} := ⟨d, dl⟩
    let E : (H l) ≃ {q : {p : P // p ∈ l.val} // q ≠ d'} :=
      { toFun := fun x => ⟨⟨(e x.val).val, x.property⟩,
            by
              intro t
              apply (e x.val).property
              have ht : (e x.val).val = d := congrArg Subtype.val t
              exact ht ▸ dh⟩
        invFun := fun q =>
          let z : {p : P // p ∉ horizon} := ⟨q.val.val, fun h => q.property
            (Subtype.ext (only _ ⟨q.val.property, h⟩))⟩
          ⟨e.symm z, by
            change (e (e.symm z)).val ∈ l.val
            simpa using q.val.property⟩
        left_inv := by intro x; apply Subtype.ext; exact e.symm_apply_apply _
        right_inv := by intro q; apply Subtype.ext; apply Subtype.ext; simp }
    rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = d'),
      Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card]
    change pointCount P l.val - 1 = _
    rw [ProjectivePlane.pointCount_eq P l.val]
    omega
  exact primePower_of_spread hn H cover @unique hab (card a) (card b)

end PlaneSpread

theorem primePower_of_support_chart
    {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : Configuration.ProjectivePlane P L)
    {Q : Finset P → Prop} (fromLines : L ≃ {s : Finset P // Q s})
    (visits : ∀ (l : L) (x : P), x ∈ (fromLines l).val ↔ x ∈ l)
    (h : {s : Finset P // Q s}) {G : Type*} [AddCommGroup G] [Finite G]
    (t : G ≃ {x : P // x ∉ h.val})
    (tr : ∀ (g : G) (b : {s : Finset P // Q s}) (d : P),
      d ∈ h.val → d ∈ b.val → ∃ c : {s : Finset P // Q s},
        d ∈ c.val ∧ ∀ x : G, (t x).val ∈ b.val → (t (x + g)).val ∈ c.val) :
    IsPrimePow pp.order := by
  let : Configuration.ProjectivePlane P L := pp
  let horizon := fromLines.symm h
  have hit (b : {s : Finset P // Q s}) (x : P) :
      x ∈ b.val ↔ x ∈ fromLines.symm b := by
    simpa using visits (fromLines.symm b) x
  let chart : G ≃ {x : P // x ∉ horizon} :=
    t.trans (Equiv.subtypeEquivRight (fun x => not_congr (hit h x)))
  apply PlaneSpread.primePower_of_translation_chart horizon chart
  intro g l d dh dl
  obtain ⟨c, dc, hc⟩ := tr g (fromLines l) d ((hit h d).mpr dh) ((visits l d).mpr dl)
  refine ⟨fromLines.symm c, (hit c d).mp dc, ?_⟩
  intro x hx
  exact (hit c _).mp (hc x ((visits l _).mpr hx))

/-- The cyclic perfect difference set conjecture. Each nonzero residue has a unique
ordered representation as a difference. The cardinality of the generating set
is one more than the proposed order. A Frobenius obstruction discards
orders for which some prime divisor has a power equal to minus one modulo
the number of points before this step is needed. -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 < n →
    (∀ p : ℕ, p.Prime → p ∣ n → ∀ j : ℕ, 0 < j → (p : ZMod (n^2+n+1))^j ≠ -1) →
    ∀ D : Finset (ZMod (n^2 + n + 1)),
    D.card = n + 1 →
    (∀ g : ZMod (n^2 + n + 1), g ≠ 0 →
      ∃! ab : ZMod (n^2 + n + 1) × ZMod (n^2 + n + 1),
        ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = g) →
    IsPrimePow n

/-- The remaining obstruction is expressed in coordinates of a linear code.
At a mixed-prime order, exclude a system of balanced low-weight supports with
the indicated Gram form that has neither an abelian translation chart
nor a cyclic development. The supports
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
    (¬ ∃ (h : B) (G : Type) (_ : AddCommGroup G) (_ : Finite G)
        (t : G ≃ {x : P // x ∉ h.val}),
      ∀ (g : G) (b : B) (d : P), d ∈ h.val → d ∈ b.val →
        ∃ c : B, d ∈ c.val ∧ ∀ x : G, (t x).val ∈ b.val → (t (x+g)).val ∈ c.val) →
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
  have noChart : ¬ ∃ (h : {S : Finset P // Q S}) (G : Type) (_ : AddCommGroup G) (_ : Finite G)
        (t : G ≃ {x : P // x ∉ h.val}),
      ∀ (g : G) (b : {S : Finset P // Q S}) (d : P), d ∈ h.val → d ∈ b.val →
        ∃ c : {S : Finset P // Q S}, d ∈ c.val ∧ ∀ x : G, (t x).val ∈ b.val → (t (x+g)).val ∈ c.val := by
    rintro ⟨h,G,inst,fin,t,tr⟩
    exact hmix (primePower_of_support_chart pp fromLines visits h t tr)
  obtain ⟨e,f,D,hD⟩ := codes n hn hmix p rfl P (ProjectivePlane.card_points P L) C
    (PlaneCodeHelpers.code_finrank_bound p M hM hp)
    (fun _ hu _ hv => PlaneCodeHelpers.code_gram p M hM hp hu hv) num pencil noChart
  have develop (x : P) (l : L) : x ∈ l ↔ e x - (fromLines.trans f) l ∈ D :=
    (visits l x).symm.trans (hD x (fromLines l))
  obtain ⟨size, diffs⟩ := PlaneSinger.difference_set_of_development e (fromLines.trans f) D develop
  exact hmix (cyclic n hn (PlaneCyclic.sieve n hn D size diffs) D size diffs)

end OMA.R_Erdos723_erdos_723_R2
