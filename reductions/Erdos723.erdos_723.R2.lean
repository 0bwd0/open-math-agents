import FormalConjectures.ErdosProblems.«723»
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.GroupTheory.Index
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
A cyclic perfect difference set and an obstruction for the remaining incidence codes.
The first step is the prime power conjecture for cyclic perfect difference sets.
See S. Peluse, An asymptotic version of the prime power conjecture for perfect
difference sets, arXiv:2003.04929. The second step concerns intrinsic supports
of a linear code over a prime divisor chosen for each proposed order.

The bridge reconstructs the lines of any given plane from its incidence code.
Their indicators are precisely the zero-one words of weight n+1. Such a word
meets every line by the modular Gram identity. A blocking set of size n+1 is a
line, by looking at the pencil through an exterior point. This recovers both the
number of distinct supports and the size of every pencil. An abelian translation
chart forces prime-power order by the spread of subgroups through its origin
(the classical translation-plane theorem). Finally a cyclic
labelling gives a perfect difference set by uniqueness of the line through two
points. Projecting the complement onto any cyclic quotient on which a prime
dividing n is self-conjugate gives a fiber-size bound, a second-moment bound,
and even valuation of that prime in n. The proofs include explicit exclusions
for cyclic orders 12, 26, 242, 250 and 3887. Baumert and Gordon cover these orders in On the existence of cyclic difference sets with small
parameters, arXiv:math/0304502. At order 12 the proof additionally excludes any
incidence-preserving permutation of order 157 on the points. The possible prime
divisors of a collineation order are bounded here by {2,3,5,11,13}. For the
stronger published restriction on the entire group order, see Akiyama,
Suetake and Tanaka, DOI 10.1002/jcd.21869. Over the ternary
field the rank of a putative order-12 incidence matrix is exactly 79.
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

namespace PlaneCyclicQuotient
open AddMonoidAlgebra

/-- Project an autocorrelation identity onto a cyclic quotient. At a
semiprimitive prime every fiber multiplicity then vanishes modulo p. -/
theorem fiber_zero {A : Type*} [AddCommGroup A] {p d j : ℕ} [Fact p.Prime]
    (f : A →+ ZMod d) (B : Finset A)
    (hxy : (∑ a ∈ B, single a (1 : ZMod p)) * (∑ a ∈ B, single (-a) (1 : ZMod p)) = 0)
    (hm : (p : ZMod d)^j = -1) (hq : 1 < p^j) (r : ZMod d) :
    p ∣ (B.filter (fun a ↦ f a = r)).card := by
  classical
  let F := mapDomainRingHom (ZMod p) f
  have hsingle (a : A) : F (single a (1 : ZMod p)) = single (f a) 1 := by
    change mapDomain f (single a (1 : ZMod p)) = _
    simp
  have h := congrArg F hxy
  rw [map_zero, map_mul, map_sum, map_sum] at h
  simp only [hsingle, map_neg] at h
  have hx := PlaneCyclicFrobenius.twist hm B f
  have hy := PlaneCyclicFrobenius.twist hm B (fun a ↦ -f a)
  simp only [neg_neg] at hy
  have hz := PlaneCyclicFrobenius.zero_of_reciprocal_powers hq hx hy h
  have hc := congrArg (fun w : AddMonoidAlgebra (ZMod p) (ZMod d) ↦ w.coeff r) hz
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simpa [Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole] using hc

/-- A cyclic perfect difference set has complement counts divisible by p
on every residue class modulo any divisor d with p^j = -1 mod d. -/
theorem complement_fiber_sieve {n p d j : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hd : d ∣ n^2+n+1) (hj : 0 < j) (hm : (p : ZMod d)^j = -1)
    (D : Finset (ZMod (n^2+n+1))) (hD : D.card = n+1)
    (huniq : ∀ g : ZMod (n^2+n+1), g ≠ 0 →
      ∃! ab : ZMod (n^2+n+1) × ZMod (n^2+n+1),
        ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) (r : ZMod d) :
    p ∣ (Dᶜ.filter (fun a ↦ ZMod.castHom hd (ZMod d) a = r)).card := by
  apply fiber_zero (ZMod.castHom hd (ZMod d)).toAddMonoidHom Dᶜ _ hm _ r
  · exact PlaneCyclic.complement_autocorrelation_zero n p hp D (ZMod.card _) hD huniq
  · exact Nat.one_lt_pow hj.ne' (Fact.out : p.Prime).one_lt

end PlaneCyclicQuotient

namespace PerfectDifferenceQuotient

open Finset

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]

omit [Fintype B] in
/-- Count the off-diagonal ordered pairs by their difference, within one quotient class. -/
theorem difference_fiber_card (D : Finset A) (f : A →+ B)
    (perfect : ∀ g : A, g ≠ 0 → ∃! ab : A × A,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = g) (h : B) :
    (D.offDiag.filter (fun xy => f (xy.1 - xy.2) = h)).card =
      ((univ.filter (fun g : A => f g = h)).erase 0).card := by
  apply card_bij (fun xy _ => xy.1 - xy.2)
  · intro xy hxy
    obtain ⟨ho, hh⟩ := mem_filter.mp hxy
    exact mem_erase.mpr ⟨sub_ne_zero.mpr (mem_offDiag.mp ho).2.2, by simpa using hh⟩
  · intro uv huv xy hxy eq
    obtain ⟨hu, hv, hne⟩ := mem_offDiag.mp (mem_filter.mp huv).1
    obtain ⟨hx, hy, _⟩ := mem_offDiag.mp (mem_filter.mp hxy).1
    exact (perfect _ (sub_ne_zero.mpr hne)).unique ⟨hu, hv, rfl⟩ ⟨hx, hy, eq.symm⟩
  · intro g hg
    obtain ⟨hg0, hh⟩ := mem_erase.mp hg
    obtain ⟨xy, ⟨hx, hy, hd⟩, _⟩ := perfect g hg0
    refine ⟨xy, mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx, hy, ?_⟩, ?_⟩, hd⟩
    · exact sub_ne_zero.mp (hd ▸ hg0)
    · exact hd ▸ (mem_filter.mp hh).2

omit [Fintype A] [DecidableEq A] in
theorem fiber_sum (D : Finset A) (f : A →+ B) :
    (∑ i : B, (D.filter fun x => f x = i).card) = D.card :=
  (card_eq_sum_card_fiberwise (s := D) (t := univ) (fun _ _ => mem_univ _)).symm

/-- Ordered distinct pairs whose endpoints have equal quotient labels give exactly
the nonzero elements of the kernel. -/
theorem fiber_second_moment (D : Finset A) (f : A →+ B)
    (perfect : ∀ g : A, g ≠ 0 → ∃! ab : A × A,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = g) :
    (∑ i : B, (D.filter fun x => f x = i).card * ((D.filter fun x => f x = i).card - 1))
      = Nat.card f.ker - 1 := by
  let pairs := D.offDiag.filter (fun xy => f (xy.1 - xy.2) = 0)
  have split := card_eq_sum_card_fiberwise (s := pairs) (t := univ)
    (f := fun xy : A × A => f xy.1) (fun _ _ => mem_univ _)
  have local_pairs (i : B) :
      pairs.filter (fun xy => f xy.1 = i) = (D.filter fun x => f x = i).offDiag := by
    ext xy
    simp only [pairs, mem_filter, mem_offDiag, map_sub, sub_eq_zero]
    grind
  simp_rw [local_pairs, offDiag_card, ← Nat.mul_sub_one] at split
  rw [← split, difference_fiber_card D f perfect]
  have hzero : (0 : A) ∈ univ.filter (fun x => f x = 0) := by simp
  rw [card_erase_of_mem hzero]
  apply congrArg (· - 1)
  change _ = Nat.card {x : A // f x = 0}
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The map from residues modulo v to residues modulo d has m elements in its
kernel when v = d*m. -/
theorem residue_kernel_card {v d m : ℕ} [NeZero v] [NeZero d] (hv : v = d * m)
    (dv : d ∣ v) :
    Nat.card (ZMod.castHom dv (ZMod d)).toAddMonoidHom.ker = m := by
  let f := (ZMod.castHom dv (ZMod d)).toAddMonoidHom
  have quot := QuotientAddGroup.quotientKerEquivOfSurjective f (ZMod.castHom_surjective dv)
  have h := f.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr quot.toEquiv, Nat.card_zmod, Nat.card_zmod] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne d)) (h.symm.trans hv)

/-- The first two integral equations on intersection numbers of a cyclic difference set. -/
theorem cyclic_counting {v d m n : ℕ} [NeZero v] [NeZero d] (hv : v = d * m)
    (dv : d ∣ v) (D : Finset (ZMod v)) (hd : D.card = n + 1)
    (perfect : ∀ g : ZMod v, g ≠ 0 → ∃! ab : ZMod v × ZMod v,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = g) :
    let a (i : ZMod d) := (D.filter (fun x => ZMod.castHom dv (ZMod d) x = i)).card
    (∑ i, a i) = n + 1 ∧ (∑ i, a i * (a i - 1)) = m - 1 := by
  let f := (ZMod.castHom dv (ZMod d)).toAddMonoidHom
  exact ⟨(fiber_sum D f).trans hd,
    (fiber_second_moment D f perfect).trans (congrArg (· - 1) (residue_kernel_card hv dv))⟩

/-- For a nonzero quotient displacement, every element of the corresponding coset
has exactly one ordered representation. -/
theorem fiber_cross_correlation (D : Finset A) (f : A →+ B) (surj : Function.Surjective f)
    (perfect : ∀ g : A, g ≠ 0 → ∃! ab : A × A,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = g) (h : B) (hh : h ≠ 0) :
    (∑ i : B, (D.filter fun x => f x = i).card * (D.filter fun x => f x = i - h).card)
      = Nat.card f.ker := by
  let pairs := D.offDiag.filter (fun xy => f (xy.1 - xy.2) = h)
  have split := card_eq_sum_card_fiberwise (s := pairs) (t := univ)
    (f := fun xy : A × A => f xy.1) (fun _ _ => mem_univ _)
  have local_pairs (i : B) :
      pairs.filter (fun xy => f xy.1 = i) =
        (D.filter fun x => f x = i) ×ˢ (D.filter fun y => f y = i - h) := by
    ext xy
    simp only [pairs, mem_filter, mem_product, mem_offDiag, map_sub]
    constructor
    · rintro ⟨⟨⟨hx, hy, _⟩, he⟩, hi⟩
      refine ⟨⟨hx, hi⟩, hy, ?_⟩
      rw [← hi, ← he]
      abel
    · rintro ⟨⟨hx, hi⟩, hy, hj⟩
      have he : f xy.1 - f xy.2 = h := by rw [hi, hj]; abel
      exact ⟨⟨⟨hx, hy, fun t => hh (he ▸ (t ▸ sub_self _))⟩, he⟩, hi⟩
  simp_rw [local_pairs, card_product] at split
  rw [← split, difference_fiber_card D f perfect]
  have hz : (0 : A) ∉ univ.filter (fun x => f x = h) := by simp [hh.symm]
  rw [erase_eq_of_notMem hz]
  calc
    _ = Nat.card {x : A // f x = h} := by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    _ = Nat.card f.ker := Nat.card_congr (AddMonoidHom.fiberEquivKerOfSurjective surj h)

/-- Full cyclic autocorrelation, including the diagonal. -/
theorem cyclic_autocorrelation {v d m n : ℕ} [NeZero v] [NeZero d] (hv : v = d * m)
    (dv : d ∣ v) (D : Finset (ZMod v)) (hd : D.card = n + 1)
    (perfect : ∀ g : ZMod v, g ≠ 0 → ∃! ab : ZMod v × ZMod v,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = g) (h : ZMod d) :
    let a (i : ZMod d) := (D.filter (fun x => ZMod.castHom dv (ZMod d) x = i)).card
    (∑ i, a i * a (i - h)) = m + (if h = 0 then n else 0) := by
  let f := (ZMod.castHom dv (ZMod d)).toAddMonoidHom
  let a (i : ZMod d) := (D.filter (fun x => f x = i)).card
  change (∑ i, a i * a (i - h)) = _
  by_cases hh : h = 0
  · subst h
    simp only [sub_zero, ite_true, eq_self]
    obtain ⟨h₁, h₂⟩ := cyclic_counting hv dv D hd perfect
    change (∑ i, a i) = n + 1 at h₁
    change (∑ i, a i * (a i - 1)) = m - 1 at h₂
    have mul_self (x : ℕ) : x * x = x * (x - 1) + x := by
      cases x with
      | zero => rfl
      | succ x => simp [Nat.mul_succ]
    simp_rw [mul_self, sum_add_distrib, h₁, h₂]
    have hm : m ≠ 0 := by
      intro t
      exact NeZero.ne v (by simpa [t] using hv)
    omega
  · rw [if_neg hh, add_zero]
    exact (fiber_cross_correlation D f (ZMod.castHom_surjective dv) perfect h hh).trans
      (residue_kernel_card hv dv)

end PerfectDifferenceQuotient

namespace PlaneCyclicQuotient
open Finset

theorem residue_fiber_size {v d : ℕ} [NeZero v] [NeZero d] (hd : d ∣ v) (r : ZMod d) :
    (univ.filter (fun a : ZMod v ↦ ZMod.castHom hd (ZMod d) a = r)).card = v/d := by
  classical
  let f := (ZMod.castHom hd (ZMod d)).toAddMonoidHom
  let a (x : ZMod d) := (univ.filter (fun t : ZMod v ↦ f t = x)).card
  have hs : Function.Surjective f := ZMod.castHom_surjective hd
  have h (x : ZMod d) : a x = a r :=
    AddMonoidHom.card_fiber_eq_of_mem_range f (hs x) (hs r)
  have ht : v = ∑ x, a x := by
    simpa only [Finset.card_univ, ZMod.card] using
      (card_eq_sum_card_fiberwise (s := (univ : Finset (ZMod v))) (t := univ)
        (f:=f) (fun _ _ ↦ mem_univ _))
  have he : v = d * a r := ht.trans (by simpa [ZMod.card] using sum_const_nat (s:=univ) (fun x _ ↦ h x))
  change a r = v/d
  simpa [NeZero.pos d] using (congrArg (· / d) he).symm

theorem fiber_modEq {n p d j : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hd : d ∣ n^2+n+1) (hj : 0 < j) (hm : (p : ZMod d)^j = -1)
    (D : Finset (ZMod (n^2+n+1))) (hD : D.card = n+1)
    (huniq : ∀ g : ZMod (n^2+n+1), g ≠ 0 →
      ∃! ab : ZMod (n^2+n+1) × ZMod (n^2+n+1),
        ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) (r : ZMod d) :
    (D.filter (fun a ↦ ZMod.castHom hd (ZMod d) a = r)).card ≡ (n^2+n+1)/d [MOD p] := by
  classical
  let : NeZero d := ⟨by rintro rfl; simp at hd⟩
  let pred (x : ZMod (n^2+n+1)) := ZMod.castHom hd (ZMod d) x = r
  have hc := complement_fiber_sieve hp hd hj hm D hD huniq r
  have hs : (D.filter pred).card + (Dᶜ.filter pred).card = (n^2+n+1)/d := by
    rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union]
    convert residue_fiber_size hd r using 1
    congr 1
    ext x
    simp [pred]
    constructor
    · intro hx; exact mem_filter.mpr ⟨mem_univ x, hx⟩
    · intro hx; exact (mem_filter.mp hx).2
  rw [← hs]
  change _ % p = ((D.filter pred).card + (Dᶜ.filter pred).card) % p
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hc, add_zero, Nat.mod_mod]

theorem fiber_bound {n p d j : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hd : d ∣ n^2+n+1) (hj : 0 < j) (hm : (p : ZMod d)^j = -1)
    (D : Finset (ZMod (n^2+n+1))) (hD : D.card = n+1)
    (huniq : ∀ g : ZMod (n^2+n+1), g ≠ 0 →
      ∃! ab : ZMod (n^2+n+1) × ZMod (n^2+n+1),
        ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) : d * (((n^2+n+1)/d) % p) ≤ n+1 := by
  classical
  let : NeZero d := ⟨by rintro rfl; simp at hd⟩
  let f := ZMod.castHom hd (ZMod d)
  let a (r : ZMod d) := (D.filter (fun x ↦ f x = r)).card
  have hmin (r : ZMod d) : ((n^2+n+1)/d) % p ≤ a r :=
    (fiber_modEq hp hd hj hm D hD huniq r).symm.le.trans (Nat.mod_le _ _)
  calc
    _ = ∑ _ : ZMod d, ((n^2+n+1)/d) % p := by simp [ZMod.card]
    _ ≤ ∑ r, a r := sum_le_sum (fun r _ ↦ hmin r)
    _ = n+1 := by
      rw [← hD]
      exact (card_eq_sum_card_fiberwise (s:=D) (t:=univ) (f:=f) (fun _ _ ↦ mem_univ _)).symm

theorem no_order_twenty_six_cyclic (D : Finset (ZMod 703)) (hD : D.card = 27)
    (huniq : ∀ g : ZMod 703, g ≠ 0 → ∃! ab : ZMod 703 × ZMod 703,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) : False := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h := fiber_bound (n:=26) (p:=13) (d:=19) (j:=9) (by decide) (by decide) (by decide)
    (by decide) D hD huniq
  norm_num at h

end PlaneCyclicQuotient

namespace PlaneQuotientMoment
open Finset

/-- For occupancies all in the residue class r mod p, there is no integer
occupancy strictly between r and r+p. Summing (x-r)(x-r-p) ≥ 0 gives the bound. -/
theorem residue_moment {ι : Type*} [Fintype ι] (x : ι → ℕ) (p r : ℕ)
    (residue : ∀ i, x i ≡ r [MOD p]) :
    (2*r+p) * (∑ i, x i) ≤ (∑ i, x i^2) + Fintype.card ι * (r*(r+p)) := by
  have pointwise (i : ι) : (2*r+p) * x i ≤ x i^2 + r*(r+p) := by
    by_cases h : x i ≤ r
    · obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
      rw [hz]
      nlinarith [Nat.zero_le (z*(z+p))]
    · have h' := (residue i).symm.add_le_of_lt (Nat.lt_of_not_ge h)
      obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h'
      rw [hz]
      nlinarith [Nat.zero_le (z*(z+p))]
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, (x i^2 + r*(r+p)) :=
      sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => pointwise i)
    _ = _ := by rw [sum_add_distrib]; simp

/-- A second-moment obstruction for a cyclic planar difference set on any cyclic
quotient with a self-conjugate prime. The baseline r can be any representative
of the coset-size residue, including one above the smallest fiber size. -/
theorem cyclic_moment {n p d j m r : ℕ} [Fact p.Prime] [NeZero d]
    (hp : p ∣ n) (hv : n^2+n+1=d*m) (hj : 0 < j) (hw : (p : ZMod d)^j = -1)
    (hr : m ≡ r [MOD p]) (D : Finset (ZMod (n^2+n+1))) (hD : D.card = n+1)
    (perfect : ∀ g : ZMod (n^2+n+1), g ≠ 0 →
      ∃! ab : ZMod (n^2+n+1) × ZMod (n^2+n+1),
        ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) :
    (2*r+p)*(n+1) ≤ m+n+d*(r*(r+p)) := by
  classical
  let _ : NeZero (n^2+n+1) := ⟨by omega⟩
  have hd : d ∣ n^2+n+1 := ⟨m,hv⟩
  let x (i : ZMod d) := (D.filter (fun a => ZMod.castHom hd (ZMod d) a = i)).card
  have mod (i : ZMod d) : x i ≡ r [MOD p] := by
    have hi := PlaneCyclicQuotient.fiber_modEq hp hd hj hw D hD perfect i
    rw [show (n^2+n+1)/d=m by rw [hv, Nat.mul_div_cancel_left _ (NeZero.pos d)]] at hi
    exact hi.trans hr
  have sum : (∑ i, x i) = n+1 := (PerfectDifferenceQuotient.cyclic_counting hv hd D hD perfect).1
  have square : (∑ i, x i^2) = m+n := by
    simpa only [x, sub_zero, eq_self, ite_true, pow_two] using
      (PerfectDifferenceQuotient.cyclic_autocorrelation hv hd D hD perfect (0 : ZMod d))
  have h := residue_moment x p r mod
  rwa [sum,square,ZMod.card] at h

/-- The quotient of size 31 detects a contradiction at order 242:
the fiber cardinalities all equal 5 modulo 11, with sum 243 and square sum 2139. -/
theorem no_order_242 (D : Finset (ZMod 58807)) (hD : D.card = 243)
    (perfect : ∀ g : ZMod 58807, g ≠ 0 → ∃! ab : ZMod 58807 × ZMod 58807,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) : False := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h := cyclic_moment (n:=242) (p:=11) (d:=31) (j:=15) (m:=1897) (r:=5)
    (by decide) (by decide) (by decide) (by decide) (by decide) D hD perfect
  norm_num at h

/-- The shifted representative 22 gives a strict obstruction even though the
inequality at the least representative 9 passes, for this quotient of size 133. -/
theorem no_order_3887 (D : Finset (ZMod 15112657)) (hD : D.card = 3888)
    (perfect : ∀ g : ZMod 15112657, g ≠ 0 → ∃! ab : ZMod 15112657 × ZMod 15112657,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) : False := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  have h := cyclic_moment (n:=3887) (p:=13) (d:=133) (j:=9) (m:=113629) (r:=22)
    (by decide) (by decide) (by decide) (by decide) (by decide) D hD perfect
  norm_num at h

end PlaneQuotientMoment

namespace PlaneCyclicDescent
open AddMonoidAlgebra Finset

/-- Autocorrelation as the coefficient of the product with the reversed profile. -/
theorem profile_product {A R : Type*} [AddCommGroup A] [Fintype A] [Semiring R]
    (f : A → R) (h : A) :
    (((∑ a : A, single a (f a)) * (∑ b : A, single (-b) (f b))).coeff h) =
      ∑ a : A, f a * f (a-h) := by
  classical
  simp only [sum_mul, mul_sum, single_mul_single, coeff_sum, Finsupp.finsetSum_apply,
    coeff_single, Finsupp.single_apply]
  have iff (a b : A) : a + -b = h ↔ b = a-h := by
    constructor <;> intro e
    · rw [← e]; abel
    · rw [e]; abel
  rw [sum_comm]
  simp_rw [iff]
  simp

theorem weighted_twist {p d j : ℕ} [Fact p.Prime] (hm : (p : ZMod d)^j = -1)
    {ι : Type*} [Fintype ι] (g : ι → ZMod d) (f : ι → ZMod p) :
    (∑ a, single (g a) (f a))^(p^j) = ∑ a, single (-g a) (f a) := by
  let : CharP (AddMonoidAlgebra (ZMod p) (ZMod d)) p :=
    ⟨fun n ↦ by rw [natCast_def, single_eq_zero, ZMod.natCast_eq_zero_iff]⟩
  rw [sum_pow_char_pow p j]
  simp [single_pow, nsmul_eq_mul, hm, ZMod.pow_card_pow]

theorem profile_divisible {p d j : ℕ} [NeZero d] [Fact p.Prime]
    (hj : 0 < j) (hm : (p : ZMod d)^j = -1) (X : ZMod d → ℤ)
    (hc : ∀ h, (p : ℤ) ∣ ∑ a, X a * X (a-h)) (a : ZMod d) : (p : ℤ) ∣ X a := by
  classical
  let f (a : ZMod d) : ZMod p := X a
  have hz : (∑ a, single a (f a)) * (∑ b, single (-b) (f b)) = 0 := by
    apply AddMonoidAlgebra.ext
    ext h
    rw [profile_product]
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hc h)
    simpa [f] using he
  have h1 := weighted_twist hm id f
  have h2 := weighted_twist hm (fun a : ZMod d ↦ -a) f
  simp only [id_eq] at h1
  simp only [neg_neg] at h2
  have hw := PlaneCyclicFrobenius.zero_of_reciprocal_powers
    (Nat.one_lt_pow hj.ne' (Fact.out : p.Prime).one_lt) h1 h2 hz
  have ha := congrArg (fun w : AddMonoidAlgebra (ZMod p) (ZMod d) ↦ w.coeff a) hw
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  simpa [f, Finsupp.finsetSum_apply, Finsupp.single_apply] using ha

/-- At a semiprimitive prime, a primitive multiple of an integral cyclic
autocorrelation has even prime multiplicity. -/
theorem even_multiplicity {d n p j : ℕ} [NeZero d] [Fact p.Prime] (hn : 0 < n)
    (hj : 0 < j) (hm : (p : ZMod d)^j = -1) (X G : ZMod d → ℤ)
    (hG : ∃ a b, G a - G b = 1)
    (hXX : ∀ h, ∑ a : ZMod d, X a * X (a-h) = (n:ℤ)*G h) : Even (n.factorization p) := by
  classical
  have pp : p.Prime := Fact.out
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases hpn : p ∣ n
    · have hc (t : ZMod d) : (p : ℤ) ∣ ∑ a, X a * X (a-t) := by
        rw [hXX]
        exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpn) _
      choose Y hY using profile_divisible hj hm X hc
      have hYsum (t : ZMod d) :
          (n : ℤ)*G t = (p:ℤ)^2 * ∑ a, Y a * Y (a-t) := by
        rw [← hXX, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [hY a, hY (a-t)]
        ring
      obtain ⟨a,b,hab⟩ := hG
      have hd (t : ZMod d) : (p : ℤ)^2 ∣ (n:ℤ)*G t := ⟨_, hYsum t⟩
      have hsub := dvd_sub (hd a) (hd b)
      rw [← mul_sub, hab, mul_one] at hsub
      have hsq : p^2 ∣ n := by exact_mod_cast hsub
      obtain ⟨k,hk⟩ := hsq
      have hkpos : 0 < k := by
        by_contra! hk0
        have : k = 0 := by omega
        simp [this] at hk
        omega
      have hpow : 1 < p^2 := Nat.one_lt_pow (by decide) pp.one_lt
      have hlt : k < n := by
        rw [hk]
        simpa using Nat.mul_lt_mul_of_pos_right hpow hkpos
      have hy (t : ZMod d) : ∑ a, Y a * Y (a-t) = (k:ℤ)*G t := by
        have eq := hYsum t
        rw [hk, Nat.cast_mul, Nat.cast_pow, mul_assoc] at eq
        exact (mul_left_cancel₀ (pow_ne_zero 2 (by exact_mod_cast pp.ne_zero)) eq).symm
      have hke := ih k hlt hkpos Y hy
      rw [hk, Nat.factorization_mul (pow_ne_zero 2 pp.ne_zero) hkpos.ne', pp.factorization_pow]
      simpa using even_two.add hke
    · simp [Nat.factorization_eq_zero_of_not_dvd hpn]

end PlaneCyclicDescent

namespace PlaneCyclicQuotient
open Finset

/-- Centering the quotient profile by the full fiber size factors its integer
autocorrelation as the plane order times a profile with a primitive difference. -/
theorem complement_profile {n d m : ℕ} [NeZero d]
    (hv : n^2+n+1 = d*m) (hd : d ∣ n^2+n+1)
    (D : Finset (ZMod (n^2+n+1))) (hD : D.card = n+1)
    (perfect : ∀ g : ZMod (n^2+n+1), g ≠ 0 →
      ∃! ab : ZMod (n^2+n+1) × ZMod (n^2+n+1),
        ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) :
    ∃ X : ZMod d → ℤ, ∀ h : ZMod d, (∑ i, X i * X (i-h)) =
      (n : ℤ) * ((m : ℤ) * (n-1) + (if h=0 then 1 else 0)) := by
  classical
  let f := (ZMod.castHom hd (ZMod d)).toAddMonoidHom
  let a (i : ZMod d) : ℤ := (D.filter (fun x => f x=i)).card
  refine ⟨fun i => (m : ℤ) - a i, ?_⟩
  intro h
  have sum_a : (∑ i, a i) = (n : ℤ)+1 := by
    have e := (PerfectDifferenceQuotient.fiber_sum D f).trans hD
    dsimp only [a]
    exact_mod_cast e
  have translated : (∑ i, a (i-h)) = (n : ℤ)+1 := by
    simpa [sub_eq_add_neg] using (Equiv.sum_comp (Equiv.addRight (-h)) a).trans sum_a
  have corr : (∑ i, a i * a (i-h)) = (m : ℤ) + (if h=0 then (n : ℤ) else 0) := by
    have e := PerfectDifferenceQuotient.cyclic_autocorrelation hv hd D hD perfect h
    dsimp only at e
    dsimp only [a, f]
    split_ifs at * <;> exact_mod_cast e
  have expand (i : ZMod d) : ((m:ℤ)-a i)*(m-a (i-h)) =
      (m:ℤ)*m - m*a i - m*a (i-h) + a i*a (i-h) := by ring
  simp_rw [expand, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_a, translated, corr]
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have dv : (n:ℤ)^2+n+1 = d*m := by exact_mod_cast hv
  split_ifs <;> linear_combination -(m:ℤ) * dv

end PlaneCyclicQuotient

namespace PlaneCyclicQuotient

/-- A prime self-conjugate modulo any nontrivial divisor of the group order
has even valuation in the order of a cyclic plane. -/
theorem even_of_quotient {n p d j m : ℕ} [Fact p.Prime] (hn : 0<n) (hd : 1<d)
    (hv : n^2+n+1=d*m) (hj : 0<j) (hm : (p : ZMod d)^j = -1)
    (D : Finset (ZMod (n^2+n+1))) (hD : D.card=n+1)
    (perfect : ∀ g : ZMod (n^2+n+1), g ≠ 0 →
      ∃! ab : ZMod (n^2+n+1) × ZMod (n^2+n+1),
        ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) : Even (n.factorization p) := by
  let : NeZero d := ⟨by omega⟩
  let : Fact (1 < d) := ⟨hd⟩
  obtain ⟨X,hX⟩ := complement_profile hv ⟨m,hv⟩ D hD perfect
  let G (h : ZMod d) : ℤ := (m : ℤ) * (n-1) + (if h=0 then 1 else 0)
  have primitive : ∃ a b, G a - G b = 1 := ⟨0,1, by simp [G]⟩
  exact PlaneCyclicDescent.even_multiplicity hn hj hm X G primitive hX

/-- At order 250, the prime 2 is self-conjugate modulo 3 and has odd valuation. -/
theorem no_order_250_cyclic (D : Finset (ZMod 62751)) (hD : D.card=251)
    (perfect : ∀ g : ZMod 62751, g ≠ 0 → ∃! ab : ZMod 62751 × ZMod 62751,
      ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1-ab.2=g) : False := by
  have even := even_of_quotient (n:=250) (p:=2) (d:=3) (m:=20917) (j:=1)
    (by decide) (by decide) (by decide) (by decide) (by decide) D hD perfect
  have v : (250 : ℕ).factorization 2 = 1 := by
    rw [show 250 = 2 * 125 by decide, Nat.factorization_mul (by decide) (by decide)]
    simp [Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 125), Nat.prime_two.factorization_self]
  rw [v] at even
  exact (by decide : ¬ Even (1 : ℕ)) even

end PlaneCyclicQuotient

namespace PlaneCollineation

open Configuration

private theorem incidence_pow {P L : Type*} [Membership P L]
    (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l) (k : ℕ) (x : P) (l : L) :
    x ∈ l ↔ (e ^ k) x ∈ (t ^ k) l := by
  induction k with
  | zero => simp
  | succ k ih =>
    simpa only [pow_succ', Equiv.Perm.mul_apply] using (ih.trans (inc _ _))

private theorem line_power_eq_one {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l) (p : ℕ) (hep : e^p=1) :
    t^p=1 := by
  classical
  let _ : ProjectivePlane P L := pp
  ext l
  have htwo := ProjectivePlane.two_lt_pointCount P l
  let _ : Nontrivial {x : P // x ∈ l} := Finite.one_lt_card_iff_nontrivial.mp
    ((show 1 < 2 by decide).trans htwo)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne {x : P // x ∈ l}
  have keep (z : P) : z ∈ l ↔ z ∈ (t ^ p) l := by
    simpa [hep] using incidence_pow e t inc p z l
  exact ((Nondegenerate.eq_or_eq x.property y.property ((keep x).mp x.property)
    ((keep y).mp y.property)).resolve_left (fun h => hxy (Subtype.ext h))).symm

/-- A permutation of prime order on as many elements has a single orbit.
The inverse of the resulting labeling sends a residue to the corresponding
iterate of a moved point. -/
private theorem prime_orbit {A : Type*} [Fintype A] {p : ℕ} [Fact p.Prime]
    (e : Equiv.Perm A) (hA : Fintype.card A = p) (he : orderOf e = p) :
    ∃ (a : A) (E : ZMod p ≃ A), e a ≠ a ∧ ∀ i, E i = (e ^ i.val) a := by
  classical
  have hp : p.Prime := Fact.out
  have hmoved : ∃ a, e a ≠ a := by
    by_contra! h
    have h1 : e = 1 := Equiv.ext h
    exact hp.ne_one (he.symm.trans (orderOf_eq_one_iff.mpr h1))
  obtain ⟨a, ha⟩ := hmoved
  have hpow : e ^ p = 1 := he ▸ pow_orderOf_eq_one e
  have hper : Function.IsPeriodicPt e p a := by
    change (⇑e)^[p] a = a
    rw [← Equiv.Perm.coe_pow, hpow]
    rfl
  have hperiod : Function.minimalPeriod (⇑e) a = p :=
    Function.minimalPeriod_eq_prime_iff.mpr ⟨hper, ha⟩
  let f (i : ZMod p) := (e ^ i.val) a
  have hinj : Function.Injective f := by
    intro i j hij
    apply ZMod.val_injective p
    apply (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
      (show i.val < Function.minimalPeriod (⇑e) a by rw [hperiod]; exact i.val_lt)
      (show j.val < Function.minimalPeriod (⇑e) a by rw [hperiod]; exact j.val_lt)).mp
    simpa only [f, Equiv.Perm.coe_pow] using hij
  have hf := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hinj, (ZMod.card p).trans hA.symm⟩
  exact ⟨a, Equiv.ofBijective f hf, ha, fun _ => rfl⟩

/-- If the number of points is prime, a collineation of that order induces
a cyclic development. Preservation of incidence determines its action on lines. -/
theorem development_of_prime_order {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) {p : ℕ} [Fact p.Prime]
    (hp : pp.order ^ 2 + pp.order + 1 = p)
    (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l) (he : orderOf e = p) :
    ∃ (E : P ≃ ZMod p) (T : L ≃ ZMod p) (D : Finset (ZMod p)),
      ∀ (x : P) (l : L), x ∈ l ↔ E x - T l ∈ D := by
  classical
  let _ : ProjectivePlane P L := pp
  have hep : e ^ p = 1 := he ▸ pow_orderOf_eq_one e
  obtain ⟨a, E, ha, hE⟩ := prime_orbit e ((ProjectivePlane.card_points P L).trans hp) he
  have htp := line_power_eq_one pp e t inc p hep
  have ht1 : t ≠ 1 := by
    intro h1
    let l : L := HasLines.mkLine ha.symm
    have hxl : a ∈ l := (HasLines.mkLine_ax ha.symm).1
    obtain ⟨x, hx⟩ := Nondegenerate.exists_point (P := P) l
    obtain ⟨i, rfl⟩ := E.surjective x
    apply hx
    rw [hE]
    simpa [h1] using (incidence_pow e t inc i.val a l).mp hxl
  have ht : orderOf t = p := ((Nat.dvd_prime (Fact.out : p.Prime)).mp
    (orderOf_dvd_of_pow_eq_one htp)).resolve_left (fun h => ht1 (orderOf_eq_one_iff.mp h))
  obtain ⟨l, T, _, hT⟩ := prime_orbit t ((ProjectivePlane.card_lines P L).trans hp) ht
  let D := Finset.univ.filter (fun i : ZMod p => E i ∈ l)
  refine ⟨E.symm, T.symm, D, ?_⟩
  intro x m
  obtain ⟨i, rfl⟩ := E.surjective x
  obtain ⟨j, rfl⟩ := T.surjective m
  have shift (u v : ZMod p) : (e ^ u.val) (E v) = E (u + v) := by
    rw [hE, hE, ← Equiv.Perm.mul_apply, ← pow_add, ZMod.val_add]
    have hm := pow_mod_orderOf e (u.val + v.val)
    rw [he] at hm
    exact congrArg (fun z : Equiv.Perm P => z a) hm.symm
  have trans := incidence_pow e t inc j.val (E (i - j)) l
  rw [shift, add_sub_cancel, ← hT] at trans
  simpa [D] using trans.symm

/-- An order-twelve projective plane has no collineation whose permutation
on points has order 157. -/
theorem no_order_157 {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (hn : pp.order = 12)
    (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l) (he : orderOf e = 157) : False := by
  let _ : ProjectivePlane P L := pp
  let : Fact (Nat.Prime 157) := ⟨by norm_num1⟩
  obtain ⟨E, T, D, hinc⟩ := development_of_prime_order pp (p := 157) (by rw [hn]; decide) e t inc he
  obtain ⟨hc, hu⟩ := PlaneSinger.difference_set_of_development E T D hinc
  exact PlaneCyclic.no_order_twelve_cyclic D (by simpa [hn] using hc) hu

end PlaneCollineation

namespace PlaneIncidenceRank
open Matrix Finset
variable {P L : Type*} [Fintype P] [Fintype L]

/-- Integral lifting when the order is p times a p-adic unit. -/
theorem mod_kernel_subset_rows [Nonempty P] {p : ℕ} [Fact p.Prime] {t : ℤ}
    (ht : (t : ZMod p) ≠ 0) (M : Matrix L P ℤ)
    (hcol : ∀ i, ∑ l, M l i = (p:ℤ)*t+1)
    (hgram : ∀ X : P → ℤ, ∀ i, (Mᵀ *ᵥ (M *ᵥ X)) i = (p:ℤ)*t*X i + ∑ j, X j) :
    let A := M.map (Int.castRingHom (ZMod p))
    LinearMap.ker A.mulVecLin ≤ LinearMap.range Aᵀ.mulVecLin := by
  classical
  intro A x hx
  change A *ᵥ x = 0 at hx
  let X (i : P) : ℤ := (x i).val
  have hd (l : L) : (p : ℤ) ∣ (M *ᵥ X) l := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa [A, X, Matrix.mulVec, dotProduct] using congrFun hx l
  choose Y hY using hd
  have hscaled (i : P) : (p:ℤ) * ((Mᵀ *ᵥ Y) i - t*X i) = ∑ j, X j := by
    have he := hgram X i
    have eq : (Mᵀ *ᵥ (M *ᵥ X)) i = (p:ℤ) * (Mᵀ *ᵥ Y) i := by
      calc
        _ = ∑ l, M l i * ((p:ℤ)*Y l) := Finset.sum_congr rfl (fun l _ => by rw [hY l]; rfl)
        _ = _ := by simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
    rw [eq] at he
    linear_combination he
  let z : P := Classical.choice ‹Nonempty P›
  let c : ℤ := (Mᵀ *ᵥ Y) z - t * X z
  have ha (i : P) : (Mᵀ *ᵥ Y) i = t*X i+c := by
    have eq := (hscaled i).trans (hscaled z).symm
    have h := mul_left_cancel₀ (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) eq
    dsimp [c]
    linear_combination h
  let R := LinearMap.range Aᵀ.mulVecLin
  have hy : (fun i ↦ ((Mᵀ *ᵥ Y) i : ZMod p)) ∈ R := by
    refine ⟨fun l ↦ Y l, ?_⟩
    ext i
    simp [A, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
  have h1 : (fun _ : P ↦ (1 : ZMod p)) ∈ R := by
    refine ⟨fun _ ↦ 1, ?_⟩
    ext i
    have hh := congrArg (Int.castRingHom (ZMod p)) (hcol i)
    simpa [A, Matrix.mulVec, Matrix.vecMul, dotProduct] using hh
  have hh := R.smul_mem (t:ZMod p)⁻¹ (R.sub_mem hy (R.smul_mem (c:ZMod p) h1))
  change x ∈ R
  convert hh using 1
  ext i
  simp [ha, X, ht]

theorem rank_lower [Nonempty P] {p : ℕ} [Fact p.Prime] {t : ℤ}
    (ht : (t : ZMod p) ≠ 0) (M : Matrix L P ℤ)
    (hcol : ∀ i, ∑ l, M l i = (p:ℤ)*t+1)
    (hgram : ∀ X : P → ℤ, ∀ i, (Mᵀ *ᵥ (M *ᵥ X)) i = (p:ℤ)*t*X i + ∑ j, X j) :
    Fintype.card P ≤ 2 * (M.map (Int.castRingHom (ZMod p))).rank := by
  classical
  let A := M.map (Int.castRingHom (ZMod p))
  have hle := Submodule.finrank_mono (mod_kernel_subset_rows ht M hcol hgram)
  change Module.finrank (ZMod p) (LinearMap.ker A.mulVecLin) ≤ Aᵀ.rank at hle
  rw [Matrix.rank_transpose] at hle
  have hn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at hn
  change A.rank + _ = _ at hn
  change _ ≤ 2 * A.rank
  omega

theorem rank_lower_of_gram [Nonempty P] {p : ℕ} [Fact p.Prime] {t : ℤ} [DecidableEq P]
    (ht : (t : ZMod p) ≠ 0) (M : Matrix L P ℤ)
    (hcol : ∀ i, ∑ l, M l i = (p:ℤ)*t+1)
    (hgram : Mᵀ*M = ((p:ℤ)*t) • (1 : Matrix P P ℤ) + Matrix.of (fun _ _ : P ↦ (1:ℤ))) :
    Fintype.card P ≤ 2 * (M.map (Int.castRingHom (ZMod p))).rank := by
  apply rank_lower ht M hcol
  intro X i
  rw [Matrix.mulVec_mulVec, hgram, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp [Matrix.mulVec, dotProduct, mul_assoc]

open Configuration

theorem plane_rank_exact [Membership P L] [pp : ProjectivePlane P L]
    [DecidableRel (fun (x:P) (l:L) ↦ x ∈ l)]
    {p t : ℕ} [Fact p.Prime] (horder : pp.order = p * t) (ht : ¬ p ∣ t)
    (M : Matrix L P ℤ) (hM : ∀ l x, M l x = if x ∈ l then 1 else 0) :
    2 * (M.map (Int.castRingHom (ZMod p))).rank = Fintype.card P + 1 := by
  classical
  have hsum (l : L) : ∑ x : P, M l x = (pp.order : ℤ)+1 := by
    simp only [hM, Finset.sum_boole]
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    change (pointCount P l : ℤ) = _
    rw [ProjectivePlane.pointCount_eq P l, Nat.cast_add, Nat.cast_one]
  have gram : M*Mᵀ = ((p:ℤ)*t) • (1 : Matrix L L ℤ) + Matrix.of (fun _ _ : L ↦ (1:ℤ)) := by
    ext l m
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hM, ite_mul, one_mul, zero_mul,
      ← ite_and, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    by_cases e : l=m
    · subst m
      simp only [and_self, Finset.sum_boole, Matrix.one_apply_eq, mul_one]
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      change (pointCount P l : ℤ) = _
      simp [ProjectivePlane.pointCount_eq P l, horder]
    · obtain ⟨a, ha, hu⟩ := HasPoints.existsUnique_point P L l m e
      have h (x : P) : (x ∈ l ∧ x ∈ m) ↔ x=a := ⟨hu x, fun ex => ex ▸ ha⟩
      simp [h, e]
  let A := M.map (Int.castRingHom (ZMod p))
  have hA (l : L) (x : P) : A l x = if x ∈ l then 1 else 0 := by
    change ((M l x : ℤ) : ZMod p) = _
    rw [hM]
    split <;> simp
  have ub := PlaneCodeHelpers.code_finrank_bound p A hA ⟨t,horder⟩
  have upper : 2 * A.rank ≤ Fintype.card P + 1 := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact ub
  change 2 * (M.map (Int.castRingHom (ZMod p))).rank ≤ Fintype.card P + 1 at upper

  let : Nonempty L := by obtain ⟨_,_,_,l,_⟩ := pp.exists_config; exact ⟨l⟩
  have hu : ((t:ℤ) : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using ht
  have lb := rank_lower_of_gram (p:=p) (t:=(t:ℤ)) hu Mᵀ
    (by simpa [horder] using hsum) (by simpa using gram)
  have eq : Mᵀ.map (Int.castRingHom (ZMod p)) = (M.map (Int.castRingHom (ZMod p)))ᵀ := rfl
  rw [eq, Matrix.rank_transpose, ← ProjectivePlane.card_points_eq_card_lines P L] at lb
  have hcard := ProjectivePlane.card_points P L
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self pp.order
  rw [Nat.mul_add, Nat.mul_one, ← sq] at hk
  omega

theorem ternary_rank_79 [Membership P L] [pp : ProjectivePlane P L]
    [DecidableRel (fun (x:P) (l:L) ↦ x ∈ l)] (horder : pp.order = 12)
    (M : Matrix L P ℤ) (hM : ∀ l x, M l x = if x ∈ l then 1 else 0) :
    (M.map (Int.castRingHom (ZMod 3))).rank = 79 := by
  have h := plane_rank_exact (p:=3) (t:=4) horder (by decide) M hM
  rw [ProjectivePlane.card_points P L, horder] at h
  omega

end PlaneIncidenceRank

namespace PlaneCollineation

open Configuration

/-- A permutation whose pth power is the identity fixes every member of
an invariant set of cardinality less than the prime p. -/
private theorem fixed_on_small_set {A : Type*} [Finite A] {p : ℕ} [Fact p.Prime]
    (e : Equiv.Perm A) (he : e ^ p = 1) (S : Set A)
    (hS : Set.MapsTo e S S) (hcard : Nat.card S < p) {a : A} (ha : a ∈ S) :
    e a = a := by
  classical
  let _ := Fintype.ofFinite S
  let f := Set.MapsTo.restrict e S S hS
  let z : S := ⟨a, ha⟩
  have per : Function.IsPeriodicPt f p z := by
    apply Subtype.ext
    change ((Set.MapsTo.restrict e S S hS)^[p] z : A) = z
    rw [hS.coe_iterate_restrict, ← Equiv.Perm.coe_pow, he]
    rfl
  by_contra h
  have hperiod : Function.minimalPeriod f z = p :=
    Function.minimalPeriod_eq_prime_iff.mpr
      ⟨per, fun hz => h (congrArg Subtype.val hz)⟩
  have bound := Function.minimalPeriod_le_card (f := f) (x := z)
  rw [hperiod, ← Nat.card_eq_fintype_card] at bound
  exact (not_lt_of_ge bound) hcard

/-- A collineation of prime order greater than the number of points on a
line acts without fixed points. In particular its order divides the number
of points of the plane. -/
theorem large_prime_action {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) {p : ℕ} (hp : p.Prime) (hlarge : pp.order + 1 < p)
    (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l) (he : orderOf e = p) :
    (∀ x : P, e x ≠ x) ∧ p ∣ pp.order ^ 2 + pp.order + 1 := by
  classical
  let _ : ProjectivePlane P L := pp
  let _ : Fact p.Prime := ⟨hp⟩
  have hep : e ^ p = 1 := he ▸ pow_orderOf_eq_one e
  have htp := line_power_eq_one pp e t inc p hep
  have free (a : P) : e a ≠ a := by
    intro ha
    have lines (l : L) (hal : a ∈ l) : t l = l := by
      apply fixed_on_small_set t htp {m : L | a ∈ m} _ _ hal
      · intro m hm
        change a ∈ t m
        change a ∈ m at hm
        simpa only [ha] using (inc a m).mp hm
      · exact (ProjectivePlane.lineCount_eq L a).trans_lt hlarge
    have points (l : L) (hl : t l = l) (x : P) (hx : x ∈ l) : e x = x := by
      apply fixed_on_small_set e hep {z : P | z ∈ l} _ _ hx
      · intro z hz
        change e z ∈ l
        change z ∈ l at hz
        simpa only [hl] using (inc z l).mp hz
      · exact (ProjectivePlane.pointCount_eq P l).trans_lt hlarge
    have h1 : e = 1 := by
      ext x
      by_cases hax : a = x
      · exact hax ▸ ha
      · let l : L := HasLines.mkLine hax
        exact points l (lines l (HasLines.mkLine_ax hax).1) x (HasLines.mkLine_ax hax).2
    exact hp.ne_one (he.symm.trans (orderOf_eq_one_iff.mpr h1))
  refine ⟨free, ?_⟩
  rw [← ProjectivePlane.card_points P L]
  by_contra h
  obtain ⟨a, ha⟩ := Equiv.Perm.exists_fixed_point_of_prime (n := 1) h
    (σ := e) (by simpa using hep)
  exact free a ha

/-- In a plane of order twelve, every prime divisor of the order of a
collineation's permutation on points is at most thirteen. -/
theorem prime_divisor_le_thirteen {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (hn : pp.order = 12)
    (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ orderOf e) : p ≤ 13 := by
  classical
  by_contra! hlarge
  let k := orderOf e / p
  have hk : orderOf (e ^ k) = p := orderOf_pow_orderOf_div (orderOf_pos e).ne' hd
  have h := (large_prime_action pp hp (by omega) (e ^ k) (t ^ k) (incidence_pow e t inc k) hk).2
  have h157 : p ∣ 157 := by simpa [hn] using h
  have heq : p = 157 := ((Nat.dvd_prime (by norm_num1 : Nat.Prime 157)).mp h157).resolve_left hp.ne_one
  exact no_order_157 pp hn (e ^ k) (t ^ k) (incidence_pow e t inc k) (hk.trans heq)

end PlaneCollineation

namespace PlaneCollineation
open Configuration

/-- On the special line through x and its distinct image there are at most n+1
fixed points. The other fixed points determine distinct remaining rays at x. -/
theorem fixed_points_upper {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l) (hm : ∃ x : P, e x ≠ x) :
    Nat.card {x : P // e x = x} ≤ 2 * pp.order + 1 := by
  classical
  let _ : ProjectivePlane P L := pp
  obtain ⟨x, hx⟩ := hm
  let h : L := HasLines.mkLine hx.symm
  obtain ⟨xh, eh⟩ := HasLines.mkLine_ax (L:=L) hx.symm
  let F := {a : P // e a = a}
  let Out := {a : F // a.val ∉ h}
  let Pencil := {l : L // x ∈ l}
  let base : Pencil := ⟨h, xh⟩
  have diff (a : F) : x ≠ a.val := by
    rintro heq
    exact hx (heq ▸ a.property)
  let ray (a : F) : L := HasLines.mkLine (diff a)
  have hits (a : F) : x ∈ ray a ∧ a.val ∈ ray a := HasLines.mkLine_ax (diff a)
  let φ (u : Out) : {l : Pencil // l ≠ base} :=
    ⟨⟨ray u.val, (hits u.val).1⟩, fun hl => u.property
      ((congrArg (fun w : L ↦ u.val.val ∈ w)
        (show ray u.val = h from congrArg (fun a : Pencil ↦ a.val) hl)).mp (hits u.val).2)⟩
  have hinj : Function.Injective φ := by
    intro u v huv
    have he : ray u.val = ray v.val := congrArg (fun l : {l : Pencil // l ≠ base} => l.val.val) huv
    let l := ray u.val
    have hu : u.val.val ∈ l := (hits u.val).2
    have hv : v.val.val ∈ l := by change v.val.val ∈ ray u.val; rw [he]; exact (hits v.val).2
    by_contra ne
    have points : u.val.val ≠ v.val.val := fun eq => ne (Subtype.ext (Subtype.ext eq))
    have hu' : u.val.val ∈ t l := u.val.property ▸ (inc _ _).mp hu
    have hv' : v.val.val ∈ t l := v.val.property ▸ (inc _ _).mp hv
    have inv : l = t l := (Nondegenerate.eq_or_eq hu hv hu' hv').resolve_left points
    have exl : e x ∈ l := inv ▸ (inc x l).mp (hits u.val).1
    have eq : l = h := (Nondegenerate.eq_or_eq (hits u.val).1 exl xh eh).resolve_left hx.symm
    exact u.property ((congrArg (fun w : L ↦ u.val.val ∈ w) eq).mp hu)
  have out := Fintype.card_le_of_injective φ hinj
  have pincard : Fintype.card Pencil = pp.order+1 := by
    simpa [Pencil, lineCount, Nat.card_eq_fintype_card] using ProjectivePlane.lineCount_eq L x
  rw [Fintype.card_subtype_compl (fun l : Pencil => l = base), Fintype.card_subtype_eq, pincard] at out
  have inside : Fintype.card {a : F // a.val ∈ h} ≤ pp.order+1 := by
    let g (u : {a : F // a.val ∈ h}) : {a : P // a ∈ h} := ⟨u.val.val,u.property⟩
    have bound := Fintype.card_le_of_injective g fun _ _ eq =>
      Subtype.ext (Subtype.ext (congrArg (fun z : {q : P // q ∈ h} ↦ z.val) eq))
    have hsize : Fintype.card {a : P // a ∈ h} = pp.order+1 := by
      simpa [pointCount, Nat.card_eq_fintype_card] using ProjectivePlane.pointCount_eq P h
    exact bound.trans_eq hsize
  change Fintype.card {a : F // ¬a.val ∈ h} ≤ _ at out
  rw [Fintype.card_subtype_compl] at out
  rw [Nat.card_eq_fintype_card]
  change Fintype.card F ≤ _
  omega

end PlaneCollineation

namespace PlaneCollineation

open Configuration Finset

/-- An invariant thirteen-element set contains at least six fixed elements
of any permutation whose seventh power is the identity. -/
private theorem six_fixed_of_thirteen {A : Type*} [Fintype A] (e : Equiv.Perm A)
    (he : e ^ 7 = 1) (Q : A → Prop) (hQ : ∀ x, Q (e x) ↔ Q x)
    (hcard : Nat.card {x : A // Q x} = 13) :
    6 ≤ Nat.card {x : A // Q x ∧ e x = x} := by
  classical
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let f := e.subtypePerm hQ
  have hf : f ^ 7 = 1 := by
    simp only [f, Equiv.Perm.subtypePerm_pow, he]
    rfl
  have hm := Equiv.Perm.card_compl_support_modEq (n := 1) (p := 7) (σ := f) (by simpa using hf)
  change f.supportᶜ.card % 7 = Fintype.card {x : A // Q x} % 7 at hm
  rw [← Nat.card_eq_fintype_card, hcard] at hm
  have mem (z : {x : A // Q x}) : z ∈ f.supportᶜ ↔ e z.val = z.val := by
    rw [Finset.mem_compl, Equiv.Perm.mem_support, not_not]
    exact Subtype.ext_iff
  let E : (f.supportᶜ : Finset {x : A // Q x}) ≃ {x : A // Q x ∧ e x = x} :=
    { toFun := fun z => ⟨z.val.val, z.val.property, (mem _).mp z.property⟩
      invFun := fun z => ⟨⟨z.val, z.property.1⟩, (mem _).mpr z.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe]
  omega

/-- A collineation of order seven in a plane of order twelve would fix at
least thirty-one points. Its fixed lines through a fixed point meet only
at that point. -/
theorem order_seven_fixed_lower {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (hn : pp.order = 12) (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l) (he : orderOf e = 7) :
    31 ≤ Nat.card {x : P // e x = x} := by
  classical
  let _ : ProjectivePlane P L := pp
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hep : e ^ 7 = 1 := he ▸ pow_orderOf_eq_one e
  have htp := line_power_eq_one pp e t inc 7 hep
  have hcard : Fintype.card P = 157 := by rw [ProjectivePlane.card_points P L, hn]; decide
  obtain ⟨a, ha⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 7) (n := 1)
    (by rw [hcard]; decide) (σ := e) (by simpa using hep)
  let pencil := Finset.univ.filter (fun l : L => a ∈ l ∧ t l = l)
  let fixedOn (l : L) := Finset.univ.filter (fun x : P => x ∈ l ∧ e x = x)
  let other (l : L) := (fixedOn l).erase a
  let F := Finset.univ.filter (fun x : P => e x = x)
  have pencilCard : 6 ≤ pencil.card := by
    have H := six_fixed_of_thirteen t htp (fun l : L => a ∈ l)
      (fun l => by simpa only [ha] using (inc a l).symm)
      (by simpa [lineCount, hn] using ProjectivePlane.lineCount_eq L a)
    simpa only [pencil, Nat.card_eq_fintype_card, Fintype.card_subtype] using H
  have each (l : L) (hl : l ∈ pencil) : 5 ≤ (other l).card := by
    obtain ⟨hal, htl⟩ := (Finset.mem_filter.mp hl).2
    have H := six_fixed_of_thirteen e hep (fun x : P => x ∈ l)
      (fun x => by simpa only [htl] using (inc x l).symm)
      (by simpa [pointCount, hn] using ProjectivePlane.pointCount_eq P l)
    have h6 : 6 ≤ (fixedOn l).card := by
      simpa only [fixedOn, Nat.card_eq_fintype_card, Fintype.card_subtype] using H
    have mem : a ∈ fixedOn l := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hal, ha⟩
    change 5 ≤ ((fixedOn l).erase a).card
    rw [Finset.card_erase_of_mem mem]
    omega
  have disj : (pencil : Set L).PairwiseDisjoint other := by
    intro l hl m hm hlm
    apply Finset.disjoint_left.mpr
    intro x hxl hxm
    obtain ⟨hxa, hx⟩ := Finset.mem_erase.mp hxl
    have xl := (Finset.mem_filter.mp hx).2.1
    have xm := (Finset.mem_filter.mp (Finset.mem_erase.mp hxm).2).2.1
    exact hlm ((Nondegenerate.eq_or_eq xl (Finset.mem_filter.mp hl).2.1
      xm (Finset.mem_filter.mp hm).2.1).resolve_left hxa)
  have sub : pencil.biUnion other ⊆ F.erase a := by
    intro x hx
    obtain ⟨l, _, hxl⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxa, hx⟩ := Finset.mem_erase.mp hxl
    exact Finset.mem_erase.mpr ⟨hxa, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.2⟩⟩
  have bound := (Finset.card_le_card sub)
  rw [Finset.card_biUnion disj,
    Finset.card_erase_of_mem (show a ∈ F by simpa [F] using ha)] at bound
  have hsum := Finset.sum_le_sum each
  simp only [Finset.sum_const, smul_eq_mul] at hsum
  have big : 31 ≤ F.card := by omega
  simpa only [F, Nat.card_eq_fintype_card, Fintype.card_subtype] using big

/-- The lower bound from fixed lines through a fixed point exceeds the
upper bound from all lines through a moved point. -/
theorem no_order_seven {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (hn : pp.order = 12) (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l) (he : orderOf e = 7) : False := by
  classical
  have hm : ∃ x : P, e x ≠ x := by
    by_contra! h
    have h1 : e = 1 := Equiv.ext h
    have := (orderOf_eq_one_iff.mpr h1).symm.trans he
    contradiction
  have lower := order_seven_fixed_lower pp hn e t inc he
  have upper := fixed_points_upper pp e t inc hm
  rw [hn] at upper
  omega

/-- Every prime divisor of a collineation's order in an order-twelve
projective plane belongs to this five-element list. -/
theorem prime_divisor_list {P L : Type*} [Membership P L] [Fintype P] [Fintype L]
    (pp : ProjectivePlane P L) (hn : pp.order = 12) (e : Equiv.Perm P) (t : Equiv.Perm L)
    (inc : ∀ (x : P) (l : L), x ∈ l ↔ e x ∈ t l)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ orderOf e) :
    p ∈ ({2, 3, 5, 11, 13} : Finset ℕ) := by
  classical
  have small := prime_divisor_le_thirteen pp hn e t inc hp hd
  have different : p ≠ 7 := by
    rintro rfl
    let k := orderOf e / 7
    have hk : orderOf (e ^ k) = 7 := orderOf_pow_orderOf_div (orderOf_pos e).ne' hd
    apply no_order_seven pp hn (e ^ k) (t ^ k) _ hk
    exact incidence_pow e t inc k
  interval_cases p <;> first | decide | contradiction

end PlaneCollineation

/-- The cyclic perfect difference set conjecture. Each nonzero residue has a unique
ordered representation as a difference. The cardinality of the generating set
is one more than the proposed order. The residual orders pass the
valuation, occupancy and second-moment tests on all self-conjugate quotients
of the point group. -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 < n →
    (∀ p : ℕ, p.Prime → p ∣ n → ∀ d m : ℕ, 1 < d → n^2+n+1 = d*m →
      ∀ j : ℕ, 0 < j → (p : ZMod d)^j = -1 →
      Even (n.factorization p) ∧ d*(m%p) ≤ n+1 ∧
      ∀ r : ℕ, m ≡ r [MOD p] → (2*r+p)*(n+1) ≤ m+n+d*(r*(r+p))) →
    ∀ D : Finset (ZMod (n^2 + n + 1)),
    D.card = n + 1 →
    (∀ g : ZMod (n^2 + n + 1), g ≠ 0 →
      ∃! ab : ZMod (n^2 + n + 1) × ZMod (n^2 + n + 1),
        ab.1 ∈ D ∧ ab.2 ∈ D ∧ ab.1 - ab.2 = g) →
    IsPrimePow n

/-- The remaining obstruction is expressed in coordinates of a linear code.
At a mixed-prime order, exclude a system of balanced low-weight supports with
the indicated Gram form that has neither an abelian translation chart
nor a cyclic development. The field may be chosen for each order. A prime dividing the order exactly
once forces equality in the rank bound. The supports are read directly
from the code, with no given point-line geometry. -/
def H2 : Prop :=
  ∀ (n : ℕ), 1 < n → ¬ IsPrimePow n →
    ∃ (p : ℕ) (_ : Fact p.Prime), p ∣ n ∧
    ∀ (P : Type) [Fintype P] [DecidableEq P], Fintype.card P = n^2 + n + 1 →
    ∀ C : Submodule (ZMod p) (P → ZMod p),
    2 * Module.finrank (ZMod p) C ≤ Fintype.card P + 1 →
    (¬ p^2 ∣ n → 2 * Module.finrank (ZMod p) C = Fintype.card P + 1) →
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
  obtain ⟨p, prime, hp, overField⟩ := codes n hn hmix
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
  have exactRank (hsq : ¬ p^2 ∣ n) : 2 * Module.finrank (ZMod p) C = Fintype.card P + 1 := by
    obtain ⟨t,ht⟩ := hp
    have unit : ¬ p ∣ t := by
      rintro ⟨k,hk⟩
      apply hsq
      refine ⟨k, ?_⟩
      rw [ht, hk, pow_two, Nat.mul_assoc]
    let Z : Matrix L P ℤ := fun l x => if x ∈ l then 1 else 0
    have hz := PlaneIncidenceRank.plane_rank_exact ht unit Z (fun _ _ => rfl)
    have cast : Z.map (Int.castRingHom (ZMod p)) = M := by
      ext l x
      change (((if x ∈ l then 1 else 0) : ℤ) : ZMod p) = _
      rw [hM]
      split <;> simp
    rw [cast, Matrix.rank_eq_finrank_span_row] at hz
    exact hz
  obtain ⟨e,f,D,hD⟩ := overField P (ProjectivePlane.card_points P L) C
    (PlaneCodeHelpers.code_finrank_bound p M hM hp) exactRank
    (fun _ hu _ hv => PlaneCodeHelpers.code_gram p M hM hp hu hv) num pencil noChart
  have develop (x : P) (l : L) : x ∈ l ↔ e x - (fromLines.trans f) l ∈ D :=
    (visits l x).symm.trans (hD x (fromLines l))
  obtain ⟨size, diffs⟩ := PlaneSinger.difference_set_of_development e (fromLines.trans f) D develop
  apply hmix
  apply cyclic n hn _ D size diffs
  intro q hq hqn d m hd hv j hj hm
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero d := ⟨by omega⟩
  have hdv : d ∣ n^2+n+1 := ⟨m,hv⟩
  refine ⟨PlaneCyclicQuotient.even_of_quotient (by omega) hd hv hj hm D size diffs, ?_, ?_⟩
  · have bound := PlaneCyclicQuotient.fiber_bound hqn hdv hj hm D size diffs
    rwa [hv, Nat.mul_div_cancel_left _ (NeZero.pos d)] at bound
  · intro r hr
    exact PlaneQuotientMoment.cyclic_moment hqn hv hj hm hr D size diffs

end OMA.R_Erdos723_erdos_723_R2
