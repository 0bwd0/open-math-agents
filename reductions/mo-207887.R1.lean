import OMAStatements.S_mo_207887
import Mathlib

/-!
# Sentences true in all finite groups

For part (b) we prove that the identity is a witness in every group.
If w(1,y,z) moves a point, its finite evaluation path can first be
simulated by two permutations of a finite set. In a sufficiently large
symmetric group consider any proposed first-variable witness x. Choose
many disjoint bounded orbit segments of x with the same internal
coincidences. Permuting their labels simulates the two test permutations,
while each occurrence of x only changes the offset along the segment.
The nontrivial erased word therefore still moves a point.

This gives a direct elementary proof of the implication also supplied by
the nonsingular case of Schneider and Thom, *Word maps with constants on
symmetric groups*, https://arxiv.org/abs/2206.11956.

For part (a) it suffices to solve one-variable equations with coefficients
the two generators of a fixed free group, given roots in all its finite
quotients. Inverting the word reduces negative exponent sum to positive.
Each remaining case comes with a common word witness in all groups of nilpotency class at most two. The cases are separated by the signed exponent of the unknown.
-/

namespace OMA.R_mo_207887_R1

/-- Two labelled point families with the same collision pattern can be matched by a permutation. -/
theorem extend_edges {A B : Type} [Finite B] (u v : A → B)
    (h : ∀ i j, u i = u j ↔ v i = v j) :
    ∃ p : Equiv.Perm B, ∀ a, p (u a) = v a := by
  classical
  let := Fintype.ofFinite B
  let f : Set.range u → Set.range v := fun x => ⟨v x.2.choose,Set.mem_range_self _⟩
  let g : Set.range v → Set.range u := fun x => ⟨u x.2.choose,Set.mem_range_self _⟩
  have hf (i : A) : f ⟨u i,Set.mem_range_self _⟩ = ⟨v i,Set.mem_range_self _⟩ :=
    Subtype.ext ((h _ _).mp (Exists.choose_spec (Set.mem_range_self i : u i ∈ Set.range u)))
  have hg (i : A) : g ⟨v i,Set.mem_range_self _⟩ = ⟨u i,Set.mem_range_self _⟩ :=
    Subtype.ext ((h _ _).mpr (Exists.choose_spec (Set.mem_range_self i : v i ∈ Set.range v)))
  let e : Set.range u ≃ Set.range v :=
    ⟨f,g,by rintro ⟨_,i,rfl⟩; rw [hf,hg],by rintro ⟨_,i,rfl⟩; rw [hg,hf]⟩
  let hcomp := Fintype.card_compl_eq_card_compl (· ∈ Set.range u) (· ∈ Set.range v) (Fintype.card_congr e)
  let e' := Fintype.equivOfCardEq hcomp
  refine ⟨Equiv.subtypeCongr e e',fun a => ?_⟩
  simp [Equiv.subtypeCongr,Equiv.sumCompl_symm_apply_of_pos (Set.mem_range_self a : u a ∈ Set.range u),e,hf]

/-- Restrict an arbitrary permutation to a finite set, preserving every edge whose ends lie in it. -/
theorem simulate_on {A : Type} (s : Finset A) (g : Equiv.Perm A) :
    ∃ p : Equiv.Perm s, ∀ (i j : s), g i = j → p i = j := by
  classical
  let D := {i : s // g i ∈ s}
  let u : D → s := fun i => i.1
  let v : D → s := fun i => ⟨g i.1,i.2⟩
  have hu : Function.Injective u := Subtype.val_injective
  have hv : Function.Injective v := by
    intro i j hij
    apply Subtype.ext
    exact Subtype.ext (g.injective (congrArg Subtype.val hij))
  obtain ⟨p,hp⟩ := extend_edges u v (fun i j => hu.eq_iff.trans hv.eq_iff.symm)
  refine ⟨p,fun i j hij => ?_⟩
  have hi : g i ∈ s := hij ▸ j.2
  exact (hp ⟨i,hi⟩).trans (Subtype.ext hij)

open OMA.S_mo_207887

theorem finite_test {G : Type} [Group G] (y z : G) (w : FreeGroup (Fin 3))
    (h : eval w 1 y z ≠ 1) :
    ∃ (B : Type) (_ : Fintype B) (Y Z : Equiv.Perm B), eval w 1 Y Z ≠ 1 := by
  classical
  induction w using Quot.inductionOn with | h L =>
  let g : Fin 3 → G := ![1,y,z]
  let v := fun l : List (Fin 3 × Bool) => (FreeGroup.lift g) (FreeGroup.mk l)
  let s : Finset G := (L.tails.map v).toFinset
  have hs (l) (hl : l <:+ L) : v l ∈ s := by
    apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨l,(List.mem_tails l L).2 hl,rfl⟩
  have e₀ : v [] = 1 := by simp [v,FreeGroup.lift_mk]
  have h₀ : (1 : G) ∈ s := e₀ ▸ hs [] List.nil_suffix
  obtain ⟨Y,hY⟩ := simulate_on s (Equiv.mulLeft y)
  obtain ⟨Z,hZ⟩ := simulate_on s (Equiv.mulLeft z)
  let P : Fin 3 → Equiv.Perm s := ![1,Y,Z]
  have step (i : Fin 3) (a b : s) (hab : (g i)*a = b) : P i a = b := by
    fin_cases i
    · apply Subtype.ext; simpa [P,g] using hab
    · exact hY _ _ hab
    · exact hZ _ _ hab
  let o : s := ⟨1,h₀⟩
  have trace (l : List (Fin 3 × Bool)) (hl : l <:+ L) :
      ((FreeGroup.lift P (FreeGroup.mk l)) o : G) = v l := by
    induction l with
    | nil => simp [FreeGroup.lift_mk,v,o]
    | cons t l ih =>
      have tail := ih ((List.suffix_cons t l).trans hl)
      let a := (FreeGroup.lift P (FreeGroup.mk l)) o
      let b : s := ⟨v (t::l),hs _ hl⟩
      change (a : G) = v l at tail
      obtain ⟨i,sg⟩ := t
      have he : v ((i,sg)::l) = (if sg then g i else (g i)⁻¹) * v l := by
        cases sg <;> simp [v,FreeGroup.lift_mk]
      have heP : FreeGroup.lift P (FreeGroup.mk ((i,sg)::l)) =
          (if sg then P i else (P i)⁻¹) * FreeGroup.lift P (FreeGroup.mk l) := by
        cases sg <;> simp [FreeGroup.lift_mk]
      rw [heP,Equiv.Perm.mul_apply]
      change ((if sg then P i else (P i)⁻¹) a : G) = b.val
      cases sg with
      | false =>
        simp only [Bool.false_eq_true,if_false] at he ⊢
        have hba : g i * b.val = a.val := by rw [tail]; dsimp [b]; rw [he]; simp
        have hh := step i b a hba
        exact congrArg Subtype.val ((Equiv.symm_apply_eq (P i)).2 hh.symm)
      | true =>
        simp only [if_true] at he ⊢
        exact congrArg Subtype.val (step i a b (by rw [tail]; exact he.symm))
  refine ⟨s,inferInstance,Y,Z,?_⟩
  intro ht
  apply h
  have ht' : FreeGroup.lift P (FreeGroup.mk L) = 1 := ht
  have tr := trace L (List.suffix_refl L)
  rw [ht'] at tr
  exact tr.symm

open Finset

/-- Greedily choose points whose labelled images under a fixed finite list of permutations
do not overlap. -/
theorem pack {U J : Type} [Fintype U] [Fintype J] (r : J → Equiv.Perm U) (k : ℕ)
    (bound : k * (1 + Fintype.card J * Fintype.card J) ≤ Fintype.card U) :
    ∃ S : Finset U, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, ∀ i j, r i x = r j y → x = y := by
  classical
  induction k with
  | zero => exact ⟨∅,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨S,hS,sep⟩ := ih ((Nat.mul_le_mul_right _ (Nat.le_succ k)).trans bound)
    let V := S ×ˢ (univ : Finset (J × J))
    let F := S ∪ V.image (fun t => (r t.2.2).symm (r t.2.1 t.1))
    have cardF : F.card ≤ k * (1 + Fintype.card J * Fintype.card J) := by
      refine (card_union_le ..).trans ((Nat.add_le_add_left Finset.card_image_le S.card).trans ?_)
      simp [V,hS,Nat.mul_add]
    have small : F.card < (univ : Finset U).card := by
      simp only [card_univ]
      exact cardF.trans_lt ((Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) (by omega)).trans_le bound)
    obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card small
    have fresh : z ∉ S := fun h => hz (mem_union_left _ h)
    have apart {x : U} (hx : x ∈ S) (i j : J) : r i x ≠ r j z := by
      intro he
      apply hz
      apply mem_union_right
      exact mem_image.mpr ⟨(x,i,j),mem_product.mpr ⟨hx,mem_univ _⟩,by simp [he]⟩
    refine ⟨insert z S, by simp [fresh,hS],?_⟩
    intro x hx y hy i j he
    by_cases ex : x=z
    · by_cases ey : y=z
      · exact ex.trans ey.symm
      · exact False.elim (apart ((mem_insert.mp hy).resolve_left ey) j i (ex ▸ he.symm))
    · have hxS := (mem_insert.mp hx).resolve_left ex
      by_cases ey : y=z
      · exact False.elim (apart hxS i j (ey ▸ he))
      · exact sep x hxS y ((mem_insert.mp hy).resolve_left ey) i j he

/-- In a large enough finite set, the disjoint patches can all be chosen
with exactly the same internal coincidence relations. -/
theorem patches (B J : Type) [Fintype B] [Fintype J] :
    ∃ N : ℕ, ∀ r : J → Equiv.Perm (Fin N), ∃ f : B → Fin N,
      (∀ a b i j, r i (f a) = r j (f b) → a = b) ∧
      (∀ a b i j, r i (f a) = r j (f a) ↔ r i (f b) = r j (f b)) := by
  classical
  let C := J → J → Bool
  let k := Fintype.card C * Fintype.card B + 1
  let N := k * (1 + Fintype.card J * Fintype.card J)
  refine ⟨N,fun r => ?_⟩
  obtain ⟨S,hS,sep⟩ := pack r k (by simp [N])
  let color : S → C := fun x i j => decide (r i x.val = r j x.val)
  have big : Fintype.card C * Fintype.card B < Fintype.card S := by simp [hS,k]
  obtain ⟨c,hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card color big
  obtain ⟨e,he⟩ := Function.Embedding.exists_of_card_le_finset hc.le
  have good (a : B) : color (e a) = c :=
    (mem_filter.mp (he (Set.mem_range_self a))).2
  refine ⟨fun a => (e a).val, ?_, ?_⟩
  · intro a b i j eq
    exact e.injective (Subtype.ext (sep _ (e a).property _ (e b).property i j eq))
  · intro a b i j
    have h := congrFun (congrFun ((good a).trans (good b).symm) i) j
    simpa [color] using h

open OMA.S_mo_207887

theorem move_patches {B U J : Type} [Finite U] (g : B → J → U)
    (sep : ∀ a b i j, g a i = g b j → a=b)
    (same : ∀ a b i j, g a i = g a j ↔ g b i = g b j)
    (p : Equiv.Perm B) : ∃ P : Equiv.Perm U, ∀ a i, P (g a i) = g (p a) i := by
  let u := fun t : B × J => g t.1 t.2
  let v := fun t : B × J => g (p t.1) t.2
  have comp : ∀ i j, u i = u j ↔ v i = v j := by
    rintro ⟨a,i⟩ ⟨b,j⟩
    constructor
    · intro eq
      obtain rfl := sep _ _ _ _ eq
      exact (same a (p a) i j).mp eq
    · intro eq
      obtain rfl := p.injective (sep _ _ _ _ eq)
      exact (same (p a) a i j).mp eq
  obtain ⟨P,hP⟩ := extend_edges u v comp
  exact ⟨P,fun a i => hP (a,i)⟩

/-- A finite test where erasing the first variable changes a point can be
simulated against every choice of its value in one larger symmetric group. -/
theorem large_counterexample {B : Type} [Fintype B] (Y Z : Equiv.Perm B)
    (L : List (Fin 3 × Bool)) (fails : eval (FreeGroup.mk L) 1 Y Z ≠ 1) :
    ∃ N : ℕ, ∀ x : Equiv.Perm (Fin N), ∃ y z : Equiv.Perm (Fin N),
      eval (FreeGroup.mk L) x y z ≠ 1 := by
  classical
  let D : ℤ := L.length
  let J := Set.Icc (-D) D
  let : Fintype J := inferInstanceAs (Fintype (Set.Icc (-D) D))
  obtain ⟨N,pack⟩ := patches B J
  refine ⟨N,fun x => ?_⟩
  let r := fun t : J => x ^ (t.val : ℤ)
  obtain ⟨f,sep,same⟩ := pack r
  let grid := fun a (t : J) => r t (f a)
  obtain ⟨y,hy⟩ := move_patches grid sep same Y
  obtain ⟨z,hz⟩ := move_patches grid sep same Z
  let small : Fin 3 → Equiv.Perm B := ![1,Y,Z]
  let big : Fin 3 → Equiv.Perm (Fin N) := ![x,y,z]
  have act (P : Equiv.Perm (Fin N)) (p : Equiv.Perm B)
      (hp : ∀ a i, P (grid a i) = grid (p a) i) (sg : Bool) (a : B) (i : J) :
      (if sg then P else P⁻¹) (grid a i) = grid ((if sg then p else p⁻¹) a) i := by
    cases sg
    · simp only [Bool.false_eq_true,if_false]
      apply (Equiv.symm_apply_eq P).2
      simpa using (hp (p.symm a) i).symm
    · exact hp a i
  have trace (l : List (Fin 3 × Bool)) (hl : l.length ≤ L.length) (b : B) :
      ∃ t : ℤ, - (l.length : ℤ) ≤ t ∧ t ≤ l.length ∧
        (FreeGroup.lift big (FreeGroup.mk l)) (f b) =
          (x ^ t) (f ((FreeGroup.lift small (FreeGroup.mk l)) b)) := by
    induction l with
    | nil => exact ⟨0,by simp,by simp,by simp [FreeGroup.lift_mk]⟩
    | cons e l ih =>
      simp only [List.length_cons] at hl ⊢
      obtain ⟨t,htl,htr,he⟩ := ih (by omega)
      let i : J := ⟨t,by change -(L.length : ℤ) ≤ t ∧ t ≤ (L.length : ℤ); constructor <;> omega⟩
      obtain ⟨j,sg⟩ := e
      have head {A : Type} [Group A] (p : Fin 3 → A) :
          FreeGroup.lift p (FreeGroup.mk ((j,sg)::l)) =
          (if sg then p j else (p j)⁻¹) * FreeGroup.lift p (FreeGroup.mk l) := by
        cases sg <;> simp [FreeGroup.lift_mk]
      rw [head,head,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,he]
      let a := (FreeGroup.lift small (FreeGroup.mk l)) b
      change ∃ t' : ℤ, _ ∧ _ ∧ (if sg then big j else (big j)⁻¹) ((x^t) (f a)) =
        (x^t') (f ((if sg then small j else (small j)⁻¹) a))
      fin_cases j
      · cases sg
        · refine ⟨-1+t,by omega,by omega,?_⟩
          simp [big,small,zpow_add,Equiv.Perm.mul_apply]
        · refine ⟨1+t,by omega,by omega,?_⟩
          simp [big,small,zpow_add,Equiv.Perm.mul_apply]
      · exact ⟨t,by omega,by omega,act y Y hy sg a i⟩
      · exact ⟨t,by omega,by omega,act z Z hz sg a i⟩
  refine ⟨y,z,fun hw => fails ?_⟩
  have eq : FreeGroup.lift big (FreeGroup.mk L) = 1 := hw
  apply Equiv.ext
  intro b
  obtain ⟨t,ht₁,ht₂,ht⟩ := trace L le_rfl b
  let i : J := ⟨t,ht₁,ht₂⟩
  let o : J := ⟨0,by change -(L.length : ℤ) ≤ 0 ∧ 0 ≤ (L.length : ℤ); constructor <;> omega⟩
  apply sep _ b i o
  change (x ^ t) (f ((FreeGroup.lift small (FreeGroup.mk L)) b)) = (x ^ (0 : ℤ)) (f b)
  simpa only [eq,zpow_zero,Equiv.Perm.one_apply] using ht.symm

/-- Part (b): the identity itself serves as the witness in every group. -/
theorem erased_law (w : FreeGroup (Fin 3))
    (h : ∀ (G : Type) [Group G] [Finite G], ∃ x : G, ∀ y z : G, eval w x y z = 1)
    (G : Type) [Group G] (y z : G) : eval w 1 y z = 1 := by
  by_contra bad
  obtain ⟨B,inst,Y,Z,fail⟩ := finite_test y z w bad
  induction w using Quot.inductionOn with | h L =>
  obtain ⟨N,hn⟩ := large_counterexample Y Z L fail
  obtain ⟨u,hu⟩ := h (Equiv.Perm (Fin N))
  obtain ⟨p,q,hpq⟩ := hn u
  exact hpq (hu p q)

open OMA.S_mo_207887

theorem natural_eval {F G : Type} [Group F] [Group G] (φ : F →* G)
    (w : FreeGroup (Fin 3)) (a b t : F) :
    φ (eval w a b t) = eval w (φ a) (φ b) (φ t) := by
  have h : φ.comp (FreeGroup.lift ![a,b,t]) = FreeGroup.lift ![φ a,φ b,φ t] := by
    apply FreeGroup.ext_hom
    intro i; fin_cases i <;> simp
  exact DFunLike.congr_fun h w

/-- The class-two case of the finite-to-arbitrary-group implication. -/
def H3 : Prop := ∀ w : FreeGroup (Fin 3),
    (∀ (G : Type) [Group G] [Finite G], ∀ x y : G, ∃ z : G, eval w x y z=1) →
    (∃ s t v : ℤ, ∀ (G : Type) [Group G] (x y : G),
    let k := x*y*x⁻¹*y⁻¹
    Commute x k → Commute y k → eval w x y (y^t*x^s*k^v)=1)

/-- One-variable equations with zero signed exponent of the unknown, over the rank-two free group. -/
def H1 : Prop :=
  let F := FreeGroup (Fin 2)
  let a : F := FreeGroup.of 0
  let b : F := FreeGroup.of 1
  ∀ w : FreeGroup (Fin 3), (∃ s t v : ℤ, ∀ (G : Type) [Group G] (x y : G),
    let k := x*y*x⁻¹*y⁻¹
    Commute x k → Commute y k → eval w x y (y^t*x^s*k^v)=1) →
    (eval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd = 0 →
    (∀ N : Subgroup F, ∀ [N.Normal] [Finite (F ⧸ N)], ∃ t : F, eval w a b t ∈ N) →
    ∃ t : F, eval w a b t = 1

/-- One-variable equations with positive signed exponent of the unknown, over the rank-two free group. -/
def H2 : Prop :=
  let F := FreeGroup (Fin 2)
  let a : F := FreeGroup.of 0
  let b : F := FreeGroup.of 1
  ∀ w : FreeGroup (Fin 3), (∃ s t v : ℤ, ∀ (G : Type) [Group G] (x y : G),
    let k := x*y*x⁻¹*y⁻¹
    Commute x k → Commute y k → eval w x y (y^t*x^s*k^v)=1) →
    0 < (eval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd →
    (∀ N : Subgroup F, ∀ [N.Normal] [Finite (F ⧸ N)], ∃ t : F, eval w a b t ∈ N) →
    ∃ t : F, eval w a b t = 1

/-- The word map is invertible on any nilpotent group on which its last
exponent admits a uniform inverse power. -/
def H4 : Prop := ∀ (w : FreeGroup (Fin 3)) (e : ℤ) (G : Type) [Group G] [Group.IsNilpotent G],
  let d := (eval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd
  (∀ g : G, g^(d*e)=g) → ∀ x y : G, Function.Bijective (eval w x y)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_207887.main := by
  intro hz hp hclass hnil
  constructor
  · intro w hw G _ x y
    by_cases power : Group.IsNilpotent G ∧ ∃ e : ℤ, ∀ g : G,
        g^((eval w (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd*e)=g
    · obtain ⟨nil,e,he⟩ := power
      letI : Group.IsNilpotent G := nil
      exact ((hnil w e G he x y).2 1)
    have witness := hclass w hw
    by_cases central : Commute x (x*y*x⁻¹*y⁻¹) ∧ Commute y (x*y*x⁻¹*y⁻¹)
    · obtain ⟨s,t,v,valid⟩ := witness
      exact ⟨_,valid G x y central.1 central.2⟩
    let F := FreeGroup (Fin 2)
    let a : F := FreeGroup.of 0
    let b : F := FreeGroup.of 1
    have localRoot (N : Subgroup F) [N.Normal] [Finite (F ⧸ N)] :
        ∃ t : F, eval w a b t ∈ N := by
      let π := QuotientGroup.mk' N
      obtain ⟨v,hv⟩ := hw (F ⧸ N) (π a) (π b)
      obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective N v
      refine ⟨t,(QuotientGroup.eq_one_iff _).mp ?_⟩
      change π (eval w a b t) = 1
      simpa only [natural_eval] using hv
    let e := fun v : FreeGroup (Fin 3) => (eval v (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1)).toAdd
    have hi {A : Type} [Group A] (x y z : A) :
        eval w⁻¹ x y z = (eval w x y z)⁻¹ := map_inv _ _
    have root : ∃ t : F, eval w a b t = 1 := by
      rcases lt_trichotomy (e w) 0 with neg|zero|pos
      · have pos' : 0 < e w⁻¹ := by
          change 0 < Multiplicative.toAdd (eval w⁻¹ (1 : Multiplicative ℤ) 1 (Multiplicative.ofAdd 1))
          rw [hi]
          exact neg_pos.mpr neg
        have inverseWitness : (∃ s t v : ℤ, ∀ (G : Type) [Group G] (x y : G),
    let k := x*y*x⁻¹*y⁻¹
    Commute x k → Commute y k → eval w⁻¹ x y (y^t*x^s*k^v)=1) := by
          obtain ⟨s,t,v,valid⟩ := witness
          refine ⟨s,t,v,?_⟩
          intro K inst a b c ac bc
          rw [hi,valid K a b ac bc,inv_one]
        obtain ⟨t,ht⟩ := hp w⁻¹ inverseWitness pos' (fun N _ _ => by
          obtain ⟨t,ht⟩ := localRoot N
          exact ⟨t,hi a b t ▸ N.inv_mem ht⟩)
        exact ⟨t,inv_eq_one.mp ((hi a b t) ▸ ht)⟩
      · exact hz w witness zero localRoot
      · exact hp w witness pos localRoot
    obtain ⟨t,ht⟩ := root
    let φ : F →* G := FreeGroup.lift ![x,y]
    refine ⟨φ t,?_⟩
    have h := congrArg φ ht
    rw [natural_eval,map_one] at h
    have hx : φ a = x := FreeGroup.lift_apply_of (f := ![x,y]) (x := 0)
    have hy : φ b = y := FreeGroup.lift_apply_of (f := ![x,y]) (x := 1)
    simpa only [hx,hy] using h
  · intro w h G _
    exact ⟨1,fun y z => erased_law w h G y z⟩

end OMA.R_mo_207887_R1
