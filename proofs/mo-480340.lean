import OMAStatements.S_mo_480340
import Mathlib

namespace Mo480340Proof

inductive V (H : Type) (k : ℕ) : Type
  | star : V H k
  | base : H → V H k
  | mid : H → Fin k → V H k
  | sink : H → Fin k → V H k
  | tag : Fin (3 * k + 10) → V H k
  deriving DecidableEq

def vEquiv (H : Type) (k : ℕ) :
    V H k ≃ Unit ⊕ H ⊕ (H × Fin k) ⊕ (H × Fin k) ⊕ Fin (3 * k + 10) where
  toFun
    | .star => Sum.inl ()
    | .base g => Sum.inr (Sum.inl g)
    | .mid g i => Sum.inr (Sum.inr (Sum.inl (g, i)))
    | .sink g i => Sum.inr (Sum.inr (Sum.inr (Sum.inl (g, i))))
    | .tag t => Sum.inr (Sum.inr (Sum.inr (Sum.inr t)))
  invFun
    | Sum.inl () => .star
    | Sum.inr (Sum.inl g) => .base g
    | Sum.inr (Sum.inr (Sum.inl (g, i))) => .mid g i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (g, i)))) => .sink g i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr t))) => .tag t
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | ⟨_, _⟩ | ⟨_, _⟩ | _ <;> rfl

instance instFintypeV (H : Type) [Fintype H] (k : ℕ) : Fintype (V H k) :=
  Fintype.ofEquiv _ (vEquiv H k).symm

def adjRel {H : Type} [Group H] {k : ℕ} (e : H ≃ Fin k) : V H k → V H k → Prop
  | .star, .star => False
  | .star, _ => True
  | _, .star => True
  | .base g, .mid g' _ => g = g'
  | .mid g' _, .base g => g = g'
  | .mid g i, .sink g' i' => g = g' ∧ i = i'
  | .sink g' i', .mid g i => g = g' ∧ i = i'
  | .sink g i, .base g' => g' = g * e.symm i
  | .base g', .sink g i => g' = g * e.symm i
  | .mid _ i, .tag t => t.val = 3 * i.val
  | .tag t, .mid _ i => t.val = 3 * i.val
  | .sink _ i, .tag t => t.val = 3 * i.val + 1 ∨ t.val = 3 * i.val + 2
  | .tag t, .sink _ i => t.val = 3 * i.val + 1 ∨ t.val = 3 * i.val + 2
  | .base _, .tag t => t.val < k + 6
  | .tag t, .base _ => t.val < k + 6
  | .tag t, .tag s =>
      (t.val + 1 = s.val) ∨ (s.val + 1 = t.val) ∨
      (t.val = 0 ∧ s.val = 2) ∨ (t.val = 2 ∧ s.val = 0) ∨
      (t.val < 4 ∧ 4 ≤ s.val) ∨ (s.val < 4 ∧ 4 ≤ t.val)
  | _, _ => False

instance instDecidableAdjRel {H : Type} [Group H] [DecidableEq H] {k : ℕ} (e : H ≃ Fin k) :
    DecidableRel (adjRel e) := by
  intro x y
  cases x <;> cases y <;> simp only [adjRel] <;> infer_instance

def mkGraph {H : Type} [Group H] {k : ℕ} (e : H ≃ Fin k) : SimpleGraph (V H k) where
  Adj := adjRel e
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp only [adjRel] at h ⊢ <;> tauto⟩
  loopless := ⟨fun x h => by
    cases x <;> simp only [adjRel] at h
    omega⟩

instance instDecidableAdjMkGraph {H : Type} [Group H] [DecidableEq H] {k : ℕ} (e : H ≃ Fin k) :
    DecidableRel (mkGraph e).Adj :=
  instDecidableAdjRel e

lemma mkGraph_diam_le_two {H : Type} [Group H] {k : ℕ} (e : H ≃ Fin k) (x y : V H k) :
    x = y ∨ (mkGraph e).Adj x y ∨ ∃ z, (mkGraph e).Adj x z ∧ (mkGraph e).Adj z y := by
  cases x <;> cases y
  · left; rfl
  all_goals
    try (right; left; trivial)
  all_goals
    right; right; exact ⟨.star, trivial, trivial⟩

lemma mkGraph_edist_le_two {H : Type} [Group H] {k : ℕ} (e : H ≃ Fin k) (x y : V H k) :
    (mkGraph e).edist x y ≤ 2 := by
  rcases mkGraph_diam_le_two e x y with rfl | h | ⟨z, h1, h2⟩
  · simp
  · exact (SimpleGraph.edist_eq_one_iff_adj.mpr h).le.trans (by norm_num)
  · calc (mkGraph e).edist x y ≤ (mkGraph e).edist x z + (mkGraph e).edist z y :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr h1).le
          (SimpleGraph.edist_eq_one_iff_adj.mpr h2).le
      _ = 2 := by norm_num

section Degrees
variable {H : Type} [Group H] [Fintype H] [DecidableEq H] {k : ℕ} (e : H ≃ Fin k)

lemma adj_star_iff (x : V H k) : (mkGraph e).Adj .star x ↔ x ≠ .star := by
  cases x <;> simp [mkGraph, adjRel]

lemma degree_star (hk : Fintype.card H = k) :
    (mkGraph e).degree .star = Fintype.card (V H k) - 1 := by
  have h2 : (mkGraph e).neighborFinset .star = Finset.univ.erase (V.star : V H k) := by
    ext x
    simp [adj_star_iff]
  rw [SimpleGraph.degree, h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]

lemma degree_lt_star (hk : Fintype.card H = k) (hkpos : 0 < k) (x : V H k) (hx : x ≠ .star) :
    (mkGraph e).degree x < (mkGraph e).degree .star := by
  have hnon : ∃ y : V H k, y ≠ x ∧ ¬ (mkGraph e).Adj x y := by
    cases x with
    | star => exact absurd rfl hx
    | base g => exact ⟨.tag ⟨3 * k + 9, by omega⟩, by simp, by simp [mkGraph, adjRel]; omega⟩
    | mid g i => exact ⟨.tag ⟨3 * k + 9, by omega⟩, by simp, by simp [mkGraph, adjRel]; omega⟩
    | sink g i => exact ⟨.tag ⟨3 * k + 9, by omega⟩, by simp, by simp [mkGraph, adjRel]; omega⟩
    | tag t =>
      by_cases ht0 : t.val = 0
      · exact ⟨.sink 1 ⟨0, hkpos⟩, by simp, by simp [mkGraph, adjRel, ht0]⟩
      · exact ⟨.mid 1 ⟨0, hkpos⟩, by simp, by simp [mkGraph, adjRel, ht0]⟩
  rcases hnon with ⟨y, hyx, hna⟩
  have hsub : (mkGraph e).neighborFinset x ⊆ (Finset.univ.erase x).erase y := by
    intro z hz
    rw [SimpleGraph.mem_neighborFinset] at hz
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    · rintro rfl; exact hna hz
    · rintro rfl; exact (mkGraph e).loopless.irrefl _ hz
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hcard
  have hpos : 2 ≤ Fintype.card (V H k) := by
    have : ({V.star, x} : Finset (V H k)).card ≤ Fintype.card (V H k) := Finset.card_le_univ _
    rwa [Finset.card_pair hx.symm] at this
  rw [degree_star e hk]
  change (mkGraph e).degree x ≤ Fintype.card (V H k) - 2 at hcard
  omega

lemma neighborFinset_mid (g : H) (i : Fin k) :
    (mkGraph e).neighborFinset (.mid g i) =
      {.star, .base g, .sink g i, .tag ⟨3 * i.val, by omega⟩} := by
  ext x
  rw [SimpleGraph.mem_neighborFinset]
  cases x with
  | star => simp [mkGraph, adjRel]
  | base g' => simp [mkGraph, adjRel, eq_comm]
  | mid g' i' => simp [mkGraph, adjRel]
  | sink g' i' => simp [mkGraph, adjRel, eq_comm]
  | tag t => simp [mkGraph, adjRel, Fin.ext_iff]

lemma degree_mid (g : H) (i : Fin k) : (mkGraph e).degree (.mid g i) = 4 := by
  rw [SimpleGraph.degree, neighborFinset_mid]
  rw [Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp),
    Finset.card_pair (by simp)]

lemma neighborFinset_sink (g : H) (i : Fin k) :
    (mkGraph e).neighborFinset (.sink g i) =
      {.star, .mid g i, .base (g * e.symm i),
        .tag ⟨3 * i.val + 1, by omega⟩, .tag ⟨3 * i.val + 2, by omega⟩} := by
  ext x
  rw [SimpleGraph.mem_neighborFinset]
  cases x with
  | star => simp [mkGraph, adjRel]
  | base g' => simp [mkGraph, adjRel, eq_comm]
  | mid g' i' => simp [mkGraph, adjRel, eq_comm]
  | sink g' i' => simp [mkGraph, adjRel]
  | tag t => simp [mkGraph, adjRel, Fin.ext_iff]

lemma degree_sink (g : H) (i : Fin k) : (mkGraph e).degree (.sink g i) = 5 := by
  rw [SimpleGraph.degree, neighborFinset_sink]
  have h12 : (⟨3 * i.val + 1, by omega⟩ : Fin (3 * k + 10)) ≠ ⟨3 * i.val + 2, by omega⟩ := by
    simp [Fin.ext_iff]
  rw [Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp),
    Finset.card_pair (by simpa using h12)]

lemma degree_base (hk : Fintype.card H = k) (g : H) :
    (mkGraph e).degree (.base g) = 3 * k + 7 := by
  have hset : (mkGraph e).neighborFinset (.base g) =
      {.star} ∪ (Finset.univ.image (V.mid g)) ∪
        (Finset.univ.image (fun i : Fin k => V.sink (g * (e.symm i)⁻¹) i)) ∪
        (Finset.univ.image (fun t : Fin (k + 6) => (V.tag ⟨t.val, by omega⟩ : V H k))) := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | star => simp [mkGraph, adjRel]
    | base g' => simp [mkGraph, adjRel]
    | mid g' i' => simp [mkGraph, adjRel, eq_comm]
    | sink g' i' =>
      simp [mkGraph, adjRel]
      constructor
      · intro h; rw [h, mul_assoc, mul_inv_cancel, mul_one]
      · intro h; rw [← h, mul_assoc, inv_mul_cancel, mul_one]
    | tag t =>
      simp [mkGraph, adjRel, Fin.ext_iff]
      constructor
      · intro h; exact ⟨⟨t.val, h⟩, rfl⟩
      · rintro ⟨s, hs⟩; rw [← hs]; exact s.isLt
  rw [SimpleGraph.degree, hset]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; intro x hx; simp at hx ⊢
    rcases hx with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> intro s hs <;> cases hs)]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; intro x hx; simp at hx ⊢
    rcases hx with rfl | ⟨i, rfl⟩ <;> intro i' hi' <;> cases hi')]
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; intro x hx; simp at hx ⊢
    subst hx; intro i hi; cases hi)]
  rw [Finset.card_singleton,
    Finset.card_image_of_injective _ (fun a b h => by cases h; rfl),
    Finset.card_image_of_injective _ (fun a b h => by injection h),
    Finset.card_image_of_injective _ (fun a b h => by
      injection h with h1
      simp only [Fin.mk.injEq] at h1
      exact Fin.ext (by omega)),
    Finset.card_fin, Finset.card_fin]
  omega

lemma degree_tag_lt4 (hk : Fintype.card H = k) (hkpos : 0 < k)
    (t : Fin (3 * k + 10)) (ht : t.val < 4) :
    3 * k + 7 < (mkGraph e).degree (.tag t) := by
  have hsub : ({.star} ∪ (Finset.univ.image (V.base : H → V H k)) ∪
      (Finset.univ.image (fun s : Fin (3 * k + 6) =>
        (V.tag ⟨s.val + 4, by omega⟩ : V H k)))) ⊆
      (mkGraph e).neighborFinset (.tag t) := by
    intro x hx
    rw [SimpleGraph.mem_neighborFinset]
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and] at hx
    rcases hx with (rfl | ⟨g, rfl⟩) | ⟨s, rfl⟩
    · trivial
    · simp only [mkGraph, adjRel]; omega
    · simp only [mkGraph, adjRel]; right; right; right; right; left; exact ⟨ht, by omega⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; intro x hx; simp at hx ⊢
    rcases hx with rfl | ⟨g, rfl⟩ <;> intro s hs <;> cases hs)] at hcard
  rw [Finset.card_union_of_disjoint (by
    rw [Finset.disjoint_left]; intro x hx; simp at hx ⊢
    subst hx; intro g hg; cases hg)] at hcard
  rw [Finset.card_singleton,
    Finset.card_image_of_injective _ (fun a b h => by cases h; rfl),
    Finset.card_image_of_injective _ (fun a b h => by
      injection h with h1
      simp only [Fin.mk.injEq] at h1
      exact Fin.ext (by omega)),
    Finset.card_univ, hk, Finset.card_fin] at hcard
  change 1 + k + (3 * k + 6) ≤ (mkGraph e).degree (.tag t) at hcard
  omega

lemma degree_tag_ge4_le (hk : Fintype.card H = k) (hkpos : 0 < k)
    (t : Fin (3 * k + 10)) (ht : 4 ≤ t.val) :
    6 ≤ (mkGraph e).degree (.tag t) ∧ (mkGraph e).degree (.tag t) < 3 * k + 7 := by
  constructor
  · let tnext : Fin (3 * k + 10) :=
      if htmax : t.val + 1 < 3 * k + 10 then ⟨t.val + 1, htmax⟩ else ⟨t.val - 1, by omega⟩
    have htnext_ge4 : 4 ≤ tnext.val := by
      dsimp [tnext]; split_ifs <;> dsimp <;> omega
    have htnext_adj : (mkGraph e).Adj (.tag t) (.tag tnext) := by
      dsimp [tnext]; split_ifs with h
      · simp [mkGraph, adjRel]
      · simp [mkGraph, adjRel]; omega
    let S : Finset (V H k) :=
      {.star, .tag ⟨0, by omega⟩, .tag ⟨1, by omega⟩, .tag ⟨2, by omega⟩, .tag ⟨3, by omega⟩,
        .tag tnext}
    have hsub : S ⊆ (mkGraph e).neighborFinset (.tag t) := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · simp only [mkGraph, adjRel]; right; right; right; right; right; exact ⟨by omega, ht⟩
      · simp only [mkGraph, adjRel]; right; right; right; right; right; exact ⟨by omega, ht⟩
      · simp only [mkGraph, adjRel]; right; right; right; right; right; exact ⟨by omega, ht⟩
      · simp only [mkGraph, adjRel]; right; right; right; right; right; exact ⟨by omega, ht⟩
      · exact htnext_adj
    have hcard := Finset.card_le_card hsub
    have hS : S.card = 6 := by
      dsimp [S]
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]; omega),
        Finset.card_pair (by simp [Fin.ext_iff]; omega)]
    rw [hS] at hcard
    exact hcard
  · let tprev : Fin (3 * k + 10) := ⟨t.val - 1, by omega⟩
    let tsucc : Fin (3 * k + 10) := ⟨min (t.val + 1) (3 * k + 9), by omega⟩
    let S0 : Finset (V H k) :=
      {.star, .tag ⟨0, by omega⟩, .tag ⟨1, by omega⟩, .tag ⟨2, by omega⟩, .tag ⟨3, by omega⟩,
        .tag tprev, .tag tsucc}
    let Sbase : Finset (V H k) := Finset.univ.image V.base
    let Smid : Finset (V H k) :=
      if hdiv : t.val / 3 < k then
        if t.val % 3 = 0 then Finset.univ.image (fun g => V.mid g ⟨t.val / 3, hdiv⟩)
        else Finset.univ.image (fun g => V.sink g ⟨t.val / 3, hdiv⟩)
      else ∅
    have hsub : (mkGraph e).neighborFinset (.tag t) ⊆ S0 ∪ Sbase ∪ Smid := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      cases x with
      | star => simp [S0]
      | base g => simp [Sbase]
      | mid g i =>
        simp only [mkGraph, adjRel] at hx
        have hdiv : t.val / 3 = i.val := by omega
        have hmod : t.val % 3 = 0 := by omega
        have hlt : t.val / 3 < k := by rw [hdiv]; exact i.isLt
        have hi : (⟨t.val / 3, hlt⟩ : Fin k) = i := Fin.ext hdiv
        simp only [Finset.mem_union, Smid, dif_pos hlt, if_pos hmod, Finset.mem_image,
          Finset.mem_univ, true_and]
        right
        exact ⟨g, by rw [hi]⟩
      | sink g i =>
        simp only [mkGraph, adjRel] at hx
        have hdiv : t.val / 3 = i.val := by omega
        have hmod : t.val % 3 ≠ 0 := by omega
        have hlt : t.val / 3 < k := by rw [hdiv]; exact i.isLt
        have hi : (⟨t.val / 3, hlt⟩ : Fin k) = i := Fin.ext hdiv
        simp only [Finset.mem_union, Smid, dif_pos hlt, if_neg hmod, Finset.mem_image,
          Finset.mem_univ, true_and]
        right
        exact ⟨g, by rw [hi]⟩
      | tag s =>
        simp only [mkGraph, adjRel] at hx
        simp only [Finset.mem_union, S0, Finset.mem_insert, Finset.mem_singleton, V.tag.injEq]
        left; left
        rcases hx with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; right; right; right; right; right; apply Fin.ext; dsimp [tsucc]; omega
        · right; right; right; right; right; left; apply Fin.ext; dsimp [tprev]; omega
        · omega
        · omega
        · omega
        · interval_cases hsval : s.val
          · right; left; exact Fin.ext hsval
          · right; right; left; exact Fin.ext hsval
          · right; right; right; left; exact Fin.ext hsval
          · right; right; right; right; left; exact Fin.ext hsval
    have hcard := Finset.card_le_card hsub
    have hS0 : S0.card ≤ 7 := by
      dsimp [S0]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))))))))))
    have hSbase : Sbase.card = k := by
      rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl), Finset.card_univ, hk]
    have hSmid : Smid.card ≤ k := by
      dsimp [Smid]
      split_ifs
      · rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl), Finset.card_univ, hk]
      · rw [Finset.card_image_of_injective _ (fun a b h => by cases h; rfl), Finset.card_univ, hk]
      · simp
    have hunion : (S0 ∪ Sbase ∪ Smid).card ≤ S0.card + Sbase.card + Smid.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    change (mkGraph e).degree (.tag t) ≤ _ at hcard
    omega

lemma degree_tag_last (k : ℕ) (hkpos : 0 < k) {H : Type} [Group H] [Fintype H] [DecidableEq H]
    (e : H ≃ Fin k) :
    (mkGraph e).degree (.tag ⟨3 * k + 9, by omega⟩) = 6 := by
  have hset : (mkGraph e).neighborFinset (.tag ⟨3 * k + 9, by omega⟩) =
      {.star, .tag ⟨0, by omega⟩, .tag ⟨1, by omega⟩, .tag ⟨2, by omega⟩,
        .tag ⟨3, by omega⟩, .tag ⟨3 * k + 8, by omega⟩} := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x with
    | star => simp [mkGraph, adjRel]
    | base g => simp only [mkGraph, adjRel]; simp; omega
    | mid g i => simp only [mkGraph, adjRel]; simp; omega
    | sink g i => simp only [mkGraph, adjRel]; simp; omega
    | tag s =>
      simp only [mkGraph, adjRel, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        false_or, or_false, V.tag.injEq, Fin.ext_iff]
      constructor
      · intro h
        rcases h with h | h | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · omega
        · right; right; right; right; omega
        · omega
        · omega
        · omega
        · interval_cases s.val <;> simp
      · intro h
        rcases h with h | h | h | h | h
        · right; right; right; right; right; exact ⟨by omega, by omega⟩
        · right; right; right; right; right; exact ⟨by omega, by omega⟩
        · right; right; right; right; right; exact ⟨by omega, by omega⟩
        · right; right; right; right; right; exact ⟨by omega, by omega⟩
        · right; left; omega
  rw [SimpleGraph.degree, hset]
  rw [Finset.card_insert_of_notMem (by simp),
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
    Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
    Finset.card_pair (by simp [Fin.ext_iff])]

lemma degree_tag_mid_gt6 (hkpos : 0 < k) {H : Type} [Group H] [Fintype H] [DecidableEq H]
    (e : H ≃ Fin k) (t : Fin (3 * k + 10)) (ht1 : 4 ≤ t.val) (ht2 : t.val < 3 * k + 9) :
    6 < (mkGraph e).degree (.tag t) := by
  by_cases ht4 : t.val = 4
  · let S : Finset (V H k) :=
      {.star, .tag ⟨0, by omega⟩, .tag ⟨1, by omega⟩, .tag ⟨2, by omega⟩, .tag ⟨3, by omega⟩,
        .tag ⟨5, by omega⟩, .base 1}
    have hsub : S ⊆ (mkGraph e).neighborFinset (.tag t) := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · trivial
      · simp only [mkGraph, adjRel]; right; right; right; right; right; exact ⟨by omega, ht1⟩
      · simp only [mkGraph, adjRel]; right; right; right; right; right; exact ⟨by omega, ht1⟩
      · simp only [mkGraph, adjRel]; right; right; right; right; right; exact ⟨by omega, ht1⟩
      · simp only [mkGraph, adjRel]; right; right; right; right; right; exact ⟨by omega, ht1⟩
      · simp only [mkGraph, adjRel]; left; omega
      · simp only [mkGraph, adjRel]; omega
    have hcard := Finset.card_le_card hsub
    have hS : S.card = 7 := by
      dsimp [S]
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_pair (by simp)]
    rw [hS] at hcard
    exact lt_of_lt_of_le (by norm_num) hcard
  · haveI : NeZero (3 * k + 10) := ⟨by omega⟩
    let f : Fin 7 → V H k
      | 0 => .star
      | 1 => .tag ⟨0, by omega⟩
      | 2 => .tag ⟨1, by omega⟩
      | 3 => .tag ⟨2, by omega⟩
      | 4 => .tag ⟨3, by omega⟩
      | 5 => .tag ⟨t.val - 1, by omega⟩
      | 6 => .tag ⟨t.val + 1, by omega⟩
    have hf_inj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> dsimp [f] at hab ⊢
      all_goals try rfl
      all_goals try cases hab
      all_goals
        injection hab with h
        have hv := congrArg Fin.val h
        simp only [Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.val_two] at hv
        omega
    have hsub : Finset.univ.image f ⊆ (mkGraph e).neighborFinset (.tag t) := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨a, rfl⟩
      fin_cases a
      · trivial
      · simp only [f, mkGraph, adjRel]; right; right; right; right; right; exact ⟨by simp, ht1⟩
      · simp only [f, mkGraph, adjRel]; right; right; right; right; right; exact ⟨by simp, ht1⟩
      · simp only [f, mkGraph, adjRel]; right; right; right; right; right; exact ⟨by simp, ht1⟩
      · simp only [f, mkGraph, adjRel]; right; right; right; right; right; exact ⟨by simp, ht1⟩
      · simp only [f, mkGraph, adjRel]; right; left; omega
      · simp [f, mkGraph, adjRel]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin] at hcard
    exact lt_of_lt_of_le (by norm_num) hcard

end Degrees

section Aut
variable {H : Type} [Group H] [Fintype H] [DecidableEq H] {k : ℕ} (e : H ≃ Fin k)

def leftMulV (c : H) : Equiv.Perm (V H k) where
  toFun
    | .star => .star
    | .base g => .base (c * g)
    | .mid g i => .mid (c * g) i
    | .sink g i => .sink (c * g) i
    | .tag t => .tag t
  invFun
    | .star => .star
    | .base g => .base (c⁻¹ * g)
    | .mid g i => .mid (c⁻¹ * g) i
    | .sink g i => .sink (c⁻¹ * g) i
    | .tag t => .tag t
  left_inv x := by cases x <;> simp [inv_mul_cancel_left]
  right_inv x := by cases x <;> simp [mul_inv_cancel_left]

lemma leftMulV_adj (c : H) (x y : V H k) :
    (mkGraph e).Adj (leftMulV c x) (leftMulV c y) ↔ (mkGraph e).Adj x y := by
  cases x <;> cases y <;> simp only [leftMulV, Equiv.coe_fn_mk, mkGraph, adjRel]
  all_goals try rfl
  all_goals try (simp only [mul_left_cancel_iff])
  all_goals try (simp only [mul_assoc, mul_left_cancel_iff])

def phi (e : H ≃ Fin k) : H →* Equiv.Perm (V H k) where
  toFun := leftMulV
  map_one' := by ext x; cases x <;> simp [leftMulV]
  map_mul' a b := by ext x; cases x <;> simp [leftMulV, mul_assoc]

lemma phi_injective : Function.Injective (phi e) := by
  intro a b h
  have h1 := congrArg (fun σ => σ (.base 1)) h
  simpa [phi, leftMulV] using h1

lemma perm_preserves_degree (σ : Equiv.Perm (V H k))
    (hσ : ∀ x y, (mkGraph e).Adj (σ x) (σ y) ↔ (mkGraph e).Adj x y) (x : V H k) :
    (mkGraph e).degree (σ x) = (mkGraph e).degree x := by
  rw [SimpleGraph.degree, SimpleGraph.degree]
  refine Finset.card_bij (fun y _ => σ.symm y) ?_ ?_ ?_
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy ⊢
    rw [← hσ, σ.apply_symm_apply]
    exact hy
  · intro a _ b _ hab
    exact σ.symm.injective hab
  · intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    refine ⟨σ y, ?_, σ.symm_apply_apply y⟩
    rw [SimpleGraph.mem_neighborFinset, hσ]
    exact hy

lemma aut_fixes_all (hk : Fintype.card H = k) (hkpos : 0 < k)
    (σ : Equiv.Perm (V H k))
    (hσ : ∀ x y, (mkGraph e).Adj (σ x) (σ y) ↔ (mkGraph e).Adj x y) :
    ∃ c : H, phi e c = σ := by
  have hdeg := perm_preserves_degree e σ hσ
  have hσ_star : σ .star = .star := by
    by_contra hne
    have hlt := degree_lt_star e hk hkpos (σ .star) hne
    rw [hdeg .star] at hlt
    exact lt_irrefl _ hlt
  have hσ_base : ∀ g : H, ∃ g' : H, σ (.base g) = .base g' := by
    intro g
    have hd : (mkGraph e).degree (σ (.base g)) = 3 * k + 7 := by
      rw [hdeg, degree_base e hk g]
    cases hval : σ (.base g) with
    | star =>
      have : σ (.base g) = σ .star := hval.trans hσ_star.symm
      exact absurd (σ.injective this) (by simp)
    | base g' => exact ⟨g', rfl⟩
    | mid g' i' => rw [hval, degree_mid] at hd; omega
    | sink g' i' => rw [hval, degree_sink] at hd; omega
    | tag t =>
      rw [hval] at hd
      by_cases ht : t.val < 4
      · have := degree_tag_lt4 e hk hkpos t ht; omega
      · have := (degree_tag_ge4_le e hk hkpos t (by omega)).2; omega
  choose f hf using hσ_base
  have hσ_mid_class : ∀ g i, ∃ g' i', σ (.mid g i) = .mid g' i' := by
    intro g i
    have hd : (mkGraph e).degree (σ (.mid g i)) = 4 := by rw [hdeg, degree_mid]
    cases hval : σ (.mid g i) with
    | star => exact absurd (σ.injective (hval.trans hσ_star.symm)) (by simp)
    | base g' => rw [hval, degree_base e hk] at hd; omega
    | mid g' i' => exact ⟨g', i', rfl⟩
    | sink g' i' => rw [hval, degree_sink] at hd; omega
    | tag t =>
      rw [hval] at hd
      by_cases ht : t.val < 4
      · have := degree_tag_lt4 e hk hkpos t ht; omega
      · have := (degree_tag_ge4_le e hk hkpos t (by omega)).1; omega
  have hσ_sink_class : ∀ g i, ∃ g' i', σ (.sink g i) = .sink g' i' := by
    intro g i
    have hd : (mkGraph e).degree (σ (.sink g i)) = 5 := by rw [hdeg, degree_sink]
    cases hval : σ (.sink g i) with
    | star => exact absurd (σ.injective (hval.trans hσ_star.symm)) (by simp)
    | base g' => rw [hval, degree_base e hk] at hd; omega
    | mid g' i' => rw [hval, degree_mid] at hd; omega
    | sink g' i' => exact ⟨g', i', rfl⟩
    | tag t =>
      rw [hval] at hd
      by_cases ht : t.val < 4
      · have := degree_tag_lt4 e hk hkpos t ht; omega
      · have := (degree_tag_ge4_le e hk hkpos t (by omega)).1; omega
  have hσ_tag_ge4 : ∀ t : Fin (3 * k + 10), 4 ≤ t.val →
      ∃ s : Fin (3 * k + 10), 4 ≤ s.val ∧ σ (.tag t) = .tag s := by
    intro t ht
    have h6 := (degree_tag_ge4_le e hk hkpos t ht).1
    have hlt := (degree_tag_ge4_le e hk hkpos t ht).2
    rw [← hdeg (.tag t)] at h6 hlt
    cases hval : σ (.tag t) with
    | star => exact absurd (σ.injective (hval.trans hσ_star.symm)) (by simp)
    | base g' => rw [hval, degree_base e hk] at hlt; omega
    | mid g' i' => rw [hval, degree_mid] at h6; omega
    | sink g' i' => rw [hval, degree_sink] at h6; omega
    | tag s =>
      rw [hval] at h6 hlt
      by_cases hs : s.val < 4
      · have := degree_tag_lt4 e hk hkpos s hs; omega
      · exact ⟨s, by omega, rfl⟩
  have hσ_tag_lt4 : ∀ t : Fin (3 * k + 10), t.val < 4 →
      ∃ s : Fin (3 * k + 10), s.val < 4 ∧ σ (.tag t) = .tag s := by
    intro t ht
    have hgt := degree_tag_lt4 e hk hkpos t ht
    rw [← hdeg (.tag t)] at hgt
    cases hval : σ (.tag t) with
    | star => exact absurd (σ.injective (hval.trans hσ_star.symm)) (by simp)
    | base g' => rw [hval, degree_base e hk] at hgt; omega
    | mid g' i' => rw [hval, degree_mid] at hgt; omega
    | sink g' i' => rw [hval, degree_sink] at hgt; omega
    | tag s =>
      rw [hval] at hgt
      by_cases hs : s.val < 4
      · exact ⟨s, hs, rfl⟩
      · have := (degree_tag_ge4_le e hk hkpos s (by omega)).2; omega
  have hσ_tag_ge4_fix : ∀ n : ℕ, n ≤ 3 * k + 5 →
      ∀ t : Fin (3 * k + 10), t.val = 3 * k + 9 - n → σ (.tag t) = .tag t := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        intro _ t ht
        have ht_eq : t = ⟨3 * k + 9, by omega⟩ := Fin.ext (by omega)
        rw [ht_eq]
        have hd : (mkGraph e).degree (σ (.tag ⟨3 * k + 9, by omega⟩)) = 6 := by
          rw [hdeg, degree_tag_last k hkpos e]
        rcases hσ_tag_ge4 ⟨3 * k + 9, by omega⟩ (by simp) with ⟨s, hs, hval⟩
        rw [hval] at hd
        by_cases hslast : s.val = 3 * k + 9
        · rw [hval]; congr 1; exact Fin.ext hslast
        · have := degree_tag_mid_gt6 hkpos e s hs (by omega)
          omega
      | succ m =>
        intro hm t ht
        have ht_ge4 : 4 ≤ t.val := by omega
        have hsucc_lt : t.val + 1 < 3 * k + 10 := by omega
        let t1 : Fin (3 * k + 10) := ⟨t.val + 1, hsucc_lt⟩
        have ht1_fix : σ (.tag t1) = .tag t1 :=
          ih m (Nat.lt_succ_self m) (by omega) t1 (by dsimp [t1]; omega)
        have hadj_t1 : (mkGraph e).Adj (.tag t) (.tag t1) := by
          simp [mkGraph, adjRel, t1]
        rcases hσ_tag_ge4 t ht_ge4 with ⟨s, hs, hval⟩
        have hadj_s : (mkGraph e).Adj (.tag s) (.tag t1) := by
          rw [← hval, ← ht1_fix, hσ]
          exact hadj_t1
        simp only [mkGraph, adjRel, t1] at hadj_s
        rcases hadj_s with h | h | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [hval]; congr 1; apply Fin.ext; omega
        · exfalso
          have hs_eq : s.val = t.val + 2 := by omega
          have hm_pos : 1 ≤ m := by
            have := s.isLt
            omega
          have hm1 : s.val = 3 * k + 9 - (m - 1) := by omega
          have hs_fix : σ (.tag s) = .tag s :=
            ih (m - 1) (by omega) (by omega) s hm1
          have heq := σ.injective (hval.trans hs_fix.symm)
          have : t.val = s.val := by
            have := congrArg (fun x => match x with | .tag u => u.val | _ => 0) heq
            simpa using this
          omega
        · omega
        · omega
        · omega
        · omega
  have hσ_tag_lt4_fix : ∀ t : Fin (3 * k + 10), t.val < 4 → σ (.tag t) = .tag t := by
    have hfix2 : σ (.tag ⟨2, by omega⟩) = .tag ⟨2, by omega⟩ := by
      rcases hσ_tag_lt4 ⟨2, by omega⟩ (by simp) with ⟨s, hs, hval⟩
      have hadj : ∀ u : Fin (3 * k + 10), u.val < 4 → u.val ≠ 2 →
          (mkGraph e).Adj (.tag ⟨2, by omega⟩) (.tag u) := by
        intro u hu hu2
        simp only [mkGraph, adjRel]
        interval_cases u.val <;> simp at hu2 ⊢
      have ha_pre : ∀ a : Fin (3 * k + 10), a.val < 4 →
          ∃ c : Fin (3 * k + 10), c.val < 4 ∧ σ (.tag c) = .tag a := by
        intro a ha
        cases hprev : σ.symm (.tag a) with
        | star =>
          have : (.tag a : V H k) = .star := by
            rw [← σ.apply_symm_apply (.tag a), hprev, hσ_star]
          cases this
        | base g' =>
          have hdeg_prev : 3 * k + 7 < (mkGraph e).degree (σ.symm (.tag a)) := by
            have := hdeg (σ.symm (.tag a))
            rw [σ.apply_symm_apply] at this
            rw [← this]
            exact degree_tag_lt4 e hk hkpos a ha
          rw [hprev, degree_base e hk] at hdeg_prev; omega
        | mid g' i' =>
          have hdeg_prev : 3 * k + 7 < (mkGraph e).degree (σ.symm (.tag a)) := by
            have := hdeg (σ.symm (.tag a))
            rw [σ.apply_symm_apply] at this
            rw [← this]
            exact degree_tag_lt4 e hk hkpos a ha
          rw [hprev, degree_mid] at hdeg_prev; omega
        | sink g' i' =>
          have hdeg_prev : 3 * k + 7 < (mkGraph e).degree (σ.symm (.tag a)) := by
            have := hdeg (σ.symm (.tag a))
            rw [σ.apply_symm_apply] at this
            rw [← this]
            exact degree_tag_lt4 e hk hkpos a ha
          rw [hprev, degree_sink] at hdeg_prev; omega
        | tag c =>
          have hdeg_prev : 3 * k + 7 < (mkGraph e).degree (σ.symm (.tag a)) := by
            have := hdeg (σ.symm (.tag a))
            rw [σ.apply_symm_apply] at this
            rw [← this]
            exact degree_tag_lt4 e hk hkpos a ha
          rw [hprev] at hdeg_prev
          by_cases hc : c.val < 4
          · exact ⟨c, hc, by rw [← hprev, σ.apply_symm_apply]⟩
          · have := (degree_tag_ge4_le e hk hkpos c (by omega)).2; omega
      have hs_adj_3 : ∀ a : Fin (3 * k + 10), a.val < 4 → a ≠ s →
          (mkGraph e).Adj (.tag s) (.tag a) := by
        intro a ha has
        rcases ha_pre a ha with ⟨c, hc, hcval⟩
        have hc2 : c.val ≠ 2 := by
          intro h2
          have hc_eq : c = ⟨2, by omega⟩ := Fin.ext h2
          rw [hc_eq] at hcval
          exact has (by
            have := hcval.symm.trans hval
            cases this; rfl)
        rw [← hval, ← hcval, hσ]
        exact hadj c hc hc2
      rcases (by omega : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3) with
          hsval | hsval | hsval | hsval
      · have h := hs_adj_3 ⟨3, by omega⟩ (by simp) (by simp [Fin.ext_iff, hsval])
        simp [mkGraph, adjRel, hsval] at h
      · have h := hs_adj_3 ⟨3, by omega⟩ (by simp) (by simp [Fin.ext_iff, hsval])
        simp [mkGraph, adjRel, hsval] at h
      · rw [hval]; congr 1; exact Fin.ext hsval
      · have h := hs_adj_3 ⟨0, by omega⟩ (by simp) (by simp [Fin.ext_iff, hsval])
        simp [mkGraph, adjRel, hsval] at h
    have hfix3 : σ (.tag ⟨3, by omega⟩) = .tag ⟨3, by omega⟩ := by
      rcases hσ_tag_lt4 ⟨3, by omega⟩ (by simp) with ⟨s, hs, hval⟩
      have hpre_lt4 : ∀ u : Fin (3 * k + 10), u.val < 4 →
          ∃ c : Fin (3 * k + 10), c.val < 4 ∧ σ (.tag c) = .tag u := by
        intro u hu
        cases hprev : σ.symm (.tag u) with
        | star =>
          have : (.tag u : V H k) = .star := by
            rw [← σ.apply_symm_apply (.tag u), hprev, hσ_star]
          cases this
        | base g' =>
          have hdeg_prev : 3 * k + 7 < (mkGraph e).degree (σ.symm (.tag u)) := by
            have := hdeg (σ.symm (.tag u))
            rw [σ.apply_symm_apply] at this
            rw [← this]
            exact degree_tag_lt4 e hk hkpos u hu
          rw [hprev, degree_base e hk] at hdeg_prev; omega
        | mid g' i' =>
          have hdeg_prev : 3 * k + 7 < (mkGraph e).degree (σ.symm (.tag u)) := by
            have := hdeg (σ.symm (.tag u))
            rw [σ.apply_symm_apply] at this
            rw [← this]
            exact degree_tag_lt4 e hk hkpos u hu
          rw [hprev, degree_mid] at hdeg_prev; omega
        | sink g' i' =>
          have hdeg_prev : 3 * k + 7 < (mkGraph e).degree (σ.symm (.tag u)) := by
            have := hdeg (σ.symm (.tag u))
            rw [σ.apply_symm_apply] at this
            rw [← this]
            exact degree_tag_lt4 e hk hkpos u hu
          rw [hprev, degree_sink] at hdeg_prev; omega
        | tag c =>
          have hdeg_prev : 3 * k + 7 < (mkGraph e).degree (σ.symm (.tag u)) := by
            have := hdeg (σ.symm (.tag u))
            rw [σ.apply_symm_apply] at this
            rw [← this]
            exact degree_tag_lt4 e hk hkpos u hu
          rw [hprev] at hdeg_prev
          by_cases hc : c.val < 4
          · exact ⟨c, hc, by rw [← hprev, σ.apply_symm_apply]⟩
          · have := (degree_tag_ge4_le e hk hkpos c (by omega)).2; omega
      have hnot01 : ∀ u : Fin (3 * k + 10), u.val < 4 → u.val ≠ 2 → u ≠ s →
          ¬ (mkGraph e).Adj (.tag s) (.tag u) := by
        intro u hu hu2 hus hadj
        rcases hpre_lt4 u hu with ⟨c, hc, hcval⟩
        have hc_ne2 : c.val ≠ 2 := by
          intro h2
          have : c = ⟨2, by omega⟩ := Fin.ext h2
          rw [this, hfix2] at hcval
          cases hcval
          exact hu2 rfl
        have hc_ne3 : c.val ≠ 3 := by
          intro h3
          have : c = ⟨3, by omega⟩ := Fin.ext h3
          rw [this] at hcval
          have heq := hcval.symm.trans hval
          cases heq
          exact hus rfl
        have hadj3 : (mkGraph e).Adj (.tag ⟨3, by omega⟩) (.tag c) := by
          rw [← hσ, hval, hcval]; exact hadj
        simp only [mkGraph, adjRel] at hadj3
        omega
      have hs_ne2 : s.val ≠ 2 := by
        intro h2
        have : s = ⟨2, by omega⟩ := Fin.ext h2
        rw [this] at hval
        have := σ.injective (hval.trans hfix2.symm)
        cases this
      have hs_ne0 : s.val ≠ 0 := by
        intro h0
        have : (mkGraph e).Adj (.tag s) (.tag ⟨1, by omega⟩) := by
          simp only [mkGraph, adjRel]; left; simp [h0]
        exact hnot01 ⟨1, by omega⟩ (by simp) (by simp)
          (by intro heq; rw [← heq] at h0; simp at h0) this
      have hs_ne1 : s.val ≠ 1 := by
        intro h1
        have : (mkGraph e).Adj (.tag s) (.tag ⟨0, by omega⟩) := by
          simp only [mkGraph, adjRel]; right; left; simp [h1]
        exact hnot01 ⟨0, by omega⟩ (by simp) (by simp)
          (by intro heq; rw [← heq] at h1; simp at h1) this
      have hs3 : s.val = 3 := by omega
      rw [hval]; congr 1; exact Fin.ext hs3
    have hfix0 : σ (.tag ⟨0, by omega⟩) = .tag ⟨0, by omega⟩ := by
      rcases hσ_tag_lt4 ⟨0, by omega⟩ (by simp) with ⟨s, hs, hval⟩
      have hadj_mid : (mkGraph e).Adj (.tag ⟨0, by omega⟩) (.mid 1 ⟨0, hkpos⟩) := by
        simp [mkGraph, adjRel]
      rcases hσ_mid_class 1 ⟨0, hkpos⟩ with ⟨g', i', hmid⟩
      have hadj_s : (mkGraph e).Adj (.tag s) (.mid g' i') := by
        rw [← hval, ← hmid, hσ]; exact hadj_mid
      simp only [mkGraph, adjRel] at hadj_s
      have hs_ne3 : s.val ≠ 3 := by
        intro h3
        have : s = ⟨3, by omega⟩ := Fin.ext h3
        rw [this] at hval
        have := σ.injective (hval.trans hfix3.symm)
        cases this
      have hs0 : s.val = 0 := by omega
      rw [hval]; congr 1; exact Fin.ext hs0
    have hfix1 : σ (.tag ⟨1, by omega⟩) = .tag ⟨1, by omega⟩ := by
      rcases hσ_tag_lt4 ⟨1, by omega⟩ (by simp) with ⟨s, hs, hval⟩
      have hs_ne0 : s.val ≠ 0 := by
        intro h0
        have : s = ⟨0, by omega⟩ := Fin.ext h0
        rw [this] at hval
        have := σ.injective (hval.trans hfix0.symm)
        cases this
      have hs_ne2 : s.val ≠ 2 := by
        intro h2
        have : s = ⟨2, by omega⟩ := Fin.ext h2
        rw [this] at hval
        have := σ.injective (hval.trans hfix2.symm)
        cases this
      have hs_ne3 : s.val ≠ 3 := by
        intro h3
        have : s = ⟨3, by omega⟩ := Fin.ext h3
        rw [this] at hval
        have := σ.injective (hval.trans hfix3.symm)
        cases this
      have hs1 : s.val = 1 := by omega
      rw [hval]; congr 1; exact Fin.ext hs1
    intro t ht
    interval_cases htval : t.val
    · rw [show t = ⟨0, by omega⟩ from Fin.ext htval]; exact hfix0
    · rw [show t = ⟨1, by omega⟩ from Fin.ext htval]; exact hfix1
    · rw [show t = ⟨2, by omega⟩ from Fin.ext htval]; exact hfix2
    · rw [show t = ⟨3, by omega⟩ from Fin.ext htval]; exact hfix3
  have hσ_tag_fix : ∀ t : Fin (3 * k + 10), σ (.tag t) = .tag t := by
    intro t
    by_cases ht : t.val < 4
    · exact hσ_tag_lt4_fix t ht
    · exact hσ_tag_ge4_fix (3 * k + 9 - t.val) (by omega) t (by omega)
  have hσ_mid : ∀ g i, σ (.mid g i) = .mid (f g) i := by
    intro g i
    rcases hσ_mid_class g i with ⟨g', i', hval⟩
    have hadj_b : (mkGraph e).Adj (.base (f g)) (.mid g' i') := by
      rw [← hf g, ← hval, hσ]; simp [mkGraph, adjRel]
    have hadj_t : (mkGraph e).Adj (.mid g' i') (.tag ⟨3 * i.val, by omega⟩) := by
      rw [← hval, ← hσ_tag_fix ⟨3 * i.val, by omega⟩, hσ]; simp [mkGraph, adjRel]
    simp only [mkGraph, adjRel] at hadj_b hadj_t
    have hi : i' = i := Fin.ext (by omega)
    rw [hval, hadj_b, hi]
  have hσ_sink : ∀ g i, σ (.sink g i) = .sink (f g) i := by
    intro g i
    rcases hσ_sink_class g i with ⟨g', i', hval⟩
    have hadj_m : (mkGraph e).Adj (.mid (f g) i) (.sink g' i') := by
      rw [← hσ_mid g i, ← hval, hσ]; simp [mkGraph, adjRel]
    simp only [mkGraph, adjRel] at hadj_m
    rw [hval, hadj_m.1, hadj_m.2]
  have hf_mul : ∀ g i, f (g * e.symm i) = f g * e.symm i := by
    intro g i
    have hadj : (mkGraph e).Adj (.sink (f g) i) (.base (f (g * e.symm i))) := by
      rw [← hσ_sink g i, ← hf (g * e.symm i), hσ]
      simp [mkGraph, adjRel]
    simp only [mkGraph, adjRel] at hadj
    exact hadj
  refine ⟨f 1, ?_⟩
  ext x
  cases x with
  | star => exact hσ_star.symm
  | base g =>
    have hg := hf_mul 1 (e g)
    simp only [Equiv.symm_apply_apply, one_mul] at hg
    rw [hf g, hg]; rfl
  | mid g i =>
    have hg := hf_mul 1 (e g)
    simp only [Equiv.symm_apply_apply, one_mul] at hg
    rw [hσ_mid g i, hg]; rfl
  | sink g i =>
    have hg := hf_mul 1 (e g)
    simp only [Equiv.symm_apply_apply, one_mul] at hg
    rw [hσ_sink g i, hg]; rfl
  | tag t =>
    rw [hσ_tag_fix t]; rfl

end Aut

end Mo480340Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480340.main) := by
  intro hmain
  let C : (n : ℕ) → SimpleGraph (Fin n) → Prop :=
    fun n G => ∀ x y : Fin n, G.edist x y ≤ 2
  have hclosed : ∀ n m G G', C n G →
      (∃ a b : Fin n, G.Adj a b ∧ ∃ q : Fin n → Fin m, Function.Surjective q ∧
        (∀ x y, q x = q y ↔ x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)) ∧
        (∀ u v, G'.Adj u v ↔ u ≠ v ∧ ∃ x y, q x = u ∧ q y = v ∧ G.Adj x y)) →
      C m G' := by
    intro n m G G' hG ⟨a, b, _, q, hq, _, hAdj⟩ u v
    rcases hq u with ⟨x, rfl⟩
    rcases hq v with ⟨y, rfl⟩
    have hxy := hG x y
    have hne_top : G.edist x y ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hxy (WithTop.coe_lt_top 2))
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne_top
    have hw_len : w.length ≤ 2 := by
      have : (w.length : ℕ∞) ≤ 2 := hw ▸ hxy
      exact Nat.cast_le.mp this
    have hadj_q : ∀ c d : Fin n, G.Adj c d → G'.edist (q c) (q d) ≤ 1 := by
      intro c d hcd
      by_cases hqeq : q c = q d
      · rw [hqeq, SimpleGraph.edist_self]; simp
      · exact (SimpleGraph.edist_eq_one_iff_adj.mpr
          ((hAdj (q c) (q d)).mpr ⟨hqeq, c, d, rfl, rfl, hcd⟩)).le
    match w with
    | .nil => simp
    | .cons h1 .nil => exact (hadj_q x y h1).trans (by norm_num)
    | .cons h1 (.cons h2 .nil) =>
      calc G'.edist (q x) (q y) ≤ G'.edist (q x) (q _) + G'.edist (q _) (q y) :=
            SimpleGraph.edist_triangle
        _ ≤ 1 + 1 := add_le_add (hadj_q _ _ h1) (hadj_q _ _ h2)
        _ = 2 := by norm_num
    | .cons _ (.cons _ (.cons _ w')) =>
      simp [SimpleGraph.Walk.length] at hw_len
  have hreal : ∀ (H : Type) [Group H] [Finite H], ∃ n G, C n G ∧
      ∃ φ : H →* Equiv.Perm (Fin n), Function.Injective φ ∧
        ∀ σ : Equiv.Perm (Fin n), (∃ h : H, φ h = σ) ↔
          ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y := by
    intro H _ _
    classical
    letI : Fintype H := Fintype.ofFinite H
    let k := Fintype.card H
    have hkpos : 0 < k := Fintype.card_pos
    let e : H ≃ Fin k := Fintype.equivFin H
    let G0 := Mo480340Proof.mkGraph e
    let N := Fintype.card (Mo480340Proof.V H k)
    let eV : Mo480340Proof.V H k ≃ Fin N := Fintype.equivFin _
    let G : SimpleGraph (Fin N) :=
      { Adj := fun u v => G0.Adj (eV.symm u) (eV.symm v)
        symm := ⟨fun _ _ h => G0.adj_symm h⟩
        loopless := ⟨fun _ h => G0.loopless.irrefl _ h⟩ }
    refine ⟨N, G, ?_, ?_⟩
    · intro u v
      rcases Mo480340Proof.mkGraph_diam_le_two e (eV.symm u) (eV.symm v) with heq | hadj | ⟨z, h1, h2⟩
      · rw [eV.symm.injective heq]; simp
      · have : G.Adj u v := hadj
        exact (SimpleGraph.edist_eq_one_iff_adj.mpr this).le.trans (by norm_num)
      · have h1' : G.Adj u (eV z) := by simpa [G] using h1
        have h2' : G.Adj (eV z) v := by simpa [G] using h2
        calc G.edist u v ≤ G.edist u (eV z) + G.edist (eV z) v := SimpleGraph.edist_triangle
          _ ≤ 1 + 1 := add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr h1').le
              (SimpleGraph.edist_eq_one_iff_adj.mpr h2').le
          _ = 2 := by norm_num
    · let conj : Equiv.Perm (Mo480340Proof.V H k) ≃* Equiv.Perm (Fin N) :=
        { toFun := fun τ => eV.symm.trans (τ.trans eV)
          invFun := fun σ => eV.trans (σ.trans eV.symm)
          left_inv := fun τ => by ext x; simp
          right_inv := fun σ => by ext x; simp
          map_mul' := fun τ₁ τ₂ => by ext x; simp }
      let φ : H →* Equiv.Perm (Fin N) := conj.toMonoidHom.comp (Mo480340Proof.phi e)
      refine ⟨φ, conj.injective.comp (Mo480340Proof.phi_injective e), ?_⟩
      intro σ
      constructor
      · rintro ⟨h, rfl⟩ x y
        change G0.Adj (eV.symm (eV (Mo480340Proof.phi e h (eV.symm x))))
            (eV.symm (eV (Mo480340Proof.phi e h (eV.symm y)))) ↔
          G0.Adj (eV.symm x) (eV.symm y)
        simp only [Equiv.symm_apply_apply]
        exact Mo480340Proof.leftMulV_adj e h (eV.symm x) (eV.symm y)
      · intro hσ
        let τ : Equiv.Perm (Mo480340Proof.V H k) := eV.trans (σ.trans eV.symm)
        have hτ : ∀ x y, G0.Adj (τ x) (τ y) ↔ G0.Adj x y := by
          intro x y
          have h := hσ (eV x) (eV y)
          simpa [G, τ] using h
        rcases Mo480340Proof.aut_fixes_all e rfl hkpos τ hτ with ⟨c, hc⟩
        have hconj := congrArg conj hc
        refine ⟨c, ?_⟩
        exact Equiv.ext fun x => by
          have hx := congrArg (fun ρ => ρ x) hconj
          simpa [φ, conj, τ] using hx
  have hdim0 : ∀ r : ℕ, 0 < r → ∃ D : ℕ, ∀ n G, C n G →
      ∃ cover : Finset (Set (Fin n)),
        (∀ x, ∃ U ∈ cover, x ∈ U) ∧
        (∀ U ∈ cover, ∀ x ∈ U, ∀ y ∈ U, G.edist x y ≤ (D : ℕ∞)) ∧
        (∀ x, {U | U ∈ cover ∧ ∃ y ∈ U, G.edist x y ≤ (r : ℕ∞)}.ncard ≤ 0 + 1) := by
    intro r _
    refine ⟨2, fun n G hG => ⟨{Set.univ}, ?_, ?_, ?_⟩⟩
    · intro x; exact ⟨Set.univ, Finset.mem_singleton_self _, trivial⟩
    · intro U hU x _ y _
      rw [Finset.mem_singleton] at hU
      exact hG x y
    · intro x
      have hsub : {U : Set (Fin n) | U ∈ ({Set.univ} : Finset (Set (Fin n))) ∧
          ∃ y ∈ U, G.edist x y ≤ (r : ℕ∞)} ⊆ {Set.univ} := by
        intro U hU
        simpa using hU.1
      calc {U | U ∈ ({Set.univ} : Finset (Set (Fin n))) ∧
            ∃ y ∈ U, G.edist x y ≤ (r : ℕ∞)}.ncard
          ≤ ({Set.univ} : Set (Set (Fin n))).ncard := Set.ncard_le_ncard hsub
        _ = 1 := Set.ncard_singleton Set.univ
  exact hmain C hclosed hreal 0 hdim0
