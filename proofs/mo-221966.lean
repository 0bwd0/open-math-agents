import OMAStatements.S_mo_221966
import Mathlib

/-!
Proof for mo-221966: the ribbon Schur function is the signed sum over coarsenings,
`s_α = ∑_{T ⊆ D} (-1)^{|D \ T|} h_{β(T)}`.

Credit: the answer of R. Stanley at https://mathoverflow.net/questions/221966 (Enumerative
Combinatorics vol. 1, Example 2.2.4: an inclusion-exclusion argument). The Lean argument below
is written for this file.

* `h_{β(T)}` is the sum of `∏ X (w i)` over words `w` with all descents in `T` (words that
  weakly increase on every block of `T`). For one block this is the bijection between weakly
  increasing words and multisets (`Sym`); in general, split off the last block with
  `Fin.append` and induct on `T` from its maximum.
* Exchanging the sums, the coefficient of a word `w` with descent set `E` is
  `∑_{E ⊆ T ⊆ D} (-1)^{|D \ T|} = [E = D]` (`Finset.sum_powerset_neg_one_pow_card`), and the
  ribbon fillings are exactly the words with descent set `D`.
-/

open MvPolynomial OMA.S_mo_221966

namespace OMA.P_mo_221966

/-! ### Descents -/

/-- All strict descents of `w` lie in `T`. -/
def DesIn {n N : ℕ} (T : Finset ℕ) (w : Fin n → Fin N) : Prop :=
  ∀ i k : Fin n, k.val = i.val + 1 → w k < w i → k.val ∈ T

open Classical in
/-- The descent set of a word. -/
noncomputable def des {n N : ℕ} (w : Fin n → Fin N) : Finset ℕ :=
  (Finset.range n).filter (fun j => ∃ i k : Fin n, k.val = i.val + 1 ∧ k.val = j ∧ w k < w i)

theorem mem_des {n N : ℕ} (w : Fin n → Fin N) (j : ℕ) :
    j ∈ des w ↔ ∃ i k : Fin n, k.val = i.val + 1 ∧ k.val = j ∧ w k < w i := by
  unfold des
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · rintro ⟨i, k, h1, h2, h3⟩
    exact ⟨by have := k.2; omega, i, k, h1, h2, h3⟩

theorem desIn_iff {n N : ℕ} (w : Fin n → Fin N) (T : Finset ℕ) : DesIn T w ↔ des w ⊆ T := by
  constructor
  · intro h j hj
    obtain ⟨i, k, h1, h2, h3⟩ := (mem_des w j).mp hj
    rw [← h2]
    exact h i k h1 h3
  · intro h i k h1 h3
    exact h ((mem_des w k.val).mpr ⟨i, k, h1, rfl, h3⟩)

theorem ribbon_iff {n N : ℕ} {D : Finset ℕ} (hD : D ⊆ Finset.Ioo 0 n) (w : Fin n → Fin N) :
    IsRibbonFilling n N D w ↔ des w = D := by
  constructor
  · intro h
    ext j
    rw [mem_des]
    constructor
    · rintro ⟨i, k, h1, rfl, h3⟩
      by_contra hk
      exact absurd ((h i k h1).2 hk) (not_le.mpr h3)
    · intro hj
      have hj' := Finset.mem_Ioo.mp (hD hj)
      have e : (⟨j, by omega⟩ : Fin n).val = (⟨j - 1, by omega⟩ : Fin n).val + 1 := by
        show j = j - 1 + 1
        omega
      exact ⟨⟨j - 1, by omega⟩, ⟨j, by omega⟩, e, rfl, (h _ _ e).1 hj⟩
  · intro h i k hk
    constructor
    · intro hkD
      rw [← h] at hkD
      obtain ⟨i', k', h1, h2, h3⟩ := (mem_des w _).mp hkD
      have e1 : k' = k := Fin.ext h2
      have e2 : i' = i := Fin.ext (by omega)
      subst e1
      subst e2
      exact h3
    · intro hkD
      by_contra hlt
      rw [not_le] at hlt
      apply hkD
      rw [← h]
      exact (mem_des w _).mpr ⟨i, k, hk, rfl, hlt⟩

theorem mono_of_adj {n N : ℕ} (w : Fin n → Fin N)
    (h : ∀ i k : Fin n, k.val = i.val + 1 → w i ≤ w k) : Monotone w := by
  intro a b hab
  obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d :=
    ⟨b.val - a.val, by have := Fin.le_iff_val_le_val.mp hab; omega⟩
  have key : ∀ d : ℕ, ∀ c : Fin n, c.val = a.val + d → w a ≤ w c := by
    intro d
    induction d with
    | zero =>
      intro c hc
      have e : c = a := Fin.ext (by omega)
      subst e
      exact le_rfl
    | succ d ih =>
      intro c hc
      have hlt : a.val + d < n := by have := c.2; omega
      have h1 : w a ≤ w ⟨a.val + d, hlt⟩ := ih ⟨a.val + d, hlt⟩ rfl
      exact h1.trans (h _ _ (by show c.val = a.val + d + 1; omega))
  exact key d b hd

theorem desIn_empty_iff {n N : ℕ} (w : Fin n → Fin N) : DesIn ∅ w ↔ Monotone w := by
  constructor
  · intro h
    apply mono_of_adj
    intro i k hk
    by_contra hlt
    rw [not_le] at hlt
    simpa using h i k hk hlt
  · intro hw i k hk hlt
    exact absurd (hw (Fin.le_iff_val_le_val.mpr (by omega))) (not_le.mpr hlt)

/-! ### Weakly increasing words and `hsymm` -/

/-- The multiset of letters of a word. -/
def toSym {n N : ℕ} (w : Fin n → Fin N) : Sym (Fin N) n :=
  ⟨Finset.univ.val.map w, by simp⟩

/-- The weakly increasing word with a given multiset of letters. -/
def ofSym {n N : ℕ} (s : Sym (Fin N) n) : Fin n → Fin N := fun i =>
  (Multiset.sort s.1)[i.val]'(by rw [Multiset.length_sort, s.2]; exact i.2)

theorem ofSym_mono {n N : ℕ} (s : Sym (Fin N) n) : Monotone (ofSym s) := by
  intro a b hab
  rcases lt_or_eq_of_le (Fin.le_iff_val_le_val.mp hab) with h | h
  · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort s.1 (fun a b => a ≤ b)) _ _ _ _ h
  · have e : a = b := Fin.ext h
    subst e
    exact le_rfl

theorem ofSym_toSym {n N : ℕ} (w : Fin n → Fin N) (hw : Monotone w) : ofSym (toSym w) = w := by
  funext i
  have key : Multiset.sort (toSym w).1 = List.ofFn w := by
    show Multiset.sort (Finset.univ.val.map w) = List.ofFn w
    rw [Fin.univ_val_map, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ (List.pairwise_ofFn.mpr (fun i j hij => hw hij.le))
  have aux : ∀ (l : List (Fin N)), l = List.ofFn w → ∀ (h : i.val < l.length),
      l[i.val]'h = w i := by
    intro l hl h
    subst hl
    simp
  exact aux _ key _

theorem toSym_ofSym {n N : ℕ} (s : Sym (Fin N) n) : toSym (ofSym s) = s := by
  apply Sym.ext
  show Finset.univ.val.map (ofSym s) = s.1
  rw [Fin.univ_val_map]
  have e : List.ofFn (ofSym s) = Multiset.sort s.1 := by
    apply List.ext_getElem
    · rw [List.length_ofFn, Multiset.length_sort, s.2]
    · intro j h1 h2
      simp only [List.getElem_ofFn]
      rfl
  rw [e, Multiset.sort_eq]

theorem prod_toSym {n N : ℕ} (w : Fin n → Fin N) :
    (∏ i, (X (w i) : MvPolynomial (Fin N) ℤ)) =
      (((toSym w).1).map (X : Fin N → MvPolynomial (Fin N) ℤ)).prod := by
  rw [Finset.prod_eq_multiset_prod]
  show _ = ((Finset.univ.val.map w).map X).prod
  exact congrArg Multiset.prod
    (Multiset.map_map (X : Fin N → MvPolynomial (Fin N) ℤ) w Finset.univ.val).symm

open Classical in
/-- The sum of `∏ X (w i)` over words whose descents all lie in `T`. -/
noncomputable def wsum (n N : ℕ) (T : Finset ℕ) : MvPolynomial (Fin N) ℤ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin N => DesIn T w), ∏ i, X (w i)

open Classical in
theorem wsum_empty (n N : ℕ) : wsum n N ∅ = hsymm (Fin N) ℤ n := by
  unfold wsum
  rw [MvPolynomial.hsymm]
  apply Finset.sum_nbij' toSym ofSym
  · exact fun _ _ => Finset.mem_univ _
  · exact fun s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (desIn_empty_iff _).mpr (ofSym_mono s)⟩
  · exact fun w hw => ofSym_toSym w ((desIn_empty_iff w).mp (Finset.mem_filter.mp hw).2)
  · exact fun s _ => toSym_ofSym s
  · exact fun w _ => prod_toSym w

/-! ### Splitting off the last block -/

theorem app_lt {a k N : ℕ} (u : Fin a → Fin N) (v : Fin k → Fin N) (i : Fin (a + k))
    (h : i.val < a) : Fin.append u v i = u ⟨i.val, h⟩ := by
  have e : Fin.castAdd k (⟨i.val, h⟩ : Fin a) = i := Fin.ext rfl
  conv_lhs => rw [← e]
  exact Fin.append_left _ _ _

theorem app_ge {a k N : ℕ} (u : Fin a → Fin N) (v : Fin k → Fin N) (i : Fin (a + k))
    (h : a ≤ i.val) : Fin.append u v i = v ⟨i.val - a, by have := i.2; omega⟩ := by
  have e : Fin.natAdd a (⟨i.val - a, by have := i.2; omega⟩ : Fin k) = i :=
    Fin.ext (by simp only [Fin.val_natAdd]; omega)
  conv_lhs => rw [← e]
  exact Fin.append_right _ _ _

theorem desIn_append_iff (a k N : ℕ) (s : Finset ℕ) (hs : ∀ x ∈ s, x < a)
    (u : Fin a → Fin N) (v : Fin k → Fin N) :
    DesIn (insert a s) (Fin.append u v) ↔ DesIn s u ∧ DesIn ∅ v := by
  constructor
  · intro h
    refine ⟨fun i j hj hlt => ?_, fun i j hj hlt => ?_⟩
    · have := h (Fin.castAdd k i) (Fin.castAdd k j) (by simp only [Fin.val_castAdd]; exact hj)
        (by simpa only [Fin.append_left] using hlt)
      simp only [Fin.val_castAdd] at this
      rcases Finset.mem_insert.mp this with h' | h'
      · exact absurd h' (by have := j.2; omega)
      · exact h'
    · have := h (Fin.natAdd a i) (Fin.natAdd a j) (by simp only [Fin.val_natAdd]; omega)
        (by simpa only [Fin.append_right] using hlt)
      simp only [Fin.val_natAdd] at this
      exfalso
      rcases Finset.mem_insert.mp this with h' | h'
      · omega
      · have := hs _ h'
        omega
  · rintro ⟨hu, hv⟩ i j hj hlt
    by_cases hja : j.val < a
    · have hia : i.val < a := by omega
      rw [app_lt u v j hja, app_lt u v i hia] at hlt
      exact Finset.mem_insert_of_mem (hu ⟨i.val, hia⟩ ⟨j.val, hja⟩ hj hlt)
    · by_cases hja' : j.val = a
      · rw [hja']
        exact Finset.mem_insert_self a s
      · have hia : a ≤ i.val := by omega
        rw [app_ge u v j (by omega), app_ge u v i hia] at hlt
        exfalso
        have := hv ⟨i.val - a, by have := i.2; omega⟩ ⟨j.val - a, by have := j.2; omega⟩
          (by show j.val - a = i.val - a + 1; omega) hlt
        simpa using this

theorem prod_append {a k N : ℕ} (u : Fin a → Fin N) (v : Fin k → Fin N) :
    (∏ i, (X (Fin.append u v i) : MvPolynomial (Fin N) ℤ)) =
      (∏ i, (X (u i) : MvPolynomial (Fin N) ℤ)) * ∏ i, (X (v i) : MvPolynomial (Fin N) ℤ) := by
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem wsum_split (a k N : ℕ) (s : Finset ℕ) (hs : ∀ x ∈ s, x < a) :
    wsum (a + k) N (insert a s) = wsum a N s * wsum k N ∅ := by
  unfold wsum
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum,
    ← Equiv.sum_comp (Fin.appendEquiv a k), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  have hiff : DesIn (insert a s) ((Fin.appendEquiv a k) (u, v)) ↔ DesIn s u ∧ DesIn ∅ v :=
    desIn_append_iff a k N s hs u v
  have hprod : (∏ i, (X ((Fin.appendEquiv a k) (u, v) i) : MvPolynomial (Fin N) ℤ)) =
      (∏ i, (X (u i) : MvPolynomial (Fin N) ℤ)) * ∏ i, (X (v i) : MvPolynomial (Fin N) ℤ) :=
    prod_append u v
  by_cases h1 : DesIn s u <;> by_cases h2 : DesIn ∅ v
  · rw [if_pos (hiff.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2, hprod]
  · rw [if_neg (fun h => h2 (hiff.mp h).2), if_pos h1, if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1, zero_mul]
  · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1, zero_mul]

theorem nextBd_empty (k : ℕ) : nextBd k ∅ 0 = k := by
  unfold nextBd
  apply le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
  apply Finset.le_min'
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact le_rfl
  · simp at hy

theorem hProd_empty (k N : ℕ) : hProd k N ∅ = hsymm (Fin N) ℤ k := by
  unfold hProd blockLen
  rw [Finset.insert_empty, Finset.prod_singleton, nextBd_empty, Nat.sub_zero]

theorem nextBd_top (a k : ℕ) (s : Finset ℕ) (hs : ∀ x ∈ s, x < a) :
    nextBd (a + k) (insert a s) a = a + k := by
  unfold nextBd
  apply le_antisymm
  · exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  · apply Finset.le_min'
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact le_rfl
    · obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
      rcases Finset.mem_insert.mp hy1 with rfl | hy1
      · exact absurd hy2 (lt_irrefl _)
      · exact absurd hy2 (not_lt.mpr (hs y hy1).le)

theorem nextBd_mid (a k : ℕ) (s : Finset ℕ) (b : ℕ) (hb : b < a) :
    nextBd (a + k) (insert a s) b = nextBd a s b := by
  unfold nextBd
  apply le_antisymm
  · apply Finset.le_min'
    intro y hy
    apply Finset.min'_le
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hb⟩)
    · obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_insert_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hy1, hy2⟩)
  · apply Finset.le_min'
    intro y hy
    rcases Finset.mem_insert.mp hy with h | hy
    · rw [h]
      exact le_trans (Finset.min'_le _ a (Finset.mem_insert_self _ _)) (Nat.le_add_right a k)
    · obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
      rcases Finset.mem_insert.mp hy1 with h | hy1
      · rw [h]
        exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)
      · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hy1, hy2⟩))

theorem hProd_split (a k N : ℕ) (s : Finset ℕ) (hs : ∀ x ∈ s, x < a) (ha : 0 < a) :
    hProd (a + k) N (insert a s) = hProd a N s * hsymm (Fin N) ℤ k := by
  unfold hProd blockLen
  have hna : a ∉ insert 0 s := by
    rw [Finset.mem_insert, not_or]
    exact ⟨by omega, fun h => lt_irrefl a (hs a h)⟩
  rw [Finset.insert_comm, Finset.prod_insert hna, nextBd_top a k s hs, Nat.add_sub_cancel_left,
    mul_comm (hsymm (Fin N) ℤ k)]
  congr 1
  refine Finset.prod_congr rfl (fun b hb => ?_)
  have hb' : b < a := by
    rcases Finset.mem_insert.mp hb with h | h
    · omega
    · exact hs b h
  rw [nextBd_mid a k s b hb']

theorem wsum_eq (N : ℕ) (T : Finset ℕ) : ∀ n, T ⊆ Finset.Ioo 0 n → wsum n N T = hProd n N T := by
  induction T using Finset.induction_on_max with
  | empty =>
    intro n _
    rw [wsum_empty, hProd_empty]
  | insert a s hs ih =>
    intro n hT
    have ha := Finset.mem_Ioo.mp (hT (Finset.mem_insert_self a s))
    have hsub : s ⊆ Finset.Ioo 0 a := fun x hx =>
      Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp (hT (Finset.mem_insert_of_mem hx))).1, hs x hx⟩
    obtain ⟨k, rfl⟩ : ∃ k, n = a + k := ⟨n - a, by omega⟩
    rw [wsum_split a k N s hs, ih a hsub, wsum_empty, hProd_split a k N s hs ha.1]

/-! ### Inclusion-exclusion -/

theorem incl_excl {R : Type*} [CommRing R] (E D : Finset ℕ) :
    (∑ T ∈ D.powerset, if E ⊆ T then (-1 : R) ^ (D \ T).card else 0) =
      if E = D then 1 else 0 := by
  by_cases hED : E ⊆ D
  · have hfilter : D.powerset.filter (fun T => E ⊆ T) = Finset.Icc E D := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_Icc, Finset.le_iff_subset]
      exact and_comm
    have hsum : (∑ T ∈ D.powerset, if E ⊆ T then (-1 : R) ^ (D \ T).card else 0) =
        ∑ T ∈ Finset.Icc E D, (-1 : R) ^ (D \ T).card := by
      rw [← hfilter, Finset.sum_filter]
    have hinj : Set.InjOn (fun V => E ∪ V) ↑(D \ E).powerset := by
      intro V1 hV1 V2 hV2 heq
      have d1 : Disjoint E V1 := Finset.disjoint_of_subset_right
        (Finset.mem_powerset.mp (Finset.mem_coe.mp hV1)) Finset.disjoint_sdiff
      have d2 : Disjoint E V2 := Finset.disjoint_of_subset_right
        (Finset.mem_powerset.mp (Finset.mem_coe.mp hV2)) Finset.disjoint_sdiff
      rw [← Finset.union_sdiff_cancel_left d1, ← Finset.union_sdiff_cancel_left d2]
      exact congrArg (fun S => S \ E) heq
    have key : ∀ V ∈ (D \ E).powerset,
        (-1 : R) ^ (D \ (E ∪ V)).card = (-1) ^ (D \ E).card * (-1) ^ V.card := by
      intro V hV
      rw [Finset.mem_powerset] at hV
      have h1 : D \ (E ∪ V) = (D \ E) \ V := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
        tauto
      have h2 : ((D \ E) \ V).card + V.card = (D \ E).card := Finset.card_sdiff_add_card_eq_card hV
      have hsq : ((-1 : R) ^ V.card) * (-1) ^ V.card = 1 := by
        rw [← mul_pow]
        simp
      rw [h1, ← h2, pow_add, mul_assoc, hsq, mul_one]
    rw [hsum, Finset.Icc_eq_image_powerset hED, Finset.sum_image hinj, Finset.sum_congr rfl key,
      ← Finset.mul_sum]
    by_cases hA : D \ E = ∅
    · have hDE : E = D := Finset.Subset.antisymm hED (Finset.sdiff_eq_empty_iff_subset.mp hA)
      rw [hA, if_pos hDE]
      simp
    · have hne : (D \ E).Nonempty := Finset.nonempty_iff_ne_empty.mpr hA
      have hz : ∑ V ∈ (D \ E).powerset, (-1 : R) ^ V.card = 0 := by
        have := congrArg (Int.cast : ℤ → R) (Finset.sum_powerset_neg_one_pow_card_of_nonempty hne)
        push_cast at this
        exact this
      have hED' : E ≠ D := fun h => hA (by subst h; simp)
      rw [hz, mul_zero, if_neg hED']
  · rw [if_neg (fun h => hED (by subst h; exact Finset.Subset.refl _))]
    exact Finset.sum_eq_zero (fun T hT => if_neg (fun h => hED (h.trans (Finset.mem_powerset.mp hT))))

/-! ### The main identity -/

theorem main_proof (n N : ℕ) (D : Finset ℕ) (hD : D ⊆ Finset.Ioo 0 n) :
    ribbon n N D = ∑ T ∈ D.powerset, (-1) ^ (D \ T).card * hProd n N T := by
  have h1 : ∀ T ∈ D.powerset, (-1 : MvPolynomial (Fin N) ℤ) ^ (D \ T).card * hProd n N T =
      ∑ w : Fin n → Fin N,
        (if des w ⊆ T then (-1 : MvPolynomial (Fin N) ℤ) ^ (D \ T).card else 0) *
          ∏ i, X (w i) := by
    intro T hT
    rw [← wsum_eq N T n ((Finset.mem_powerset.mp hT).trans hD), wsum, Finset.sum_filter,
      Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases h : des w ⊆ T
    · rw [if_pos ((desIn_iff w T).mpr h), if_pos h]
    · rw [if_neg (fun h' => h ((desIn_iff w T).mp h')), if_neg h, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  unfold ribbon
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  rw [← Finset.sum_mul, incl_excl (des w) D]
  by_cases h : IsRibbonFilling n N D w
  · rw [if_pos h, if_pos ((ribbon_iff hD w).mp h), one_mul]
  · rw [if_neg h, if_neg (fun h' => h ((ribbon_iff hD w).mpr h')), zero_mul]

end OMA.P_mo_221966

theorem OMA.solution : type_of% @OMA.S_mo_221966.main := by
  intro n N D hD
  exact OMA.P_mo_221966.main_proof n N D hD
-- Filed after statement merge (2026-12-04).
