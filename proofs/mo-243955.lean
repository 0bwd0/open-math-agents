import OMAStatements.S_mo_243955

open OMA.S_mo_243955

namespace OMA.P_mo_243955

lemma key (n k m : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) (E : Fin n → Fin n → Prop)
    (a b : Fin m → Fin k ↪ Fin n)
    (hinj : Function.Injective (fun p : Fin m × Fin k => (a p.1 p.2, b p.1 p.2)))
    (hE : ∀ x y, E x y ↔ ∃ i j, (a i j, b i j) = (x, y))
    (hind : ∀ i j l, E (a i j) (b i l) ↔ j = l)
    (hle : n * (n + 1 - k) ≤ m * k) :
    ∀ i j y, ¬ E (a i j) y → ∃ l, b i l = y := by
  classical
  have hAT : ∀ i j, ((Finset.univ.filter (fun y => E (a i j) y)) ∪
      (Finset.univ.erase j).image (b i)).card
      = (Finset.univ.filter (fun y => E (a i j) y)).card + (k - 1) := by
    intro i j
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (b i).injective,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    rw [Finset.disjoint_left]
    intro y hy hy'
    rw [Finset.mem_filter] at hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy'
    exact Finset.ne_of_mem_erase hl ((hind i j l).mp hy.2).symm
  have hd : ∀ x, (Finset.univ.filter (fun y => E x y)).card ≤ n + 1 - k := by
    intro x
    by_cases h : ∃ y, E x y
    · obtain ⟨y, hy⟩ := h
      obtain ⟨i, j, hij⟩ := (hE x y).mp hy
      have hx : a i j = x := (Prod.mk.inj hij).1
      subst hx
      have h1 := hAT i j
      have h2 := Finset.card_le_univ ((Finset.univ.filter (fun y => E (a i j) y)) ∪
        (Finset.univ.erase j).image (b i))
      rw [Fintype.card_fin] at h2
      omega
    · have h0 : (Finset.univ.filter (fun y => E x y)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro y _ hy
        exact h ⟨y, hy⟩
      rw [h0]
      simp
  have hcard : (Finset.univ.filter (fun p : Fin n × Fin n => E p.1 p.2)).card = m * k := by
    have h0 : Finset.univ.filter (fun p : Fin n × Fin n => E p.1 p.2)
        = Finset.univ.image (fun p : Fin m × Fin k => (a p.1 p.2, b p.1 p.2)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists]
      exact hE x y
    rw [h0, Finset.card_image_of_injective _ hinj]
    simp
  have hsum : (Finset.univ.filter (fun p : Fin n × Fin n => E p.1 p.2)).card
      = ∑ x : Fin n, (Finset.univ.filter (fun y => E x y)).card := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  have heq : ∑ x : Fin n, (Finset.univ.filter (fun y => E x y)).card
      = ∑ _x : Fin n, (n + 1 - k) := by
    refine le_antisymm (Finset.sum_le_sum (fun x _ => hd x)) ?_
    rw [← hsum, hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact hle
  have hdeg : ∀ x ∈ (Finset.univ : Finset (Fin n)),
      (Finset.univ.filter (fun y => E x y)).card = n + 1 - k :=
    (Finset.sum_eq_sum_iff_of_le (fun x _ => hd x)).mp heq
  intro i j y hy
  have h1 := hAT i j
  rw [hdeg (a i j) (Finset.mem_univ _)] at h1
  have h2 : (Finset.univ.filter (fun y => E (a i j) y)) ∪
      (Finset.univ.erase j).image (b i) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [h1, Fintype.card_fin]
    omega
  have hy' : y ∈ (Finset.univ.filter (fun y => E (a i j) y)) ∪
      (Finset.univ.erase j).image (b i) := by
    rw [h2]
    exact Finset.mem_univ y
  rcases Finset.mem_union.mp hy' with h | h
  · exact absurd (Finset.mem_filter.mp h).2 hy
  · obtain ⟨l, _, hl⟩ := Finset.mem_image.mp h
    exact ⟨l, hl⟩

end OMA.P_mo_243955

theorem OMA.solution : type_of% @OMA.S_mo_243955.main := by
  intro n k m hk3 hkn _ E a b hinj hE hind
  by_contra hcon
  have hle : n * (n + 1 - k) ≤ m * k := Nat.le_of_not_lt hcon
  have L : ∀ i j y, ¬ E (a i j) y → ∃ l, b i l = y :=
    OMA.P_mo_243955.key n k m (by omega) (by omega) E a b hinj hE hind hle
  have hinj' : Function.Injective (fun p : Fin m × Fin k => (b p.1 p.2, a p.1 p.2)) := by
    intro p q h
    apply hinj
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h.2, h.1⟩
  have hE' : ∀ x y, E y x ↔ ∃ i j, (b i j, a i j) = (x, y) := by
    intro x y
    rw [hE]
    constructor
    · rintro ⟨i, j, h⟩
      refine ⟨i, j, ?_⟩
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
    · rintro ⟨i, j, h⟩
      refine ⟨i, j, ?_⟩
      simp only [Prod.mk.injEq] at h ⊢
      exact ⟨h.2, h.1⟩
  have hind' : ∀ i j l, E (a i l) (b i j) ↔ j = l := by
    intro i j l
    rw [hind]
    exact eq_comm
  have R : ∀ i j x, ¬ E x (b i j) → ∃ l, a i l = x :=
    OMA.P_mo_243955.key n k m (by omega) (by omega) (fun x y => E y x) b a hinj' hE' hind' hle
  have hpos : 0 < n * (n + 1 - k) := Nat.mul_pos (by omega) (by omega)
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, Nat.zero_mul] at hle
      omega
    · exact h
  have hk0 : 0 < k := by omega
  obtain ⟨y, hy⟩ : ∃ y, ∀ l, b ⟨0, hm⟩ l ≠ y := by
    by_contra hcon2
    push_neg at hcon2
    have hs : Function.Surjective (b ⟨0, hm⟩) := hcon2
    have hc := Fintype.card_le_of_surjective _ hs
    simp only [Fintype.card_fin] at hc
    omega
  have hEy : E (a ⟨0, hm⟩ ⟨0, hk0⟩) y := by
    by_contra hne
    obtain ⟨l, hl⟩ := L ⟨0, hm⟩ ⟨0, hk0⟩ y hne
    exact hy l hl
  obtain ⟨i, j, hij⟩ := (hE _ _).mp hEy
  obtain ⟨hij1, hij2⟩ := Prod.mk.inj hij
  have hi : i ≠ ⟨0, hm⟩ := by
    intro h
    rw [h] at hij2
    exact hy j hij2
  have hc : 1 < (Finset.univ.erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨l1, h1, l2, h2, h12⟩ := Finset.one_lt_card.mp hc
  have h1j : l1 ≠ j := Finset.ne_of_mem_erase h1
  have h2j : l2 ≠ j := Finset.ne_of_mem_erase h2
  have n1 : ¬ E (a ⟨0, hm⟩ ⟨0, hk0⟩) (b i l1) := by
    rw [← hij1, hind]
    exact fun h => h1j h.symm
  have n2 : ¬ E (a ⟨0, hm⟩ ⟨0, hk0⟩) (b i l2) := by
    rw [← hij1, hind]
    exact fun h => h2j h.symm
  obtain ⟨p1, hp1⟩ := L ⟨0, hm⟩ ⟨0, hk0⟩ (b i l1) n1
  obtain ⟨p2, hp2⟩ := L ⟨0, hm⟩ ⟨0, hk0⟩ (b i l2) n2
  have n3 : ¬ E (a i l1) (b ⟨0, hm⟩ p2) := by
    rw [hp2, hind]
    exact h12
  obtain ⟨q, hq⟩ := R ⟨0, hm⟩ p2 (a i l1) n3
  have e1 : E (a ⟨0, hm⟩ q) (b ⟨0, hm⟩ p1) := by
    rw [hq, hp1, hind]
  have hqp : q = p1 := (hind _ _ _).mp e1
  rw [hqp] at hq
  have hfin := @hinj (⟨0, hm⟩, p1) (i, l1) (by
    show (a ⟨0, hm⟩ p1, b ⟨0, hm⟩ p1) = (a i l1, b i l1)
    rw [hq, hp1])
  exact hi (Prod.mk.inj hfin).1.symm
