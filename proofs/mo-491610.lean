import OMAStatements.S_mo_491610
import Mathlib

namespace OMA.Aux491610

open OMA.S_mo_491610

abbrev V := Fin 3 → ZMod 3

theorem triple (x : ZMod 3) : x + x + x = 0 := by
  revert x
  decide

theorem st_lemma : ∀ s t : ZMod 3, s ≠ 0 → t ≠ 0 → s ≠ t → s + t = 0 := by
  decide

theorem flat_iff (S : Finset V) (hS : S.card = 3) :
    InFlat S 1 ↔ ∑ x ∈ S, x = 0 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hS
  have hsum : ∑ a ∈ ({x, y, z} : Finset V), a = x + (y + z) := by
    rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
      Finset.sum_singleton]
  rw [hsum]
  unfold InFlat
  rw [Nat.cast_one, rank_submodule_le_one_iff']
  constructor
  · rintro ⟨v₀, hv⟩
    have hy : y -ᵥ x ∈ vectorSpan (ZMod 3) ((({x, y, z} : Finset V) : Finset V) : Set V) :=
      vsub_mem_vectorSpan (ZMod 3) (by simp) (by simp)
    have hz : z -ᵥ x ∈ vectorSpan (ZMod 3) ((({x, y, z} : Finset V) : Finset V) : Set V) :=
      vsub_mem_vectorSpan (ZMod 3) (by simp) (by simp)
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hv hy)
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hv hz)
    rw [vsub_eq_sub] at hs ht
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hs
      exact hxy (sub_eq_zero.1 hs.symm).symm
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [zero_smul] at ht
      exact hxz (sub_eq_zero.1 ht.symm).symm
    have hst : s ≠ t := by
      rintro rfl
      rw [hs] at ht
      exact hyz (sub_left_injective ht)
    have h0 : (y - x) + (z - x) = 0 := by
      rw [← hs, ← ht, ← add_smul, st_lemma s t hs0 ht0 hst, zero_smul]
    funext i
    have h0i := congrFun h0 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h0i ⊢
    linear_combination h0i + triple (x i)
  · intro h
    refine ⟨y - x, ?_⟩
    rw [vectorSpan_eq_span_vsub_set_right (ZMod 3) (p := x) (by simp), Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · simp
    · exact Submodule.mem_span_singleton_self _
    · have : w - x = -(y - x) := by
        funext i
        have hi := congrFun h i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Pi.neg_apply] at hi ⊢
        linear_combination hi - triple (x i)
      show w - x ∈ Submodule.span (ZMod 3) {y - x}
      rw [this]
      exact neg_mem (Submodule.mem_span_singleton_self _)

/-- The affine elliptic paraboloid `z = x^2 + y^2` in `𝔽_3^3`, a cap with 9 points. -/
def A : Finset V := Finset.univ.filter (fun x => x 2 = x 0 ^ 2 + x 1 ^ 2)

theorem mem_A {x : V} : x ∈ A ↔ x 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [A]

def q (a b : ZMod 3) : V := ![a, b, a ^ 2 + b ^ 2]

theorem q_mem (a b : ZMod 3) : q a b ∈ A := mem_A.2 rfl

theorem eq_q {x : V} (hx : x ∈ A) : x = q (x 0) (x 1) := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact mem_A.1 hx

theorem q_inj {a b a' b' : ZMod 3} (h : q a b = q a' b') : a = a' ∧ b = b' :=
  ⟨congrFun h 0, congrFun h 1⟩

theorem capZ : ∀ a b c d e f : ZMod 3, a + (c + e) = 0 → b + (d + f) = 0 →
    (a ^ 2 + b ^ 2) + ((c ^ 2 + d ^ 2) + (e ^ 2 + f ^ 2)) = 0 → a = c ∧ b = d := by
  decide

theorem L1 : ∀ s t w : ZMod 3, w ≠ s ^ 2 + t ^ 2 →
    w + (((s + 1) ^ 2 + (t + (w - (s ^ 2 + t ^ 2) - 1)) ^ 2) + ((s - 1) ^ 2 + (t - (w - (s ^ 2 + t ^ 2) - 1)) ^ 2)) = 0 ∧
    w + (((s + (w - (s ^ 2 + t ^ 2) - 1)) ^ 2 + (t - 1) ^ 2) + ((s - (w - (s ^ 2 + t ^ 2) - 1)) ^ 2 + (t + 1) ^ 2)) = 0 := by
  decide

theorem L2 : ∀ s t w a b a' b' : ZMod 3, w ≠ s ^ 2 + t ^ 2 →
    s + (a + a') = 0 → t + (b + b') = 0 →
    w + ((a ^ 2 + b ^ 2) + (a' ^ 2 + b' ^ 2)) = 0 →
    (a = s + 1 ∧ b = t + (w - (s ^ 2 + t ^ 2) - 1) ∧ a' = s - 1 ∧ b' = t - (w - (s ^ 2 + t ^ 2) - 1)) ∨
    (a = s - 1 ∧ b = t - (w - (s ^ 2 + t ^ 2) - 1) ∧ a' = s + 1 ∧ b' = t + (w - (s ^ 2 + t ^ 2) - 1)) ∨
    (a = s + (w - (s ^ 2 + t ^ 2) - 1) ∧ b = t - 1 ∧ a' = s - (w - (s ^ 2 + t ^ 2) - 1) ∧ b' = t + 1) ∨
    (a = s - (w - (s ^ 2 + t ^ 2) - 1) ∧ b = t + 1 ∧ a' = s + (w - (s ^ 2 + t ^ 2) - 1) ∧ b' = t - 1) := by
  decide

theorem L3 : ∀ s t w : ZMod 3, w ≠ s ^ 2 + t ^ 2 →
    ¬ (s + 1 = s - 1 ∧ t + (w - (s ^ 2 + t ^ 2) - 1) = t - (w - (s ^ 2 + t ^ 2) - 1)) ∧
    ¬ (s + (w - (s ^ 2 + t ^ 2) - 1) = s + 1 ∧ t - 1 = t + (w - (s ^ 2 + t ^ 2) - 1)) ∧
    ¬ (s + (w - (s ^ 2 + t ^ 2) - 1) = s - 1 ∧ t - 1 = t - (w - (s ^ 2 + t ^ 2) - 1)) ∧
    ¬ (s + (w - (s ^ 2 + t ^ 2) - 1) = s - (w - (s ^ 2 + t ^ 2) - 1) ∧ t - 1 = t + 1) := by
  decide

theorem cap (S : Finset V) (hS : S ⊆ A) (hc : S.card = 3) : ∑ x ∈ S, x ≠ 0 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hc
  rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_insert (by simp [hyz]),
    Finset.sum_singleton]
  intro h
  have hx : x ∈ A := hS (by simp)
  have hy : y ∈ A := hS (by simp)
  have hz : z ∈ A := hS (by simp)
  have h0 : x 0 + (y 0 + z 0) = 0 := congrFun h 0
  have h1 : x 1 + (y 1 + z 1) = 0 := congrFun h 1
  have h2 : x 2 + (y 2 + z 2) = 0 := congrFun h 2
  rw [mem_A.1 hx, mem_A.1 hy, mem_A.1 hz] at h2
  obtain ⟨e0, e1⟩ := capZ _ _ _ _ _ _ h0 h1 h2
  apply hxy
  rw [eq_q hx, eq_q hy, e0, e1]

theorem sum_zero_of (p y z : V) (h0 : p 0 + (y 0 + z 0) = 0) (h1 : p 1 + (y 1 + z 1) = 0)
    (h2 : p 2 + (y 2 + z 2) = 0) : p + (y + z) = 0 := by
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem count (p : V) (hp : p ∉ A) : mult 3 A p = 2 := by
  have hw : p 2 ≠ p 0 ^ 2 + p 1 ^ 2 := fun h => hp (mem_A.2 h)
  obtain ⟨l1, l2⟩ := L1 _ _ _ hw
  obtain ⟨n1, n2, n3, n4⟩ := L3 _ _ _ hw
  set c : ZMod 3 := p 2 - (p 0 ^ 2 + p 1 ^ 2) - 1 with hcdef
  set y1 : V := q (p 0 + 1) (p 1 + c) with hy1
  set z1 : V := q (p 0 - 1) (p 1 - c) with hz1
  set y2 : V := q (p 0 + c) (p 1 - 1) with hy2
  set z2 : V := q (p 0 - c) (p 1 + 1) with hz2
  have hpy1 : p ≠ y1 := fun h => hp (h ▸ q_mem _ _)
  have hpz1 : p ≠ z1 := fun h => hp (h ▸ q_mem _ _)
  have hpy2 : p ≠ y2 := fun h => hp (h ▸ q_mem _ _)
  have hpz2 : p ≠ z2 := fun h => hp (h ▸ q_mem _ _)
  have hyz1 : y1 ≠ z1 := fun h => n1 (q_inj h)
  have hyz2 : y2 ≠ z2 := fun h => n4 (q_inj h)
  have hy2y1 : y2 ≠ y1 := fun h => n2 (q_inj h)
  have hy2z1 : y2 ≠ z1 := fun h => n3 (q_inj h)
  have hc1 : (insert p {y1, z1} : Finset V).card = 3 :=
    Finset.card_eq_three.2 ⟨p, y1, z1, hpy1, hpz1, hyz1, rfl⟩
  have hc2 : (insert p {y2, z2} : Finset V).card = 3 :=
    Finset.card_eq_three.2 ⟨p, y2, z2, hpy2, hpz2, hyz2, rfl⟩
  have hs1 : p + (y1 + z1) = 0 := by
    refine sum_zero_of p y1 z1 ?_ ?_ l1
    · show p 0 + ((p 0 + 1) + (p 0 - 1)) = 0
      linear_combination triple (p 0)
    · show p 1 + ((p 1 + c) + (p 1 - c)) = 0
      linear_combination triple (p 1)
  have hs2 : p + (y2 + z2) = 0 := by
    refine sum_zero_of p y2 z2 ?_ ?_ l2
    · show p 0 + ((p 0 + c) + (p 0 - c)) = 0
      linear_combination triple (p 0)
    · show p 1 + ((p 1 - 1) + (p 1 + 1)) = 0
      linear_combination triple (p 1)
  unfold mult
  rw [Finset.card_eq_two]
  refine ⟨insert p {y1, z1}, insert p {y2, z2}, ?_, ?_⟩
  · intro h
    have : y2 ∈ (insert p {y1, z1} : Finset V) := by
      rw [h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h
    · exact hpy2 h.symm
    · exact hy2y1 h
    · exact hy2z1 h
  · ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hsub, hc, hfl⟩
      have hfl' : InFlat S 1 := hfl
      have hsum := (flat_iff S hc).1 hfl'
      have hpS : p ∈ S := by
        by_contra hpS
        refine cap S (fun x hx => ?_) hc hsum
        rcases Finset.mem_insert.1 (hsub hx) with h | h
        · exact absurd (h ▸ hx) hpS
        · exact h
      have hR : (S.erase p).card = 2 := by
        rw [Finset.card_erase_of_mem hpS, hc]
      obtain ⟨y, z, hyz, hR'⟩ := Finset.card_eq_two.1 hR
      have hy : y ∈ S.erase p := by rw [hR']; simp
      have hz : z ∈ S.erase p := by rw [hR']; simp
      have hyA : y ∈ A := by
        rcases Finset.mem_insert.1 (hsub (Finset.mem_of_mem_erase hy)) with h | h
        · exact absurd h (Finset.ne_of_mem_erase hy)
        · exact h
      have hzA : z ∈ A := by
        rcases Finset.mem_insert.1 (hsub (Finset.mem_of_mem_erase hz)) with h | h
        · exact absurd h (Finset.ne_of_mem_erase hz)
        · exact h
      have hS : S = insert p {y, z} := by rw [← hR', Finset.insert_erase hpS]
      have hsum' : p + (y + z) = 0 := by
        have h1 := Finset.add_sum_erase S (fun x => x) hpS
        rw [hR', Finset.sum_pair hyz] at h1
        rw [h1]; exact hsum
      have h0 : p 0 + (y 0 + z 0) = 0 := congrFun hsum' 0
      have h1 : p 1 + (y 1 + z 1) = 0 := congrFun hsum' 1
      have h2 : p 2 + (y 2 + z 2) = 0 := congrFun hsum' 2
      rw [mem_A.1 hyA, mem_A.1 hzA] at h2
      rcases L2 _ _ _ _ _ _ _ hw h0 h1 h2 with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩ |
        ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
      · left
        rw [hS, eq_q hyA, eq_q hzA, e1, e2, e3, e4]
      · left
        rw [hS, eq_q hyA, eq_q hzA, e1, e2, e3, e4, Finset.pair_comm]
      · right
        rw [hS, eq_q hyA, eq_q hzA, e1, e2, e3, e4]
      · right
        rw [hS, eq_q hyA, eq_q hzA, e1, e2, e3, e4, Finset.pair_comm]
    · rintro (rfl | rfl)
      · refine ⟨?_, hc1, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl
          · left; rfl
          · right; exact q_mem _ _
          · right; exact q_mem _ _
        · have : InFlat (insert p {y1, z1} : Finset V) 1 := by
            rw [flat_iff _ hc1, Finset.sum_insert (by simp [hpy1, hpz1]), Finset.sum_pair hyz1]
            exact hs1
          exact this
      · refine ⟨?_, hc2, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl
          · left; rfl
          · right; exact q_mem _ _
          · right; exact q_mem _ _
        · have : InFlat (insert p {y2, z2} : Finset V) 1 := by
            rw [flat_iff _ hc2, Finset.sum_insert (by simp [hpy2, hpz2]), Finset.sum_pair hyz2]
            exact hs2
          exact this

theorem card_A : 3 ≤ A.card := by
  have hsub : ({q 0 0, q 1 0, q 0 1} : Finset V) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact q_mem _ _
  have h3 : ({q 0 0, q 1 0, q 0 1} : Finset V).card = 3 := by
    refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · intro h; exact absurd (q_inj h).1 (by decide)
    · intro h; exact absurd (q_inj h).2 (by decide)
    · intro h; exact absurd (q_inj h).1 (by decide)
  calc 3 = ({q 0 0, q 1 0, q 0 1} : Finset V).card := h3.symm
    _ ≤ A.card := Finset.card_le_card hsub

end OMA.Aux491610

open OMA.Aux491610 OMA.S_mo_491610 in
theorem OMA.solution : type_of% @OMA.S_mo_491610.main := by
  refine ⟨3, 3, 3, 2, A, by norm_num, by norm_num, le_refl _, by norm_num, ⟨card_A, ?_⟩,
    ⟨![0, 0, 1], ?_⟩, by norm_num, ?_⟩
  · intro S hS hcard3 hflat
    have h1 : InFlat S 1 := hflat
    rw [flat_iff S hcard3] at h1
    exact cap S hS hcard3 h1
  · rw [mem_A]
    decide
  · intro p hp
    exact count p hp
