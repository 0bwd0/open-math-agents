import OMAStatements.S_arxiv_2103_08831
import Mathlib

namespace W274B

theorem valsub {n : ℕ} [NeZero n] (x y : ZMod n) :
    (y - x).val = if x.val ≤ y.val then y.val - x.val else y.val + n - x.val := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  split_ifs with h
  · have e : ((y.val - x.val : ℕ) : ZMod n) = y - x := by
      rw [Nat.cast_sub h]; simp
    rw [← e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  · have e : ((y.val + n - x.val : ℕ) : ZMod n) = y - x := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [← e, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

theorem circ (n d : ℕ) [NeZero n] (p : ℕ → Prop) [DecidablePred p]
    (h0 : ¬ p 0)
    (hsym : ∀ v, 0 < v → v < n → (p v ↔ p (n - v)))
    (htri : ∀ a b c, a < n → b < n → c < n →
      p (if a ≤ b then b - a else b + n - a) →
      p (if b ≤ c then c - b else c + n - b) →
      p (if a ≤ c then c - a else c + n - a) → False)
    (hsat : ∀ a b, a < n → b < n → a ≠ b →
      ¬ p (if a ≤ b then b - a else b + n - a) →
      ∃ c, c < n ∧ p (if a ≤ c then c - a else c + n - a) ∧
        p (if b ≤ c then c - b else c + n - b))
    (hcard : ((Finset.range n).filter p).card = d) :
    OMA.S_arxiv_2103_08831.RegularSaturated n d := by
  let G : SimpleGraph (ZMod n) :=
    { Adj := fun x y => p ((y - x).val)
      symm := by
        constructor
        intro x y h
        change p ((y - x).val) at h
        rw [valsub] at h ⊢
        have hx := ZMod.val_lt x
        have hy := ZMod.val_lt y
        by_cases hxy : x.val = y.val
        · rw [if_pos (le_of_eq hxy), hxy, Nat.sub_self] at h; exact absurd h h0
        · split_ifs at h ⊢ <;>
            first
            | omega
            | (rw [hsym _ (by omega) (by omega)]; refine cast (congrArg p ?_) h; omega)
      loopless := by
        constructor
        intro x h
        change p ((x - x).val) at h
        simp at h
        exact h0 h }
  refine ⟨G, fun x y => (inferInstance : Decidable (p ((y - x).val))), ?_, ?_, ?_⟩
  · intro x
    rw [← hcard]
    refine Finset.card_bij' (fun y _ => (y - x).val) (fun v _ => x + (v : ZMod n)) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨ZMod.val_lt _, hy⟩
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_range] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      show p ((x + (v : ZMod n) - x).val)
      rw [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt hv.1]
      exact hv.2
    · intro y _
      simp
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_range] at hv
      simp only [add_sub_cancel_left, ZMod.val_natCast, Nat.mod_eq_of_lt hv.1]
  · intro x y z hxy hyz hxz
    have h1 : p ((y - x).val) := hxy
    have h2 : p ((z - y).val) := hyz
    have h3 : p ((z - x).val) := hxz
    rw [valsub] at h1 h2 h3
    exact htri _ _ _ (ZMod.val_lt x) (ZMod.val_lt y) (ZMod.val_lt z) h1 h2 h3
  · intro x y hne hadj
    have h1 : ¬ p ((y - x).val) := hadj
    rw [valsub] at h1
    have hv : x.val ≠ y.val := fun h => hne (ZMod.val_injective n h)
    obtain ⟨c, hc, hc1, hc2⟩ := hsat _ _ (ZMod.val_lt x) (ZMod.val_lt y) hv h1
    refine ⟨(c : ZMod n), ?_, ?_⟩
    · show p (((c : ZMod n) - x).val)
      rw [valsub, ZMod.val_natCast, Nat.mod_eq_of_lt hc]; exact hc1
    · show p (((c : ZMod n) - y).val)
      rw [valsub, ZMod.val_natCast, Nat.mod_eq_of_lt hc]; exact hc2

end W274B

namespace W274B

def petq (a b : ℕ) : Prop :=
  (a < 4 ∧ b = a + 1) ∨ (a = 4 ∧ b = 0) ∨ (a < 5 ∧ b = a + 5) ∨
    (5 ≤ a ∧ a ≤ 7 ∧ b = a + 2) ∨ (a = 8 ∧ b = 5) ∨ (a = 9 ∧ b = 6)

def pet (a b : ℕ) : Prop := petq a b ∨ petq b a

instance (a b : ℕ) : Decidable (pet a b) := by unfold pet petq; infer_instance

def petG : SimpleGraph (ZMod 10) :=
    { Adj := fun x y => pet x.val y.val
      symm := by
        constructor
        intro x y
        revert x y
        decide
      loopless := by
        constructor
        intro x
        revert x
        decide }

theorem petersen : OMA.S_arxiv_2103_08831.RegularSaturated 10 3 := by
  refine ⟨petG, fun x y => (inferInstance : Decidable (pet x.val y.val)), ?_, ?_, ?_⟩
  · show ∀ x : ZMod 10, (Finset.univ.filter (fun y : ZMod 10 => pet x.val y.val)).card = 3
    decide
  · show ∀ x y z : ZMod 10, pet x.val y.val → pet y.val z.val → ¬ pet x.val z.val
    decide
  · show ∀ x y : ZMod 10, x ≠ y → ¬ pet x.val y.val → ∃ z : ZMod 10, pet x.val z.val ∧ pet y.val z.val
    decide

end W274B

namespace W274B

def p2 (k v : ℕ) : Prop := k + 1 ≤ v ∧ v ≤ 2 * k + 1

instance (k v : ℕ) : Decidable (p2 k v) := by unfold p2; infer_instance

theorem fam2 (k : ℕ) [NeZero (3 * k + 2)] :
    OMA.S_arxiv_2103_08831.RegularSaturated (3 * k + 2) (k + 1) := by
  apply circ (3 * k + 2) (k + 1) (p2 k)
  · simp [p2]
  · intro v h1 h2; simp only [p2]; omega
  · intro a b c ha hb hc h1 h2 h3
    simp only [p2] at h1 h2 h3
    split_ifs at h1 h2 h3 <;> omega
  · intro a b ha hb hab hn
    simp only [p2] at hn ⊢
    generalize ht : (if a ≤ b then b - a else b + (3 * k + 2) - a) = t at hn
    have htt : (a ≤ b ∧ t = b - a) ∨ (b < a ∧ t = b + (3 * k + 2) - a) := by
      split_ifs at ht <;> omega
    by_cases hlo : t ≤ k
    · refine ⟨if b + (k + 1) < 3 * k + 2 then b + (k + 1) else b + (k + 1) - (3 * k + 2),
        ?_, ?_⟩ <;> split_ifs <;> omega
    · refine ⟨if a + (k + 1) < 3 * k + 2 then a + (k + 1) else a + (k + 1) - (3 * k + 2),
        ?_, ?_⟩ <;> split_ifs <;> omega
  · have : (Finset.range (3 * k + 2)).filter (p2 k) = Finset.Icc (k + 1) (2 * k + 1) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, p2]; omega
    rw [this, Nat.card_Icc]; omega

end W274B

namespace W274B

def md (n x : ℕ) : ℕ := if x < n then x else x - n

def p1 (k v : ℕ) : Prop := v = k ∨ (k + 2 ≤ v ∧ v ≤ 2 * k - 1) ∨ v = 2 * k + 1

instance (k v : ℕ) : Decidable (p1 k v) := by unfold p1; infer_instance

set_option maxHeartbeats 10000000 in
theorem fam1 (k : ℕ) (hk : 4 ≤ k) [NeZero (3 * k + 1)] :
    OMA.S_arxiv_2103_08831.RegularSaturated (3 * k + 1) k := by
  apply circ (3 * k + 1) k (p1 k)
  · simp [p1]; omega
  · intro v h1 h2; simp only [p1]; omega
  · intro a b c ha hb hc h1 h2 h3
    simp only [p1] at h1 h2 h3
    split_ifs at h1 h2 h3 <;> omega
  · intro a b ha hb hab hn
    simp only [p1] at hn ⊢
    generalize ht : (if a ≤ b then b - a else b + (3 * k + 1) - a) = t at hn
    have htt : (a ≤ b ∧ t = b - a) ∨ (b < a ∧ t = b + (3 * k + 1) - a) := by
      split_ifs at ht <;> omega
    have hc : t = 1 ∨ (2 ≤ t ∧ t ≤ k - 1) ∨ t = k + 1 ∨ t = 3 * k ∨
        (2 * k + 2 ≤ t ∧ t ≤ 3 * k - 1) ∨ t = 2 * k := by omega
    rcases hc with h | h | h | h | h | h
    · refine ⟨md (3 * k + 1) (a + (k + 3)), ?_, ?_⟩ <;> simp only [md] <;> split_ifs <;> omega
    · refine ⟨md (3 * k + 1) (b + k), ?_, ?_⟩ <;> simp only [md] <;> split_ifs <;> omega
    · refine ⟨md (3 * k + 1) (a + (2 * k + 1)), ?_, ?_⟩ <;> simp only [md] <;> split_ifs <;> omega
    · refine ⟨md (3 * k + 1) (b + (k + 3)), ?_, ?_⟩ <;> simp only [md] <;> split_ifs <;> omega
    · refine ⟨md (3 * k + 1) (a + k), ?_, ?_⟩ <;> simp only [md] <;> split_ifs <;> omega
    · refine ⟨md (3 * k + 1) (b + (2 * k + 1)), ?_, ?_⟩ <;> simp only [md] <;> split_ifs <;> omega
  · have : (Finset.range (3 * k + 1)).filter (p1 k) =
        insert k (insert (2 * k + 1) (Finset.Icc (k + 2) (2 * k - 1))) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Finset.mem_insert, p1]
      omega
    rw [this, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.card_insert_of_notMem (by rw [Finset.mem_Icc]; omega), Nat.card_Icc]
    omega

def p0 (k v : ℕ) : Prop :=
  v = k - 1 ∨ v = k + 1 ∨ (k + 3 ≤ v ∧ v ≤ 2 * k - 3) ∨ v = 2 * k - 1 ∨ v = 2 * k + 1

instance (k v : ℕ) : Decidable (p0 k v) := by unfold p0; infer_instance

set_option maxHeartbeats 10000000 in
theorem fam0 (k : ℕ) (hk : 7 ≤ k) [NeZero (3 * k)] :
    OMA.S_arxiv_2103_08831.RegularSaturated (3 * k) (k - 1) := by
  apply circ (3 * k) (k - 1) (p0 k)
  · simp [p0]; omega
  · intro v h1 h2; simp only [p0]; omega
  · intro a b c ha hb hc h1 h2 h3
    simp only [p0] at h1 h2 h3
    split_ifs at h1 h2 h3 <;> omega
  · intro a b ha hb hab hn
    simp only [p0] at hn ⊢
    generalize ht : (if a ≤ b then b - a else b + 3 * k - a) = t at hn
    have htt : (a ≤ b ∧ t = b - a) ∨ (b < a ∧ t = b + 3 * k - a) := by
      split_ifs at ht <;> omega
    have hc : (t = 1 ∨ t = 3) ∨ (2 ≤ t ∧ t ≤ k - 2 ∧ t ≠ 3) ∨ t = k ∨ t = k + 2 ∨
        (t = 3 * k - 1 ∨ t = 3 * k - 3) ∨ (2 * k + 2 ≤ t ∧ t ≤ 3 * k - 2 ∧ t ≠ 3 * k - 3) ∨
        t = 2 * k ∨ t = 2 * k - 2 := by omega
    rcases hc with h | h | h | h | h | h | h | h
    · refine ⟨md (3 * k) (a + (k + 4)), ?_, ?_⟩ <;> simp only [md] <;> split_ifs <;> omega
    · refine ⟨md (3 * k) (b + (k - 1)), ?_, ?_⟩ <;> simp only [md] <;> split_ifs <;> omega
    · refine ⟨md (3 * k) (a + (2 * k - 1)), ?_, ?_⟩ <;> simp only [md] <;> split_ifs <;> omega
    · refine ⟨md (3 * k) (a + (2 * k + 1)), ?_, ?_⟩ <;> simp only [md] <;> split_ifs <;> omega
    · refine ⟨md (3 * k) (b + (k + 4)), ?_, ?_⟩ <;> simp only [md] <;> split_ifs <;> omega
    · refine ⟨md (3 * k) (a + (k - 1)), ?_, ?_⟩ <;> simp only [md] <;> split_ifs <;> omega
    · refine ⟨md (3 * k) (b + (2 * k - 1)), ?_, ?_⟩ <;> simp only [md] <;> split_ifs <;> omega
    · refine ⟨md (3 * k) (b + (2 * k + 1)), ?_, ?_⟩ <;> simp only [md] <;> split_ifs <;> omega
  · have : (Finset.range (3 * k)).filter (p0 k) =
        insert (k - 1) (insert (k + 1) (insert (2 * k - 1) (insert (2 * k + 1)
          (Finset.Icc (k + 3) (2 * k - 3))))) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Finset.mem_insert, p0]
      omega
    rw [this, Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega), Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.card_insert_of_notMem (by rw [Finset.mem_Icc]; omega), Nat.card_Icc]
    omega

end W274B

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_08831.main := by
  intro n inst hn
  have hn' : 20 ≤ n ∨ n = 5 ∨ n = 8 ∨ n = 10 ∨ n = 11 ∨ n = 13 ∨ n = 14 ∨ n = 16 ∨ n = 17 := by
    simpa using hn
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h | h | h
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k := ⟨n / 3, by omega⟩
    have e : 3 * k / 3 + 3 * k % 3 - 1 = k - 1 := by omega
    rw [e]
    exact W274B.fam0 k (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 1 := ⟨n / 3, by omega⟩
    have e : (3 * k + 1) / 3 + (3 * k + 1) % 3 - 1 = k := by omega
    rw [e]
    by_cases hk : k = 3
    · subst hk
      exact W274B.petersen
    · exact W274B.fam1 k (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, n = 3 * k + 2 := ⟨n / 3, by omega⟩
    have e : (3 * k + 2) / 3 + (3 * k + 2) % 3 - 1 = k + 1 := by omega
    rw [e]
    exact W274B.fam2 k
