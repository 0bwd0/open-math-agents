import OMAStatements.S_mo_156128
import Mathlib

namespace OMA.S_mo_156128.Sol

def go (n : ℕ) (N : ℤ) (phi : ℕ) : ℕ → ℕ × Bool
  | 0 => (0, true)
  | x + 1 =>
    let r := go n N phi x
    let c := r.1 + (if Nat.Coprime (x + 1) n then 1 else 0)
    (c, r.2 && decide ((n : ℤ) * (c : ℤ) - ((x + 1 : ℕ) : ℤ) * (phi : ℤ) ≤ N))

lemma cnt_zero (n : ℕ) : cnt n 0 = 0 := by simp [cnt]

lemma cnt_succ (n x : ℕ) :
    cnt n (x + 1) = cnt n x + (if Nat.Coprime (x + 1) n then 1 else 0) := by
  unfold cnt
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega : 1 ≤ x + 1), Finset.filter_insert]
  by_cases h : Nat.Coprime (x + 1) n
  · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
  · rw [if_neg h, if_neg h, add_zero]

lemma go_fst (n : ℕ) (N : ℤ) (phi : ℕ) (x : ℕ) : (go n N phi x).1 = cnt n x := by
  induction x with
  | zero => simp [go, cnt_zero]
  | succ x ih => simp only [go]; rw [ih, cnt_succ]

lemma go_snd (n : ℕ) (N : ℤ) (x : ℕ) (h : (go n N (Nat.totient n) x).2 = true) :
    ∀ y ∈ Finset.Icc 1 x, dev n y ≤ N := by
  induction x with
  | zero => intro y hy; simp at hy
  | succ x ih =>
    simp only [go, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [go_fst, ← cnt_succ] at h
    intro y hy
    rcases Finset.mem_Icc.mp hy with ⟨hy1, hy2⟩
    rcases Nat.lt_or_ge y (x + 1) with hlt | hge
    · exact ih h.1 y (Finset.mem_Icc.mpr ⟨hy1, by omega⟩)
    · have : y = x + 1 := by omega
      subst this
      exact h.2

lemma dev_eq (n : ℕ) (N : ℤ) (x : ℕ)
    (h : (n : ℤ) * ((go n N (Nat.totient n) x).1 : ℤ) - (x : ℤ) * (Nat.totient n : ℤ) = N) :
    dev n x = N := by
  rw [go_fst] at h; exact h

lemma prim2 : primorial 2 = 2 := by decide
lemma prim3 : primorial 3 = 6 := by decide
lemma prim5 : primorial 5 = 30 := by decide
lemma prim7 : primorial 7 = 210 := by decide
lemma prim11 : primorial 11 = 2310 := by decide

lemma tot2 : Nat.totient 2 = 1 := by decide
lemma tot6 : Nat.totient 6 = 2 := by decide
lemma tot30 : Nat.totient 30 = 8 := by decide
lemma tot210 : Nat.totient 210 = 48 := by decide
lemma tot2310 : Nat.totient 2310 = 480 := by
  have h : Nat.totient (210 * 11) = Nat.totient 210 * Nat.totient 11 :=
    Nat.totient_mul (by norm_num)
  rw [show (2310 : ℕ) = 210 * 11 by norm_num, h, tot210, Nat.totient_prime (by norm_num)]

lemma case (P : ℕ) (N : ℤ) (phi w : ℕ) (hphi : Nat.totient P = phi)
    (hw : 1 ≤ w ∧ w ≤ P - 1)
    (h1 : (P : ℤ) * ((go P N phi w).1 : ℤ) - (w : ℤ) * (phi : ℤ) = N)
    (h2 : (go P N phi (P - 1)).2 = true) :
    (∃ x ∈ Finset.Icc 1 (P - 1), dev P x = N) ∧
      (∀ x ∈ Finset.Icc 1 (P - 1), dev P x ≤ N) := by
  subst hphi
  exact ⟨⟨w, Finset.mem_Icc.mpr hw, dev_eq P N w h1⟩, go_snd P N (P - 1) h2⟩

end OMA.S_mo_156128.Sol

open OMA.S_mo_156128.Sol in
set_option maxRecDepth 200000 in
theorem OMA.solution : type_of% @OMA.S_mo_156128.main := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with h | h | h | h | h <;> subst h <;> dsimp only
  · rw [prim2]; exact case 2 1 1 1 tot2 (by norm_num) (by decide) (by decide)
  · rw [prim3]; exact case 6 4 2 1 tot6 (by norm_num) (by decide) (by decide)
  · rw [prim5]; exact case 30 28 8 19 tot30 (by norm_num) (by decide) (by decide)
  · rw [prim7]; exact case 210 318 48 199 tot210 (by norm_num) (by decide) (by decide)
  · rw [prim11]; exact case 2310 5820 480 113 tot2310 (by norm_num) (by decide) (by decide)
