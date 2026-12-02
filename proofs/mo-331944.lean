import OMAStatements.S_mo_331944
import Mathlib
open OMA.S_mo_331944 Finset
private lemma mean {V : Type*} [Fintype V] [Nonempty V] (T : SimpleGraph V) (h : T.IsTree)
    (N : ℕ) (hN : Fintype.card V ≤ N) :
    ∑ d ∈ range (N+1), (d : ℚ) * freq T d = 2 - 2 / Fintype.card V := by
  classical
  have hc := h.card_edgeFinset
  have hs := T.sum_degrees_eq_twice_card_edges
  have hp : (Fintype.card V : ℚ) ≠ 0 := by positivity
  unfold freq
  simp_rw [← mul_div_assoc, ← sum_div]
  have he : ∑ d ∈ range (N+1), (d : ℚ) * ↑(univ.filter (fun v => T.degree v = d)).card = ∑ v, (T.degree v : ℚ) := by
    have expand (d : ℕ) : (d : ℚ) * ↑(univ.filter (fun v => T.degree v = d)).card = ∑ v : V, (if T.degree v = d then (d : ℚ) else 0) := by
      rw [← sum_filter]
      simp [mul_comm]
    simp_rw [expand]
    rw [sum_comm]
    apply sum_congr rfl
    intro v hv
    simp [Nat.lt_succ_of_le (le_trans (le_of_lt (T.degree_lt_card_verts v)) hN)]
  rw [he, ← Nat.cast_sum, hs]
  field_simp
  have hh : T.edgeFinset.card + 1 = Fintype.card V := by omega
  push_cast
  have e : (T.edgeFinset.card : ℚ) + 1 = Fintype.card V := by exact_mod_cast hh
  linarith
theorem OMA.solution : type_of% @OMA.S_mo_331944.main := by
  classical
  intro n hn w hw T inst ht hu k A ha U hU eq
  letI := ha
  letI : NeZero n := ⟨by omega⟩
  have hle : Fintype.card A ≤ n := by simpa using Fintype.card_subtype_le (fun v : Fin n => T.degree v = k)
  have hm := mean U hU.1 n hle
  simp_rw [eq] at hm
  rw [mean T ht.1 n (by simp), Fintype.card_fin] at hm
  have hp : (Fintype.card A : ℚ) ≠ 0 := by positivity
  have hn' : (n : ℚ) ≠ 0 := by positivity
  field_simp at hm
  have hsize : Fintype.card A = n := by exact_mod_cast (show (Fintype.card A : ℚ) = n by linarith)
  have hall : ∀ v, T.degree v = k := by
    intro v
    by_contra h
    have hh : Fintype.card A < n := by simpa only [Fintype.card_fin] using Fintype.card_subtype_lt (p := fun z => T.degree z = k) (x := v) h
    omega
  have hs := T.sum_degrees_eq_twice_card_edges
  simp only [hall, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  have hc : T.edgeFinset.card + 1 = n := by simpa only [Fintype.card_fin] using ht.1.card_edgeFinset
  by_cases hk : k ≤ 1
  · have hcases : k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl <;> omega
  · have hh := Nat.mul_le_mul_left n (show 2 ≤ k by omega)
    omega
