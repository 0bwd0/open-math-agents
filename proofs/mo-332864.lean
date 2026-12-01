import OMAStatements.S_mo_332864
import Mathlib

open OMA.S_mo_332864

theorem OMA.solution : type_of% @OMA.S_mo_332864.main := by
  constructor
  · intro S hS
    let D : Seq → Seq := fun b n => b (n+1) - b n
    have tel (b : Seq) (n : ℕ) : partialSum (D b) n = b n - b 0 := by
      induction n with
      | zero => simp [partialSum]
      | succ n ih =>
        simp only [partialSum, Finset.sum_range_succ] at *
        dsimp [D] at *
        linarith
    refine ⟨fun b => S (D b) + b 0, ?_, ?_⟩
    · intro b r hb
      have h := hb.sub (tendsto_const_nhds (x := b 0))
      have e : partialSum (D b) = fun n => b n - b 0 := funext (tel b)
      change S (D b) + b 0 = r
      rw [hS (D b) (r - b 0) (e ▸ h)]
      ring
    · intro a
      have e : D (partialSum a) = a := by ext n; simp [D, partialSum, Finset.sum_range_succ]
      simp [e, partialSum]
  · rintro ⟨L, hm, hi⟩
    let x := indexSeq
    have hx (n : ℕ) : 0 < x n := by simp [x, indexSeq]; positivity
    have h0 := hm 0
    have h1 := hm 1
    have h2 := hm 2
    norm_num at h0 h1 h2
    have ha := hi x hx
    have hb := hi (x + 1) (fun n => by change 0 < x n + 1; linarith [hx n])
    have hc := hi (x^2 + x) (fun n => by change 0 < x n ^ 2 + x n; positivity [hx n])
    have iden : (x^2 + x)⁻¹ = x⁻¹ - (x+1)⁻¹ := by
      ext n
      change (x n ^ 2 + x n)⁻¹ = (x n)⁻¹ - (x n + 1)⁻¹
      have h := hx n
      rw [show x n ^ 2 + x n = x n * (x n + 1) by ring]
      field_simp <;> nlinarith
    rw [iden, map_sub, ha, hb, map_add, map_add] at hc
    dsimp [x] at hc
    rw [h0, h1, h2] at hc
    norm_num at hc
