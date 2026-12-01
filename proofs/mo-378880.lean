import OMAStatements.S_mo_378880
import Mathlib
open OMA.S_mo_378880
private theorem hp {m : ℕ} (i : Fin (m+1)) : 0 < h m i := by
  have hi : i.val ≤ m := by omega
  unfold h
  have hh : (i.val:ℝ) ≤ m := by exact_mod_cast hi
  linarith
private theorem mass {m : ℕ} (p : slice m) : 0 < ∑ i, h m i * p.val.1 i := by
  obtain ⟨hn, hs, he⟩ := p.property
  have aux (x : V m) (hx : ∀ i, 0 ≤ x i) (hz : ∑ i, h m i * x i = 0) : ∑ i, x i = 0 := by
    have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => mul_nonneg (hp i).le (hx i))).1 hz
    apply Finset.sum_eq_zero
    intro i hi
    exact (mul_eq_zero.mp (hh i hi)).resolve_left (hp i).ne'
  have hn' : 0 ≤ ∑ i, h m i * p.val.1 i := Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (hn i).1
  by_contra! hf
  have hz := le_antisymm hf hn'
  have h1 := aux _ (fun i => (hn i).1) hz
  have h2 := aux _ (fun i => (hn i).2) (he.symm.trans hz)
  linarith
private noncomputable def f {m : ℕ} (p : slice m) : (simplex m ×ˢ simplex m : Set (V m × V m)) := by
  let s := ∑ i, h m i * p.val.1 i
  have hs : 0 < s := mass p
  refine ⟨(fun i => h m i * p.val.1 i / s, fun i => h m i * p.val.2 i / s), ?_⟩
  obtain ⟨hn, _, he⟩ := p.property
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i; exact div_nonneg (mul_nonneg (hp i).le (hn i).1) hs.le
  · rw [← Finset.sum_div]; exact div_self hs.ne'
  · intro i; exact div_nonneg (mul_nonneg (hp i).le (hn i).2) hs.le
  · rw [← Finset.sum_div, ← he]; exact div_self hs.ne'
private noncomputable def t {m : ℕ} (q : (simplex m ×ˢ simplex m : Set (V m × V m))) := (∑ i, q.val.1 i / h m i) + ∑ i, q.val.2 i / h m i
private theorem tp {m : ℕ} (q : (simplex m ×ˢ simplex m : Set (V m × V m))) : 0 < t q := by
  obtain ⟨⟨ha,sa⟩,⟨hb,sb⟩⟩ := q.property
  have ha' := fun i => div_nonneg (ha i) (hp i).le
  have hb' := fun i => div_nonneg (hb i) (hp i).le
  have h1 := Finset.sum_nonneg (s := Finset.univ) (fun i _ => ha' i)
  have h2 := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hb' i)
  unfold t
  by_contra! hn
  have hz : ∑ i, q.val.1 i / h m i = 0 := by linarith
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ) => ha' i)).1 hz
  have H : ∑ i, q.val.1 i = 0 := Finset.sum_eq_zero fun i hi => (div_eq_zero_iff.mp (hz' i hi)).resolve_right (hp i).ne'
  linarith
private noncomputable def g {m : ℕ} (q : (simplex m ×ˢ simplex m : Set (V m × V m))) : slice m := by
  refine ⟨(fun i => q.val.1 i / h m i / t q, fun i => q.val.2 i / h m i / t q), ?_⟩
  obtain ⟨⟨ha,sa⟩,⟨hb,sb⟩⟩ := q.property
  refine ⟨?_, ?_, ?_⟩
  · intro i; exact ⟨div_nonneg (div_nonneg (ha i) (hp i).le) (tp q).le, div_nonneg (div_nonneg (hb i) (hp i).le) (tp q).le⟩
  · simp only [← Finset.sum_div, ← add_div]; exact div_self (tp q).ne'
  · have eqn (x : V m) (i) : h m i * (x i / h m i / t q) = x i / t q := by field_simp [(hp i).ne']
    simp only [eqn, ← Finset.sum_div, sa, sb]
theorem OMA.solution : type_of% @OMA.S_mo_378880.main := by
  intro m _
  refine ⟨⟨f, g, ?_, ?_⟩, ?_⟩
  · intro p
    let s := ∑ i, h m i * p.val.1 i
    have hs : s ≠ 0 := (mass p).ne'
    have eqn (x : V m) (i) : h m i * x i / s / h m i = x i / s := by field_simp [(hp i).ne']
    have ht : t (f p) = 1 / s := by
      change (∑ i, h m i * p.val.1 i / s / h m i) + (∑ i, h m i * p.val.2 i / s / h m i) = _
      simp only [eqn, ← Finset.sum_div, ← add_div, p.property.2.1]
    apply Subtype.ext
    apply Prod.ext <;> funext i
    · change h m i * p.val.1 i / s / h m i / t (f p) = _
      rw [eqn, ht]; field_simp
    · change h m i * p.val.2 i / s / h m i / t (f p) = _
      rw [eqn, ht]; field_simp
  · intro q
    have eqn (x : V m) (i) : h m i * (x i / h m i / t q) = x i / t q := by field_simp [(hp i).ne']
    have ht : (∑ i, h m i * (g q).val.1 i) = 1 / t q := by
      change (∑ i, h m i * (q.val.1 i / h m i / t q)) = _
      simp only [eqn, ← Finset.sum_div, q.property.1.2]
    apply Subtype.ext
    apply Prod.ext <;> funext i
    · change h m i * (q.val.1 i / h m i / t q) / (∑ j, h m j * (g q).val.1 j) = _
      rw [eqn, ht]; field_simp [(tp q).ne']
    · change h m i * (q.val.2 i / h m i / t q) / (∑ j, h m j * (g q).val.1 j) = _
      rw [eqn, ht]; field_simp [(tp q).ne']
  · intro p i
    change (h m i * p.val.1 i / (∑ j, h m j * p.val.1 j) = 0 ↔ _) ∧ (h m i * p.val.2 i / (∑ j, h m j * p.val.1 j) = 0 ↔ _)
    simp [(hp i).ne', (mass p).ne']
