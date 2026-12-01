import OMAStatements.S_mo_326228
import Mathlib

open OMA.S_mo_326228

private theorem fp {n} (i j : Fin n) (a : M n) : frob (Matrix.single i j 1) a = a i j := by
  classical
  simp [frob, Matrix.single_apply, ite_mul, Finset.sum_ite_irrel, ite_and]

private theorem fsub {n} (a b c : M n) : frob (a-b) c = frob a c - frob b c := by
  simp [frob, sub_mul, Finset.sum_sub_distrib]

theorem OMA.solution : type_of% @OMA.S_mo_326228.main := by
  constructor
  · intro n h
    let i : Fin (n+2) := 0
    let j : Fin (n+2) := 1
    have hij : i < j := by simp [i,j]
    have hn := ne_of_lt hij
    let a : M (n+2) := Matrix.single j i 1
    let b : M (n+2) := Matrix.single i j 1
    let v : T (n+2) := (a-b,b)
    have ht : tangent v := by
      constructor
      · intro s t
        change (a-b) s t = -(a-b) t s
        simp only [a,b,Matrix.sub_apply,Matrix.single_apply,and_comm, neg_sub]
      · intro s t hts
        change Matrix.single i j (1:ℝ) s t = 0
        simp only [Matrix.single_apply, ite_eq_right_iff]
        rintro ⟨rfl,rfl⟩
        exact (not_lt_of_ge hij.le hts).elim
    have hor : ∀ z : T (n+2), tangent z → z.1 = 0 → original 1 1 v z = 0 := by
      intro z hz hz0
      simpa [original,velocity,v,hz0,a,fp] using hz.2 j i hij
    have e := h.2 v ht hor
    simp [original, velocity, v, fsub, a, b, fp, hn,Ne.symm hn] at e
  · intro n _ q r _
    constructor
    · intro k hk
      exact ⟨(k,0), ⟨hk,fun _ _ _ => rfl⟩,rfl⟩
    · intro v hv hh
      have h := hh (0,v.2) ⟨fun _ _ => by simp, hv.2⟩ rfl
      simp [productMetric,frob] at h ⊢
      linarith
