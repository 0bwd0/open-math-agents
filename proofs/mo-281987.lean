import OMAStatements.S_mo_281987
import Mathlib
open OMA.S_mo_281987

private lemma transit {L z v : ℝ} (hz : z ∈ Set.Icc 0 L) (hv : v ≠ 0) :
    0 ≤ (z - edge L v) * v⁻¹ := by
  rcases lt_or_gt_of_ne hv with h | h
  · simp only [edge, if_neg (not_lt.mpr h.le)]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hz.2) (inv_nonpos.mpr h.le)
  · simpa [edge, h] using mul_nonneg hz.1 (inv_nonneg.mpr h.le)

theorem OMA.solution : type_of% @OMA.S_mo_281987.main := by
  intro m n hm hn L hL x y hx hy hX hY
  have crit : ∀ (v : Fin m → ℝ) (w : Fin n → ℝ), (∀ i, v i ≠ 0) → (∀ j, w j ≠ 0) →
      (sched L x y v w ↔ ∀ i k j l,
        (y j - y l) * ((v i)⁻¹ - (v k)⁻¹) = (x i - x k) * ((w j)⁻¹ - (w l)⁻¹)) := by
    intro v w hv hw
    constructor
    · rintro ⟨a,b,H⟩
      have E (i j) : a i + (y j - edge L (v i)) * (v i)⁻¹ = b j + (x i - edge L (w j)) * (w j)⁻¹ := by
        obtain ⟨t,_,_,h,g⟩ := H i j
        rw [← h, ← g]
        field_simp [hv i, hw j]
        <;> ring
      intro i k j l
      linear_combination E i j - E i l - E k j + E k l
    · intro H
      let p : Fin m := ⟨0,hm⟩
      let q : Fin n := ⟨0,hn⟩
      let A := fun i => (x i - x p) * (w q)⁻¹ - y q * (v i)⁻¹ + edge L (v i) * (v i)⁻¹
      let B := fun j => (y j - y q) * (v p)⁻¹ - x p * (w j)⁻¹ + edge L (w j) * (w j)⁻¹
      refine ⟨A,B,?_⟩
      intro i j
      have e : A i + (y j - edge L (v i)) * (v i)⁻¹ = B j + (x i - edge L (w j)) * (w j)⁻¹ := by
        dsimp [A,B]
        linear_combination H i p j q
      refine ⟨_, le_add_of_nonneg_right (transit (hY j) (hv i)), ?_, ?_, ?_⟩
      · rw [e]; exact le_add_of_nonneg_right (transit (hX i) (hw j))
      · field_simp [hv i] <;> ring
      · rw [e]; field_simp [hw j] <;> ring
  refine ⟨crit, ?_⟩
  intro p q r hr
  let C := (L + 1) * (1 + r⁻¹)
  have hC : L < C := by dsimp [C]; nlinarith [mul_nonneg (by linarith : 0 ≤ L+1) (inv_pos.mpr hr).le]
  have hCr : L < C*r := by
    dsimp [C]; field_simp [hr.ne']; nlinarith [mul_pos (by linarith : 0 < L+1) hr]
  let U := fun i => C + x i - x p
  let W := fun j => C*r + y j - y q
  have hU (i) : 0 < U i := by dsimp [U]; linarith [(hX i).1, (hX p).2]
  have hW (j) : 0 < W j := by dsimp [W]; linarith [(hY j).1, (hY q).2]
  refine ⟨fun i => (U i)⁻¹, fun j => (W j)⁻¹, fun i => inv_pos.mpr (hU i), fun j => inv_pos.mpr (hW j), ?_, ?_, ?_, ?_⟩
  · intro i k e; apply hx; have := inv_injective e; dsimp [U] at this; linarith
  · intro j l e; apply hy; have := inv_injective e; dsimp [W] at this; linarith
  · simp [U,W,div_eq_mul_inv, mul_comm, (show C ≠ 0 by linarith)]
  · apply (crit _ _ (fun i => (inv_pos.mpr (hU i)).ne') (fun j => (inv_pos.mpr (hW j)).ne')).2
    intro i k j l
    simp only [inv_inv,U,W]; ring
