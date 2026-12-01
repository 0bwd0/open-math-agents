import OMAStatements.S_mo_291959
import Mathlib

open OMA.S_mo_291959

private lemma scalar {g t p q : ℝ} (hg : 0 < g) (h : |t| ≤ p+q) (hp : 0 ≤ p) (hpg : p ≤ g) (hq : 0 ≤ q) : huber g t ≤ p^2/(2*g) + q := by
  have hd : 0 < 2*g := by positivity
  have hs : 0 ≤ |t| := abs_nonneg t
  unfold huber
  split_ifs with ht
  · have hsq : |t|^2 ≤ p^2 + 2*g*q := by
      by_cases htp : |t| ≤ p
      · nlinarith
      · have htpq : |t|-p ≤ q := by linarith
        have hm : (|t|-p) * (|t|+p) ≤ q * (2*g) :=
          mul_le_mul htpq (by linarith) (by positivity) hq
        nlinarith
    rw [sq_abs] at hsq
    calc
      t ^ 2 / (2*g) ≤ (p^2 + 2*g*q)/(2*g) := (div_le_div_iff_of_pos_right hd).2 hsq
      _ = p^2/(2*g) + q := by field_simp <;> ring
  · have hmain : 2*g*|t| - g^2 ≤ p^2 + 2*g*q := by
      have hlin : 2*g*|t| ≤ 2*g*p + 2*g*q := by nlinarith
      nlinarith [sq_nonneg (g-p)]
    calc
      |t| - g/2 = (2*g*|t| - g^2)/(2*g) := by field_simp <;> ring
      _ ≤ (p^2 + 2*g*q)/(2*g) := (div_le_div_iff_of_pos_right hd).2 hmain
      _ = p^2/(2*g) + q := by field_simp <;> ring

private lemma tight (g t : ℝ) (hg : 0 < g) : (min |t| g)^2/(2*g) + (|t| - min |t| g) = huber g t := by
  unfold huber
  split_ifs with ht
  · rw [min_eq_left ht.le, sub_self, add_zero, sq_abs]
  · rw [min_eq_right (le_of_not_gt ht)]
    field_simp <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_291959.main := by
  intro m n hm hn A b g a hg ha x
  classical
  have sumshift (f : Fin m → ℝ) : (∑ i, (f i - g/2)) = (∑ i, f i) - m*(g/2) := by simp [Finset.sum_sub_distrib]
  constructor
  · let u := fun j => max (x j) 0
    let v := fun j => max (-x j) 0
    have huv : u-v = x := by
      funext j
      change max (x j) 0 - max (-x j) 0 = x j
      rcases le_total 0 (x j) with h|h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    have hab j : u j + v j = |x j| := by
      dsimp [u,v]
      rcases le_total 0 (x j) with h|h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]
    let r := residual A b x
    let p := fun i => min |r i| g
    let q := fun i => |r i| - p i
    refine ⟨u,v,p,q,huv,⟨fun j => ⟨le_max_right _ _, le_max_right _ _⟩, ?_⟩, ?_⟩
    · intro i
      rw [huv]; change -p i - q i ≤ r i ∧ r i ≤ p i + q i ∧ _
      dsimp [q,p]; refine ⟨by linarith [neg_abs_le (r i)], by linarith [le_abs_self (r i)], le_min (abs_nonneg _) hg.le, min_le_right _ _, sub_nonneg.mpr (min_le_left _ _)⟩
    · have he i : p i ^ 2 / (2*g) + (q i - g/2) = huber g (r i) - g/2 := by linarith [show p i ^ 2 / (2*g) + q i = huber g (r i) from tight g (r i) hg]
      simp only [qp,obj,he,hab,sumshift]; dsimp [r]; ring
  · rintro z ⟨u,v,p,q,hx,⟨hu,hf⟩,rfl⟩
    subst x
    have hi i : huber g (residual A b (u-v) i) - g/2 ≤ p i ^ 2/(2*g) + (q i-g/2) := by
      obtain ⟨hl,hr,hp,hpg,hq⟩ := hf i
      have h := scalar hg (abs_le.mpr ⟨by linarith,hr⟩) hp hpg hq
      linarith
    have hj j : |(u-v) j| ≤ u j + v j := by
      obtain ⟨h,k⟩ := hu j
      change |u j-v j| ≤ _; exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
    rw [sumshift] at hs
    have hp := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hj j)) ha
    unfold obj qp; linarith
