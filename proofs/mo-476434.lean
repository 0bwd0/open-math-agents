import OMAStatements.S_mo_476434
import Mathlib

open OMA.S_mo_476434

private theorem chainBound {X : Type*} [MetricSpace X] (hs : Subdivisible X) (f : X → ℝ)
    {x y : X} {r K : ℝ} (hr : 0 < r) (hd : r ≤ dist x y) (hk : 0 ≤ K)
    (hw : modulus f r ≤ ENNReal.ofReal (K*r)) : dist (f x) (f y) ≤ 2*K*dist x y := by
  let n := ⌈dist x y / r⌉₊
  have hpos : 0 < n := Nat.ceil_pos.mpr (div_pos (hr.trans_le hd) hr)
  have hreal : 0 < (n : ℝ) := by exact_mod_cast hpos
  have ha : dist x y ≤ (n : ℝ)*r := (div_le_iff₀ hr).mp (Nat.le_ceil _)
  have hb : (n : ℝ)*r ≤ 2 * dist x y := by
    have h : (n : ℝ) < dist x y / r + 1 := Nat.ceil_lt_add_one (by positivity)
    have h' := (lt_div_iff₀ hr).mp (show (n : ℝ)-1 < dist x y/r by linarith)
    nlinarith
  obtain ⟨p,h0,hn,hp⟩ := hs x y n hpos
  have hh := dist_le_range_sum_dist (fun i => f (p i)) n
  simp only [h0,hn] at hh
  calc
    dist (f x) (f y) ≤ _ := hh
    _ ≤ ∑ _i ∈ Finset.range n, (K*r) := by
      apply Finset.sum_le_sum
      intro i hi
      have hdiv : dist x y / (n : ℝ) ≤ r := by
        apply (div_le_iff₀ hreal).2
        nlinarith [ha]
      have hd' : dist (p i) (p (i+1)) ≤ r :=
        (hp i (Finset.mem_range.mp hi)).trans hdiv
      apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hk hr.le)).mp
      apply le_trans _ hw
      exact le_iSup_of_le (p i) (le_iSup_of_le (p (i+1)) (le_iSup_of_le hd' le_rfl))
    _ = K * ((n : ℝ)*r) := by simp; ring
    _ ≤ 2*K*dist x y := by nlinarith [mul_le_mul_of_nonneg_left hb hk]

theorem OMA.solution : type_of% @OMA.S_mo_476434.main := by
  intro X _ hs f _
  constructor
  · constructor
    · intro H x y
      by_contra h
      have hf := dist_pos.mpr h
      have hd : 0 < dist x y := dist_pos.mpr (fun hxy => h (congrArg f hxy))
      let e := dist (f x) (f y) / (4 * dist x y)
      have he : 0 < e := div_pos hf (by positivity)
      obtain ⟨s,hs',hb⟩ := H e he
      let r := min (s/2) (dist x y)
      have hr : 0 < r := lt_min (by linarith) hd
      have hrs : r < s := (min_le_left _ _).trans_lt (by linarith)
      have hh := chainBound hs f hr (min_le_right _ _) he.le (hb r hr hrs)
      have heq : e * (4 * dist x y) = dist (f x) (f y) := div_mul_cancel₀ _ (by positivity)
      linarith
    · intro H e he
      refine ⟨1,one_pos,?_⟩
      intro r hr _
      unfold modulus
      exact iSup_le fun x => iSup_le fun y => iSup_le fun _ => by simp [H x y]
  · constructor
    · intro H ⟨K,hK⟩
      obtain ⟨s,hs',hb⟩ := H ((K:ℝ)+1) (by positivity)
      let r := s/2
      have hr : 0 < r := by dsimp [r]; linarith
      apply (not_le_of_gt (hb r hr (by dsimp [r]; linarith)))
      unfold modulus
      refine iSup_le fun x => iSup_le fun y => iSup_le fun hd => ENNReal.ofReal_le_ofReal ?_
      have hh := hK.dist_le_mul x y
      nlinarith [mul_le_mul_of_nonneg_left hd K.coe_nonneg]
    · intro H K hK
      by_contra! hn
      apply H
      refine ⟨⟨2*K,by positivity⟩,LipschitzWith.of_dist_le_mul ?_⟩
      intro x y
      by_cases h : x = y
      · simp [h]
      obtain ⟨r,hr,hd,hw⟩ := hn (dist x y) (dist_pos.mpr h)
      exact chainBound hs f hr hd.le hK.le hw
