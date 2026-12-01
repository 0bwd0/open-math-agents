import OMAStatements.S_mo_14321
import Mathlib

open OMA.S_mo_14321

private lemma splitInd (P : ℝ → ℝ → Prop)
    (left : ∀ s t, 0 ≤ s → s < t → t ≤ 1/2 → P (2*s) (2*t) → P s t)
    (right : ∀ s t, 1/2 ≤ s → s < t → t ≤ 1 → P (2*s-1) (2*t-1) → P s t)
    (cross : ∀ s t, 0 ≤ s → s < 1/2 → 1/2 < t → t ≤ 1 → P s t)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) : P s t := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hst) (show (1/2 : ℝ) < 1 by norm_num)
  induction n generalizing s t with
  | zero => simp only [pow_zero] at hn; linarith
  | succ n ih =>
    rw [pow_succ] at hn
    by_cases h : t ≤ 1/2
    · apply left s t hs hst h
      apply ih <;> linarith
    · by_cases g : 1/2 ≤ s
      · apply right s t g hst ht
        apply ih <;> linarith
      · exact cross s t hs (lt_of_not_ge g) (lt_of_not_ge h) ht

theorem OMA.solution : type_of% @OMA.S_mo_14321.main := by
  intro d e q c _ _ hc h0 h1 hq qr boxes hd he
  obtain ⟨cont, eqs⟩ := hc
  have L (s : ℝ) (a : 0 ≤ s) (b : s ≤ 1/2) : c s = d (c (2*s)) := by
    convert (eqs (2*s) ⟨by linarith, by linarith⟩).1 using 2 <;> ring
  have R (s : ℝ) (a : 1/2 ≤ s) (b : s ≤ 1) : c s = e (c (2*s-1)) := by
    convert (eqs (2*s-1) ⟨by linarith, by linarith⟩).2 using 2 <;> ring
  have endshalf (s t : ℝ) (hs : 0 ≤ s) (hst : s < 1/2) (hts : 1/2 < t) (ht : t ≤ 1) :
      s = 0 ∨ t = 1 → Below (c s) (c t) := by
    rintro (rfl|rfl)
    · rw [h0, R t hts.le ht]; have hh := (boxes (c (2*t-1))).2
      exact ⟨hq.1.trans_le hh.1, hq.2.trans_le hh.2⟩
    · rw [h1, L s hs hst.le]; have hh := (boxes (c (2*s))).1
      exact ⟨hh.1.trans_lt qr.1, hh.2.trans_lt qr.2⟩
  have ends {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) :
      s = 0 ∨ t = 1 → Below (c s) (c t) := by
    apply splitInd (fun s t => s = 0 ∨ t = 1 → Below (c s) (c t)) _ _ endshalf hs hst ht
    · intro s t hs hst ht ih h
      rw [L s hs (hst.le.trans ht), L t (hs.trans hst.le) ht]
      apply hd; apply ih; left; rcases h with h|h <;> linarith
    · intro s t hs hst ht ih h
      rw [R s hs (hst.le.trans ht), R t (hs.trans hst.le) ht]
      apply he; apply ih; right; rcases h with h|h <;> linarith
  have inc {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) : Below (c s) (c t) := by
    apply splitInd (fun s t => Below (c s) (c t)) _ _ _ hs hst ht
    · intro s t hs hst ht ih
      rw [L s hs (hst.le.trans ht), L t (hs.trans hst.le) ht]; exact hd _ _ ih
    · intro s t hs hst ht ih
      rw [R s hs (hst.le.trans ht), R t (hs.trans hst.le) ht]; exact he _ _ ih
    · intro s t hs hst hts ht
      have h := hd _ _ (ends (s := 2*s) (t := 1) (by linarith) (by linarith) le_rfl (Or.inr rfl))
      have k := (boxes (c 1)).1.trans (boxes (c (2*t-1))).2
      rw [L s hs hst.le, R t hts.le ht]; exact ⟨h.1.trans_le k.1,h.2.trans_le k.2⟩
  let a : I → I := fun x => (c x).1
  let b : I → I := fun x => (c x).2
  have ha : StrictMono a := fun x y h => (inc x.2.1 h y.2.2).1
  have hb : StrictMono b := fun x y h => (inc x.2.1 h y.2.2).2
  have onto (p : Square → I) (hp : Continuous p) (p0 : p (0,0) = 0) (p1 : p (1,1) = 1) : Function.Surjective (fun x : I => p (c x)) := by
    intro y
    have h := intermediate_value_Icc (a := (0:ℝ)) (b := 1) zero_le_one (hp.comp_continuousOn cont)
    obtain ⟨x,hx,heq⟩ := h (show y ∈ Set.Icc (p (c 0)) (p (c 1)) by rw [h0,h1,p0,p1]; exact ⟨bot_le,le_top⟩)
    exact ⟨⟨x,hx⟩,heq⟩
  let A : I ≃ I := Equiv.ofBijective a ⟨ha.injective, onto Prod.fst continuous_fst rfl rfl⟩
  refine ⟨b ∘ A.symm, (show Function.Bijective b from ⟨hb.injective, onto Prod.snd continuous_snd rfl rfl⟩).comp A.symm.bijective, ?_⟩
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    let t : I := ⟨x,hx⟩
    refine ⟨A t, ?_⟩
    simp only [Function.comp_apply, Equiv.symm_apply_apply]; rfl
  · rintro ⟨x,rfl⟩
    refine ⟨(A.symm x : I), (A.symm x).property, Prod.ext ?_ rfl⟩
    exact A.apply_symm_apply x
