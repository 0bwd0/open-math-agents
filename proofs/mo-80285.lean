import OMAStatements.S_mo_80285

open Finset OMA.S_mo_80285

namespace OMA.X_mo_80285

private theorem count_multiples (L H m : ℕ) (hm : 0 < m) :
    ((Ioc L H).filter (fun x => m ∣ x)).card = H/m-L/m := by
  have he : (Ioc (L/m) (H/m)).image (m*·) = (Ioc L H).filter (fun x => m ∣ x) := by
    ext x
    simp only [mem_image,mem_filter,mem_Ioc]
    constructor
    · rintro ⟨k,⟨hL,hH⟩,rfl⟩
      exact ⟨⟨by simpa only [mul_comm] using (Nat.div_lt_iff_lt_mul hm).mp hL,
        by simpa only [mul_comm] using (Nat.le_div_iff_mul_le hm).mp hH⟩,dvd_mul_right _ _⟩
    · rintro ⟨⟨hL,hH⟩,⟨k,rfl⟩⟩
      exact ⟨k,⟨(Nat.div_lt_iff_lt_mul hm).mpr (by simpa only [mul_comm] using hL),
        (Nat.le_div_iff_mul_le hm).mpr (by simpa only [mul_comm] using hH)⟩,rfl⟩
  rw [← he,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hm h),Nat.card_Ioc]

end OMA.X_mo_80285

open OMA.X_mo_80285

theorem OMA.solution : type_of% @OMA.S_mo_80285.main := by
  classical
  intro p a hp
  dsimp only
  let L := p^(a-1)
  let U := p^a-1
  let E := exclusions p a
  let Q (e : ℕ × ℕ) := (Ioc L U).filter (fun x => e.1 ∣ x ∧ x ≤ e.2)
  let D := E.biUnion Q
  have hpos : 0 < L := pow_pos hp.pos _
  have hpairs (e : ℕ × ℕ) (he : e ∈ E) : 0 < e.1 := by
    change e ∈ insert (2,U) (insert (p,U) ((Ioo 1 (a-1)).biUnion fun b =>
      (Ioo 0 (p^b)).image fun d => (d,d*p^(a-b)))) at he
    rcases mem_insert.mp he with rfl | he
    · exact Nat.zero_lt_two
    rcases mem_insert.mp he with rfl | he
    · exact hp.pos
    obtain ⟨b,_,hb⟩ := mem_biUnion.mp he
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    exact (mem_Ioo.mp hd).1
  have hsub : D ⊆ Ioc L U := fun x hx => by
    obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hx).1
  have hfilter : (Ioc L U).filter (fun x => x.Coprime (2*p) ∧
      ∀ b d : ℕ, 1 < b → b < a-1 → d ∣ x → d < p^b → p^(a-b) < x/d) = (Ioc L U) \ D := by
    ext x
    rw [mem_filter,mem_sdiff]
    apply and_congr_right
    intro hx
    have hxU := (mem_Ioc.mp hx).2
    have hx0 : x ≠ 0 := (hpos.trans (mem_Ioc.mp hx).1).ne'
    have hcop : x.Coprime (2*p) ↔ ¬2∣x ∧ ¬p∣x := by
      rw [Nat.coprime_mul_iff_right]
      exact and_congr (Nat.coprime_comm.trans ((by decide : Nat.Prime 2).coprime_iff_not_dvd))
        (Nat.coprime_comm.trans hp.coprime_iff_not_dvd)
    have hQ (e : ℕ × ℕ) : x ∈ Q e ↔ e.1 ∣ x ∧ x ≤ e.2 := by simp [Q,hx]
    constructor
    · rintro ⟨hc,h⟩ hD
      have ⟨h₂,hp'⟩ := hcop.mp hc
      obtain ⟨e,he,hex⟩ := mem_biUnion.mp hD
      have hE : e = (2,U) ∨ e = (p,U) ∨ ∃ b, b ∈ Ioo 1 (a-1) ∧
          ∃ d ∈ Ioo 0 (p^b), (d,d*p^(a-b)) = e := by
        simpa only [E,exclusions,mem_insert,mem_biUnion,mem_image]
          using he
      rcases hE with rfl | rfl | ⟨b,hb,d,hd,rfl⟩
      · exact h₂ (hQ _ |>.mp hex).1
      · exact hp' (hQ _ |>.mp hex).1
      · obtain ⟨hdiv,hle⟩ := (hQ _).mp hex
        have hdq := (mem_Ioo.mp hd)
        have hbq := (mem_Ioo.mp hb)
        have hmul := Nat.div_mul_cancel hdiv
        have hle' : x/d ≤ p^(a-b) := by
          apply le_of_not_gt
          intro hgt
          exact (not_lt_of_ge hle) (by
            simpa only [hmul,mul_comm] using Nat.mul_lt_mul_of_pos_right hgt hdq.1)
        exact (h b d hbq.1 hbq.2 hdiv hdq.2).not_ge hle'
    · intro h
      have he₂ : (2,U) ∈ E := mem_insert_self _ _
      have hep : (p,U) ∈ E := mem_insert_of_mem (mem_insert_self _ _)
      refine ⟨hcop.mpr ⟨fun h₂ => h (mem_biUnion.mpr ⟨_,he₂,(hQ _).mpr ⟨h₂,hxU⟩⟩),
        fun hp' => h (mem_biUnion.mpr ⟨_,hep,(hQ _).mpr ⟨hp',hxU⟩⟩)⟩,?_⟩
      intro b d hb hb' hdiv hd
      apply lt_of_not_ge
      intro hge
      have hd0 : 0 < d := Nat.pos_of_ne_zero (fun he => hx0 (zero_dvd_iff.mp (he ▸ hdiv)))
      have he : (d,d*p^(a-b)) ∈ E :=
        mem_insert_of_mem (mem_insert_of_mem (mem_biUnion.mpr
          ⟨b,mem_Ioo.mpr ⟨hb,hb'⟩,mem_image.mpr ⟨d,mem_Ioo.mpr ⟨hd0,hd⟩,rfl⟩⟩))
      have hle : x ≤ d*p^(a-b) := by
        simpa only [Nat.div_mul_cancel hdiv,mul_comm d] using Nat.mul_le_mul_right d hge
      exact h (mem_biUnion.mpr ⟨_,he,(hQ _).mpr ⟨hdiv,hle⟩⟩)
  have hcard (T : ↑(E.powerset.filter (·.Nonempty))) :
      (T.1.inf' (mem_filter.mp T.2).2 Q).card =
      T.1.inf' (mem_filter.mp T.2).2 (fun e => min U e.2) / T.1.lcm Prod.fst -
        L / T.1.lcm Prod.fst := by
    let H := T.1.inf' (mem_filter.mp T.2).2 (fun e => min U e.2)
    let m := T.1.lcm Prod.fst
    have hm : 0 < m := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr
      (fun e he => (hpairs e ((mem_powerset.mp (mem_filter.mp T.2).1) he)).ne'))
    have he : T.1.inf' (mem_filter.mp T.2).2 Q = (Ioc L H).filter (fun x => m∣x) := by
      ext x
      simp only [Finset.mem_inf',Q,mem_filter,mem_Ioc,m,Finset.lcm_dvd_iff,H,Finset.le_inf'_iff,
        le_min_iff]
      constructor
      · intro hx
        obtain ⟨e,he⟩ := (mem_filter.mp T.2).2
        exact ⟨⟨(hx e he).1.1,fun f hf => ⟨(hx f hf).1.2,(hx f hf).2.2⟩⟩,
          fun f hf => (hx f hf).2.1⟩
      · rintro ⟨⟨hL,hU⟩,hdiv⟩ e he
        exact ⟨⟨hL,(hU e he).1⟩,hdiv e he,(hU e he).2⟩
    rw [he,count_multiples _ _ _ hm]
  change (((Ioc L U).filter _).card : ℤ) = _
  rw [hfilter,card_sdiff_of_subset hsub,Nat.cast_sub (card_mono hsub),Nat.card_Ioc]
  rw [show (D.card : ℤ) = _ from inclusion_exclusion_card_biUnion E Q]
  simp only [hcard]
  rfl
