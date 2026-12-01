import OMAStatements.S_mo_298101
import Mathlib

private theorem globalization {R : Type*} [CommRing R] (z x : R)
    (h : ∀ M : MaximalSpectrum R, ∃ s : R, s ∉ M.asIdeal ∧ z ∣ s*x) : z ∣ x := by
  let I : Ideal R := {
    carrier := {s | z ∣ s*x}
    zero_mem' := by simp
    add_mem' := by intro a b ha hb; change z ∣ (a+b)*x; rw [add_mul]; exact dvd_add ha hb
    smul_mem' := by intro a b hb; change z ∣ (a*b)*x; rw [mul_assoc]; exact dvd_mul_of_dvd_right hb a }
  have ht : I = ⊤ := by
    by_contra hn
    obtain ⟨M, hm, hi⟩ := I.exists_le_maximal hn
    obtain ⟨s, hs, hd⟩ := h ⟨M,hm⟩
    exact hs (hi (show s ∈ I from hd))
  have hh : (1:R) ∈ I := by rw [ht]; trivial
  simpa using (show z ∣ 1*x from hh)

private theorem glue {R : Type*} [CommRing R] {M : Ideal R} [M.IsMaximal]
    {a b c d s : R} (hs : s ∉ M) (hd : d ∈ M) (hc : c - 1 ∈ M) (hab : a ∣ s*b) :
    ∃ t : R, t ∉ M ∧ (c*a+d*b) ∣ t*a ∧ (c*a+d*b) ∣ t*b := by
  obtain ⟨k,hk⟩ := hab
  let u := c*s+d*k
  have hu : u ∉ M := by
    intro H
    apply hs
    have h1 := M.mul_mem_right s hc
    have h2 := M.mul_mem_right k hd
    convert M.sub_mem (M.sub_mem H h2) h1 using 1 <;> dsimp [u] <;> ring
  have he : u*a = (c*a+d*b)*s := by dsimp [u]; linear_combination -d*hk
  refine ⟨u*s, M.primeCompl.mul_mem hu hs, ⟨s*s, ?_⟩, ⟨s*k, ?_⟩⟩
  · linear_combination s*he
  · linear_combination u*hk + k*he

theorem OMA.solution : type_of% @OMA.S_mo_298101.main := by
  classical
  intro R _ _ _ _
  rw [IsBezout.iff_span_pair_isPrincipal]
  constructor
  · intro H M x y
    obtain ⟨d,he⟩ := (H x y).principal
    change Ideal.span {x,y} = Ideal.span {d} at he
    have hx : x ∈ Ideal.span ({x,y} : Set R) := Ideal.subset_span (by simp)
    have hy : y ∈ Ideal.span ({x,y} : Set R) := Ideal.subset_span (by simp)
    rw [he, Ideal.mem_span_singleton] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    by_cases ha : a ∈ M.asIdeal
    · by_cases hb : b ∈ M.asIdeal
      · have hd : d ∈ Ideal.span ({d*a,d*b} : Set R) := by rw [he]; exact Ideal.subset_span (by simp)
        obtain ⟨p,q,hpq⟩ := Ideal.mem_span_pair.mp hd
        let s := 1-(p*a+q*b)
        have hs : s ∉ M.asIdeal := by
          intro hh
          have hh' := M.asIdeal.add_mem hh (M.asIdeal.add_mem (M.asIdeal.mul_mem_left p ha) (M.asIdeal.mul_mem_left q hb))
          simp [s, Ideal.one_notMem] at hh'
        refine ⟨s,hs, Or.inl ⟨0, ?_⟩⟩
        dsimp [s]; linear_combination -b*hpq
      · exact ⟨b,hb,Or.inr ⟨a, by ring⟩⟩
    · exact ⟨a,ha,Or.inl ⟨b, by ring⟩⟩
  · intro H x y
    let P (M : MaximalSpectrum R) := ∃ s : R, s ∉ M.asIdeal ∧ x ∣ s*y
    have hp : Pairwise (Function.onFun IsCoprime (MaximalSpectrum.asIdeal (R := R))) := by
      intro i j hij
      exact Ideal.isCoprime_of_isMaximal (by intro hh; apply hij; exact MaximalSpectrum.ext hh)
    obtain ⟨c,hc⟩ := Ideal.pi_quotient_surjective hp (fun M => if P M then 1 else 0)
    let z := c*x+(1-c)*y
    have hloc (M : MaximalSpectrum R) : ∃ s : R, s ∉ M.asIdeal ∧ z ∣ s*x ∧ z ∣ s*y := by
      by_cases h : P M
      · have hc1 : c-1 ∈ M.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp (by simp [hc M, h])
        obtain ⟨s,hs,hd⟩ := h
        exact glue hs (by convert M.asIdeal.neg_mem hc1 using 1 <;> ring) hc1 hd
      · have hc0 : c ∈ M.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [h] using hc M)
        obtain ⟨s,hs,hd⟩ := H M x y
        rcases hd with hd | hd
        · exact (h ⟨s,hs,hd⟩).elim
        · obtain ⟨t,ht,h1,h2⟩ := glue hs hc0 (c := 1-c) (by convert M.asIdeal.neg_mem hc0 using 1 <;> ring) hd
          exact ⟨t,ht,by simpa [z,add_comm] using h2,by simpa [z,add_comm] using h1⟩
    refine ⟨z, le_antisymm (Ideal.span_le.mpr ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)⟩
    · intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      apply Ideal.mem_span_singleton.mpr
      rcases ha with rfl | rfl
      · exact globalization z _ (fun M => (hloc M).imp fun s hs => ⟨hs.1,hs.2.1⟩)
      · exact globalization z _ (fun M => (hloc M).imp fun s hs => ⟨hs.1,hs.2.2⟩)
    · exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))) (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
