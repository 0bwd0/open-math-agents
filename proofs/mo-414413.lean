import OMAStatements.S_mo_414413
import Mathlib
open OMA.S_mo_414413

private theorem local_criterion {G : Type*} [Group G] (H K : Subgroup G) (g : G) :
    MulAction.IsPretransitive (extStab H K g) (H ⧸ K.subgroupOf H) ↔
      ∀ h : H, ∃ s : extStab H K g, (s.val : G)⁻¹ * h.val ∈ K := by
  constructor
  · intro p h
    obtain ⟨s, hs⟩ := p.exists_smul_eq ((1 : H) : H ⧸ K.subgroupOf H) (h : H ⧸ K.subgroupOf H)
    change ((s.val * 1 : H) : H ⧸ K.subgroupOf H) = _ at hs
    rw [mul_one] at hs
    have hh : (s.val : H)⁻¹ * h ∈ K.subgroupOf H := QuotientGroup.eq.mp hs
    exact ⟨s, hh⟩
  · intro p
    constructor
    intro x y
    induction x using Quotient.inductionOn with | _ a =>
    induction y using Quotient.inductionOn with | _ b =>
    obtain ⟨s, hs⟩ := p a
    obtain ⟨t, ht⟩ := p b
    have ea : (s.val : H ⧸ K.subgroupOf H) = (a : H ⧸ K.subgroupOf H) := QuotientGroup.eq.mpr hs
    have eb : (t.val : H ⧸ K.subgroupOf H) = (b : H ⧸ K.subgroupOf H) := QuotientGroup.eq.mpr ht
    refine ⟨t * s⁻¹, ?_⟩
    change (t * s⁻¹) • (a : H ⧸ K.subgroupOf H) = (b : H ⧸ K.subgroupOf H)
    rw [← ea, ← eb]
    change (((t.val * s.val⁻¹) * s.val : H) : H ⧸ K.subgroupOf H) = _
    simp

theorem OMA.solution : type_of% @OMA.S_mo_414413.main := by
  intro G _ H K kh _
  have invout (g : G) (hg : g ∉ H) : g⁻¹ ∉ H := fun h => hg (H.inv_mem_iff.mp h)
  constructor
  · intro p
    constructor
    · intro g hg x hx
      obtain ⟨a, ha, b, hb, e⟩ := DoubleCoset.mem_doubleCoset.mp (p g hg x hx)
      exact DoubleCoset.mem_doubleCoset.mpr ⟨a, kh.le ha, b, kh.le hb, e⟩
    · intro g hg
      apply (local_criterion H K g).mpr
      intro h
      have ho : (h : G)⁻¹ * g ∉ H := by
        intro hh
        exact hg (by simpa using H.mul_mem h.property hh)
      obtain ⟨a, ha, b, hb, e⟩ := DoubleCoset.mem_doubleCoset.mp (p g hg _ ho)
      let s : H := h * ⟨a, kh.le ha⟩
      have se : g⁻¹ * (s : G) * g = b⁻¹ := by
        change g⁻¹ * ((h : G) * a) * g = b⁻¹
        calc
          _ = g⁻¹ * ((h : G) * (a * g * b)) * b⁻¹ := by group
          _ = _ := by rw [← e]; group
      refine ⟨⟨s, show g⁻¹ * (s : G) * g ∈ K from se ▸ K.inv_mem hb⟩, ?_⟩
      change ((h : G) * a)⁻¹ * (h : G) ∈ K
      simpa using K.inv_mem ha
  · rintro ⟨q, p⟩
    have rightmove (g : G) (hg : g ∉ H) (h : H) : ∃ a ∈ K, ∃ b ∈ K, g * h.val = a * g * b := by
      obtain ⟨s, hs⟩ := (local_criterion H K g⁻¹).mp (p _ (invout g hg)) h
      have hm := s.property
      change g⁻¹⁻¹ * (s.val : G) * g⁻¹ ∈ K at hm
      rw [inv_inv] at hm
      exact ⟨_, hm, _, hs, by group⟩
    intro g hg x hx
    obtain ⟨u, hu, v, hv, e⟩ := DoubleCoset.mem_doubleCoset.mp (q g hg x hx)
    obtain ⟨a, ha, b, hb, er⟩ := rightmove g hg ⟨v, hv⟩
    obtain ⟨c, hc, d, hd, el⟩ := rightmove g⁻¹ (invout g hg) ⟨(u*a)⁻¹, H.inv_mem (H.mul_mem hu (kh.le ha))⟩
    apply DoubleCoset.mem_doubleCoset.mpr
    refine ⟨d⁻¹, K.inv_mem hd, c⁻¹ * b, K.mul_mem (K.inv_mem hc) hb, ?_⟩
    change g * v = _ at er
    change g⁻¹ * (u*a)⁻¹ = _ at el
    calc
      x = u * (g*v) := by rw [e, mul_assoc]
      _ = ((u*a)*g)*b := by rw [er]; group
      _ = (g⁻¹ * (u*a)⁻¹)⁻¹*b := by group
      _ = _ := by rw [el]; group
