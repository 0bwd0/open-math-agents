import OMAStatements.S_mo_98861
import Mathlib

namespace OMA.P988

open OMA.S_mo_98861

theorem wap_mono {k N M : ℕ} {c : ℕ → Bool} (h : HasMonoWAP k N c) (hNM : N ≤ M) :
    HasMonoWAP k M c := by
  obtain ⟨x, d, b, hx, h1, h2⟩ := h
  exact ⟨x, d, b, hx, fun i => ⟨(h1 i).1, (h1 i).2.1.trans hNM, (h1 i).2.2⟩, h2⟩

theorem wap_open (k N : ℕ) : IsOpen {c : ℕ → Bool | HasMonoWAP k N c} := by
  rw [isOpen_iff_forall_mem_open]
  intro c hc
  obtain ⟨x, d, b, hx, h1, h2⟩ := hc
  refine ⟨{c' : ℕ → Bool | ∀ i : Fin k, c' (x i) = b}, ?_, ?_, ?_⟩
  · intro c' hc'
    exact ⟨x, d, b, hx, fun i => ⟨(h1 i).1, (h1 i).2.1, hc' i⟩, h2⟩
  · have : {c' : ℕ → Bool | ∀ i : Fin k, c' (x i) = b} =
        ⋂ i : Fin k, (fun c' : ℕ → Bool => c' (x i)) ⁻¹' {b} := by
      ext c'
      simp
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_discrete {b}).preimage (continuous_apply (x i))
  · intro i
    exact (h1 i).2.2

theorem vdw (k : ℕ) : ∃ N0 : ℕ, ∀ c : ℕ → Bool, HasMonoWAP k N0 c := by
  by_contra hcon
  push Not at hcon
  let t : ℕ → Set (ℕ → Bool) := fun N => {c | ¬ HasMonoWAP k N c}
  have htd : ∀ i, t (i + 1) ⊆ t i := by
    intro i c hc h
    exact hc (wap_mono h (Nat.le_succ i))
  have htn : ∀ i, (t i).Nonempty := fun i => hcon i
  have htcl : ∀ i, IsClosed (t i) := fun i => (wap_open k i).isClosed_compl
  have ht0 : IsCompact (t 0) := (htcl 0).isCompact
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
    ht0 htcl
  rw [Set.mem_iInter] at hc
  obtain ⟨a, ha, b, col, h⟩ :=
    Combinatorics.exists_mono_homothetic_copy (Finset.range k) (fun n => c (n + 1))
  apply hc (a * k + b + 1)
  refine ⟨fun i => a * (i : ℕ) + b + 1, a, col, ?_, ?_, ?_⟩
  · intro i j hij
    have hij' : (i : ℕ) < j := hij
    have : a * (i : ℕ) < a * j := Nat.mul_lt_mul_of_pos_left hij' ha
    dsimp
    omega
  · intro i
    refine ⟨by dsimp only; omega, ?_, ?_⟩
    · have : a * (i : ℕ) ≤ a * k := Nat.mul_le_mul_left a i.2.le
      dsimp only
      omega
    · have := h i (Finset.mem_range.2 i.2)
      simpa [smul_eq_mul] using this
  · intro i j hji
    right
    dsimp only
    rw [hji, Nat.mul_succ]
    omega

end OMA.P988

theorem OMA.solution : type_of% @OMA.S_mo_98861.main := by
  intro k t _ _
  obtain ⟨N0, hN0⟩ := OMA.P988.vdw k
  refine ⟨N0, fun N color b hno => ?_⟩
  have hN : N < N0 := by
    by_contra hge
    exact hno (OMA.P988.wap_mono (hN0 color) (Nat.le_of_not_lt hge))
  calc (OMA.S_mo_98861.starts N t color b).card ≤ (Finset.Icc 1 N).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ N0 := by simp; omega
