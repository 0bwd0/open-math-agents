import OMAStatements.S_mo_235694
import Mathlib

private structure DiscR where
  val : ℝ

private instance : TopologicalSpace DiscR := ⊥

private instance : DiscreteTopology DiscR := ⟨rfl⟩

private instance : LocallyCompactSpace DiscR where
  local_compact_nhds x n hn :=
    ⟨{x}, by simp [nhds_discrete], by simpa using mem_of_mem_nhds hn, isCompact_singleton⟩

private def heisMul (a b : ℝ × DiscR × DiscR) : ℝ × DiscR × DiscR :=
  (a.1 + b.1, ⟨a.2.1.val + b.2.1.val⟩, ⟨a.2.2.val + b.2.2.val + a.1 * b.2.1.val⟩)

private def heisOne : ℝ × DiscR × DiscR := (0, ⟨0⟩, ⟨0⟩)

private def heisInv (a : ℝ × DiscR × DiscR) : ℝ × DiscR × DiscR :=
  (-a.1, ⟨-a.2.1.val⟩, ⟨-a.2.2.val + a.1 * a.2.1.val⟩)

private instance heisGroup : Group (ℝ × DiscR × DiscR) where
  mul := heisMul
  one := heisOne
  inv := heisInv
  mul_assoc a b c := by
    show heisMul (heisMul a b) c = heisMul a (heisMul b c)
    simp only [heisMul, Prod.mk.injEq, DiscR.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  one_mul a := by
    show heisMul heisOne a = a
    rcases a with ⟨x, ⟨y⟩, ⟨z⟩⟩
    simp only [heisMul, heisOne, Prod.mk.injEq, DiscR.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  mul_one a := by
    show heisMul a heisOne = a
    rcases a with ⟨x, ⟨y⟩, ⟨z⟩⟩
    simp only [heisMul, heisOne, Prod.mk.injEq, DiscR.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  inv_mul_cancel a := by
    show heisMul (heisInv a) a = heisOne
    simp only [heisMul, heisInv, heisOne, Prod.mk.injEq, DiscR.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩

private lemma not_continuous_mk : ¬ Continuous (DiscR.mk : ℝ → DiscR) := by
  intro h
  have hopen : IsOpen ((DiscR.mk : ℝ → DiscR) ⁻¹' {⟨0⟩}) :=
    h.isOpen_preimage {⟨0⟩} (isOpen_discrete _)
  have hpre : (DiscR.mk : ℝ → DiscR) ⁻¹' {⟨0⟩} = ({0} : Set ℝ) := by
    ext x
    simp
  rw [hpre, Metric.isOpen_singleton_iff] at hopen
  obtain ⟨ε, hε, hball⟩ := hopen
  have h0 : ε / 2 = 0 := hball (ε / 2) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_235694.main := by
  refine ⟨ℝ × DiscR × DiscR, heisGroup, inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro a
    let g : DiscR × DiscR → DiscR × DiscR :=
      fun q => (⟨a.2.1.val + q.1.val⟩, ⟨a.2.2.val + q.2.val + a.1 * q.1.val⟩)
    have hg : Continuous g := continuous_of_discreteTopology
    change Continuous (fun p : ℝ × DiscR × DiscR => (a.1 + p.1, g p.2))
    exact (continuous_const.add continuous_fst).prodMk (hg.comp continuous_snd)
  · refine ⟨(0, ⟨1⟩, ⟨0⟩), ?_⟩
    intro h
    apply not_continuous_mk
    have hcomp : Continuous (fun x : ℝ =>
        (heisMul (x, ⟨0⟩, ⟨0⟩) (0, ⟨1⟩, ⟨0⟩)).2.2) :=
      continuous_snd.comp (continuous_snd.comp (h.comp (continuous_id.prodMk continuous_const)))
    have heq : (fun x : ℝ => (heisMul (x, ⟨0⟩, ⟨0⟩) (0, ⟨1⟩, ⟨0⟩)).2.2) = DiscR.mk := by
      funext x
      simp [heisMul]
    rwa [heq] at hcomp
  · intro h
    apply not_continuous_mk
    have hcomp : Continuous (fun x : ℝ => (heisInv (x, ⟨1⟩, ⟨0⟩)).2.2) :=
      continuous_snd.comp (continuous_snd.comp (h.comp (continuous_id.prodMk continuous_const)))
    have heq : (fun x : ℝ => (heisInv (x, ⟨1⟩, ⟨0⟩)).2.2) = DiscR.mk := by
      funext x
      simp [heisInv]
    rwa [heq] at hcomp
