import OMAStatements.S_arxiv_2609_31907
import Mathlib

namespace OMA.X_arxiv_2609_31907

variable {G : Type} [Group G]

private lemma cycle (a b c : G) (ha : b * c = a ^ 2) (hb : c * a = b ^ 2) (hc : a * b = c ^ 2) :
    a * (a * c * b) = (b * a * c) * a ∧ a * (b * a * c) = (c * b * a) * a ∧
      a * (c * b * a) = (a * c * b) * a := by
  constructor
  · calc
      a * (a * c * b) = a ^ 2 * c * b := by simp only [pow_two, mul_assoc]
      _ = b * c ^ 2 * b := by rw [← ha]; simp only [pow_two, mul_assoc]
      _ = b * a * b ^ 2 := by rw [← hc]; simp only [pow_two, mul_assoc]
      _ = (b * a * c) * a := by rw [← hb]; simp only [pow_two, mul_assoc]
  constructor
  · calc
      a * (b * a * c) = c ^ 2 * a * c := by rw [← hc]; simp only [pow_two, mul_assoc]
      _ = c * b ^ 2 * c := by rw [← hb]; simp only [pow_two, mul_assoc]
      _ = c * b * a ^ 2 := by rw [← ha]; simp only [pow_two, mul_assoc]
      _ = (c * b * a) * a := by simp only [pow_two, mul_assoc]
  · group

private lemma push_triple {a b c u v w q : G}
    (hb : b * u = v * b) (hc : c * v = w * c) (ha : a * w = q * a) :
    (a * c * b) * u = q * (a * c * b) := by
  calc
    _ = a * (c * (b * u)) := by simp only [pow_two, mul_assoc]
    _ = a * ((c * v) * b) := by rw [hb]; simp only [pow_two, mul_assoc]
    _ = (a * w) * c * b := by rw [hc]; simp only [pow_two, mul_assoc]
    _ = _ := by rw [ha]; simp only [pow_two, mul_assoc]

private lemma remaining {a b c : G} (ha : a ∈ Subgroup.center G) (h : b * c = a ^ 2) :
    b * c = c * b := by
  have ha' := Subgroup.pow_mem (Subgroup.center G) ha 2
  apply mul_left_cancel (a := b)
  calc
    b * (b * c) = b * a ^ 2 := by rw [h]
    _ = a ^ 2 * b := Subgroup.mem_center_iff.mp ha' b
    _ = b * (c * b) := by rw [← h]; simp only [pow_two, mul_assoc]

end OMA.X_arxiv_2609_31907

open OMA.X_arxiv_2609_31907

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31907.main := by
  intro G _ a b c ha hb hc hgen hmem
  let x := a * c * b
  let y := b * a * c
  let z := c * b * a
  let A : Set G := {a, b, c}
  let H := Subgroup.closure ({x, y, z} : Set G)
  change Subgroup.closure A = ⊤ at hgen
  change a ∈ H ∨ b ∈ H ∨ c ∈ H at hmem
  obtain ⟨ax, ay, az⟩ := cycle a b c ha hb hc
  obtain ⟨by', bz, bx⟩ := cycle b c a hb hc ha
  obtain ⟨cz, cx, cy⟩ := cycle c a b hc ha hb
  have hxy : x * y = y * x := push_triple by' cz ax
  have hxz : x * z = z * x := push_triple bz cx ay
  have hHx : H ≤ Subgroup.centralizer ({x} : Set G) := by
    change Subgroup.closure ({x, y, z} : Set G) ≤ _
    rw [Subgroup.closure_le]
    intro t ht
    apply Subgroup.mem_centralizer_iff.mpr
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst w
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · rfl
    · exact hxy
    · exact hxz
  have hstep (t : G) (ht : t ∈ A) : t * x = y * t ∧ t * y = z * t ∧ t * z = x * t := by
    simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨ax, ay, az⟩
    · exact ⟨bx, by', bz⟩
    · exact ⟨cx, cy, cz⟩
  obtain ⟨t, htA, htH⟩ : ∃ t : G, t ∈ A ∧ t ∈ H := by
    rcases hmem with h | h | h
    · exact ⟨a, by simp [A], h⟩
    · exact ⟨b, by simp [A], h⟩
    · exact ⟨c, by simp [A], h⟩
  have htx : x * t = t * x := Subgroup.mem_centralizer_iff.mp (hHx htH) x (by simp)
  have hEq : x = y := mul_right_cancel (htx.trans (hstep t htA).1)
  have hEq' : y = z := by
    refine mul_right_cancel (b := t) ?_
    calc
      _ = x * t := by rw [hEq]
      _ = t * y := by simpa [hEq] using htx
      _ = _ := (hstep t htA).2.1
  have hxc : x ∈ Subgroup.center G := by
    have hle : Subgroup.closure A ≤ Subgroup.centralizer ({x} : Set G) := by
      rw [Subgroup.closure_le]
      intro u hu
      have he : u * x = x * u := by simpa only [← hEq] using (hstep u hu).1
      exact Subgroup.mem_centralizer_iff.mpr (by simpa using he.symm)
    rw [hgen] at hle
    apply Subgroup.mem_center_iff.mpr
    intro u
    exact (Subgroup.mem_centralizer_iff.mp (hle (Subgroup.mem_top u)) x (by simp)).symm
  have hHc : H ≤ Subgroup.center G := by
    change Subgroup.closure ({x, y, z} : Set G) ≤ _
    rw [Subgroup.closure_le]
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact hxc
    · exact hEq ▸ hxc
    · exact (hEq.trans hEq') ▸ hxc
  have ab : a * b = b * a := by
    rcases hmem with h | h | h
    · exact (Subgroup.mem_center_iff.mp (hHc h) b).symm
    · exact Subgroup.mem_center_iff.mp (hHc h) a
    · exact remaining (hHc h) hc
  have bc : b * c = c * b := by
    rcases hmem with h | h | h
    · exact remaining (hHc h) ha
    · exact (Subgroup.mem_center_iff.mp (hHc h) c).symm
    · exact Subgroup.mem_center_iff.mp (hHc h) b
  have ca : c * a = a * c := by
    rcases hmem with h | h | h
    · exact Subgroup.mem_center_iff.mp (hHc h) c
    · exact remaining (hHc h) hb
    · exact (Subgroup.mem_center_iff.mp (hHc h) a).symm
  have hpair (u : G) (hu : u ∈ A) (v : G) (hv : v ∈ A) : u * v = v * u := by
    simp only [A, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | rfl | exact ab | exact ab.symm | exact bc | exact bc.symm | exact ca | exact ca.symm
  letI := Subgroup.isMulCommutative_closure hpair
  intro u v
  have hu : u ∈ Subgroup.closure A := hgen.symm ▸ Subgroup.mem_top u
  have hv : v ∈ Subgroup.closure A := hgen.symm ▸ Subgroup.mem_top v
  exact setLike_mul_comm hu hv
