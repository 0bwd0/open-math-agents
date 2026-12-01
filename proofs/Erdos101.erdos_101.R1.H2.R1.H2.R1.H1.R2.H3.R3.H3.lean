/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R3
import Mathlib

/-!
# Arbitrary-slope parallel-pencil cap for line-injective non-vertical triple systems
(`Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2.H3.R3.H3`)

For a finite point set `S ⊆ ℝ²` and a family `T` of triples `t = (t.1, t.2.1, t.2.2)` of points of
`S` such that `t ↦ line(t.1, t.2.1)` is injective on `T`, the number of triples whose first two points
have the same value of `φ x = x 1 - m * x 0` (i.e. lie on a line of slope `m`) is at most `S.card`.

The filtered triples are those for which `t.1` and `t.2.1` lie on a common line of slope `m`, and the
triple is non-vertical (`t.1 0 ≠ t.2.1 0`). We show that the first projection `t ↦ t.1` is injective
on them: if two such triples share their first point `p`, then the two difference vectors
`t.2.1 -ᵥ p` and `t'.2.1 -ᵥ p` both lie in the kernel of the (nonzero) linear functional
`v ↦ v 1 - m * v 0`, a one-dimensional space; non-verticality makes them nonzero, so they are
parallel, and the two lines through `p` coincide — contradicting line-injectivity. Hence
`#(T.filter _) ≤ #S`.
-/

open EuclideanGeometry
open scoped Classical EuclideanGeometry

namespace MBimrose101

/-- Two points `q₁, q₂` that have the same value of `φ x = x 1 - m * x 0` as `p` and are not
vertically above `p` (i.e. `p 0 ≠ qᵢ 0`) lie on one and the same line through `p`: the difference
vectors `qᵢ -ᵥ p` are parallel because they both satisfy `v 1 = m * v 0`. -/
theorem line_eq_of_slope_eq {m : ℝ} {p q₁ q₂ : ℝ²}
    (h1 : q₁ 1 - m * q₁ 0 = p 1 - m * p 0)
    (h2 : q₂ 1 - m * q₂ 0 = p 1 - m * p 0)
    (hp1 : p 0 ≠ q₁ 0) (hp2 : p 0 ≠ q₂ 0) :
    line[ℝ, p, q₁] = line[ℝ, p, q₂] := by
  classical
  have hq₁0 : q₁ 0 - p 0 ≠ 0 := by
    intro h
    exact hp1 (by linarith)
  have hq₂0 : q₂ 0 - p 0 ≠ 0 := by
    intro h
    exact hp2 (by linarith)
  set c : ℝ := (q₂ 0 - p 0) / (q₁ 0 - p 0) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact div_ne_zero hq₂0 hq₁0
  have hc₁ : c * (q₁ 0 - p 0) = q₂ 0 - p 0 := by
    rw [hc]
    exact div_mul_cancel₀ _ hq₁0
  -- the two slope equations in "difference" form
  have e1 : q₁ 1 - p 1 = m * (q₁ 0 - p 0) := by linarith
  have e2 : q₂ 1 - p 1 = m * (q₂ 0 - p 0) := by linarith
  have hc₂ : c * (q₁ 1 - p 1) = q₂ 1 - p 1 := by
    rw [e1, e2]
    calc c * (m * (q₁ 0 - p 0)) = m * (c * (q₁ 0 - p 0)) := by ring
      _ = m * (q₂ 0 - p 0) := by rw [hc₁]
  -- the difference vectors are parallel
  have hD : ∀ i : Fin 2, (q₂ -ᵥ p) i = c * ((q₁ -ᵥ p) i) := by
    intro i
    fin_cases i
    · show q₂ 0 - p 0 = c * (q₁ 0 - p 0)
      rw [hc₁]
    · show q₂ 1 - p 1 = c * (q₁ 1 - p 1)
      rw [hc₂]
  have hD₁ : q₂ -ᵥ p = c • (q₁ -ᵥ p) := by
    ext i
    simpa using hD i
  have hD₂ : q₁ -ᵥ p = c⁻¹ • (q₂ -ᵥ p) := by
    rw [hD₁, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  -- both points lie on the other line, so the two lines coincide
  have hq₂ : q₂ ∈ line[ℝ, p, q₁] := by
    have h := smul_vsub_vadd_mem_affineSpan_pair (k := ℝ) c p q₁
    rwa [← hD₁, vsub_vadd] at h
  have hq₁ : q₁ ∈ line[ℝ, p, q₂] := by
    have h := smul_vsub_vadd_mem_affineSpan_pair (k := ℝ) c⁻¹ p q₂
    rwa [← hD₂, vsub_vadd] at h
  exact le_antisymm
    (affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ p q₂) hq₁)
    (affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair ℝ p q₁) hq₂)

end MBimrose101

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R3.H3 := by
  intro m S T hinj hne
  classical
  -- the first projection is injective on the filtered family
  refine Finset.card_le_card_of_injOn (fun t : S × S × S => ((t.1 : S) : ℝ²)) ?_ ?_
  · intro t _
    exact (t.1).2
  · intro t ht t' ht' hfst
    obtain ⟨htT, htφ⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht'T, ht'φ⟩ := Finset.mem_filter.mp ht'
    have hfst' : (t.1 : ℝ²) = (t'.1 : ℝ²) := hfst
    have hp1 : (t.1 : ℝ²) 0 ≠ (t.2.1 : ℝ²) 0 := hne t htT
    have hp2 : (t.1 : ℝ²) 0 ≠ (t'.2.1 : ℝ²) 0 := by
      rw [hfst']
      exact hne t' ht'T
    have hφ2 : (t'.2.1 : ℝ²) 1 - m * (t'.2.1 : ℝ²) 0 =
        (t.1 : ℝ²) 1 - m * (t.1 : ℝ²) 0 := by
      rw [hfst']
      exact ht'φ.symm
    have hline : line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] =
        line[ℝ, (t'.1 : ℝ²), (t'.2.1 : ℝ²)] := by
      have hA : line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] =
          line[ℝ, (t.1 : ℝ²), (t'.2.1 : ℝ²)] :=
        MBimrose101.line_eq_of_slope_eq (m := m) (p := (t.1 : ℝ²))
          (q₁ := (t.2.1 : ℝ²)) (q₂ := (t'.2.1 : ℝ²)) htφ.symm hφ2 hp1 hp2
      have hB : line[ℝ, (t.1 : ℝ²), (t'.2.1 : ℝ²)] =
          line[ℝ, (t'.1 : ℝ²), (t'.2.1 : ℝ²)] :=
        congrArg (fun z : ℝ² => line[ℝ, z, (t'.2.1 : ℝ²)]) hfst'
      exact hA.trans hB
    exact hinj htT ht'T hline
