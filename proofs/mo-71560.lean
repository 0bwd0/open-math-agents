import OMAStatements.S_mo_71560
import Mathlib
open OMA.S_mo_71560
local instance : TopologicalSpace H := ⊥
local instance : DiscreteTopology H := ⟨rfl⟩
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_71560.main) := by
  intro hyp
  let a : H → ℝ × H → ℝ × H := fun g p => (p.1,g*p.2)
  have hc : Continuous (fun q : H × (ℝ × H) => a q.1 q.2) := by
    have hm : Continuous (fun z : H × H => z.1*z.2) := continuous_of_discreteTopology
    exact continuous_snd.fst.prodMk (hm.comp (continuous_fst.prodMk continuous_snd.snd))
  obtain ⟨ρ, hr⟩ := hyp a hc (by simp [a]) (by simp [a,mul_assoc]) (by simp [a]) (by simp [a,mul_assoc])
  let g : H := Equiv.swap 0 1
  let k : H := Equiv.swap 1 2
  have he := congrArg Prod.snd (hr g (0,1))
  have hg : g = (ρ g : H) := by simpa [a] using he
  have hz := (Subgroup.mem_center_iff.mp (ρ g).property) k
  rw [← hg] at hz
  have hn : k*g ≠ g*k := by decide
  exact hn hz
