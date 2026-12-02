import OMAStatements.S_mo_266040

open Set Filter Topology OMA.S_mo_266040

namespace OMA.X_mo_266040

private theorem size_eq (G A : Type*) [Group G] [Fintype A] (n : ℕ) :
    alphabetSize G A n = Fintype.card A ^ n := by
  classical
  letI : TopologicalSpace A := ⊥
  have hcard : Fintype.card (Fin n → A) = Fintype.card A ^ n := by simp
  let code : (Fin n → A) ≃ Fin (Fintype.card A ^ n) :=
    (Fintype.equivFin _).trans (Equiv.cast (congrArg Fin hcard))
  have hadm : admitsEmbedding G A n (Fintype.card A ^ n) := by
    letI : TopologicalSpace (Fin (Fintype.card A ^ n)) := ⊥
    letI : DiscreteTopology A := ⟨rfl⟩
    letI : DiscreteTopology (Fin n → A) := inferInstance
    refine ⟨fun x j => code (fun i => x i j), ?_, ?_, by intros; rfl⟩
    · exact continuous_pi fun j =>
        continuous_of_discreteTopology.comp (continuous_pi fun i =>
          (continuous_apply j).comp (continuous_apply i))
    · intro x y h
      funext i j
      exact congrFun (code.injective (congrFun h j)) i
  have hlower (k : ℕ) (hk : admitsEmbedding G A n k) : Fintype.card A ^ n ≤ k := by
    obtain ⟨f, _, hinj, heq⟩ := hk
    let c (x : Fin n → A) : Fin k := f (fun i _ => x i) 1
    have hc : Function.Injective c := by
      intro x y h
      have hf (z : Fin n → A) (j : G) : f (fun i _ => z i) j = c z := by
        simpa [c] using (heq j (fun i _ => z i) j)
      have hseq : f (fun i _ => x i) = f (fun i _ => y i) := by
        funext j
        rw [hf, hf, h]
      funext i
      exact congrFun (congrFun (hinj hseq) i) (1 : G)
    simpa [hcard] using Fintype.card_le_of_injective c hc
  apply le_antisymm
  · exact Nat.sInf_le hadm
  · exact le_csInf ⟨_, hadm⟩ fun k hk => hlower k hk

end OMA.X_mo_266040

open OMA.X_mo_266040

theorem OMA.solution : type_of% @OMA.S_mo_266040.main := by
  intro G A _ _ _
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [size_eq, Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
