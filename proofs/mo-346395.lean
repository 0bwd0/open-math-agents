import OMAStatements.S_mo_346395
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_346395.main := by
 classical
 intro k A _ _ _ _ G _ htop h0 m hm hend pairing I line left right
 obtain ⟨p,hp,rfl⟩ := line
 obtain ⟨f,hf,hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp G p).mp (by rw [htop]; trivial)
 have hn : f.support.Nonempty := by
   by_contra! h
   apply hp
   simpa [Finsupp.sum,h] using hs.symm
 let i := f.support.min' hn
 have hi : i ∈ f.support := Finset.min'_mem _ _
 have hfi := Finsupp.mem_support_iff.mp hi
 have him : i ≤ m := by
   by_contra! h
   have := hf i
   rw [hend i h] at this
   exact hfi this
 obtain ⟨y,hy,hnz⟩ := pairing i him _ (hf i) hfi
 have he : y*p = y*f i := by
   rw [← hs, Finsupp.sum, Finset.mul_sum]
   apply Finset.sum_eq_single i
   · intro j hj hji
     have hij : i ≤ j := Finset.min'_le _ _ hj
     have hh : y * f j ∈ G ((m-i)+j) := SetLike.mul_mem_graded hy (hf j)
     rw [hend _ (by omega)] at hh
     exact hh
   · exact fun h => (h hi).elim
 have ht : y*p ∈ G m := by
   rw [he]
   convert SetLike.mul_mem_graded hy (hf i) using 2 <;> omega
 have hline := left y p (Submodule.subset_span (Set.mem_singleton p))
 obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hline
 have hc0 : c ≠ 0 := by
   intro hh
   rw [hh,zero_smul,he] at hc
   exact hnz hc.symm
 apply Submodule.span_le.mpr
 intro x hx
 obtain rfl : x = p := hx
 have hh := (G m).smul_mem c⁻¹ ht
 rwa [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] at hh
