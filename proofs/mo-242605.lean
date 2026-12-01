import OMAStatements.S_mo_242605
import Mathlib
open Finset OMA.S_mo_242605
private theorem countSup (v u : Finset ℕ) (hu : u ⊆ v) (n : ℕ) : ((v.powersetCard n).filter fun s => u ⊆ s).card = if u.card ≤ n then (v.card-u.card).choose (n-u.card) else 0 := by
 split_ifs with h
 · rw [← card_sdiff_of_subset hu, ← card_powersetCard]
   apply card_bij (fun s _ => s \ u)
   · intro s hs
     obtain ⟨hs,hu'⟩ := mem_filter.mp hs
     obtain ⟨hv,hn⟩ := mem_powersetCard.mp hs
     exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left _ hv, by rw [card_sdiff_of_subset hu',hn]⟩
   · intro a ha b hb he
     simpa [sdiff_union_of_subset (mem_filter.mp ha).2, sdiff_union_of_subset (mem_filter.mp hb).2] using congrArg (· ∪ u) he
   · intro b hb
     obtain ⟨hb,hc⟩ := mem_powersetCard.mp hb
     have hd : Disjoint b u := disjoint_of_subset_left hb sdiff_disjoint
     refine ⟨b ∪ u, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hb.trans sdiff_subset) hu, ?_⟩, subset_union_right⟩, ?_⟩
     · rw [card_union_of_disjoint hd,hc]; omega
     · simp [union_sdiff_distrib,hd.sdiff_eq_left]
 · apply card_eq_zero.mpr
   apply eq_empty_iff_forall_notMem.mpr
   intro s hs
   have h1 := card_le_card (mem_filter.mp hs).2
   have h2 := (mem_powersetCard.mp (mem_filter.mp hs).1).2
   omega

theorem OMA.solution : type_of% @OMA.S_mo_242605.main := by
 intro p n k hp hk hkn
 classical
 let v := ground p
 let B := bad p k
 let A := v.powersetCard n
 have avoid (s : Finset ℕ) (hs : s ∈ A) : s ∈ selections p n k ↔ B.filter (· ⊆ s) = ∅ := by
   have hv := (mem_powersetCard.mp hs).1
   rw [eq_empty_iff_forall_notMem]
   simp only [selections,mem_filter, B,bad,mem_union,mem_powersetCard]
   constructor
   · rintro ⟨_,hc,hm⟩ e ⟨he,hes⟩
     rcases he with ⟨_,x,hx,y,hy,hxy,hh⟩ | ⟨⟨_,he⟩,hle⟩
     · exact hh (hc x (hes hx) y (hes hy) hxy)
     · exact (hm e ⟨hes,he⟩).not_ge hle
   · intro hh
     refine ⟨mem_powersetCard.mp hs, ?_, ?_⟩
     · intro x hx y hy hxy
       by_contra hn
       apply hh {x,y}
       have hsub : ({x,y} : Finset ℕ) ⊆ s := insert_subset hx (singleton_subset_iff.mpr hy)
       exact ⟨Or.inl ⟨⟨hsub.trans hv,card_pair hxy⟩,x,mem_insert_self ..,y,mem_insert_of_mem (mem_singleton_self y),hxy,hn⟩,hsub⟩
     · intro e he
       by_contra! h
       exact hh e ⟨Or.inr ⟨⟨he.1.trans hv,he.2⟩,h⟩,he.1⟩
 have sel : selections p n k = A.filter (fun s => B.filter (· ⊆ s) = ∅) := by
   ext s; rw [mem_filter]; constructor
   · intro h; have hs : s ∈ A := (mem_filter.mp h).1; exact ⟨hs,(avoid s hs).mp h⟩
   · rintro ⟨hs,h⟩; exact (avoid s hs).mpr h
 rw [sel,card_filter]; push_cast
 calc
   _ = ∑ s ∈ A, ∑ f ∈ B.powerset, (if f.biUnion id ⊆ s then (-1:ℤ)^f.card else 0) := by
     apply sum_congr rfl; intro s hs
     rw [← sum_filter]
     have eq : B.powerset.filter (fun f => f.biUnion id ⊆ s) = (B.filter (· ⊆ s)).powerset := by
       ext f
       simp only [mem_filter, mem_powerset]
       constructor
       · rintro ⟨hfB, hsub⟩
         have hall : ∀ e ∈ f, e ⊆ s := biUnion_subset.mp hsub
         exact fun e he => mem_filter.mpr ⟨hfB he, hall e he⟩
       · intro hf
         have hall : ∀ e ∈ f, e ⊆ s := fun e he => (mem_filter.mp (hf he)).2
         exact ⟨fun e he => (mem_filter.mp (hf he)).1, biUnion_subset.mpr hall⟩
     rw [eq,sum_powerset_neg_one_pow_card]
   _ = _ := by
     rw [sum_comm]; apply sum_congr rfl; intro f hf
     let u := f.biUnion id
     have hu : u ⊆ v := by
       intro x hx
       obtain ⟨e,he,hx⟩ := mem_biUnion.mp hx
       have he' := mem_powerset.mp hf he
       rcases mem_union.mp he' with h|h <;> exact (mem_powersetCard.mp (mem_filter.mp h).1).1 hx
     rw [← sum_filter,sum_const,nsmul_eq_mul,countSup v u hu]
     have hv : v.card = p-1 := by simp [v,ground]
     rw [hv]; change _ = (-1:ℤ)^f.card * _ * (if u.card ≤ n then 1 else 0)
     split_ifs <;> simp_all [u,mul_comm]
