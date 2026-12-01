import OMAStatements.S_oeis_a289193
import Mathlib
open OMA.S_oeis_a289193 Finset
theorem OMA.solution : type_of% @OMA.S_oeis_a289193.main := by
  intro n
  generalize (Nat.nth Nat.Prime n)^3 = m
  change (reps m).card = countPairs m
  unfold countPairs
  apply Finset.card_bij (fun t _ => (t.1,t.2.1))
  · rintro ⟨a,b,c⟩ ht
    simp only [reps, mem_filter, mem_product, mem_range] at ht
    obtain ⟨⟨_,hb,_⟩,ha,hp,hc,hab,hbc,hs⟩ := ht
    simp only [mem_filter, mem_product, mem_range]
    have he : m-a-b=c := by omega
    exact ⟨⟨by omega,hb⟩,ha,hp,hab,by omega,he ▸ hc⟩
  · rintro ⟨a,b,c⟩ ht ⟨d,e,f⟩ hu h
    simp only [Prod.mk.injEq] at h ⊢
    simp only [reps, mem_filter] at ht hu
    obtain ⟨_,_,_,_,_,_,hs⟩ := ht
    obtain ⟨_,_,_,_,_,_,hr⟩ := hu
    exact ⟨h.1,h.2,by omega⟩
  · rintro ⟨a,b⟩ ht
    simp only [mem_filter, mem_product, mem_range] at ht
    obtain ⟨⟨ha,hb⟩,hp,hq,hab,hlt,hr⟩ := ht
    refine ⟨(a,b,m-a-b), ?_, rfl⟩
    simp only [reps, mem_filter, mem_product, mem_range]
    exact ⟨⟨by omega,hb,by omega⟩,hp,hq,hr,hab,by omega,by omega⟩
