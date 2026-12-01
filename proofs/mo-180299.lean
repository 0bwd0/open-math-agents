import OMAStatements.S_mo_180299
import Mathlib
open OMA.S_mo_180299
namespace OMA.S_mo_180299
private def vx (b p : ℕ) : Fin 20 := ⟨(5*b+p)%20, by omega⟩
private def G (v : Fin 20) : List (Fin 20) :=
 let b := v.val / 5
 let p := v.val % 5
 if p < 2 then [vx b 2, vx b 3, vx b 4] else [vx b 0, vx b 1, vx (b+p-1) (6-p)]
private def rot (v : Fin 20) : Fin 20 :=
 let p := v.val % 5
 vx (v.val/5+1) (if v.val/5 = 3 ∧ p < 2 then 1-p else p)
private def candidates {n : ℕ} (g : Graph n) : ℕ → List (Fin n) → List (List (Fin n × Fin n))
 | 0, [] => [[]]
 | 0, _::_ => []
 | _+1, [] => [[]]
 | k+1, v::t => ((g v).filter (fun w => t.contains w)).flatMap fun w =>
     (candidates g k (t.erase w)).map ((v,w) :: ·)
private def partner {n : ℕ} (ps : List (Fin n × Fin n)) (v : Fin n) : Fin n :=
 match ps with
 | [] => v
 | (a,b)::t => if v=a then b else if v=b then a else partner t v
private theorem complete {n : ℕ} (g : Graph n) (f : Fin n → Fin n) (hf : matching g f) (hne : ∀ v, f v ≠ v) (k : ℕ) (t : List (Fin n)) (hl : t.length ≤ k) (hd : t.Nodup) (hc : ∀ v ∈ t, f v ∈ t) : ∃ ps ∈ candidates g k t, ∀ v ∈ t, partner ps v = f v := by
 induction k generalizing t with
 | zero => have ht : t = [] := List.length_eq_zero_iff.mp (by omega); subst t; exact ⟨[], by simp [candidates], by simp⟩
 | succ k ih =>
   cases t with
   | nil => exact ⟨[], by simp [candidates], by simp⟩
   | cons a l =>
     have hw : f a ∈ l := by simpa [hne a] using hc a (by simp)
     have hn := List.nodup_cons.mp hd
     have hsub (x) : x ∈ l.erase (f a) ↔ x ≠ f a ∧ x ∈ l := by rw [hn.2.mem_erase_iff]
     have hcl (x) (hx : x ∈ l.erase (f a)) : f x ∈ l.erase (f a) := by
       obtain ⟨hxw,hxl⟩ := (hsub x).mp hx
       apply (hsub _).mpr
       have hxa : x ≠ a := fun e => hn.1 (e ▸ hxl)
       have h1 : f x ≠ f a := fun e => hxa (by simpa [(hf x).2,(hf a).2] using congrArg f e)
       have h2 : f x ≠ a := fun e => hxw (by simpa [(hf x).2] using congrArg f e)
       exact ⟨h1, by simpa [h2] using hc x (List.mem_cons_of_mem _ hxl)⟩
     obtain ⟨ps,hps,hp⟩ := ih (l.erase (f a)) (by have := List.length_erase_le (a := f a) (l := l); simp at hl; omega) (hn.2.erase _) hcl
     refine ⟨(a,f a)::ps, List.mem_flatMap.mpr ⟨f a, by simp [(hf a).1,hw], List.mem_map.mpr ⟨ps,hps,rfl⟩⟩, ?_⟩
     intro x hx
     by_cases e : x=a
     · simp [partner,e]
     by_cases e' : x=f a
     · simp [partner,e',hne a,(hf a).2]
     · simpa [partner,e,e'] using hp x ((hsub x).mpr ⟨e',by simpa [e] using hx⟩)
end OMA.S_mo_180299
open OMA.S_mo_180299
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_180299.main := by
 refine ⟨20,G,by decide,by decide,by decide,by decide,by decide,by decide,?_,?_,rot,8,by decide,by decide,by decide,?_⟩
 · let f := partner ((candidates G 20 (List.finRange 20)).head! )
   exact ⟨f, by dsimp [f,matching]; decide⟩
 · intro f hf
   have hne : ∀ x, f x ≠ x := by
     have hl : ∀ v, v ∉ G v := by decide
     intro x e; apply hl x; simpa only [e] using (hf x).1
   obtain ⟨ps,hm,h⟩ := complete G f hf hne 20 (List.finRange 20) (by simp) (List.nodup_finRange _) (by simp)
   have hpf : partner ps = f := funext fun v => h v (List.mem_finRange v)
   have ok : ∀ p ∈ candidates G 20 (List.finRange 20), spans (fun v => (G v).erase (partner p v)) (List.finRange 20) = true := by decide
   simpa [hpf] using ok ps hm
 · intro j hj hj'; interval_cases j <;> decide
