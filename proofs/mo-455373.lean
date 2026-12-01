import OMAStatements.S_mo_455373
import Mathlib
open OMA.S_mo_455373
private def distrib {α} (x : L (L α)) : L (L α) := lm (fun a => (a, x.2.map Prod.fst)) x.1
private theorem suffmap {α β} (f : α → β) (l : List α) : suffix (l.map f) = (suffix l).map (lm f) := by
 induction l with
 | nil => rfl
 | cons a l ih => simp [suffix, lm, ih]
private def listLaw : Mixed L (@lm) (@one) (@join) where
 law := distrib
 natural := by intros; simp [distrib,lm,List.map_map,Function.comp_def]
 unitLaw := by intro α x; cases x; simp [distrib,lm,one,List.map_map,Function.comp_def]
 multLaw := by intro α x; simp [distrib,lm,join,List.map_map,Function.comp_def,List.map_append,List.map_flatMap,List.flatMap_map]
 counit := by intros; simp [distrib,lm,List.map_map,Function.comp_def]
 comult := by intro α x; simp [distrib,lm,dup,List.map_map,Function.comp_def,suffmap]

private abbrev Law := Mixed P (@pm) (@po) (@pj)
private def U : P Bool := ⟨Set.univ, Set.univ_nonempty⟩
private def twoB : L (P Bool) := (U,[U])
private def oneB : L (P Bool) := one U
private lemma collapse (s : P Bool) : pm (fun _ => false) s = po false := by
 apply Subtype.ext
 exact Set.Nonempty.image_const s.property false
private lemma lenLaw (d : Law) (x : L (P Bool)) (v : L Bool) (hv : v ∈ (d.law x).val) : v.2.length = x.2.length := by
 let c := fun _ : Bool => false
 have eq : lm (pm c) x = lm po (lm (fun _ => false) x) := by simp [lm,List.map_map,Function.comp_def,c,collapse]
 have h := d.natural c x
 rw [eq,d.unitLaw] at h
 have mem : lm c v ∈ (pm (lm c) (d.law x)).val := ⟨_,hv,rfl⟩
 rw [h] at mem
 have e : lm c v = lm (fun _ => false) x := mem
 simpa [lm] using congrArg (fun z : L Bool => z.2.length) e
private def twist (z : L Bool) : L Bool := if z.2 = [] then (!z.1, []) else z
private lemma twotwist (d : Law) : pm twist (d.law twoB) = d.law twoB := by
 apply Subtype.ext
 apply Set.EqOn.image_eq_self
 intro v hv
 have h := lenLaw d twoB v hv
 have hn : v.2 ≠ [] := by intro e; simp [twoB,e] at h
 simp [twist,hn]
private lemma onetwist (d : Law) : pm twist (d.law oneB) = d.law oneB := by
 have iffmem (v : L Bool) : v ∈ (d.law oneB).val ↔ v.2 = [] := by
  constructor
  · intro h; simpa [oneB,one] using lenLaw d oneB v h
  · intro h
    have m : v.1 ∈ (pm Prod.fst (d.law oneB)).val := by rw [d.counit]; trivial
    obtain ⟨w,hw,he⟩ := m
    have h' : w.2 = [] := by simpa [oneB,one] using lenLaw d oneB w hw
    rwa [show v = w by exact Prod.ext he.symm (h.trans h'.symm)]
 apply Subtype.ext
 ext v
 change (∃ z ∈ (d.law oneB).val, twist z = v) ↔ _
 constructor
 · rintro ⟨z,hz,rfl⟩; simp [iffmem,twist,(iffmem z).mp hz]
 · intro hv
   have hh := (iffmem v).mp hv
   refine ⟨(!v.1,[]), (iffmem _).mpr rfl, ?_⟩
   cases v; simp_all [twist]
private lemma impossible (d : Law) : False := by
 let y := lm d.law (dup twoB)
 have ey : lm (pm twist) y = y := by change (pm twist (d.law twoB),[pm twist (d.law oneB)]) = _; rw [twotwist,onetwist]; rfl
 have invariant := d.natural twist y
 rw [ey] at invariant
 obtain ⟨v,hv⟩ := (d.law twoB).property
 have hlen := lenLaw d twoB v hv
 obtain ⟨a,t⟩ := v
 obtain ⟨b,rfl⟩ : ∃ b, t = [b] := List.length_eq_one_iff.mp hlen
 have hdup : dup (a,[b]) ∈ (d.law y).val := by change _ ∈ (d.law (lm d.law (dup twoB))).val; rw [← d.comult]; exact ⟨_,hv,rfl⟩
 have bad : lm twist (dup (a,[b])) ∈ (pm (lm twist) (d.law y)).val := ⟨_,hdup,rfl⟩
 rw [invariant] at bad
 change _ ∈ (d.law (lm d.law (dup twoB))).val at bad
 rw [← d.comult] at bad
 obtain ⟨w,hw,e⟩ := bad
 have ew := congrArg Prod.fst e
 change w = (a,[b]) at ew
 subst w
 cases b <;> simp [dup,suffix,lm,twist] at e

theorem OMA.solution : type_of% @OMA.S_mo_455373.main := by
 exact ⟨⟨listLaw⟩, fun ⟨d⟩ => impossible d⟩
