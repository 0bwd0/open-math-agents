import OMAStatements.S_mo_349714
import Mathlib
open OMA.S_mo_349714
universe u
private structure Test (G : Type u) [Group G] (h : ℕ) where
  Q : Type u
  [grp : Group Q]
  [fin : Finite Q]
  map : G →* Q
  s : Series Q h
  nil : ∀ i < h, Group.IsNilpotent (s.Factor i)
private instance Test.grpInst {G : Type u} [Group G] {h : ℕ} (t : Test G h) : Group t.Q := t.grp
private instance Test.finInst {G : Type u} [Group G] {h : ℕ} (t : Test G h) : Finite t.Q := t.fin
theorem OMA.solution : type_of% @OMA.S_mo_349714.main := by
  intro G _ h res bound
  classical
  let L (i : ℕ) : Subgroup G := { carrier := {x | ∀ t : Test G h, t.map x ∈ t.s.layer i}, one_mem' := by intro t; simp, mul_mem' := by intro x y hx hy t; simpa using (t.s.layer i).mul_mem (hx t) (hy t), inv_mem' := by intro x hx t; simpa using (t.s.layer i).inv_mem (hx t) }
  have charL (i) : (L i).Characteristic := by
    constructor
    intro e
    ext x
    change (∀ t : Test G h, t.map (e x) ∈ t.s.layer i) ↔ ∀ t : Test G h, t.map x ∈ t.s.layer i
    constructor
    · intro H t
      simpa using H {t with map := t.map.comp e.symm.toMonoidHom}
    · intro H t
      exact H {t with map := t.map.comp e.toMonoidHom}
  have lastL : L h = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    change x = 1
    by_contra hn
    obtain ⟨N, inst, hN, hf, _⟩ := res x hn
    obtain ⟨_, a, ha⟩ := bound N hf
    let t : Test G h := { Q := G ⧸ N, fin := hf, map := QuotientGroup.mk' N, s := a, nil := ha }
    have H := hx t
    rw [t.s.last] at H
    exact hN ((QuotientGroup.eq_one_iff x).mp H)
  let s : Series G h := {
    layer := L
    normal := fun i => by letI := charL i; infer_instance
    last := lastL
    first := by apply top_unique; intro x _ t; rw [t.s.first]; trivial
    down := by intro i hi x hx t; exact t.s.down i hi (hx t) }
  refine ⟨s, charL, ?_⟩
  intro i hi z
  letI := s.normal (i+1)
  induction z using QuotientGroup.induction_on with
  | _ x =>
    intro hn
    have bad : ¬ ∀ t : Test G h, t.map x.val ∈ t.s.layer (i+1) := fun H => hn ((QuotientGroup.eq_one_iff x).2 H)
    push_neg at bad
    obtain ⟨t, ht⟩ := bad
    letI := t.s.normal (i+1)
    let f : s.layer i →* t.s.layer i := (t.map.comp (s.layer i).subtype).codRestrict _ (fun y => y.property t)
    let g := (QuotientGroup.mk' ((t.s.layer (i+1)).subgroupOf (t.s.layer i))).comp f
    let F := QuotientGroup.lift ((s.layer (i+1)).subgroupOf (s.layer i)) g (by intro y hy; exact (QuotientGroup.eq_one_iff (f y)).2 (hy t))
    exact ⟨t.s.Factor i, inferInstance, by unfold Series.Factor; infer_instance, t.nil i hi, F, fun H => ht ((QuotientGroup.eq_one_iff (f x)).1 H)⟩
