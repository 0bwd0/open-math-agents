import OMAStatements.S_mo_420480
import Mathlib
open OMA.S_mo_420480
private theorem map_eval {Y H : Type*} [Group H] (f : Option Y → H) (w : FreeGroup Y) :
    FreeGroup.lift f (FreeGroup.map some w) = FreeGroup.lift (fun i => f (some i)) w := by
  have h : (FreeGroup.lift f).comp (FreeGroup.map some) = FreeGroup.lift (fun i => f (some i)) := by
    ext i
    simp
  exact DFunLike.congr_fun h w
private theorem mk_eval {Y : Type*} (R : List (FreeGroup Y)) :
    FreeGroup.lift (PresentedGroup.of : Y → G R) = PresentedGroup.mk {r | r ∈ R} := by
  ext i
  simp [PresentedGroup.of]
private theorem named {Y : Type*} (R : List (FreeGroup Y)) (w : FreeGroup Y) :
    (PresentedGroup.of none : G (enlarged R w)) = 1 ↔ PresentedGroup.mk {r | r ∈ R} w = 1 := by
  let S := enlarged R w
  let a : Option Y → G S := PresentedGroup.of
  let q := PresentedGroup.mk {r | r ∈ R}
  let f : Option Y → G R := fun i => i.elim (q w) PresentedGroup.of
  have hf : ∀ r ∈ ({r | r ∈ S} : Set _), FreeGroup.lift f r = 1 := by
    intro r hr
    change r ∈ enlarged R w at hr
    rcases List.mem_cons.mp hr with h | h
    · subst r
      simp [map_eval, f, mk_eval, q]
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      rw [map_eval]
      change FreeGroup.lift (PresentedGroup.of : Y → G R) v = 1
      rw [mk_eval]
      exact PresentedGroup.one_of_mem hv
  have hn : a none = FreeGroup.lift (fun i => a (some i)) w := by
    have hr : FreeGroup.of (none : Option Y) * (FreeGroup.map some w)⁻¹ ∈ S := List.mem_cons_self
    have h := PresentedGroup.one_of_mem (rels := {r | r ∈ S}) hr
    rw [← mk_eval S] at h
    simpa [map_eval, a, mul_inv_eq_one] using h
  have ha : ∀ r ∈ ({r | r ∈ R} : Set _), FreeGroup.lift (fun i => a (some i)) r = 1 := by
    intro r hr
    rw [← map_eval]
    change FreeGroup.lift (PresentedGroup.of : Option Y → G S) _ = 1
    rw [mk_eval]
    apply PresentedGroup.one_of_mem
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
  constructor
  · intro h
    have h' := congrArg (PresentedGroup.toGroup hf) h
    simpa [PresentedGroup.toGroup.of, f, q] using h'
  · intro h
    change a none = 1
    rw [hn]
    have he : (PresentedGroup.toGroup ha).comp q = FreeGroup.lift (fun i => a (some i)) := by
      ext i
      change (PresentedGroup.toGroup ha) (PresentedGroup.mk {r | r ∈ R} (FreeGroup.of i)) = a (some i)
      rw [show PresentedGroup.mk {r | r ∈ R} (FreeGroup.of i) = PresentedGroup.of i by rfl]
      exact PresentedGroup.toGroup.of ha
    rw [← he, MonoidHom.comp_apply, show q w = 1 from h, map_one]

theorem OMA.solution : type_of% @OMA.S_mo_420480.main := by
  classical
  intro Y _ _ R w
  let a : Option Y → G (enlarged R w) := PresentedGroup.of
  constructor
  · intro hw
    let b : Option Y → Bool := fun i => decide (a i = 1)
    have hb (i : Option Y) : b i = true ↔ a i = 1 := by simp [b]
    refine ⟨b, ?_, fun g x y => g = 1 ∧ x = y, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h : a none ≠ 1 := fun h => hw ((named R w).mp h)
      simp [b,h]
    · intro g
      exact ⟨fun _ _ _ h k => h.2.symm.trans k.2, fun _ _ _ h k => h.2.trans k.2.symm⟩
    · simp
    · intro g x y
      simp [eq_comm (a := x) (b := y)]
    · rintro g h x y z ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
      simp
    · intro i x y
      simp [testEdge, hb, a]
    · intro g x y
      constructor
      · rintro ⟨rfl,rfl⟩
        exact Path.nil _
      · intro h
        induction h with
        | nil => simp
        | pos i _ e ih =>
          obtain ⟨hg,hxy⟩ := ih
          exact ⟨by rw [show PresentedGroup.of i = 1 from (hb i).mp e.1,hg,one_mul],hxy.trans e.2⟩
        | neg i _ e ih =>
          obtain ⟨hg,hxy⟩ := ih
          exact ⟨by rw [show PresentedGroup.of i = 1 from (hb i).mp e.1,hg,inv_one,one_mul],hxy.trans e.2.symm⟩
  · rintro ⟨b,hb,p,_,hid,_,_,he,_⟩ hw
    have h := (he none 0 0).mp (by rw [(named R w).mpr hw]; exact (hid 0 0).mpr rfl)
    have := h.1
    simp_all
