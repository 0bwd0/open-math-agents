import OMAStatements.S_mo_368287
import Mathlib
open OMA.S_mo_368287
private def sp {n : ℕ} (xs : List (Vec n)) := Submodule.span ℝ (realVec '' {x | x ∈ xs})
private lemma sp_cons {n} (x : Vec n) (ys) : sp (x :: ys) = ℝ ∙ realVec x ⊔ sp ys := by
  unfold sp
  rw [show {z | z ∈ x :: ys} = insert x {z | z ∈ ys} by ext; simp, Set.image_insert_eq, Submodule.span_insert]
private noncomputable def proj {n} (x : Vec n) (j : Fin n) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun y := fun k => (realVec x j) * y k - y j * realVec x k
  map_add' := by intros; ext; simp; ring
  map_smul' := by intros; ext; simp; ring
private lemma proj_cast {n} (x y : Vec n) (j) : proj x j (realVec y) = realVec (reduceAt x j y) := by ext; simp [proj, realVec, reduceAt]
private lemma sp_map {n} (x : Vec n) (j) (ys) : sp (ys.map (reduceAt x j)) = (sp ys).map (proj x j) := by
  unfold sp
  rw [Submodule.map_span]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_setOf_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, proj_cast ..⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, (proj_cast ..).symm⟩
private lemma correct {n} (xs : List (Vec n)) (u : Vec n) : test xs u = true ↔ realVec u ∈ sp xs := by
  cases xs with
  | nil => simp [test, sp, show realVec u = 0 ↔ u = 0 by simp [funext_iff, realVec]]
  | cons x ys =>
    rw [test, sp_cons]
    split
    next h =>
      have hx : x = 0 := by
        funext j
        have := List.find?_eq_none.mp h j (by simp)
        simpa using this
      subst x
      have hz : realVec (0 : Vec n) = 0 := by ext; simp [realVec]
      simpa [hz] using correct ys u
    next j h =>
      have hj : realVec x j ≠ 0 := by simpa [realVec] using List.find?_some h
      rw [correct, sp_map, ← proj_cast, Submodule.mem_map, Submodule.mem_sup]
      constructor
      · rintro ⟨y, hy, he⟩
        let a := (realVec u j - y j) / realVec x j
        refine ⟨a • realVec x, Submodule.smul_mem _ _ (Submodule.subset_span (by simp)), y, hy, ?_⟩
        ext k
        have e := congrFun he k
        change realVec x j * y k - y j * realVec x k = realVec x j * realVec u k - realVec u j * realVec x k at e
        change a * realVec x k + y k = realVec u k
        dsimp only [a]; field_simp [hj]; nlinarith
      · rintro ⟨w, hw, y, hy, he⟩
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
        refine ⟨y, hy, ?_⟩
        rw [← he, map_add, map_smul]
        have hz : proj x j (realVec x) = 0 := by ext; simp [proj]
        simp [hz]
termination_by xs.length
private lemma opt_mem {n N} (v : Fin N → Vec n) (u) (s) : s ∈ options v u ↔ s.Sublist (List.finRange N) ∧ feasible v u s.toFinset := by
  have h : {x | x ∈ List.map v s} = v '' (s.toFinset : Set (Fin N)) := by ext; simp [List.mem_map, Set.mem_image]
  simp only [options, List.mem_filter, List.mem_sublists, correct, feasible, sp, h, Set.image_image, Function.comp_def]
private lemma reprS {N} (t : Finset (Fin N)) : ∃ s : List (Fin N), s.Sublist (List.finRange N) ∧ s.toFinset = t := by
  refine ⟨(List.finRange N).filter (fun i => decide (i ∈ t)), List.filter_sublist, ?_⟩
  ext; simp
private lemma sum_eq {N} (c : Fin N → ℤ) (s : List (Fin N)) (h : s.Sublist (List.finRange N)) : (s.map c).sum = ∑ i ∈ s.toFinset, c i := by
  rw [List.sum_toFinset _ (h.nodup (List.nodup_finRange N))]
theorem OMA.solution : type_of% @OMA.S_mo_368287.main := by
  intro n N v u c _ hu
  obtain ⟨l, hl, he⟩ := reprS (Finset.univ : Finset (Fin N))
  have hm := (opt_mem v u l).mpr ⟨hl, he ▸ hu⟩
  cases h : solve v u c with
  | none => exact False.elim (by unfold solve at h; rw [List.argmin_eq_none.mp h] at hm; simpa using hm)
  | some s =>
    have hs : s ∈ (options v u).argmin (fun l => (l.map c).sum) := h
    have hh := (opt_mem v u s).mp (List.argmin_mem hs)
    refine ⟨s, rfl, hh.1.nodup (List.nodup_finRange N), hh.2, ?_⟩
    intro t ht
    obtain ⟨k, hk, rfl⟩ := reprS t
    have H := List.le_of_mem_argmin ((opt_mem v u k).mpr ⟨hk, ht⟩) hs
    simpa only [sum_eq c s hh.1, sum_eq c k hk] using H
