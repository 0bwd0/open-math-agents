import OMAStatements.S_mo_260270
import Mathlib

open OMA.S_mo_260270

private theorem clique_iff {G : Type*} [Group G] [Finite G] (g : G) :
    g ∈ cover G (fun P => P ≠ ⊥) ↔ fixesClique g := by
  classical
  constructor
  · rintro ⟨P, hn, hp, hg⟩
    letI : Nontrivial P := P.nontrivial_iff_ne_bot.mpr hn
    let Z := Subgroup.center P
    letI : Nontrivial Z := hp.center_nontrivial
    obtain ⟨z, hz⟩ := exists_ne (1 : Z)
    obtain ⟨k, hk⟩ := (hp.to_subgroup Z) z
    have aux (n : ℕ) (a : Z) (ha : a ≠ 1) (h : a ^ 2 ^ n = 1) : ∃ b : Z, b ≠ 1 ∧ b ^ 2 = 1 := by
      induction n generalizing a with
      | zero => simp_all
      | succ n ih =>
        by_cases hh : a ^ 2 = 1
        · exact ⟨a, ha, hh⟩
        · apply ih (a ^ 2) hh
          rwa [← pow_mul, mul_comm, ← pow_succ]
    obtain ⟨b, hb, hb2⟩ := aux k z hz hk
    let s : Set G := {x | x ∈ P ∧ x ≠ 1 ∧ x ^ 2 = 1 ∧ ∀ y ∈ P, Commute x y}
    refine ⟨s, ⟨(b.val : G), b.val.property, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact fun h => hb (Subtype.ext (Subtype.ext h))
    · exact congrArg (fun t : Z => (t.val : G)) hb2
    · intro y hy
      exact congrArg Subtype.val ((Subgroup.mem_center_iff.mp b.property) ⟨y, hy⟩).symm
    · exact fun x hx => ⟨hx.2.1, hx.2.2.1⟩
    · exact fun x hx y hy => hx.2.2.2 y hy.1
    · let f := MulAut.conj g
      have hP : ∀ x : G, x ∈ P ↔ f x ∈ P := Subgroup.mem_normalizer_iff.mp hg
      have hS (x : G) : x ∈ s ↔ f x ∈ s := by
        change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
        constructor
        · rintro ⟨hx, h1, h2, hc⟩
          refine ⟨(hP x).mp hx, fun he => h1 (f.injective (he.trans f.map_one.symm)), ?_, ?_⟩
          · rw [← map_pow, h2, map_one]
          · intro y hy
            obtain ⟨u, rfl⟩ := f.surjective y
            exact (hc u ((hP u).mpr hy)).map f
        · rintro ⟨hx, h1, h2, hc⟩
          refine ⟨(hP x).mpr hx, fun he => h1 (he ▸ f.map_one), f.injective (by simpa using h2), ?_⟩
          intro y hy
          apply f.injective
          simpa only [map_mul] using (hc (f y) ((hP y).mp hy)).eq
      ext y
      obtain ⟨x, rfl⟩ := f.surjective y
      change (∃ a, a ∈ s ∧ f a = f x) ↔ f x ∈ s
      constructor
      · rintro ⟨a, ha, he⟩
        have hax : a = x := f.injective he
        exact (hS x).mp (hax ▸ ha)
      · exact fun h => ⟨x, (hS x).mpr h, rfl⟩
  · rintro ⟨s, ⟨x,hx⟩, hi, hc, hs⟩
    let P := Subgroup.closure s
    have hcomm (a : G) (ha : a ∈ P) (b : G) (hb : b ∈ P) : Commute a b := by
      apply Subgroup.closure_induction (p := fun b _ => Commute a b) _ _ _ _ hb
      · intro y hy
        apply Subgroup.closure_induction (p := fun a _ => Commute a y) _ _ _ _ ha
        · exact fun t ht => hc t ht y hy
        · exact Commute.one_left _
        · exact fun _ _ _ _ ht hu => ht.mul_left hu
        · exact fun _ _ ht => ht.inv_left
      · exact Commute.one_right _
      · exact fun _ _ _ _ ht hu => ht.mul_right hu
      · exact fun _ _ ht => ht.inv_right
    refine ⟨P, ?_, ?_, Subgroup.mem_normalizer_iff_map_conj_eq.mpr ?_⟩
    · intro he
      have hm : x ∈ P := Subgroup.subset_closure hx
      rw [he] at hm
      exact (hi x hx).1 hm
    · intro a
      refine ⟨1, Subtype.ext ?_⟩
      change (a : G) ^ (2 ^ 1 : ℕ) = 1
      rw [pow_one]
      apply Subgroup.closure_induction (p := fun t _ => t ^ 2 = 1) _ _ _ _ a.property
      · exact fun t ht => (hi t ht).2
      · simp
      · intro t u ht hu h1 h2
        rw [(hcomm t ht u hu).mul_pow, h1, h2, one_mul]
      · intro t ht h
        simp [inv_pow, h]
    · change (Subgroup.closure s).map _ = Subgroup.closure s
      rw [MonoidHom.map_closure]
      exact congrArg Subgroup.closure hs

theorem OMA.solution : type_of% @OMA.S_mo_260270.main := by
  classical
  intro G _ _
  constructor
  · apply Set.eq_univ_of_forall
    intro g
    exact ⟨⊥, trivial, IsPGroup.of_bot, by rw [Subgroup.normalizer_eq_top_iff.mpr inferInstance]; trivial⟩
  · constructor
    · intro h
      by_contra! all
      exact h (Set.eq_univ_of_forall (fun g => (clique_iff g).mpr (all g)))
    · rintro ⟨g,hg⟩ he
      apply hg
      apply (clique_iff g).mp
      rw [he]
      trivial
