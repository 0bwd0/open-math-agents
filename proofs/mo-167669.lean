import OMAStatements.S_mo_167669
import Mathlib

namespace W205c

def G (n : ℕ) : SimpleGraph (Fin n × Bool) where
  Adj a b := (a.1 ≠ b.1 ∧ a.2 = b.2) ∨ (a.1 = b.1 ∧ a.2 ≠ b.2)
  symm := ⟨by
    rintro a b (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨Ne.symm h1, h2.symm⟩
    · exact Or.inr ⟨h1.symm, Ne.symm h2⟩⟩
  loopless := ⟨by
    rintro a (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h1 rfl
    · exact h2 rfl⟩

lemma adj_iff {n : ℕ} (a b : Fin n × Bool) :
    (G n).Adj a b ↔ (a.1 ≠ b.1 ∧ a.2 = b.2) ∨ (a.1 = b.1 ∧ a.2 ≠ b.2) := Iff.rfl

lemma walk {n : ℕ} (x y : Fin n × Bool) : ∃ p : (G n).Walk x y, p.length ≤ 2 := by
  obtain ⟨i, b⟩ := x
  obtain ⟨j, c⟩ := y
  by_cases h1 : i = j
  · by_cases h2 : b = c
    · subst h1; subst h2
      exact ⟨SimpleGraph.Walk.nil, by simp⟩
    · subst h1
      have a : (G n).Adj (i, b) (i, c) := Or.inr ⟨rfl, h2⟩
      exact ⟨SimpleGraph.Walk.cons a SimpleGraph.Walk.nil, by simp⟩
  · by_cases h2 : b = c
    · subst h2
      have a : (G n).Adj (i, b) (j, b) := Or.inl ⟨h1, rfl⟩
      exact ⟨SimpleGraph.Walk.cons a SimpleGraph.Walk.nil, by simp⟩
    · have a : (G n).Adj (i, b) (j, b) := Or.inl ⟨h1, rfl⟩
      have a' : (G n).Adj (j, b) (j, c) := Or.inr ⟨rfl, h2⟩
      exact ⟨SimpleGraph.Walk.cons a (SimpleGraph.Walk.cons a' SimpleGraph.Walk.nil), by simp⟩

lemma dist_le_two {n : ℕ} (x y : Fin n × Bool) : (G n).dist x y ≤ 2 := by
  obtain ⟨p, hp⟩ := walk x y
  exact (SimpleGraph.dist_le p).trans hp

lemma conn {n : ℕ} : (G (n + 3)).Connected := by
  have : Nonempty (Fin (n + 3) × Bool) := ⟨(0, false)⟩
  exact ⟨fun x y => ⟨(walk x y).choose⟩⟩

lemma dist_two {n : ℕ} (x y : Fin (n + 3) × Bool) (h : (G (n + 3)).dist x y = 2) :
    x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
  by_contra hc
  by_cases h1 : x.1 = y.1
  · by_cases h2 : x.2 = y.2
    · have : x = y := Prod.ext h1 h2
      rw [this, SimpleGraph.dist_self] at h
      omega
    · have a : (G (n + 3)).Adj x y := Or.inr ⟨h1, h2⟩
      rw [SimpleGraph.dist_eq_one_iff_adj.2 a] at h
      omega
  · by_cases h2 : x.2 = y.2
    · have a : (G (n + 3)).Adj x y := Or.inl ⟨h1, h2⟩
      rw [SimpleGraph.dist_eq_one_iff_adj.2 a] at h
      omega
    · exact hc ⟨h1, h2⟩

open Classical in
lemma layer_one {n : ℕ} (x : Fin (n + 3) × Bool) :
    OMA.S_mo_167669.layerSize (G (n + 3)) x 1 = n + 3 := by
  unfold OMA.S_mo_167669.layerSize
  let f : Fin (n + 3) → {y : Fin (n + 3) × Bool // (G (n + 3)).dist x y = 1} := fun j =>
    if h : j = x.1 then ⟨(x.1, !x.2), SimpleGraph.dist_eq_one_iff_adj.2 (Or.inr ⟨rfl, by simp⟩)⟩
    else ⟨(j, x.2), SimpleGraph.dist_eq_one_iff_adj.2 (Or.inl ⟨Ne.symm h, rfl⟩)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro j j' hjj
      by_cases h : j = x.1 <;> by_cases h' : j' = x.1
      · rw [h, h']
      · simp [f, h, h'] at hjj
      · simp [f, h, h'] at hjj
      · simp only [f, h, h', dif_neg, not_false_eq_true, Subtype.mk.injEq, Prod.mk.injEq] at hjj
        exact hjj.1
    · rintro ⟨⟨j, c⟩, hy⟩
      have a := SimpleGraph.dist_eq_one_iff_adj.1 hy
      rcases a with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨j, ?_⟩
        have : ¬ j = x.1 := fun h => h1 h.symm
        simp only [f, this, dif_neg, not_false_eq_true, Subtype.mk.injEq, Prod.mk.injEq, true_and]
        exact h2
      · refine ⟨x.1, ?_⟩
        simp only [f, dif_pos, Subtype.mk.injEq, Prod.mk.injEq]
        refine ⟨h1, ?_⟩
        simp only at h2
        cases hx : x.2 <;> cases c <;> simp_all
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  simp

lemma layer_zero {n : ℕ} (x : Fin (n + 3) × Bool) :
    OMA.S_mo_167669.layerSize (G (n + 3)) x 0 ≤ 1 := by
  unfold OMA.S_mo_167669.layerSize
  have : Subsingleton {y : Fin (n + 3) × Bool // (G (n + 3)).dist x y = 0} := by
    constructor
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have h1 := (conn.dist_eq_zero_iff).1 ha
    have h2 := (conn.dist_eq_zero_iff).1 hb
    exact Subtype.ext (h1.symm.trans h2)
  exact Finite.card_le_one_iff_subsingleton.2 this

lemma layer_two {n : ℕ} (x : Fin (n + 3) × Bool) :
    OMA.S_mo_167669.layerSize (G (n + 3)) x 2 ≤ n + 3 := by
  unfold OMA.S_mo_167669.layerSize
  have : Function.Injective
      (fun y : {y : Fin (n + 3) × Bool // (G (n + 3)).dist x y = 2} => y.1.1) := by
    rintro ⟨⟨j, c⟩, hy⟩ ⟨⟨j', c'⟩, hy'⟩ h
    have h1 := (dist_two _ _ hy).2
    have h2 := (dist_two _ _ hy').2
    simp only at h h1 h2
    subst h
    have : c = c' := by
      cases hx : x.2 <;> cases c <;> cases c' <;> simp_all
    subst this
    rfl
  have := Nat.card_le_card_of_injective _ this
  simpa using this

lemma layer_big {n : ℕ} (x : Fin (n + 3) × Bool) (i : ℕ) (hi : 3 ≤ i) :
    OMA.S_mo_167669.layerSize (G (n + 3)) x i = 0 := by
  unfold OMA.S_mo_167669.layerSize
  have : IsEmpty {y : Fin (n + 3) × Bool // (G (n + 3)).dist x y = i} :=
    ⟨fun y => by have := dist_le_two x y.1; have := y.2; omega⟩
  simp

end W205c

theorem OMA.solution : type_of% @OMA.S_mo_167669.main := by
  intro N
  refine ⟨Fin (N + 3) × Bool, inferInstance, W205c.G (N + 3), ?_, W205c.conn, ⟨N + 3, W205c.layer_one⟩, ?_, ?_⟩
  · simp; omega
  · intro x
    refine ⟨min 1 (W205c.G (N + 3)).diam, min_le_right _ _, ?_, ?_⟩
    · intro i hi
      have hi0 : i = 0 := by
        have := lt_of_lt_of_le hi (min_le_left _ _)
        omega
      subst hi0
      rw [W205c.layer_one]
      have := W205c.layer_zero x
      omega
    · intro i hpi hid
      have hi1 : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with h | h
        · subst h
          have : min 1 (W205c.G (N + 3)).diam = 0 := Nat.le_zero.1 hpi
          rcases min_eq_iff.1 this with ⟨h, _⟩ | ⟨h, _⟩
          · omega
          · omega
        · exact h
      rcases Nat.lt_or_ge i 2 with h | h
      · have : i = 1 := by omega
        subst this
        rw [W205c.layer_one]
        exact W205c.layer_two x
      · rw [W205c.layer_big x (i + 1) (by omega)]
        exact Nat.zero_le _
  · intro h
    obtain ⟨v0, v1, v2, h01, h02, h12⟩ : ∃ v0 v1 v2 : Fin (N + 3), v0 ≠ v1 ∧ v0 ≠ v2 ∧ v1 ≠ v2 :=
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, by simp, by simp,
        by simp [Fin.ext_iff]⟩
    have a1 : (W205c.G (N + 3)).Adj (v0, false) (v1, false) := Or.inl ⟨h01, rfl⟩
    have a2 : (W205c.G (N + 3)).Adj (v0, false) (v0, true) := Or.inr ⟨rfl, by simp⟩
    have hreg := h (v0, false) (v1, false) (v0, false) (v0, true)
      (by rw [SimpleGraph.dist_eq_one_iff_adj.2 a1, SimpleGraph.dist_eq_one_iff_adj.2 a2]) 1
    have hE : IsEmpty {z : Fin (N + 3) × Bool // (W205c.G (N + 3)).Adj (v0, true) z ∧
        (W205c.G (N + 3)).dist (v0, false) z = 1} := by
      constructor
      rintro ⟨⟨j, c⟩, hz1, hz2⟩
      have hz3 := SimpleGraph.dist_eq_one_iff_adj.1 hz2
      rw [W205c.adj_iff] at hz1 hz3
      simp only at hz1 hz3
      cases c <;> simp_all
    have hz : Nat.card {z : Fin (N + 3) × Bool // (W205c.G (N + 3)).Adj (v0, true) z ∧
        (W205c.G (N + 3)).dist (v0, false) z = 1} = 0 := Nat.card_of_isEmpty
    have hne : Nonempty {z : Fin (N + 3) × Bool // (W205c.G (N + 3)).Adj (v1, false) z ∧
        (W205c.G (N + 3)).dist (v0, false) z = 1} :=
      ⟨⟨(v2, false), Or.inl ⟨h12, rfl⟩,
        SimpleGraph.dist_eq_one_iff_adj.2 (Or.inl ⟨h02, rfl⟩)⟩⟩
    have hp := Nat.card_pos (α := {z : Fin (N + 3) × Bool // (W205c.G (N + 3)).Adj (v1, false) z ∧
        (W205c.G (N + 3)).dist (v0, false) z = 1})
    omega
