import OMAStatements.S_mo_60401
import Mathlib

namespace OMA.P60401

abbrev B6 := Bool × Bool × Bool × Bool × Bool × Bool

def TI : B6 → B6
  | (a, b, c, d, e, f) => (xor a (b && d), b, xor c (b && f), d, xor e (d && f), f)

def TJ : B6 → B6
  | (a, b, c, d, e, f) => (xor a (c && e), xor b (c && f), c, xor d (e && f), e, f)

def TI3 : Bool × Bool × Bool → Bool × Bool × Bool
  | (p, q, f) => (p, xor q (p && f), f)

def TJ3 : Bool × Bool × Bool → Bool × Bool × Bool
  | (p, q, f) => (xor p (q && f), q, f)

theorem period6 : ∀ s : B6, (TI ∘ TJ)^[6] s = s := by
  intro ⟨a, b, c, d, e, f⟩
  revert a b c d e f
  decide

theorem period3' : ∀ s : Bool × Bool × Bool, (TI3 ∘ TJ3)^[6] s = s := by
  intro ⟨p, q, f⟩
  revert p q f
  decide

open Classical in
noncomputable def v {n : ℕ} (x y i j : Fin n) (G : SimpleGraph (Fin n)) : B6 :=
  (decide (G.Adj x y), decide (G.Adj x i), decide (G.Adj x j), decide (G.Adj y i),
    decide (G.Adj y j), decide (G.Adj i j))

open Classical in
noncomputable def w {n : ℕ} (y i j : Fin n) (G : SimpleGraph (Fin n)) : Bool × Bool × Bool :=
  (decide (G.Adj y i), decide (G.Adj y j), decide (G.Adj i j))

theorem dxor (p q : Prop) [Decidable p] [Decidable q] [Decidable (Xor p q)] :
    decide (Xor p q) = xor (decide p) (decide q) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem lc_adj {n : ℕ} (k : Fin n) (G : SimpleGraph (Fin n)) (x y : Fin n) :
    (OMA.S_mo_60401.lc k G).Adj x y ↔ x ≠ y ∧ Xor (G.Adj x y) (G.Adj x k ∧ G.Adj y k) :=
  Iff.rfl

theorem step_v {n : ℕ} (x y i j : Fin n) (hxy : x ≠ y) (hxi : x ≠ i) (hxj : x ≠ j)
    (hyi : y ≠ i) (hyj : y ≠ j) (G : SimpleGraph (Fin n)) :
    v x y i j (OMA.S_mo_60401.lc i G) = TI (v x y i j G) ∧
    v x y i j (OMA.S_mo_60401.lc j G) = TJ (v x y i j G) := by
  classical
  have hji : G.Adj j i ↔ G.Adj i j := G.adj_comm j i
  constructor
  · simp only [v, TI, lc_adj, G.irrefl, and_false, hxy, hxi, hxj, hyi, hyj, ne_eq,
      not_false_eq_true, true_and, hji]
    by_cases i = j <;> simp_all [dxor]
  · simp only [v, TJ, lc_adj, G.irrefl, and_false, hxy, hxi, hxj, hyi, hyj, ne_eq,
      not_false_eq_true, true_and]
    by_cases i = j <;> simp_all [dxor, G.adj_comm]

theorem step_w {n : ℕ} (y i j : Fin n) (hyi : y ≠ i) (hyj : y ≠ j) (G : SimpleGraph (Fin n)) :
    w y i j (OMA.S_mo_60401.lc i G) = TI3 (w y i j G) ∧
    w y i j (OMA.S_mo_60401.lc j G) = TJ3 (w y i j G) := by
  classical
  have hji : G.Adj j i ↔ G.Adj i j := G.adj_comm j i
  constructor
  · simp only [w, TI3, lc_adj, G.irrefl, and_false, hyi, hyj, ne_eq,
      not_false_eq_true, true_and, hji]
    by_cases i = j <;> simp_all [dxor]
  · simp only [w, TJ3, lc_adj, G.irrefl, and_false, hyi, hyj, ne_eq,
      not_false_eq_true, true_and]
    by_cases i = j <;> simp_all [dxor, G.adj_comm]

theorem edge_ij {n : ℕ} (i j k : Fin n) (hk : k = i ∨ k = j) (G : SimpleGraph (Fin n)) :
    ((OMA.S_mo_60401.lc k G).Adj i j ↔ G.Adj i j) := by
  rw [lc_adj]
  rcases hk with rfl | rfl
  · by_cases h : k = j
    · subst h; simp
    · simp [h, Xor]
  · by_cases h : i = k
    · subst h; simp
    · simp [h, Xor]

theorem iter_v {n : ℕ} (x y i j : Fin n) (hxy : x ≠ y) (hxi : x ≠ i) (hxj : x ≠ j)
    (hyi : y ≠ i) (hyj : y ≠ j) (k : ℕ) (G : SimpleGraph (Fin n)) :
    v x y i j ((OMA.S_mo_60401.lc i ∘ OMA.S_mo_60401.lc j)^[k] G) = (TI ∘ TJ)^[k] (v x y i j G) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    simp only [Function.comp]
    rw [(step_v x y i j hxy hxi hxj hyi hyj _).1, (step_v x y i j hxy hxi hxj hyi hyj _).2]

theorem iter_w {n : ℕ} (y i j : Fin n) (hyi : y ≠ i) (hyj : y ≠ j) (k : ℕ) (G : SimpleGraph (Fin n)) :
    w y i j ((OMA.S_mo_60401.lc i ∘ OMA.S_mo_60401.lc j)^[k] G) = (TI3 ∘ TJ3)^[k] (w y i j G) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    simp only [Function.comp]
    rw [(step_w y i j hyi hyj _).1, (step_w y i j hyi hyj _).2]

theorem iter_e {n : ℕ} (i j : Fin n) (k : ℕ) (G : SimpleGraph (Fin n)) :
    (((OMA.S_mo_60401.lc i ∘ OMA.S_mo_60401.lc j)^[k] G).Adj i j ↔ G.Adj i j) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp only [Function.comp]
    rw [edge_ij i j i (Or.inl rfl), edge_ij i j j (Or.inr rfl)]

theorem adj_side {n : ℕ} (y i j : Fin n) (hyi : y ≠ i) (hyj : y ≠ j) (G : SimpleGraph (Fin n)) :
    (((OMA.S_mo_60401.lc i ∘ OMA.S_mo_60401.lc j)^[6] G).Adj y i ↔ G.Adj y i) ∧
    (((OMA.S_mo_60401.lc i ∘ OMA.S_mo_60401.lc j)^[6] G).Adj y j ↔ G.Adj y j) := by
  classical
  have h := iter_w y i j hyi hyj 6 G
  rw [period3'] at h
  simp only [w, Prod.mk.injEq, decide_eq_decide] at h
  exact ⟨h.1, h.2.1⟩

end OMA.P60401

theorem OMA.solution : type_of% @OMA.S_mo_60401.main := by
  intro n i j
  refine ⟨6, by simp, ?_⟩
  intro G
  ext x y
  set H := (OMA.S_mo_60401.lc i ∘ OMA.S_mo_60401.lc j)^[6] G with hH
  by_cases hxy : x = y
  · subst hxy; simp
  by_cases hxi : x = i
  · subst hxi
    by_cases hyj : y = j
    · subst hyj; exact OMA.P60401.iter_e x y 6 G
    by_cases hyx : y = x
    · exact absurd hyx.symm hxy
    have := (OMA.P60401.adj_side y x j hyx hyj G).1
    rw [H.adj_comm, G.adj_comm]; exact this
  by_cases hxj : x = j
  · subst hxj
    by_cases hyi : y = i
    · subst hyi; rw [H.adj_comm, G.adj_comm]; exact OMA.P60401.iter_e y x 6 G
    by_cases hyx : y = x
    · exact absurd hyx.symm hxy
    have := (OMA.P60401.adj_side y i x hyi hyx G).2
    rw [H.adj_comm, G.adj_comm]; exact this
  by_cases hyi : y = i
  · subst hyi; exact (OMA.P60401.adj_side x y j hxi hxj G).1
  by_cases hyj : y = j
  · subst hyj; exact (OMA.P60401.adj_side x i y hxi hxj G).2
  classical
  have h := OMA.P60401.iter_v x y i j hxy hxi hxj hyi hyj 6 G
  rw [OMA.P60401.period6] at h
  simp only [OMA.P60401.v, Prod.mk.injEq, decide_eq_decide] at h
  exact h.1
