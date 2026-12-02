import OMAStatements.S_mo_435674
import Mathlib

namespace W254B

open OMA.S_mo_435674

def sh1 (m : ℤ) : Point ≃ₗ[ℤ] Point where
  toFun p := (p.1, p.2 + m * p.1)
  invFun p := (p.1, p.2 - m * p.1)
  map_add' p q := by ext <;> simp; ring
  map_smul' c p := by ext <;> simp; ring
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

def sh2 (m : ℤ) : Point ≃ₗ[ℤ] Point where
  toFun p := (p.1 + m * p.2, p.2)
  invFun p := (p.1 - m * p.2, p.2)
  map_add' p q := by ext <;> simp; ring
  map_smul' c p := by ext <;> simp; ring
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

def L (m : ℤ) : Point ≃ₗ[ℤ] Point := (sh1 m).trans (sh2 m)

theorem L_apply (m : ℤ) (p : Point) :
    L m p = (p.1 + m * (p.2 + m * p.1), p.2 + m * p.1) := rfl

theorem L_inj (d : Point) (hd : d ≠ 0) : Function.Injective (fun k : ℕ => L (k : ℤ) d) := by
  intro k l h
  simp only [L_apply, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rcases eq_or_ne d.1 0 with ha | ha
  · have hb : d.2 ≠ 0 := by
      intro hb; exact hd (Prod.ext ha hb)
    rw [ha] at h1
    simp at h1
    rcases h1 with h1 | h1
    · exact_mod_cast h1
    · exact absurd h1 hb
  · have : (k : ℤ) * d.1 = (l : ℤ) * d.1 := by linarith
    exact_mod_cast mul_right_cancel₀ ha this

theorem avoid (T : Finset Point) (hT : T.Nonempty) (C : Finset Point) (x : Point) (hx : x ∉ C) :
    ∃ P : Finset Point, IsPiece T P ∧ x ∈ P ∧ Disjoint P C := by
  classical
  obtain ⟨t1, ht1⟩ := hT
  have hfin : ∀ t ∈ T, t ≠ t1 →
      Set.Finite {k : ℕ | x + L (k : ℤ) (t - t1) ∈ C} := by
    intro t _ hne
    have hd : t - t1 ≠ 0 := sub_ne_zero.mpr hne
    have : {k : ℕ | x + L (k : ℤ) (t - t1) ∈ C} =
        (fun k : ℕ => L (k : ℤ) (t - t1)) ⁻¹' ((fun c => c - x) '' (C : Set Point)) := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, Finset.mem_coe]
      constructor
      · intro h; exact ⟨_, h, by abel⟩
      · rintro ⟨c, hc, hc'⟩
        have : x + L (k : ℤ) (t - t1) = c := by rw [← hc']; abel
        rw [this]; exact hc
    rw [this]
    exact Set.Finite.preimage (L_inj _ hd).injOn ((C.finite_toSet).image _)
  have hbad : Set.Finite (⋃ t ∈ T.filter (fun t => t ≠ t1),
      {k : ℕ | x + L (k : ℤ) (t - t1) ∈ C}) := by
    apply Set.Finite.biUnion (T.filter _).finite_toSet
    intro t ht
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ht
    exact hfin t ht.1 ht.2
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset hbad.toFinset
  rw [Set.Finite.mem_toFinset] at hk
  simp only [Set.mem_iUnion, Finset.mem_filter, Set.mem_ofPred_eq, not_exists] at hk
  refine ⟨T.image (fun y => L (k : ℤ) y + (x - L (k : ℤ) t1)), ⟨L (k : ℤ), x - L (k : ℤ) t1, rfl⟩,
    ?_, ?_⟩
  · rw [Finset.mem_image]; exact ⟨t1, ht1, by abel⟩
  · rw [Finset.disjoint_left]
    intro p hp hpC
    rw [Finset.mem_image] at hp
    obtain ⟨y, hy, rfl⟩ := hp
    by_cases hyt : y = t1
    · subst hyt; apply hx; convert hpC using 1; abel
    · exact hk y ⟨hy, hyt⟩ (by convert hpC using 1; rw [map_sub]; abel)

end W254B

namespace W254B

open OMA.S_mo_435674

noncomputable def nxt (T : Finset Point) (hT : T.Nonempty) (C : Finset Point) (x : Point) :
    Finset Point :=
  if h : x ∈ C then ∅ else Classical.choose (avoid T hT C x h)

theorem nxt_spec (T : Finset Point) (hT : T.Nonempty) (C : Finset Point) (x : Point)
    (h : x ∉ C) : IsPiece T (nxt T hT C x) ∧ x ∈ nxt T hT C x ∧ Disjoint (nxt T hT C x) C := by
  unfold nxt
  rw [dif_neg h]
  exact Classical.choose_spec (avoid T hT C x h)

noncomputable def en (n : ℕ) : Point := (Denumerable.eqv Point).symm n

noncomputable def cov (T : Finset Point) (hT : T.Nonempty) : ℕ → Finset Point
  | 0 => ∅
  | n + 1 => cov T hT n ∪ nxt T hT (cov T hT n) (en n)

theorem cov_mono (T : Finset Point) (hT : T.Nonempty) {m n : ℕ} (h : m ≤ n) :
    cov T hT m ⊆ cov T hT n := by
  induction n, h using Nat.le_induction with
  | base => exact le_refl _
  | succ n _ ih => exact ih.trans (by simp only [cov]; exact Finset.subset_union_left)

theorem en_mem (T : Finset Point) (hT : T.Nonempty) (n : ℕ) : en n ∈ cov T hT (n + 1) := by
  simp only [cov, Finset.mem_union]
  by_cases h : en n ∈ cov T hT n
  · exact Or.inl h
  · exact Or.inr (nxt_spec T hT _ _ h).2.1

theorem cov_cover (T : Finset Point) (hT : T.Nonempty) (n : ℕ) : ∀ y ∈ cov T hT n,
    ∃ m < n, en m ∉ cov T hT m ∧ y ∈ nxt T hT (cov T hT m) (en m) := by
  induction n with
  | zero => intro y hy; simp [cov] at hy
  | succ n ih =>
    intro y hy
    simp only [cov, Finset.mem_union] at hy
    rcases hy with hy | hy
    · obtain ⟨m, hm, h1, h2⟩ := ih y hy
      exact ⟨m, by omega, h1, h2⟩
    · by_cases h : en n ∈ cov T hT n
      · simp [nxt, h] at hy
      · exact ⟨n, by omega, h, hy⟩

theorem parq (T : Finset Point) (hT : T.Nonempty) : Parquettable T := by
  refine ⟨{P | ∃ m, en m ∉ cov T hT m ∧ P = nxt T hT (cov T hT m) (en m)}, ?_, ?_⟩
  · rintro P ⟨m, hm, rfl⟩
    exact (nxt_spec T hT _ _ hm).1
  · intro x
    obtain ⟨n, rfl⟩ : ∃ n, en n = x := (Denumerable.eqv Point).symm.surjective x
    obtain ⟨m, _, h1, h2⟩ := cov_cover T hT (n + 1) (en n) (en_mem T hT n)
    refine ⟨nxt T hT (cov T hT m) (en m), ⟨⟨m, h1, rfl⟩, h2⟩, ?_⟩
    rintro P ⟨⟨k, hk, rfl⟩, hxk⟩
    have key : ∀ a b : ℕ, a < b → en a ∉ cov T hT a → en b ∉ cov T hT b →
        en n ∈ nxt T hT (cov T hT a) (en a) → en n ∈ nxt T hT (cov T hT b) (en b) → False := by
      intro a b hab ha hb hxa hxb
      have hsub : nxt T hT (cov T hT a) (en a) ⊆ cov T hT b := by
        refine Finset.Subset.trans ?_ (cov_mono T hT (Nat.succ_le_of_lt hab))
        simp only [cov]; exact Finset.subset_union_right
      exact Finset.disjoint_left.mp (nxt_spec T hT _ _ hb).2.2 hxb (hsub hxa)
    rcases lt_trichotomy k m with hlt | heq | hgt
    · exact (key k m hlt hk h1 hxk h2).elim
    · rw [heq]
    · exact (key m k hgt h1 hk h2 hxk).elim

end W254B

theorem OMA.solution : type_of% @OMA.S_mo_435674.main := by
  refine ⟨fun _ => true, Computable.const true, ?_⟩
  intro input hne
  simp only [true_iff]
  apply W254B.parq
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
  exact ⟨a, by simp⟩
