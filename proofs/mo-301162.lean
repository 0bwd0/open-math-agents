import OMAStatements.S_mo_301162
import Mathlib

namespace OMA.Aux301162

open scoped commutatorElement

/-- The wreath product `C_3 ≀ C_3`, as pairs (function, shift). -/
structure W where
  v : ZMod 3 → ZMod 3
  k : ZMod 3

theorem W_ext {g h : W} (hv : ∀ i, g.v i = h.v i) (hk : g.k = h.k) : g = h := by
  cases g; cases h
  simp only [W.mk.injEq]
  exact ⟨funext hv, hk⟩

instance : Mul W := ⟨fun g h => ⟨fun i => g.v i + h.v (i - g.k), g.k + h.k⟩⟩
instance : One W := ⟨⟨fun _ => 0, 0⟩⟩
instance : Inv W := ⟨fun g => ⟨fun i => - g.v (i + g.k), - g.k⟩⟩

@[simp] theorem mul_v (g h : W) (i : ZMod 3) : (g * h).v i = g.v i + h.v (i - g.k) := rfl
@[simp] theorem mul_k (g h : W) : (g * h).k = g.k + h.k := rfl
@[simp] theorem one_v (i : ZMod 3) : (1 : W).v i = 0 := rfl
@[simp] theorem one_k : (1 : W).k = 0 := rfl
@[simp] theorem inv_v (g : W) (i : ZMod 3) : (g⁻¹).v i = - g.v (i + g.k) := rfl
@[simp] theorem inv_k (g : W) : (g⁻¹).k = - g.k := rfl

instance : Group W :=
  Group.ofLeftAxioms
    (by
      intro a b c
      refine W_ext (fun i => ?_) ?_
      · simp [add_assoc, sub_sub]
      · simp [add_assoc])
    (by
      intro a
      refine W_ext (fun i => ?_) ?_
      · simp
      · simp)
    (by
      intro a
      refine W_ext (fun i => ?_) ?_
      · simp
      · simp)

def equiv : W ≃ (ZMod 3 → ZMod 3) × ZMod 3 where
  toFun g := (g.v, g.k)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite W := Finite.of_equiv _ equiv.symm

theorem card_W : Nat.card W = 3 ^ 4 := by
  rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_fun, Nat.card_zmod]
  norm_num

/-- The homomorphism to an abelian group recording the shift and the coordinate sum. -/
def psi : W →* Multiplicative (ZMod 3 × ZMod 3) where
  toFun g := Multiplicative.ofAdd (g.k, ∑ i, g.v i)
  map_one' := by
    simp
  map_mul' g h := by
    rw [← ofAdd_add]
    congr 1
    ext
    · simp
    · simp only [mul_v, Prod.snd_add, Finset.sum_add_distrib]
      congr 1
      exact Equiv.sum_comp (Equiv.subRight g.k) h.v

theorem mem_ker_psi {g : W} (hg : g ∈ psi.ker) : g.k = 0 ∧ ∑ i, g.v i = 0 := by
  rw [MonoidHom.mem_ker] at hg
  have h1 : (g.k, ∑ i, g.v i) = (0, 0) := Multiplicative.ofAdd.injective hg
  exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩

theorem comm_formula (g h : W) (hg : g.k = 0) :
    ⁅g, h⁆ = ⟨fun i => g.v i - g.v (i - h.k), 0⟩ := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  refine W_ext (fun i => ?_) ?_
  · simp [hg]
    ring
  · simp [hg]

theorem shift_lemma : ∀ v : ZMod 3 → ZMod 3, (∑ i, v i) = 0 → ∀ l m i : ZMod 3,
    v (i - m) - v (i - m - l) = v i - v (i - l) := by
  decide

theorem triple (x : ZMod 3) : x + x + x = 0 := by
  revert x
  decide

def g0 : W := ⟨fun i => if i = 0 then 1 else 0, 0⟩
def h0 : W := ⟨fun _ => 0, 1⟩

theorem lcs3 : (⊤ : Subgroup W).lowerCentralSeries 3 = ⊥ := by
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_eq_bot_iff_le_centralizer,
    Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
  intro g hg h _
  rw [Subgroup.top_lowerCentralSeries_one] at hg
  have hg' := mem_ker_psi (Abelianization.commutator_subset_ker psi hg)
  rw [comm_formula g h hg'.1, Subgroup.mem_centralizer_iff]
  intro z _
  refine W_ext (fun i => ?_) ?_
  · simp only [mul_v, sub_zero]
    rw [shift_lemma g.v hg'.2 h.k z.k i]
    ring
  · simp

theorem w0_eq : ⁅g0, h0⁆ = ⟨fun i => g0.v i - g0.v (i - 1), 0⟩ := comm_formula g0 h0 rfl

theorem lcs2 : (⊤ : Subgroup W).lowerCentralSeries 2 ≠ ⊥ := by
  intro hbot
  have h1 : ⁅g0, h0⁆ ∈ (⊤ : Subgroup W).lowerCentralSeries 1 :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have h2 : ⁅⁅g0, h0⁆, h0⁆ ∈ (⊤ : Subgroup W).lowerCentralSeries 2 :=
    Subgroup.commutator_mem_commutator h1 (Subgroup.mem_top _)
  rw [hbot, Subgroup.mem_bot, comm_formula _ h0 (by rw [w0_eq])] at h2
  have h3 := congrArg (fun g : W => g.v 0) h2
  simp only [w0_eq, one_v] at h3
  revert h3
  simp only [g0, h0]
  decide

theorem cube_eq_one (z : W)
    (hz : z ∈ Subgroup.centralizer ((commutator W : Subgroup W) : Set W)) : z ^ 3 = 1 := by
  have hw : ⁅g0, h0⁆ ∈ commutator W :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hc := Subgroup.mem_centralizer_iff.mp hz _ hw
  rw [w0_eq] at hc
  have hk : z.k = 0 := by
    have hfun : ∀ i : ZMod 3, (g0.v (i - z.k) - g0.v (i - z.k - 1)) = g0.v i - g0.v (i - 1) := by
      intro i
      have := congrArg (fun g : W => g.v i) hc
      simp only [mul_v, sub_zero] at this
      linear_combination -this
    generalize z.k = k at hfun
    revert k
    simp only [g0]
    decide
  rw [pow_succ, pow_two]
  refine W_ext (fun i => ?_) ?_
  · simp [hk, triple]
  · simp [hk]

end OMA.Aux301162

open OMA.Aux301162 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301162.main) := by
  intro h
  obtain ⟨e⟩ := h 3 (by norm_num) (by norm_num) W card_W lcs3 lcs2
  let y : Multiplicative (ZMod (3 ^ 2)) × Multiplicative (ZMod 3) :=
    (Multiplicative.ofAdd 1, 1)
  have hz : (e.symm y) ^ 3 = 1 := by
    apply Subtype.ext
    rw [Subgroup.coe_pow]
    exact cube_eq_one _ (e.symm y).2
  have hy : y ^ 3 = 1 := by
    have := congrArg e hz
    rwa [map_pow, MulEquiv.apply_symm_apply, map_one] at this
  have h1 := congrArg Prod.fst hy
  revert h1
  decide
