import OMAStatements.S_mo_356122
import Mathlib

namespace W274

open OMA.S_mo_356122

def Ueq (p : ℕ) : U 2 p ≃* Multiplicative (ZMod p) where
  toFun M := Multiplicative.ofAdd ((M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1)
  invFun a := ⟨!![1, Multiplicative.toAdd a; 0, 1], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩
  left_inv M := by
    obtain ⟨M, hM⟩ := M
    apply Subtype.ext
    have h00 := hM 0 0 le_rfl
    have h10 := hM 1 0 (by decide)
    have h11 := hM 1 1 le_rfl
    ext i j
    fin_cases i <;> fin_cases j <;> simp_all
  right_inv a := by simp
  map_mul' M N := by
    obtain ⟨M, hM⟩ := M
    obtain ⟨N, hN⟩ := N
    have h00 := hM 0 0 le_rfl
    have h11 := hN 1 1 le_rfl
    simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h00, h11]
    simp only [Matrix.one_apply_eq]
    rw [← ofAdd_add]
    congr 1
    ring

lemma two_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a : ZMod p) (h : a + a = 0) : a = 0 := by
  have := Fact.mk hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
    exact hp2 this
  have : (2 : ZMod p) * a = 0 := by rw [two_mul]; exact h
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' h2
  · exact h'

lemma invol_trivial {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {H : Type*} [Group H]
    (e : H ≃* Multiplicative (ZMod p)) (s : H) (hs : s * s = 1) : s = 1 := by
  have h1 : e s * e s = 1 := by rw [← map_mul, hs, map_one]
  have h2 : Multiplicative.toAdd (e s) + Multiplicative.toAdd (e s) = 0 := by
    rw [← toAdd_mul, h1]; rfl
  have h3 := two_eq_zero hp hp2 _ h2
  have : e s = 1 := by
    rw [← ofAdd_toAdd (e s), h3]; rfl
  exact e.injective (by rw [this, map_one])

lemma noaut {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (G : Type) [Group G]
    (e : MulAut G ≃* Multiplicative (ZMod p)) : False := by
  classical
  have := Fact.mk hp
  haveI : IsCyclic (MulAut G) := isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  have hker : (MulAut.conj : G →* MulAut G).ker ≤ Subgroup.center G := by
    intro g hg
    rw [MonoidHom.mem_ker] at hg
    rw [Subgroup.mem_center_iff]
    intro h
    have := congrArg (fun f : MulAut G => f h) hg
    simp only [MulAut.conj_apply] at this
    change g * h * g⁻¹ = h at this
    calc h * g = g * h * g⁻¹ * g := by rw [this]
      _ = g * h := by group
  have comm : ∀ a b : G, a * b = b * a :=
    (MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center _ hker).is_comm.comm
  let ι : MulAut G :=
    { toFun := fun x => x⁻¹, invFun := fun x => x⁻¹,
      left_inv := fun x => inv_inv x, right_inv := fun x => inv_inv x,
      map_mul' := fun a b => by rw [mul_inv_rev, comm] }
  have hι : ι = 1 := invol_trivial hp hp2 e ι (by ext x; simp [ι])
  have hinv : ∀ x : G, x⁻¹ = x := fun x => by
    have := congrArg (fun f : MulAut G => f x) hι
    simpa [ι] using this
  letI : CommGroup G := { ‹Group G› with mul_comm := comm }
  have h2 : ∀ x : Additive G, (2 : ℕ) • x = 0 := by
    intro x
    rw [two_nsmul]
    change Additive.ofMul (x.toMul * x.toMul) = Additive.ofMul 1
    congr 1
    nth_rewrite 1 [← hinv x.toMul]
    exact inv_mul_cancel _
  letI : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule h2
  let b := Module.Basis.ofVectorSpace (ZMod 2) (Additive G)
  -- nontrivial automorphism
  set φ : MulAut G := e.symm (Multiplicative.ofAdd 1) with hφ
  have hφ1 : φ ≠ 1 := by
    intro h
    have := congrArg e h
    rw [hφ, MulEquiv.apply_symm_apply, MulEquiv.map_one] at this
    have h1 : (1 : ZMod p) = 0 := by
      have := congrArg Multiplicative.toAdd this
      simpa using this
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    exact one_ne_zero h1
  obtain ⟨x, hx⟩ : ∃ x, φ x ≠ x := by
    by_contra hc
    push Not at hc
    exact hφ1 (MulEquiv.ext hc)
  by_cases hsub : ∃ i j : Module.Basis.ofVectorSpaceIndex (ZMod 2) (Additive G), i ≠ j
  · obtain ⟨i, j, hij⟩ := hsub
    let τ := b.equiv b (Equiv.swap i j)
    let σ : MulAut G :=
      { toFun := fun x => Additive.toMul (τ (Additive.ofMul x)),
        invFun := fun x => Additive.toMul (τ.symm (Additive.ofMul x)),
        left_inv := fun x => by simp,
        right_inv := fun x => by simp,
        map_mul' := fun a c => by
          change Additive.toMul (τ (Additive.ofMul a + Additive.ofMul c)) = _
          rw [map_add]; rfl }
    have hσ : σ * σ = 1 := by
      ext y
      change Additive.toMul (τ (τ (Additive.ofMul y))) = y
      have : ∀ v, τ (τ v) = v := by
        intro v
        have h' : (τ.trans τ) = LinearEquiv.refl _ _ := by
          apply b.ext'
          intro k
          simp [τ, Module.Basis.equiv_apply, Equiv.swap_apply_self]
        exact LinearEquiv.congr_fun h' v
      rw [this]; rfl
    have hσ1 := invol_trivial hp hp2 e σ hσ
    have : τ (b i) = b i := by
      have := congrArg (fun f : MulAut G => f (Additive.toMul (b i))) hσ1
      simpa [σ] using this
    rw [show τ (b i) = b j by simp [τ, Module.Basis.equiv_apply]] at this
    exact hij (b.injective this).symm
  · push Not at hsub
    have key : ∀ v w : Additive G, v ≠ 0 → w ≠ 0 → v = w := by
      intro v w hv hw
      apply b.repr.injective
      have hc : ∀ u : Additive G, u ≠ 0 → ∀ k, b.repr u k = 1 := by
        intro u hu k
        obtain ⟨k0, hk0⟩ : ∃ k0, b.repr u k0 ≠ 0 := by
          by_contra hc
          push Not at hc
          apply hu
          apply b.repr.injective
          ext k1
          simp [hc k1]
        rw [hsub k k0]
        generalize b.repr u k0 = c at hk0
        fin_cases c
        · exact absurd rfl hk0
        · rfl
      ext k
      rw [hc v hv k, hc w hw k]
    have hx0 : Additive.ofMul x ≠ 0 := by
      intro h
      apply hx
      have : x = 1 := h
      rw [this, map_one]
    have hy0 : Additive.ofMul (φ x) ≠ 0 := by
      intro h
      apply hx0
      have : φ x = 1 := h
      have : x = 1 := by
        apply φ.injective; rw [this, map_one]
      rw [this]; rfl
    exact hx (key _ _ hy0 hx0)

end W274

open OMA.S_mo_356122 in
theorem OMA.solution : type_of% @OMA.S_mo_356122.main := by
  refine ⟨?_, ?_⟩
  · refine ⟨Multiplicative (ZMod 3), inferInstance, ⟨?_⟩⟩
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine MulEquiv.trans ?_ (W274.Ueq 2).symm
    apply mulEquivOfPrimeCardEq (p := 2)
    · rw [Nat.card_congr (MulAutMultiplicative (ZMod 3)).toEquiv]
      rw [Nat.card_congr (Multiplicative.ofAdd.symm)]
      rw [Nat.card_congr (ZMod.AddAutEquivUnits 3).toEquiv]
      rw [Nat.card_congr (Additive.ofMul.symm)]
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      decide
    · rw [Nat.card_congr (Multiplicative.ofAdd.symm), Nat.card_zmod]
  · rintro p hp hp2 ⟨G, hG, ⟨e⟩⟩
    exact W274.noaut hp hp2 G (e.trans (W274.Ueq p))
