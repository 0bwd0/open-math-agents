import OMAStatements.S_arxiv_2409_00645
import Mathlib

namespace OMA.W267A
open OMA.S_arxiv_2409_00645

lemma R_apply' {G : Type} [Group G] {m : ℕ} (g : G) (p : Fin m × G) :
    R m g p = (p.1, p.2 * g) := rfl

lemma fwd {G : Type} [Group G] [Fintype G] {m : ℕ} (S : Fin m → Fin m → Set G)
    (n : Equiv.Perm (Fin m × G)) (hA : IsAut S n) (hN : Normalizes m n) :
    ∃ α : G ≃* G, ∃ σ : Equiv.Perm (Fin m), ∃ h : Fin m → G,
        (∀ i x, n (i, x) = (σ i, h i * α x)) ∧
        ∀ i j, S (σ i) (σ j) = {t | ∃ s ∈ S i j, t = h j * α s * (h i)⁻¹} := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    exact ⟨MulEquiv.refl G, 1, fun _ => 1, fun i => i.elim0, fun i => i.elim0⟩
  have i0 : Fin m := ⟨0, hm⟩
  have hφ : ∀ g : G, ∃ g' : G, R m g' = n * R m g * n⁻¹ := fun g =>
    let ⟨g', hg'⟩ := (hN (R m g)).1 ⟨g, rfl⟩
    ⟨g', hg'⟩
  choose φ hφ using hφ
  have P1 : ∀ i x g, n (i, x * g) = ((n (i, x)).1, (n (i, x)).2 * φ g) := by
    intro i x g
    have := congrArg (fun p => p (n (i, x))) (hφ g)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this
    rw [R_apply', R_apply'] at this
    exact this.symm
  set σ' : Fin m → Fin m := fun i => (n (i, 1)).1 with hσ'
  set h : Fin m → G := fun i => (n (i, 1)).2 with hh
  have form : ∀ i x, n (i, x) = (σ' i, h i * φ x) := by
    intro i x
    have := P1 i 1 x
    rw [one_mul] at this
    rw [this]
  have φmul : ∀ a b, φ (a * b) = φ a * φ b := by
    intro a b
    have h1 := form i0 (a * b)
    rw [P1 i0 a b, form i0 a] at h1
    have h2 := congrArg Prod.snd h1
    simp only at h2
    rw [mul_assoc] at h2
    exact (mul_left_cancel h2).symm
  have φinj : Function.Injective φ := by
    intro a b hab
    have : n (i0, a) = n (i0, b) := by rw [form, form, hab]
    exact congrArg Prod.snd (n.injective this)
  have φsurj : Function.Surjective φ := Finite.injective_iff_surjective.mp φinj
  let α : G ≃* G := MulEquiv.ofBijective (MonoidHom.mk' φ φmul) ⟨φinj, φsurj⟩
  have hα : ∀ x, α x = φ x := fun x => rfl
  have φone : φ 1 = 1 := by
    have := φmul 1 1
    rw [one_mul] at this
    exact (mul_eq_left.mp this.symm)
  have σ'inj : Function.Injective σ' := by
    intro a b hab
    obtain ⟨y, hy⟩ := φsurj ((h b)⁻¹ * h a)
    have : n (b, y) = n (a, 1) := by
      rw [form, form, hy, φone, mul_one, mul_inv_cancel_left, hab]
    exact (congrArg Prod.fst (n.injective this)).symm
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective σ' (Finite.injective_iff_bijective.mp σ'inj)
  have hσ : ∀ i, σ i = σ' i := fun i => rfl
  refine ⟨α, σ, h, fun i x => by rw [hσ, hα, form], ?_⟩
  intro i j
  have arc : ∀ s, s ∈ S i j ↔ h j * φ s * (h i)⁻¹ ∈ S (σ' i) (σ' j) := by
    intro s
    have := hA (i, 1) (j, s)
    simp only [Arc, form, φone, mul_one, inv_one] at this
    exact this
  ext t
  simp only [Set.mem_ofPred_eq, hσ, hα]
  constructor
  · intro ht
    obtain ⟨s, hs⟩ := φsurj ((h j)⁻¹ * t * h i)
    refine ⟨s, (arc s).2 ?_, ?_⟩
    · rw [hs]; simpa [mul_assoc] using ht
    · rw [hs]; group
  · rintro ⟨s, hs, rfl⟩
    exact (arc s).1 hs

lemma bwd {G : Type} [Group G] {m : ℕ} (S : Fin m → Fin m → Set G)
    (n : Equiv.Perm (Fin m × G)) (α : G ≃* G) (σ : Equiv.Perm (Fin m)) (h : Fin m → G)
    (hn : ∀ i x, n (i, x) = (σ i, h i * α x))
    (hS : ∀ i j, S (σ i) (σ j) = {t | ∃ s ∈ S i j, t = h j * α s * (h i)⁻¹}) :
    IsAut S n ∧ Normalizes m n := by
  have comm : ∀ g, n * R m g = R m (α g) * n := by
    intro g
    ext ⟨i, x⟩ : 1
    simp only [Equiv.Perm.mul_apply, R_apply', hn, map_mul, mul_assoc]
  have conj : ∀ g, n * R m g * n⁻¹ = R m (α g) := by
    intro g
    rw [comm, mul_inv_cancel_right]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, x⟩ ⟨j, y⟩
    simp only [Arc, hn, hS, Set.mem_ofPred_eq]
    constructor
    · intro hyx
      exact ⟨y * x⁻¹, hyx, by rw [map_mul, map_inv]; group⟩
    · rintro ⟨s, hs, hst⟩
      have : α (y * x⁻¹) = α s := by
        rw [map_mul, map_inv]
        have h2 : h j * α y * (α x)⁻¹ * (h i)⁻¹ = h j * α s * (h i)⁻¹ := by
          rw [← hst]; group
        have h3 := mul_right_cancel h2
        rw [mul_assoc] at h3
        exact mul_left_cancel h3
      rw [α.injective this]
      exact hs
  · intro p
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨α g, (conj g).symm⟩
    · rintro ⟨g', hg'⟩
      refine ⟨α.symm g', ?_⟩
      have : n * R m (α.symm g') * n⁻¹ = n * p * n⁻¹ := by
        rw [conj, MulEquiv.apply_symm_apply, hg']
      exact mul_left_cancel (mul_right_cancel this)

end OMA.W267A

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_00645.main := by
  intro G _ _ m S _ n
  constructor
  · rintro ⟨hA, hN⟩
    exact OMA.W267A.fwd S n hA hN
  · rintro ⟨α, σ, h, hn, hS⟩
    exact OMA.W267A.bwd S n α σ h hn hS
