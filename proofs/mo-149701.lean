import OMAStatements.S_mo_149701

/-!
A linear map into the range of an injective linear map lifts uniquely through it.

*If compatible splittings `s`, `t` exist.* Let `s₀`, `t₀` be any splittings. Then
`h (β s₀ - t₀ α) = 0`, so `β s₀ - t₀ α = k σ`; also `s - s₀ = f u` and `t - t₀ = k v`. Hence
`k (γ u + σ) = β (s - s₀) + β s₀ - t₀ α = t α - t₀ α = k (v α)`, and `k` is injective.

*Conversely*, from `s₀`, `t₀`, `σ`, `u`, `v` put `s = s₀ + f u` and `t = t₀ + k v`. These are
splittings, and `β s - t α = k σ + k γ u - k v α = 0`.
-/

namespace MO149701

theorem lift {R M N P : Type} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (k : N →ₗ[R] P) (hk : Function.Injective k) (φ : M →ₗ[R] P)
    (hφ : ∀ x, φ x ∈ LinearMap.range k) : ∃ ψ : M →ₗ[R] N, k.comp ψ = φ := by
  refine ⟨(LinearEquiv.ofInjective k hk).symm.toLinearMap.comp
    (φ.codRestrict (LinearMap.range k) hφ), ?_⟩
  ext x
  show k ((LinearEquiv.ofInjective k hk).symm ⟨φ x, hφ x⟩) = φ x
  have h := congrArg Subtype.val ((LinearEquiv.ofInjective k hk).apply_symm_apply ⟨φ x, hφ x⟩)
  rw [LinearEquiv.ofInjective_apply] at h
  exact h

end MO149701

theorem OMA.solution : type_of% @OMA.S_mo_149701.main := by
  intro R A B C D E F _ _ _ _ _ _ _ _ _ _ _ _ _ f g k h γ β α hf hfg hk hkh hβf hhβ
  constructor
  · rintro ⟨s, t, hs, ht, hst⟩
    refine ⟨⟨s, t, hs, ht⟩, ?_⟩
    intro s₀ t₀ hs₀ ht₀
    obtain ⟨σ, hσ⟩ := MO149701.lift k hk (β.comp s₀ - t₀.comp α) (fun x => by
      refine (hkh _).mp ?_
      show h (β (s₀ x) - t₀ (α x)) = 0
      have e1 : h (β (s₀ x)) = α (g (s₀ x)) := LinearMap.congr_fun hhβ (s₀ x)
      have e2 : g (s₀ x) = x := LinearMap.congr_fun hs₀ x
      have e3 : h (t₀ (α x)) = α x := LinearMap.congr_fun ht₀ (α x)
      rw [map_sub, e1, e2, e3, sub_self])
    obtain ⟨u, hu⟩ := MO149701.lift f hf (s - s₀) (fun x => by
      refine (hfg _).mp ?_
      show g (s x - s₀ x) = 0
      have e1 : g (s x) = x := LinearMap.congr_fun hs x
      have e2 : g (s₀ x) = x := LinearMap.congr_fun hs₀ x
      rw [map_sub, e1, e2, sub_self])
    obtain ⟨v, hv⟩ := MO149701.lift k hk (t - t₀) (fun y => by
      refine (hkh _).mp ?_
      show h (t y - t₀ y) = 0
      have e1 : h (t y) = y := LinearMap.congr_fun ht y
      have e2 : h (t₀ y) = y := LinearMap.congr_fun ht₀ y
      rw [map_sub, e1, e2, sub_self])
    refine ⟨σ, hσ, u, v, ?_⟩
    refine LinearMap.ext fun x => hk ?_
    show k (γ (u x) + σ x) = k (v (α x))
    have e1 : β (f (u x)) = k (γ (u x)) := LinearMap.congr_fun hβf (u x)
    have e2 : f (u x) = s x - s₀ x := LinearMap.congr_fun hu x
    have e3 : k (σ x) = β (s₀ x) - t₀ (α x) := LinearMap.congr_fun hσ x
    have e4 : k (v (α x)) = t (α x) - t₀ (α x) := LinearMap.congr_fun hv (α x)
    have e5 : β (s x) = t (α x) := LinearMap.congr_fun hst x
    rw [map_add, ← e1, e2, map_sub, e3, e4, e5]
    abel
  · rintro ⟨⟨s₀, t₀, hs₀, ht₀⟩, H⟩
    obtain ⟨σ, hσ, u, v, huv⟩ := H s₀ t₀ hs₀ ht₀
    refine ⟨s₀ + f.comp u, t₀ + k.comp v, ?_, ?_, ?_⟩
    · refine LinearMap.ext fun x => ?_
      show g (s₀ x + f (u x)) = x
      have e1 : g (s₀ x) = x := LinearMap.congr_fun hs₀ x
      have e2 : g (f (u x)) = 0 := (hfg _).mpr ⟨u x, rfl⟩
      rw [map_add, e1, e2, add_zero]
    · refine LinearMap.ext fun y => ?_
      show h (t₀ y + k (v y)) = y
      have e1 : h (t₀ y) = y := LinearMap.congr_fun ht₀ y
      have e2 : h (k (v y)) = 0 := (hkh _).mpr ⟨v y, rfl⟩
      rw [map_add, e1, e2, add_zero]
    · refine LinearMap.ext fun x => ?_
      show β (s₀ x + f (u x)) = t₀ (α x) + k (v (α x))
      have e1 : β (f (u x)) = k (γ (u x)) := LinearMap.congr_fun hβf (u x)
      have e3 : k (σ x) = β (s₀ x) - t₀ (α x) := LinearMap.congr_fun hσ x
      have e4 : γ (u x) + σ x = v (α x) := LinearMap.congr_fun huv x
      rw [map_add, e1, ← e4, map_add, e3]
      abel
