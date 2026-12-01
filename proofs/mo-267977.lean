import OMAStatements.S_mo_267977
import Mathlib
open scoped Pointwise
open OMA.S_mo_267977

private theorem calcMu (H : Type*) [CommMonoid H] (k : ℕ) (hk : 0 < k) :
    mu H k = (if k = 1 ∨ M H ^ 2 = M H then 0 else 1) := by
  classical
  have absorb (x y : H) (hx : x ∈ M H) : x*y ∈ M H := by
    intro hxy
    exact hx (isUnit_of_mul_isUnit_left hxy)
  have prime : PrimeSet H (M H) := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; exact h isUnit_one
    · intro x hx y; exact absorb x y hx
    · intro x y hxy
      by_contra! hn
      exact hxy ((Classical.not_not.mp hn.1).mul (Classical.not_not.mp hn.2))
  have down (n : ℕ) : M H ^ (n+1) ⊆ M H := by
    rw [pow_succ]
    intro a ha
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp ha
    rw [mul_comm]
    exact absorb y x hy
  have pow2sub (n : ℕ) : M H ^ (n+2) ⊆ M H ^ 2 := by
    rw [pow_succ, pow_two]
    exact Set.mul_subset_mul (down n) (fun _ hx => hx)
  have eqv : M H ^ k = M H ↔ k = 1 ∨ M H ^ 2 = M H := by
    constructor
    · intro e
      by_cases h : k = 1
      · exact Or.inl h
      · right
        obtain ⟨n, rfl⟩ : ∃ n, k = n+1+1 := ⟨k-2, by omega⟩
        exact Set.Subset.antisymm (down 1) (e.ge.trans (pow2sub n))
    · rintro (rfl | h)
      · simp
      · obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
        clear hk
        induction n with
        | zero => simp
        | succ n ih => rw [pow_succ, ih, ← pow_two, h]
  have uniq (p : Set H) (hp : PrimeSet H p) (hs : M H ^ k ⊆ p) : p = M H := by
    apply Set.Subset.antisymm
    · intro x hx hu
      obtain ⟨u, rfl⟩ := hu
      exact hp.1 (by simpa using hp.2.1 _ hx (↑(u⁻¹) : H))
    · intro x hx
      have hxp : x^k ∈ p := hs (Set.pow_mem_pow hx (n := k))
      by_contra hn
      have aux (n : ℕ) : x^n ∉ p := by
        induction n with
        | zero => simpa using hp.1
        | succ n ih =>
            rw [pow_succ]
            intro h'
            exact (hp.2.2 _ _ h').elim ih hn
      exact aux k hxp
  unfold mu
  by_cases he : k = 1 ∨ M H ^ 2 = M H
  · rw [if_pos he]
    apply le_antisymm
    · apply sSup_le
      rintro z ⟨n, rfl, hn, p, hp0, hc⟩
      obtain ⟨pr, hlt⟩ := hc 0 hn
      rw [hp0] at hlt
      have ep : p 1 = M H := uniq _ pr hlt.le
      rw [ep, (eqv.mpr he)] at hlt
      exact (lt_irrefl _ hlt).elim
    · exact bot_le
  · rw [if_neg he]
    apply le_antisymm
    · apply sSup_le
      rintro z ⟨n, rfl, hn, p, hp0, hc⟩
      by_contra! bad
      have hn' : 1 < n := by exact_mod_cast bad
      obtain ⟨pr, hlt⟩ := hc 0 hn
      obtain ⟨pr', hlt'⟩ := hc 1 hn'
      rw [hp0] at hlt
      have ep : p 1 = M H := uniq _ pr hlt.le
      have ep' : p 2 = M H := uniq _ pr' (hlt.le.trans hlt'.le)
      rw [ep, ep'] at hlt'
      exact (lt_irrefl _ hlt').elim
    · apply le_sSup
      refine ⟨1, by simp, by decide, (fun i => if i = 0 then M H ^ k else M H), by simp, ?_⟩
      intro i hi
      have hi0 : i = 0 := by omega
      subst i
      change PrimeSet H (M H) ∧ M H ^ k ⊂ M H
      refine ⟨prime, Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩⟩
      · cases k with
        | zero => omega
        | succ n => exact down n
      · intro e; exact he (eqv.mp e)

theorem OMA.solution : type_of% @OMA.S_mo_267977.main := by
  intro H _
  refine ⟨?_, ?_, ?_⟩
  · intro k hk; exact calcMu H k hk
  · rw [calcMu ℕ 1 (by decide)]; simp
  · rw [calcMu ℕ 2 (by decide)]
    have h : M ℕ ^ 2 ≠ M ℕ := by
      intro e
      have h2 : 2 ∈ M ℕ := by simp [M]
      have h' := e.ge h2
      rw [pow_two] at h'
      obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp h'
      have ha' : a ≠ 1 := by simpa [M] using ha
      have hb' : b ≠ 1 := by simpa [M] using hb
      have hd : a ∣ 2 := ⟨b, hab.symm⟩
      rcases (Nat.dvd_prime Nat.prime_two).mp hd with ha1 | ha2
      · omega
      · subst a
        omega
    simp [h]
