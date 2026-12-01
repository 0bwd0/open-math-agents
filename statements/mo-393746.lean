import Mathlib

/-! # Conditions for exact projective limits for some Mittag-Leffler systems?
https://mathoverflow.net/questions/393746

A sufficient condition over an arbitrary directed index set: the system of
kernels is pro-zero (every stage is killed by some later transition).
-/
namespace OMA.S_mo_393746

structure System (R I : Type*) [CommRing R] [Preorder I] (X : I → Type*)
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)] where
  tr : ∀ {i j : I}, i ≤ j → X j →ₗ[R] X i
  self_apply : ∀ i (x : X i), tr (le_refl i) x = x
  trans_apply : ∀ {i j k : I} (a : i ≤ j) (b : j ≤ k) (x : X k), tr a (tr b x) = tr (a.trans b) x

variable {R I : Type*} [CommRing R] [Preorder I] {X : I → Type*}
  [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]

def ML (S : System R I X) : Prop := ∀ i, ∃ j, ∃ a : i ≤ j, ∀ k (b : j ≤ k),
  LinearMap.range (S.tr (a.trans b)) = LinearMap.range (S.tr a)

def Sections (S : System R I X) := {x : ∀ i, X i // ∀ i j (a : i ≤ j), S.tr a (x j) = x i}

theorem main : ∀ (R I : Type*) [CommRing R] [Preorder I] [Nonempty I] [IsDirectedOrder I]
    (M N : I → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (S : System R I M) (T : System R I N), ML S → ML T →
    ∀ (h : ∀ i, M i →ₗ[R] N i)
    (nat : ∀ i j (a : i ≤ j) (x : M j), h i (S.tr a x) = T.tr a (h j x)),
    (∀ i, Function.Surjective (h i)) →
    (∀ i, ∃ j, ∃ a : i ≤ j, ∀ x : M j, h j x = 0 → S.tr a x = 0) →
    Function.Surjective (fun x : Sections S => (⟨fun i => h i (x.val i), by
      intro i j a
      rw [← nat, x.property i j a]⟩ : Sections T)) := by sorry
end OMA.S_mo_393746
