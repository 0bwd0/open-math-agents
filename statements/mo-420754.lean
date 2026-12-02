import Mathlib

/-!
For https://mathoverflow.net/questions/420754, how many matrix-vector or transposed
matrix-vector oracle calls are needed to compute an exact economy SVD of a full row
rank real n by m matrix? The exact count is n. The linear map T represents the
transpose, so it is injective, and its adjoint represents the original matrix.
The factors are an orthonormal basis u of row space coordinates, a positive
decreasing diagonal s, and orthonormal columns v, with T applied to u_i equal to
s_i times v_i. A transcript determines an SVD if the same output factors work for
every full row rank matrix giving those responses. Every adaptive algorithm must
pass this test along its queries, and the upper bound uses fixed queries.
There was no posted MathOverflow answer at the time of formalization.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_420754

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

def Agrees {n m : ℕ} (T B : Vec n →ₗ[ℝ] Vec m) (q : Vec n ⊕ Vec m) : Prop :=
  match q with
  | .inl x => T x = B x
  | .inr y => T.adjoint y = B.adjoint y

def ThinSVD {n m : ℕ} (T : Vec n →ₗ[ℝ] Vec m)
    (u : OrthonormalBasis (Fin n) ℝ (Vec n)) (s : Fin n → ℝ) (v : Fin n → Vec m) : Prop :=
  Antitone s ∧ (∀ i, 0 < s i) ∧ Orthonormal ℝ v ∧ ∀ i, T (u i) = s i • v i

theorem main : ∀ (n m : ℕ) (_ : 0 < n) (_ : n ≤ m) (T : Vec n →ₗ[ℝ] Vec m)
    (_ : Function.Injective T) (k : ℕ),
    (∃ (q : Fin k → Vec n ⊕ Vec m) (u : OrthonormalBasis (Fin n) ℝ (Vec n))
        (s : Fin n → ℝ) (v : Fin n → Vec m),
      ∀ B : Vec n →ₗ[ℝ] Vec m, Function.Injective B → (∀ j, Agrees T B (q j)) →
        ThinSVD B u s v) ↔ n ≤ k := by sorry

end OMA.S_mo_420754
