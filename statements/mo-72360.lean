import Mathlib

/-!
# Pseudoinverse of a column submatrix from the pseudoinverse of the full matrix

MathOverflow question by Jason DeVita, CC BY-SA 3.0.
Source: https://mathoverflow.net/questions/72360
License: https://creativecommons.org/licenses/by-sa/3.0/
Credit: @thomasharvey94

Cline's column deletion algorithm is recorded by Qing Wang and Liang Zhang,
"Online Updating the Generalized Inverse of Centered Matrices", AAAI 2011,
Lemma 2 (the original, uncentered matrix). The project board reference is due
to @davidNbreslauer. We formalize both branches over complex rectangular
matrices. Index equivalences permit selection of any column before deletion.
-/

namespace OMA.S_mo_72360
open Matrix

def MoorePenrose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (D : Matrix n m ℂ) : Prop :=
  A*D*A=A ∧ D*A*D=D ∧ (A*D)ᴴ=A*D ∧ (D*A)ᴴ=D*A

noncomputable def update {m n : Type*} [Fintype m]
    (a : Matrix m Unit ℂ) (d : Matrix Unit m ℂ) (G : Matrix n m ℂ) : Matrix n m ℂ :=
  let pivot := 1-(d*a) () ()
  if pivot=0 then G-((d*dᴴ) () ())⁻¹ • ((G*dᴴ)*d)
  else G+pivot⁻¹ • ((G*a)*d)

inductive Deletions (k : ℕ) : ℕ → Type where
  | done : Deletions k k
  | drop {n : ℕ} (i : Fin (n+1)) (rest : Deletions k n) : Deletions k (n+1)

def Deletions.kept {k : ℕ} : {n : ℕ} → Deletions k n → Fin k ↪o Fin n
  | _, .done => (OrderIso.refl _).toOrderEmbedding
  | _, .drop i rest => rest.kept.trans i.succAboveOrderEmb

noncomputable def Deletions.run {m : Type*} [Fintype m] {k : ℕ} : {n : ℕ} → Deletions k n →
    Matrix m (Fin n) ℂ → Matrix (Fin n) m ℂ → Matrix (Fin k) m ℂ
  | _, .done, _, D => D
  | _, .drop i rest, A, D => rest.run (A.submatrix id i.succAbove)
      (update (fun x _ => A x i) (fun _ x => D i x) (D.submatrix i.succAbove id))

theorem main :
    (∀ {m n : Type*} [Fintype m] [Fintype n]
      (a : Matrix m Unit ℂ) (B : Matrix m n ℂ) (d : Matrix Unit m ℂ) (G : Matrix n m ℂ),
      MoorePenrose (fromCols a B) (fromRows d G) →
      (1-(d*a) () ()=0 → (d*dᴴ) () () ≠ 0) ∧
      (1-(d*a) () ()≠0 ↔ ∃ u : Matrix n Unit ℂ, B*u=a) ∧
      ∀ Z, MoorePenrose B Z ↔ Z=update a d G) ∧
    (∀ {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] (e : k ≃ n)
      (A : Matrix m n ℂ) (D : Matrix n m ℂ), MoorePenrose A D ↔
      MoorePenrose (A.submatrix id e) (D.submatrix e id)) ∧
    (∀ {m : Type*} [Fintype m] {k n : ℕ} (s : Deletions k n) (A : Matrix m (Fin n) ℂ)
      (D : Matrix (Fin n) m ℂ), MoorePenrose A D →
      MoorePenrose (A.submatrix id s.kept) (s.run A D)) ∧
    (∀ {k n : ℕ} (f : Fin k ↪o Fin n), ∃ s : Deletions k n, s.kept=f) := by
  sorry

end OMA.S_mo_72360
