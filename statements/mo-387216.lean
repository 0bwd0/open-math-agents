import Mathlib

/-! # Multiplication of two Pauli strings
Source: https://mathoverflow.net/questions/387216

At each site keep the unsigned Pauli letter, and accumulate the local scalar
(1 for identities or equal letters, i for cyclic order, -i for reverse order).
-/
namespace OMA.S_mo_387216

inductive Letter where | id | x | y | z
open Letter

noncomputable def mat : Letter → Matrix (Fin 2) (Fin 2) ℂ
  | Letter.id => !![1, 0; 0, 1]
  | Letter.x => !![0, 1; 1, 0]
  | Letter.y => !![0, -Complex.I; Complex.I, 0]
  | Letter.z => !![1, 0; 0, -1]

def combine : Letter → Letter → Letter
  | .id, b => b
  | a, .id => a
  | .x, .y | .y, .x => .z
  | .y, .z | .z, .y => .x
  | .z, .x | .x, .z => .y
  | _, _ => .id

noncomputable def phase : Letter → Letter → ℂ
  | .x, .y | .y, .z | .z, .x => Complex.I
  | .y, .x | .z, .y | .x, .z => -Complex.I
  | _, _ => 1

def Basis : ℕ → Type
  | 0 => Fin 1
  | n+1 => Fin 2 × Basis n

instance basisFinite : (n : ℕ) → Fintype (Basis n)
  | 0 => inferInstanceAs (Fintype (Fin 1))
  | n+1 => letI := basisFinite n; inferInstanceAs (Fintype (Fin 2 × Basis n))

noncomputable def tensor : {n : ℕ} → (Fin n → Letter) → Matrix (Basis n) (Basis n) ℂ
  | 0, _ => fun _ _ => 1
  | _+1, a => Matrix.kronecker (mat (a 0)) (tensor (fun j => a j.succ))

theorem main : ∀ (n : ℕ) (a b : Fin n → Letter),
    tensor a * tensor b = (∏ j, phase (a j) (b j)) • tensor (fun j => combine (a j) (b j)) := by sorry

end OMA.S_mo_387216
