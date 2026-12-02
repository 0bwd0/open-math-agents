import OMAReductions.R_mo_494950_R1

/-! The geometric realization of a finite square-grid walk is separate from
finding the walks. A step crosses a unit face square between two different
edges. Opposite edges wrap the entire square; adjacent edges use a diagonal
fold. Edge labels may reverse at joins. -/
namespace OMA.R_mo_494950_R1_H2_R1
open OMA.S_mo_494950

def H1 : Prop := ∀ k : ℕ, 0 < k → ∃ n : ℕ, 0 < n ∧ n ≤ 6*(2*k)^2+12*(2*k) ∧
  let m := 2*k
  let cell := Fin 3 × Bool × Fin m × Fin m
  let corner (s : Fin 4) (b : Bool) : Bool × Bool := ![(false,b),(true,b),(b,false),(b,true)] s
  let vertex (c : cell) (s : Fin 4) (b : Bool) : Fin 3 → ℤ :=
    let p := corner s b
    c.1.insertNth (if c.2.1 then m else 0)
      ![(c.2.2.1.val:ℤ)+(if p.1 then 1 else 0),(c.2.2.2.val:ℤ)+(if p.2 then 1 else 0)]
  ∃ (atCell : Fin n → cell) (enter leave : Fin n → Fin 4),
    (∀ i, enter i ≠ leave i) ∧
    (∀ i j : Fin n, j.val=i.val+1 → ∃ r : Bool, ∀ b : Bool,
      vertex (atCell i) (leave i) b=vertex (atCell j) (enter j) (b ^^ r)) ∧
    (∀ c, ∃ i, atCell i=c ∧ leave i=(![1,0,3,2] : Fin 4 → Fin 4) (enter i))

def H2 : Prop := ∀ m n : ℕ, 0 < m → 0 < n →
  (let cell := Fin 3 × Bool × Fin m × Fin m
    let corner (s : Fin 4) (b : Bool) : Bool × Bool := ![(false,b),(true,b),(b,false),(b,true)] s
    let vertex (c : cell) (s : Fin 4) (b : Bool) : Fin 3 → ℤ :=
      let p := corner s b
      c.1.insertNth (if c.2.1 then m else 0)
        ![(c.2.2.1.val:ℤ)+(if p.1 then 1 else 0),(c.2.2.2.val:ℤ)+(if p.2 then 1 else 0)]
    ∃ (atCell : Fin n → cell) (enter leave : Fin n → Fin 4),
      (∀ i, enter i ≠ leave i) ∧
      (∀ i j : Fin n, j.val=i.val+1 → ∃ r : Bool, ∀ b : Bool,
        vertex (atCell i) (leave i) b=vertex (atCell j) (enter j) (b ^^ r)) ∧
      (∀ c, ∃ i, atCell i=c ∧ leave i=(![1,0,3,2] : Fin 4 → Fin 4) (enter i))) →
  ∀ r : ℕ, 0 < r → (n:ℝ)/((m:ℝ)^2*r) ∈ feasible r

theorem main : H1 → H2 → OMA.R_mo_494950_R1.H2 := by
  intro paths wrap r hr ε hε
  have rp : (0:ℝ) < r := by exact_mod_cast hr
  have ep : 0 < ε*(r:ℝ) := mul_pos hε rp
  obtain ⟨k,hk⟩ := exists_nat_gt (12/(ε*r))
  have kp : (0:ℝ)<k := lt_trans (by positivity) hk
  have kn : 0<k := by exact_mod_cast kp
  obtain ⟨n,hn,bd,path⟩ := paths k kn
  have feasibleA := wrap _ _ (by omega) hn path r hr
  refine ⟨_,feasibleA,?_⟩
  let m : ℝ := 2*k
  have mp : 0 < m := by dsimp [m];positivity
  have bound : (n:ℝ) ≤ 6*m^2+12*m := by dsimp [m];exact_mod_cast bd
  have strict : 12 < ε*r*m := by
    dsimp [m]
    nlinarith [(div_lt_iff₀ ep).mp hk,mul_pos kp ep]
  push_cast
  change (n:ℝ)/(m^2*r) < 6/r+ε
  apply (div_lt_iff₀ (by positivity : 0 < m^2*(r:ℝ))).mpr
  calc
    (n:ℝ) ≤ 6*m^2+12*m := bound
    _ < 6*m^2+(ε*r*m)*m := by linarith [mul_lt_mul_of_pos_right strict mp]
    _ = (6/(r:ℝ)+ε)*(m^2*r) := by field_simp <;> ring

end OMA.R_mo_494950_R1_H2_R1

