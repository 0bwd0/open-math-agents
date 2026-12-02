import OMAStatements.S_mo_462822
import Mathlib

structure OMA.W286.Heis where
  a : ℤ
  b : ℤ
  c : ℤ

namespace OMA.W286.Heis

theorem ext' {x y : Heis} (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c) : x = y := by
  cases x; cases y; simp_all

instance : Mul Heis := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One Heis := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heis := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

@[simp] theorem mul_a (x y : Heis) : (x * y).a = x.a + y.a := rfl
@[simp] theorem mul_b (x y : Heis) : (x * y).b = x.b + y.b := rfl
@[simp] theorem mul_c (x y : Heis) : (x * y).c = x.c + y.c + x.a * y.b := rfl
@[simp] theorem one_a : (1 : Heis).a = 0 := rfl
@[simp] theorem one_b : (1 : Heis).b = 0 := rfl
@[simp] theorem one_c : (1 : Heis).c = 0 := rfl
@[simp] theorem inv_a (x : Heis) : (x⁻¹).a = -x.a := rfl
@[simp] theorem inv_b (x : Heis) : (x⁻¹).b = -x.b := rfl
@[simp] theorem inv_c (x : Heis) : (x⁻¹).c = -x.c + x.a * x.b := rfl

instance : Group Heis where
  mul_assoc x y z := ext' (by simp <;> ring) (by simp <;> ring) (by simp <;> ring)
  one_mul x := ext' (by simp) (by simp) (by simp)
  mul_one x := ext' (by simp) (by simp) (by simp)
  inv_mul_cancel x := ext' (by simp) (by simp) (by simp <;> ring)

def proj : Heis →* Multiplicative (ℤ × ℤ) where
  toFun x := Multiplicative.ofAdd (x.a, x.b)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem nil : Group.IsNilpotent Heis := by
  apply Subgroup.isNilpotent_of_ker_le_center proj
  intro x hx
  rw [MonoidHom.mem_ker] at hx
  have h1 : x.a = 0 := congrArg (fun p => (Multiplicative.toAdd p).1) hx
  have h2 : x.b = 0 := congrArg (fun p => (Multiplicative.toAdd p).2) hx
  rw [Subgroup.mem_center_iff]
  intro g
  exact ext' (by simp <;> ring) (by simp <;> ring) (by simp [h1, h2] <;> ring)

def negAut : Heis ≃* Heis where
  toFun x := ⟨-x.a, -x.b, x.c⟩
  invFun x := ⟨-x.a, -x.b, x.c⟩
  left_inv x := by cases x; simp
  right_inv x := by cases x; simp
  map_mul' x y := ext' (by simp <;> ring) (by simp <;> ring) (by simp)

@[simp] theorem negAut_a (x : Heis) : (negAut x).a = -x.a := rfl
@[simp] theorem negAut_b (x : Heis) : (negAut x).b = -x.b := rfl
@[simp] theorem negAut_c (x : Heis) : (negAut x).c = x.c := rfl

theorem zpow_eq (n : ℕ) : (⟨0, 0, 1⟩ : Heis) ^ n = ⟨0, 0, n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    exact ext' (by simp) (by simp) (by simp)

end OMA.W286.Heis

open OMA.W286.Heis in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462822.main) := by
  intro h
  have hyp : ∀ x : OMA.W286.Heis, ∃ n : ℕ, 0 < n ∧ ∃ y : OMA.W286.Heis,
      Abelianization.of (x ^ n) = Abelianization.of (negAut y * y⁻¹) := by
    intro x
    refine ⟨2, by norm_num, x⁻¹, ?_⟩
    set k : ℤ := 2 * x.c - x.a * x.b
    have e : x ^ 2 = (negAut x⁻¹ * x⁻¹⁻¹) * ((⟨1, 0, 0⟩ : OMA.W286.Heis) * ⟨0, k, 0⟩ *
        (⟨1, 0, 0⟩ : OMA.W286.Heis)⁻¹ * (⟨0, k, 0⟩ : OMA.W286.Heis)⁻¹) := by
      rw [pow_two]
      exact ext' (by simp <;> ring) (by simp <;> ring) (by simp [k] <;> ring)
    rw [e, map_mul (Abelianization.of) (negAut x⁻¹ * x⁻¹⁻¹)]
    simp only [map_mul, map_inv]
    rw [mul_comm (Abelianization.of (⟨1, 0, 0⟩ : OMA.W286.Heis))
      (Abelianization.of (⟨0, k, 0⟩ : OMA.W286.Heis))]
    simp
  have hz : (⟨0, 0, 1⟩ : OMA.W286.Heis) ∈ Subgroup.center OMA.W286.Heis := by
    rw [Subgroup.mem_center_iff]
    intro g
    exact ext' (by simp <;> ring) (by simp <;> ring) (by simp <;> ring)
  obtain ⟨n, hn, w, hw, hzw⟩ := h OMA.W286.Heis nil negAut hyp _ hz
  rw [Subgroup.mem_center_iff] at hw
  have hw1 := hw ⟨1, 0, 0⟩
  have hw2 := hw ⟨0, 1, 0⟩
  have hb : w.b = 0 := by
    have := congrArg OMA.W286.Heis.c hw1
    simp at this; linarith
  have ha : w.a = 0 := by
    have := congrArg OMA.W286.Heis.c hw2
    simp at this; linarith
  rw [zpow_eq] at hzw
  have := congrArg OMA.W286.Heis.c hzw
  simp [ha, hb] at this
  omega

