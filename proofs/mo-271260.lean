import OMAStatements.S_mo_271260
import Mathlib

open OMA.S_mo_271260

theorem OMA.solution : type_of% @OMA.S_mo_271260.main := by
  rintro G X Y _ _ _ ⟨⟨x⟩, _⟩ ⟨⟨y⟩, _⟩ ⟨a,b,hab⟩ ⟨A,ht,h⟩
  let q := fun (u : X) (v : Y) => Quot.mk (Balance G X Y) (u,v)
  have mv (g : G) (u : X) (v : Y) : q (g • u) v = q u (g • v) := Quot.sound (.move g u v)
  have eq : q ((a*b) • x) y = q ((b*a) • x) y := calc
    q ((a*b) • x) y = q x ((a*b) • y) := mv _ _ _
    _ = q x (a • b • y) := by rw [mul_smul]
    _ = q (a • x) (b • y) := (mv _ _ _).symm
    _ = q (b • a • x) y := (mv _ _ _).symm
    _ = q ((b*a) • x) y := by rw [mul_smul]
  apply hab
  apply (ht.2 (q x y) (q ((b*a) • x) y)).unique
  · exact (h _ _ _).trans eq
  · exact h _ _ _