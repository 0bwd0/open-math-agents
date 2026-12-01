import OMAStatements.S_mo_445490
import Mathlib
open OMA.S_mo_445490
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_445490.main := by
  intro x y a A b B c C d D hx hx1 hy hyx hyx1 hs z hz hz1 hzx hzy
  dsimp only
  have h1 := sub_ne_zero.mpr hz1
  have h2 := sub_ne_zero.mpr hzx
  have h3 := sub_ne_zero.mpr hzy
  have e1 : -x*(z-(x+1))/z-1 = -(x+1)*(z-x)/z := by field_simp; ring
  have e2 : -x*(z-(x+1))/z-(-x*(y-(x+1))/y) = -(x*(x+1))*(z-y)/(z*y) := by field_simp; ring
  have hD : D = 2-(a+A+b+B+c+C+d) := by linear_combination hs
  rw [e1,e2]
  unfold P Q accessory
  rw [hD]
  constructor <;> field_simp [hx,hx1,hy,hz,h1,h2,h3] <;> ring
