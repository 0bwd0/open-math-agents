import Mathlib
/-! # Transforming a Fuchsian equation with four finite singularities to the Heun equation
https://mathoverflow.net/questions/445490 -/
namespace OMA.S_mo_445490
noncomputable section
-- Affine coordinate (z-D)/(A-B): the four poles become x+1,x,y,0.
def accessory (x y h a A b B c C d D : ℂ) : ℂ :=
  a+c-a*C-A*c - (a+b)*(A+B-1)*h + (b*B*x-a*A*(x+1))/y + c*C*(x-y)-d*D*x
-- Original monic coefficients in this affine coordinate.
def P (x y a A b B c C d D z : ℂ) : ℂ :=
  (1-a-A)/(z-(x+1))+(1-b-B)/(z-x)+(1-c-C)/(z-y)+(1-d-D)/z
def Q (x y a A b B c C d D z : ℂ) : ℂ :=
  (a*A*((x+1)-y)*(x+1)/(z-(x+1))-b*B*(x-y)*x/(z-x)+c*C*(y-(x+1))*(y-x)*y/(z-y)-d*D*(x+1)*x*y/z)/((z-(x+1))*(z-x)*(z-y)*z)
theorem main : ∀ (x y a A b B c C d D : ℂ), x ≠ 0 → x+1 ≠ 0 → y ≠ 0 → y ≠ x → y ≠ x+1 →
  a+A+b+B+c+C+d+D=2 → ∀ z : ℂ, z ≠ 0 → z ≠ x+1 → z ≠ x → z ≠ y →
  let t := -x*(z-(x+1))/z
  let h := -x*(y-(x+1))/y
  let v := -x*(x+1)/z^2
  let v' := 2*x*(x+1)/z^3
  let S := a+b+c
  let L := a/(z-(x+1))+b/(z-x)+c/(z-y)-S/z
  let L' := -a/(z-(x+1))^2-b/(z-x)^2-c/(z-y)^2+S/z^2
  let p := P x y a A b B c C d D z
  let q := accessory x y h a A b B c C d D
  v'+(2*L+p)*v = v^2*((1+a-A)/t+(1+b-B)/(t-1)+(1+c-C)/(t-h)) ∧
  L'+L^2+p*L+Q x y a A b B c C d D z = v^2*((S+d)*(S+D)*t-q)/(t*(t-1)*(t-h)) := by sorry
end
end OMA.S_mo_445490
