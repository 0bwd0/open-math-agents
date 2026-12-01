import Mathlib

/-!
https://mathoverflow.net/questions/348620

Express the inverse Dixon function for general complex parameter and argument
in standard special functions. Its normalized analytic germ is the integral
of dx divided by y squared minus a times x, on the branch of the cubic with
y at zero equal to one. Cardano radicals give the endpoint ordinate explicitly.
The rational change of coordinate U gives a Weierstrass elliptic integral of
the first kind, with the displayed invariants and with square root normalized
by V at the base point. Wedge integrals use a horizontal then a vertical
segment within a local disk. Equality of germs fixes the branches of the
multivalued formula for analytic continuation. Singular parameters give
elementary logarithms. Tyma Gaidash proposed an inverse Weierstrass formula
experimentally on MathOverflow; the formula below uses a different coordinate.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_348620

open Complex Filter
open scoped Topology

noncomputable def radical (n : ℕ) (z : ℂ) : ℂ := z ^ (1 / (n:ℂ))

noncomputable def cardano (a z : ℂ) : ℂ :=
  radical 3 ((1-z^3 + radical 2 ((1-z^3)^2 - 4*(a*z)^3))/2)

noncomputable def ordinate (a z : ℂ) : ℂ := cardano a z + a*z / cardano a z

noncomputable def U (a x y : ℂ) : ℂ := ((1+a^3)/3)/(x+y+a)-a^2/4
noncomputable def V (a x y : ℂ) : ℂ := ((1+a^3)/3)*(x-y)/(x+y+a)

noncomputable def cubic (a u : ℂ) : ℂ :=
  4*u^3 - a*(a^3-8)/12*u - (8-20*a^3-a^6)/216

noncomputable def weierstrassIntegral (a u : ℂ) : ℂ :=
  let u₀ := U a 0 1
  let v₀ := V a 0 1
  wedgeIntegral u₀ u (fun w => 1/(v₀ * radical 2 (cubic a w/v₀^2)))

noncomputable def logIntegral (a z : ℂ) : ℂ :=
  let r := (-1 + radical 2 (-3))/2
  let s := (-1 - radical 2 (-3))/2
  (log (1-s*a*z)-log (1-r*a*z))/(a*(r-s))

noncomputable def inverseDixon (a : ℂ) (y : ℂ → ℂ) (z : ℂ) : ℂ :=
  wedgeIntegral 0 z (fun x => 1/(y x^2-a*x))

theorem main : ∀ (a : ℂ) (y : ℂ → ℂ), AnalyticAt ℂ y 0 → y 0 = 1 →
    (∀ᶠ z in 𝓝 (0:ℂ), z^3+(y z)^3-3*a*z*y z = 1) →
    inverseDixon a y =ᶠ[𝓝 (0:ℂ)] fun z =>
      if 1+a^3 = 0 then logIntegral a z else weierstrassIntegral a (U a z (ordinate a z)) := by
  sorry

end OMA.S_mo_348620
