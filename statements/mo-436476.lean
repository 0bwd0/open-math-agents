import Mathlib

/-!
# Floquet coefficients under time change

Source: https://mathoverflow.net/questions/436476
Credit: @isaiahadams7

The post asks:
'Let's consider two ODEs $\tag{1}\label{1}\frac{du}{dt}=\gamma(u(t))\ F(u(t))$ and
$\tag{2}\label{2}\frac{dv}{d\tau}=F(v(\tau))$ where $f\in C^\infty(\mathbb R^n,\mathbb R^n)$ and
$\gamma\in C^\infty(\mathbb R^{n}, \mathbb R_+)$ is a positive scalar.
[...]
We now assume that \eqref{1} has a $T$-periodic orbit $\bar u(t)$, which implies that \eqref{2} has
a $T_v$-periodic orbit $\bar v$ with period $T_v=\int_0^T\gamma\circ u$. By the time change, the
stability of the two periodic solutions is the same.
(Question) However I found no easy link between the Fourier multipliers / exponents of the two ODEs,
is it obvious to some of you?
[...]
For \eqref{1}, the variational equations reads
$$\tag{VE1}\label{VE1}\frac{du}{dt} = (d\gamma(\bar u(t))\cdot u(t))\ F(\bar u(t)) + \gamma(\bar u(t))\ dF(\bar u(t))\cdot u(t) $$
and the Floquet multipliers are the eigenvalues of $u(0)\to u(T)$.
For \eqref{2}, the variational equations reads
$$\frac{dv}{d\tau} = dF(\bar v(\tau))\cdot v(\tau) $$
which after a time change with $\tau(t)=\int_0^t\gamma\circ\bar u$, gives
$$\tag{VE2}\frac{dv}{dt} = \gamma(\bar u(t))\ dF(\bar u(t))\cdot v(t) $$
which is really close to \eqref{VE1}.'

`main` states that the link is as simple as possible: the monodromy maps of (VE1) and (VE2) over
one period `[0, T]` have the same characteristic polynomial, so the Floquet multipliers of the two
periodic orbits coincide, with algebraic multiplicities. Floquet vectors and exponents
(logarithms of multipliers, which depend on the period) are not addressed.

Reading choices:
* The phase space is `Fin n → ℝ`; `F` and `γ` are `C^∞` (`ContDiff ℝ ∞`), and `γ` is everywhere
  positive. Derivatives `dF`, `dγ` are Mathlib's `fderiv`.
* The periodic orbit is a function `ubar : ℝ → (Fin n → ℝ)` solving (1) for all times with
  `ubar (t + T) = ubar t` for a fixed `T > 0` (minimality of `T` and non-constancy are not needed).
* The map `u(0) ↦ u(T)` of a linear ODE is encoded by its fundamental solution: `Φ₁`, `Φ₂` are
  operator-valued solutions of (VE1), (VE2) with value the identity at `t = 0`, so `Φ₁ t ξ` is the
  solution with initial value `ξ`, and `Φ₁ T`, `Φ₂ T` are the monodromy maps. Fundamental solutions
  of linear ODEs with continuous coefficients always exist, so the hypotheses are satisfiable.
* The monodromy of (2) is taken in the time `t` via (VE2), exactly as the post rewrites it; this is
  the same map as the time-`τ` monodromy over `[0, T_v]`, since the time change is a bijection.
* Floquet multipliers are the complex eigenvalues of the monodromy map counted with algebraic
  multiplicity, i.e. the roots of its characteristic polynomial; `main` asserts equality of the
  real characteristic polynomials, which is equivalent.
* The answer is read as yes (there is an obvious link): `main` is the equality of the
  characteristic polynomials.

Disclosure: the answer by demolishka shows the monodromy of (1) is a rank-one perturbation of the
monodromy of (2) in the direction `F(u_0)` and concludes that the Floquet multipliers coincide; the
asker herve answers with a Poincare return map argument giving the same conclusion.
-/

open scoped ContDiff

namespace OMA.S_mo_436476

/-- The monodromy maps of (VE1) and (VE2) along a `T`-periodic orbit of `du/dt = γ(u) F(u)` have
the same characteristic polynomial, i.e. the two ODEs have the same Floquet multipliers. -/
theorem main : ∀ (n : ℕ) (F : (Fin n → ℝ) → (Fin n → ℝ)) (γ : (Fin n → ℝ) → ℝ),
    ContDiff ℝ ∞ F → ContDiff ℝ ∞ γ → (∀ x, 0 < γ x) →
    ∀ (T : ℝ), 0 < T → ∀ (ubar : ℝ → (Fin n → ℝ)),
    (∀ t, HasDerivAt ubar (γ (ubar t) • F (ubar t)) t) →
    (∀ t, ubar (t + T) = ubar t) →
    ∀ (Φ₁ Φ₂ : ℝ → ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))),
    (∀ t, HasDerivAt Φ₁
      (((fderiv ℝ γ (ubar t)).smulRight (F (ubar t)) +
        γ (ubar t) • fderiv ℝ F (ubar t)).comp (Φ₁ t)) t) →
    Φ₁ 0 = ContinuousLinearMap.id ℝ (Fin n → ℝ) →
    (∀ t, HasDerivAt Φ₂ ((γ (ubar t) • fderiv ℝ F (ubar t)).comp (Φ₂ t)) t) →
    Φ₂ 0 = ContinuousLinearMap.id ℝ (Fin n → ℝ) →
    LinearMap.charpoly ((Φ₁ T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) =
      LinearMap.charpoly
        ((Φ₂ T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
  sorry

end OMA.S_mo_436476
