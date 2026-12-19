import CoelestisStatements.Plasma.PenroseNormalizedModes

/-!
# PL-13 · Separated growing solutions of the linearized Vlasov–Poisson PDE

For a one-dimensional homogeneous equilibrium whose velocity derivative is
(v g(v)), take the complex potential (e^{ik(x-zt)}) and the perturbation
(e^{ik(x-zt)} f(v)). Direct differentiation and velocity integration show
that the two PDEs are equivalent to the normalized Fourier equations.
The growing-mode threshold follows for an even quotient with one sign
change. This result concerns single separated modes on the real line.
-/

set_option autoImplicit false
open MeasureTheory

namespace Coelestis.Plasma

/-- Unit-potential plane wave with wave number k and complex phase speed z. -/
noncomputable def penrosePlaneWave (k : ℝ) (z : ℂ) (t x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * ((x : ℂ) - z * (t : ℂ)))

/-- The Penrose threshold for actual separated solutions of the linearized PDE. -/
theorem penrose_separated_pde_threshold (g : ℝ → ℝ) (hg : Integrable g)
    (heven : Function.Even g) (c : ℝ)
    (hsign : ∀ᵐ v : ℝ ∂volume, g v * (v ^ 2 - c ^ 2) ≤ 0)
    (k : ℝ) (hk : 0 < k) :
    (∃ (z : ℂ) (f : ℝ → ℂ), 0 < z.im ∧ Integrable f ∧
      (∀ t x v : ℝ,
        deriv (fun s => penrosePlaneWave k z s x * f v) t +
          (v : ℂ) * deriv (fun y => penrosePlaneWave k z t y * f v) x =
          deriv (penrosePlaneWave k z t) x * ((g v : ℂ) * (v : ℂ))) ∧
      (∀ t x : ℝ,
        -deriv (deriv (penrosePlaneWave k z t)) x =
          ∫ v, penrosePlaneWave k z t x * f v)) ↔ k ^ 2 < ∫ v, g v := by
  sorry

end Coelestis.Plasma
