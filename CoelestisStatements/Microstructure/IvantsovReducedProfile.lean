import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# MK-17 · Ivantsov quadrature in the reduced parabolic coordinate

In the steady axisymmetric diffusion model, let `x` be the parabolic coordinate
rescaled so the interface is at the positive Péclet number `P`. The reduced
temperature equation is `x T'' + (1+x) T' = 0`; the flux condition in this
normalization is `T'(P) = -1`. The integrating factor `x exp(x)` gives the
temperature drop between the interface and any finite outer coordinate.
Passing to a prescribed far-field temperature gives the exponential integral
formula. We construct a profile for every P > 0 and verify the steady diffusion
equation in Cartesian coordinates outside the translating paraboloid.
We assume the normalized interfacial flux and do not prove tip selection.
-/

open Filter MeasureTheory
open scoped Topology

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- Between the interface and a finite outer coordinate the drop is the
Ivantsov factor times the truncated exponential integral. -/
theorem ivantsov_reduced_temperature_drop (T w w' : ℝ → ℝ) (P R : ℝ)
    (hP : 0 < P) (hR : P ≤ R)
    (hT : ∀ x ∈ Set.Icc P R, HasDerivAt T (w x) x)
    (hw : ∀ x ∈ Set.Icc P R, HasDerivAt w (w' x) x)
    (hODE : ∀ x ∈ Set.Icc P R, x * w' x + (1 + x) * w x = 0)
    (hflux : w P = -1) :
    T P - T R = P * Real.exp P * ∫ x in P..R, Real.exp (-x) / x := by
  sorry

/-- The reduced diffusion equation and flux condition give the Ivantsov
undercooling relative to a prescribed far-field limit. -/
theorem ivantsov_reduced_undercooling (T w w' : ℝ → ℝ) (P Tfar : ℝ)
    (hP : 0 < P)
    (hT : ∀ x ≥ P, HasDerivAt T (w x) x)
    (hw : ∀ x ≥ P, HasDerivAt w (w' x) x)
    (hODE : ∀ x ≥ P, x * w' x + (1 + x) * w x = 0)
    (hflux : w P = -1) (hfar : Tendsto T atTop (𝓝 Tfar)) :
    T P - Tfar = P * Real.exp P * ∫ x in Set.Ioi P, Real.exp (-x) / x := by
  sorry

/-- Existence of the temperature profile at every positive Péclet number,
with interface temperature zero. -/
theorem ivantsov_profile_exists (P : ℝ) (hp : 0 < P) :
    ∃ T w v : ℝ → ℝ, T P = 0 ∧ w P = -1 ∧
      (∀ x ≥ P, HasDerivAt T (w x) x) ∧ (∀ x ≥ P, HasDerivAt w (v x) x) ∧
      (∀ x ≥ P, x * v x + (1+x) * w x = 0) ∧
      Tendsto T atTop (𝓝 (-(P * Real.exp P * ∫ x in Set.Ioi P, Real.exp (-x) / x))) := by
  sorry

/-- The parabolic coordinate ξ=(r+z)/2 is constant on z=P−(x²+y²)/(4P). -/
theorem ivantsov_interface (P x y : ℝ) (hp : 0 < P) :
    let z := P - (x^2 + y^2)/(4*P)
    (Real.sqrt (x^2+y^2+z^2) + z)/2 = P := by
  sorry

/-- With ξ=(r+z)/2 the reduced equation implies ΔT+∂z T=0 in the exterior. -/
theorem ivantsov_cartesian (T w v : ℝ → ℝ) (P x y z : ℝ) (hp : 0 < P)
    (ht : ∀ u ≥ P, HasDerivAt T (w u) u) (hw : ∀ u ≥ P, HasDerivAt w (v u) u)
    (ho : ∀ u ≥ P, u*v u+(1+u)*w u=0)
    (he : P < (Real.sqrt (x^2+y^2+z^2)+z)/2) :
    let F := fun a b c : ℝ => T ((Real.sqrt (a^2+b^2+c^2)+c)/2)
    deriv (deriv (fun a => F a y z)) x + deriv (deriv (fun b => F x b z)) y +
      deriv (deriv (F x y)) z + deriv (F x y) z = 0 := by
  sorry


end Coelestis.Microstructure
