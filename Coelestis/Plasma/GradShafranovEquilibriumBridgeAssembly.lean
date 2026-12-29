import Coelestis.Plasma.GradShafranovAxisExtension
import Coelestis.Plasma.GradShafranovOpenRegion

/-!
# Cartesian Grad–Shafranov equilibrium on regions meeting the axis (PL-11)

Take the squared-radius flux `ψ(R,Z) = ψ₀ + R² u(R²,Z)` and toroidal
profile `F(s) = (s - ψ₀) g(s)`, with C² `u`, C¹ `g` and pressure profile
`p`, and positive permeability. On the positive-radius part of an open
Cartesian region, require the lifted flux to be nonconstant on every
contained ball. The denominator-free field then satisfies Cartesian force
balance on the entire region exactly when the scalar Grad–Shafranov equation
holds at its positive-radius points.

The field and curl agree with the positive-radius formulas there. At axis
points the field and curl are axial and the pressure gradient vanishes.
The theorem prescribes the profiles and gives no scalar equation at radius
zero or solution of a boundary-value problem.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Set

/-- For the regular squared-radius field, force balance on the entire open region
is equivalent to the scalar equation on its positive-radius part. -/
theorem gradShafranov_axis_regular_equilibrium_iff_on_open_region
    (ψ₀ μ : ℝ) (u : ℝ × ℝ → ℝ) (g p : ℝ → ℝ)
    (Ω : Set (Fin 3 → ℝ)) (hOpen : IsOpen Ω)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 1 g) (hp : ContDiff ℝ 1 p) (hμ : 0 < μ)
    (hNonflat : ∀ x ∈ Ω ∩ {x | 0 < cylRadius x}, ∀ ε > 0,
      Metric.ball x ε ⊆ Ω ∩ {x | 0 < cylRadius x} →
      ∃ y ∈ Metric.ball x ε,
        gsSquaredFlux ψ₀ u (cylRadius y, y 2) ≠ gsSquaredFlux ψ₀ u (cylRadius x, x 2)) :
    (∀ x ∈ Ω, ∀ i, crossProduct (μ⁻¹ • partialCurl3 (gsAxisRegularField ψ₀ u g) x)
      (gsAxisRegularField ψ₀ u g x) i =
      partialDeriv3 (fun y => p (ψ₀ + (gsSquaredCoords y).1 * u (gsSquaredCoords y))) x i) ↔
    (∀ x ∈ Ω ∩ {x | 0 < cylRadius x},
      gradShafranovResidual (gsSquaredFlux ψ₀ u) (gsAxisToroidalProfile ψ₀ g) p μ
        (cylRadius x, x 2) = 0) := by
  have hRadius : Continuous cylRadius := by
    unfold cylRadius
    fun_prop
  have hOffAxisOpen : IsOpen (Ω ∩ {x | 0 < cylRadius x}) :=
    hOpen.inter (isOpen_lt continuous_const hRadius)
  have hFlux : ContDiff ℝ 2 (gsSquaredFlux ψ₀ u) := by
    unfold gsSquaredFlux
    fun_prop
  have hToroidal : ContDiff ℝ 1 (gsAxisToroidalProfile ψ₀ g) := by
    unfold gsAxisToroidalProfile
    fun_prop
  have hRadiusSquare (x : Fin 3 → ℝ) : cylRadius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    unfold cylRadius
    exact Real.sq_sqrt (by positivity)
  have hPressure :
      (fun y => p (ψ₀ + (gsSquaredCoords y).1 * u (gsSquaredCoords y))) =
        (fun y => p (gsSquaredFlux ψ₀ u (cylRadius y, y 2))) := by
    funext y
    simp only [gsSquaredFlux, gsSquaredCoords, hRadiusSquare]
  have hOffAxis := gradShafranov_cartesian_iff_on_open_region (gsSquaredFlux ψ₀ u)
    (gsAxisToroidalProfile ψ₀ g) p μ (Ω ∩ {x | 0 < cylRadius x}) hOffAxisOpen
    hFlux hToroidal hp hμ (fun _ hx => hx.2) hNonflat
  have huDiff := hu.differentiable (by decide)
  constructor
  · intro hBalance
    apply hOffAxis.mp
    intro x hx i
    obtain ⟨hField, hCurl⟩ :=
      gradShafranov_axis_off_axis_agreement ψ₀ u g huDiff x hx.2
    simpa only [hField, hCurl, hPressure] using hBalance x hx.1 i
  · intro hResidual x hx
    by_cases hR : 0 < cylRadius x
    · obtain ⟨hField, hCurl⟩ :=
        gradShafranov_axis_off_axis_agreement ψ₀ u g huDiff x hR
      rw [hField, hCurl, hPressure]
      exact hOffAxis.mpr hResidual x ⟨hx, hR⟩
    · have hRadiusZero : cylRadius x = 0 :=
        le_antisymm (le_of_not_gt hR) (Real.sqrt_nonneg _)
      have hRadicandZero : x 0 ^ 2 + x 1 ^ 2 = 0 := by
        simpa only [hRadiusZero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
          (hRadiusSquare x).symm
      have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by
        linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by
        linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      exact gradShafranov_axis_force_balance ψ₀ μ u g p hu hg
        (hp.differentiable (by decide)) x hx0 hx1

end Coelestis.Plasma
