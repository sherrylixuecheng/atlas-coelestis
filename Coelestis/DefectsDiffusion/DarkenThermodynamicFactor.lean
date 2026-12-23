import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Coelestis.DefectsDiffusion.Darken

/-!
# DD-21 · Darken's second relation: intrinsic diffusivity = tracer diffusivity × thermodynamic factor

Setting of DD-07 (`DefectsDiffusion/Darken`): a binary substitutional alloy `A`–`B` in one
dimension `x`, constant total concentration `c > 0`, mole fraction profile `x_A(x)` and
concentration `c_A = c x_A`. Fluxes are measured relative to the lattice.

**Mobility (linear-response) flux.** Species `A` drifts down the gradient of its chemical
potential with mobility `M > 0`: `J_A = −M c_A ∂μ_A/∂x`. The chemical potential of a regular
solution species with activity coefficient `γ_A(X) > 0`, a function of the composition `X = x_A`
alone, is `μ_A = μ_A° + R T ln(γ_A(X) X)` at constant temperature `T > 0` (gas constant `R > 0`).

**Tracer diffusivity.** A radioactive tracer of `A` in a chemically homogeneous alloy feels no
activity gradient and, carried by the same mobility, diffuses with the Einstein coefficient
`D_A* = M R T`.

**Results.**
* `mobilityFlux_eq_intrinsicFlux` (Darken's second relation): the mobility flux equals the
  intrinsic Fick flux `−D_A ∂c_A/∂x` of DD-07 with
  `D_A = D_A* (1 + d ln γ_A / d ln X) = D_A* φ_A(X)`, where `d ln γ_A / d ln X = X · d ln γ_A/dX`.
* `thermodynamicFactor_eq_of_gibbsDuhem`: the binary Gibbs–Duhem relation
  `X d ln γ_A + (1 − X) d ln γ_B = 0` (with `γ_B` a function of `x_B = 1 − X`) gives
  `φ_A(X) = φ_B(1 − X)`: both species share one thermodynamic factor.
* `darkenInterdiffusivity_eq_tracer_mul`: hence Darken's interdiffusion coefficient
  `D̃ = x_B D_A + x_A D_B` becomes `(x_B D_A* + x_A D_B*) φ`.

**Version.** Intrinsic diffusivities from mobilities (Darken 1948, as presented in Shewmon's
*Diffusion in Solids*): the same mobility governs the species in a chemical-potential gradient
and its tracer in a homogeneous alloy, `D* = M R T` (Einstein relation, here a definition), the
activity coefficient depends on composition only, isothermal and constant molar volume. The
physical hypotheses `M, c, R, T > 0` are stated explicitly; positivity of `γ_A` and of `X`, and
differentiability of `γ_A` and of the profile `x_A`, are needed for the derivative of `ln(γ X)`.

**Not covered:** correlation-factor and vacancy-wind corrections (Manning), which make the
tracer and intrinsic mobilities differ; derivation of the Einstein relation `D* = M k T`
(compare DD-01, Nernst–Einstein); off-diagonal Onsager coefficients and multicomponent alloys;
non-isothermal or stressed alloys; and the Kirkendall marker kinematics, already in DD-07.

Proof sketch: `∂μ_A/∂x = R T (γ_A'(X)/γ_A(X) + 1/X) ∂X/∂x` by the chain rule, so
`−M c X ∂μ_A/∂x = −M R T (1 + X γ_A'/γ_A) c ∂X/∂x`. For Gibbs–Duhem,
`d/dX ln γ_B(1 − X) = −(ln γ_B)'(1 − X)`, so the relation reads `φ_A(X) − 1 = φ_B(1 − X) − 1`.
The last result is a rearrangement of `x_B D_A* φ + x_A D_B* φ`.

Catalogue id: not yet assigned; extends DD-07 (direction 50, DefectsDiffusion), whose note lists
this relation as not covered. Statement drafted by Claude Opus 5.5 medium; proof by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

/-- Thermodynamic factor `φ(X) = 1 + d ln γ / d ln X = 1 + X · d(ln γ)/dX` of a species with
activity coefficient `γ` as a function of its mole fraction `X`. -/
noncomputable def thermodynamicFactor (γ : ℝ → ℝ) (X : ℝ) : ℝ :=
  1 + X * deriv (fun y => Real.log (γ y)) X

/-- Chemical potential `μ° + R T ln(γ(X) X)` of a species at mole fraction `X`. -/
noncomputable def chemicalPotential (μ0 R T : ℝ) (γ : ℝ → ℝ) (X : ℝ) : ℝ :=
  μ0 + R * T * Real.log (γ X * X)

/-- Lattice-frame flux `−M c_A ∂μ_A/∂x` of species `A` with mobility `M`, concentration
`c_A = c x_A` and chemical-potential profile `μ_A`. -/
noncomputable def mobilityFlux (M c : ℝ) (xA μA : ℝ → ℝ) (x : ℝ) : ℝ :=
  -M * (c * xA x) * deriv μA x

/-- Tracer (self-) diffusivity `D* = M R T` of a species with mobility `M` (Einstein relation). -/
def tracerDiffusivity (M R T : ℝ) : ℝ :=
  M * R * T

/-- Darken's second relation. The mobility flux of `A` down its chemical-potential gradient is
the Fick flux `−D_A ∂c_A/∂x` with intrinsic diffusivity `D_A = D_A* (1 + d ln γ_A / d ln x_A)`. -/
theorem mobilityFlux_eq_intrinsicFlux {M c μ0 R T : ℝ} {γ xA : ℝ → ℝ} {x : ℝ}
    (hM : 0 < M) (hc : 0 < c) (hR : 0 < R) (hT : 0 < T)
    (hFrac : 0 < xA x) (hγ : 0 < γ (xA x))
    (hγDiff : DifferentiableAt ℝ γ (xA x)) (hxDiff : DifferentiableAt ℝ xA x) :
    mobilityFlux M c xA (fun y => chemicalPotential μ0 R T γ (xA y)) x =
      intrinsicFlux (fun y => tracerDiffusivity M R T * thermodynamicFactor γ (xA y))
        (fun y => c * xA y) x := by
  have hγne : γ (xA x) ≠ 0 := hγ.ne'
  have hXne : xA x ≠ 0 := hFrac.ne'
  have hne : γ (xA x) * xA x ≠ 0 := mul_ne_zero hγne hXne
  have hμ : HasDerivAt (fun y => chemicalPotential μ0 R T γ (xA y))
      (R * T * ((deriv γ (xA x) * deriv xA x * xA x + γ (xA x) * deriv xA x) /
        (γ (xA x) * xA x))) x := by
    unfold chemicalPotential
    exact ((((hγDiff.hasDerivAt.comp x hxDiff.hasDerivAt).mul hxDiff.hasDerivAt).log
      hne).const_mul (R * T)).const_add μ0
  unfold mobilityFlux intrinsicFlux tracerDiffusivity thermodynamicFactor
  beta_reduce
  rw [hμ.deriv, deriv.log hγDiff hγne, deriv_const_mul c hxDiff]
  -- Clear the denominators `γ_A(X)` and `X` using `γ_A γ_A⁻¹ = 1` and `X X⁻¹ = 1`.
  linear_combination
    (-M * c * R * T * deriv γ (xA x) * deriv xA x * xA x * (γ (xA x))⁻¹ -
        M * c * R * T * deriv xA x * γ (xA x) * (γ (xA x))⁻¹) * mul_inv_cancel₀ hXne +
      (-M * c * R * T * deriv xA x) * mul_inv_cancel₀ hγne

/-- Binary Gibbs–Duhem relation `X d ln γ_A + (1 − X) d ln γ_B = 0`, written along the
composition `X = x_A` with `γ_B` a function of `x_B = 1 − X`, gives a common thermodynamic factor
`φ_A(X) = φ_B(1 − X)`. -/
theorem thermodynamicFactor_eq_of_gibbsDuhem {γA γB : ℝ → ℝ} {X : ℝ} (hX : 0 < X) (hX1 : X < 1)
    (hGibbsDuhem : X * deriv (fun y => Real.log (γA y)) X +
      (1 - X) * deriv (fun y => Real.log (γB (1 - y))) X = 0) :
    thermodynamicFactor γA X = thermodynamicFactor γB (1 - X) := by
  have hB : deriv (fun y => Real.log (γB (1 - y))) X =
      -deriv (fun y => Real.log (γB y)) (1 - X) :=
    deriv_comp_const_sub (f := fun y => Real.log (γB y)) (a := 1) (x := X)
  rw [hB] at hGibbsDuhem
  unfold thermodynamicFactor
  linear_combination hGibbsDuhem

/-- Darken's interdiffusion coefficient in tracer form: with intrinsic diffusivities
`D_A = D_A* φ_A(X)`, `D_B = D_B* φ_B(1 − X)` and the Gibbs–Duhem relation,
`D̃ = x_B D_A + x_A D_B = (x_B D_A* + x_A D_B*) φ_A(X)`. -/
theorem darkenInterdiffusivity_eq_tracer_mul {DAstar DBstar : ℝ} {γA γB : ℝ → ℝ} {X : ℝ}
    (hX : 0 < X) (hX1 : X < 1)
    (hGibbsDuhem : X * deriv (fun y => Real.log (γA y)) X +
      (1 - X) * deriv (fun y => Real.log (γB (1 - y))) X = 0) :
    darkenInterdiffusivity (DAstar * thermodynamicFactor γA X)
        (DBstar * thermodynamicFactor γB (1 - X)) X (1 - X) =
      darkenInterdiffusivity DAstar DBstar X (1 - X) * thermodynamicFactor γA X := by
  unfold darkenInterdiffusivity
  rw [← thermodynamicFactor_eq_of_gibbsDuhem hX hX1 hGibbsDuhem]
  ring

end Coelestis.DefectsDiffusion
