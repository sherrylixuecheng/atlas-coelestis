import CoelestisStatements.Plasma.GradShafranovCartesian

/-!
# PL-29 · Smooth cylindrical-axis extension of the Grad–Shafranov field

Write the meridional flux as `ψ(R,Z) = ψ₀ + R² u(R²,Z)`, and take the
toroidal flux profile `F(ψ) = (ψ - ψ₀) g(ψ)`. These forms explicitly
cancel the apparent radial denominators in the Cartesian field when
`R > 0`. With `u` of class C² and `g` of class C¹, the resulting
Cartesian field is C¹ across the geometric axis. Its restriction and
curl agree with the existing positive-radius field and curl.

On the axis the field and its curl are axial, with components
`2u(0,Z)` and `2u(0,Z)g(ψ₀)` respectively. The pressure gradient of
a differentiable flux profile is zero there. This checks pointwise
force balance on the axis for the regular field, without imposing a
desingularized scalar equation there or constructing global equilibria.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Topology Set

namespace Coelestis.Plasma

/-- Squared radial and axial coordinates of a Cartesian point. -/
def gsSquaredCoords (x : Fin 3 → ℝ) : ℝ × ℝ :=
  (x 0 ^ 2 + x 1 ^ 2, x 2)

/-- Meridional flux with constant value on the geometric axis. -/
def gsSquaredFlux (ψ₀ : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  ψ₀ + q.1 ^ 2 * u (q.1 ^ 2, q.2)

/-- Toroidal flux profile that vanishes at the axial flux value. -/
def gsAxisToroidalProfile (ψ₀ : ℝ) (g : ℝ → ℝ) (ψ : ℝ) : ℝ :=
  (ψ - ψ₀) * g ψ

/-- Cartesian field written without inverse powers of the radius. -/
noncomputable def gsAxisRegularField (ψ₀ : ℝ) (u : ℝ × ℝ → ℝ) (g : ℝ → ℝ)
    (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let q := gsSquaredCoords x
  let T := u q * g (ψ₀ + q.1 * u q)
  ![-fluxDerivZ u q * x 0 - T * x 1,
    -fluxDerivZ u q * x 1 + T * x 0,
    2 * (u q + q.1 * fluxDerivR u q)]

/-- The denominator-free field is globally C¹ under the squared-radius hypotheses. -/
theorem gradShafranov_axis_field_contDiff (ψ₀ : ℝ) (u : ℝ × ℝ → ℝ) (g : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (gsAxisRegularField ψ₀ u g) := by
  sorry

/-- Off the axis the regularized field and its curl are those of the
positive-radius Cartesian model. -/
theorem gradShafranov_axis_off_axis_agreement (ψ₀ : ℝ) (u : ℝ × ℝ → ℝ) (g : ℝ → ℝ)
    (hu : Differentiable ℝ u) (x : Fin 3 → ℝ) (hR : 0 < cylRadius x) :
    gsAxisRegularField ψ₀ u g x =
      axisymField (gsSquaredFlux ψ₀ u) (gsAxisToroidalProfile ψ₀ g) x ∧
    partialCurl3 (gsAxisRegularField ψ₀ u g) x =
      partialCurl3 (axisymField (gsSquaredFlux ψ₀ u) (gsAxisToroidalProfile ψ₀ g)) x := by
  sorry

/-- The field and its curl have nonsingular, purely axial values. -/
theorem gradShafranov_axis_field_and_curl (ψ₀ : ℝ) (u : ℝ × ℝ → ℝ) (g : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 1 g) (x : Fin 3 → ℝ)
    (hx : x 0 = 0) (hy : x 1 = 0) :
    gsAxisRegularField ψ₀ u g x = ![0, 0, 2 * u (0, x 2)] ∧
    partialCurl3 (gsAxisRegularField ψ₀ u g) x = ![0, 0, 2 * u (0, x 2) * g ψ₀] := by
  sorry

/-- The classical Cartesian force balance holds pointwise on the geometric
axis for the regular field and a differentiable pressure flux profile. -/
theorem gradShafranov_axis_force_balance (ψ₀ μ : ℝ) (u : ℝ × ℝ → ℝ) (g p : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (hg : ContDiff ℝ 1 g) (hp : Differentiable ℝ p)
    (x : Fin 3 → ℝ) (hx : x 0 = 0) (hy : x 1 = 0) :
    ∀ i, crossProduct (μ⁻¹ • partialCurl3 (gsAxisRegularField ψ₀ u g) x)
      (gsAxisRegularField ψ₀ u g x) i =
      partialDeriv3 (fun y => p (ψ₀ + (gsSquaredCoords y).1 * u (gsSquaredCoords y))) x i := by
  sorry

end Coelestis.Plasma
