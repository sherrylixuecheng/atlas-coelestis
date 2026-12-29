import CoelestisStatements.Microstructure.MullinsSekerkaHarmonicChartTrace

/-!
# MK-12 · Exterior harmonicity and far field for finite harmonic families

The one-sided quasistatic problem of Mullins and Sekerka (1963),
`mullins1963morphological`, doi:10.1063/1.1702607, uses an exterior
harmonic field with prescribed far-field value. Its finite polynomial
mixture has a Coulomb radial base and one decaying radial power for
each degree. In any orthonormal frame, the scaled three-dimensional
Laplacian is the sum of the radial Euler terms and the spherical
Hessian trace. Their degree-dependent terms cancel. The finite sum
converges to the driving value in the sphere's sup norm, uniformly
in direction.

This is the calibrated finite field used in the velocity and
Gibbs–Thomson calculations, evaluated at positive radial coordinate.
The angular functions and frames come from Apache-2.0
`gleason-theorem-lean` at commit `6d574e041bcde06c43b7010caa56bbb87f8cb342`.
The calculation uses finite families and a fixed reference radius.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter SphericalHarmonics
open scoped Topology BigOperators

namespace Coelestis.Microstructure

/-- Joint finite exterior field in the angular coordinates of a frame. -/
noncomputable def mullinsSekerkaHarmonicExteriorChart {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (Δ Γ R : ℝ) (Q : Rotation) (P : ι → Poly3)
    (e r x y : ℝ) : ℝ :=
  let base := mullinsSekerkaRadialField Δ Γ R r
  base + ∑ i ∈ modes, (mullinsSekerkaSectoralExteriorField (m i) Δ Γ R e r 0 0 - base) *
    mullinsSekerkaMixedFrameHeight Q (P i) x y

/-- The same joint exterior field as a continuous function on the unit sphere. -/
noncomputable def mullinsSekerkaHarmonicExteriorSphere {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (Δ Γ R : ℝ) (P : ι → Poly3) (e r : ℝ) : C(S2, ℝ) :=
  let base := mullinsSekerkaRadialField Δ Γ R r
  base • (1 : C(S2, ℝ)) + ∑ i ∈ modes,
    (mullinsSekerkaSectoralExteriorField (m i) Δ Γ R e r 0 0 - base) • restrictToSphere (P i)

/-- The Laplacian multiplied by r², evaluated at the centre of an
orthonormal sphere chart after radial separation. -/
noncomputable def mullinsSekerkaRadialAngularTrace (u : ℝ → ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ 2 * iteratedDeriv 2 (fun s => u s 0 0) r + 2 * r * deriv (fun s => u s 0 0) r +
    iteratedDeriv 2 (fun x => u r x 0) 0 + iteratedDeriv 2 (u r 0) 0

/-- Chart traces agree with the continuous sphere field at each frame centre. -/
theorem mullinsSekerka_harmonic_exterior_chart_centre {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (Δ Γ R : ℝ) (Q : Rotation) (P : ι → Poly3) (e r : ℝ) :
    mullinsSekerkaHarmonicExteriorChart modes m Δ Γ R Q P e r 0 0 =
      mullinsSekerkaHarmonicExteriorSphere modes m Δ Γ R P e r (Q.toSphere northPole) := by
  sorry

/-- The actual finite exterior field solves the radial-angular Laplace
equation at positive radius in every orthonormal frame. -/
theorem mullinsSekerka_harmonic_exterior_radial_angular {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (Δ Γ R : ℝ) (Q : Rotation) (P : ι → Poly3) (e r : ℝ)
    (hP : ∀ i ∈ modes, P i ∈ harmonicHomogeneousSubmodule (m i + 1)) (hr : 0 < r) :
    mullinsSekerkaRadialAngularTrace (mullinsSekerkaHarmonicExteriorChart modes m Δ Γ R Q P e) r = 0 := by
  sorry

/-- Far-field convergence holds uniformly in direction for every finite family. -/
theorem mullinsSekerka_harmonic_exterior_tendsto {ι : Type*}
    (modes : Finset ι) (m : ι → ℕ) (Δ Γ R : ℝ) (P : ι → Poly3) (e : ℝ) :
    Tendsto (mullinsSekerkaHarmonicExteriorSphere modes m Δ Γ R P e) atTop
      (𝓝 (Δ • (1 : C(S2, ℝ)))) := by
  sorry

end Coelestis.Microstructure
