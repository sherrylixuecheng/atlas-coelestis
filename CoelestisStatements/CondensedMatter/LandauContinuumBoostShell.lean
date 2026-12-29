import CoelestisStatements.CondensedMatter.LandauGalileanBoost
import CoelestisStatements.NuclearPhysics.BohrWheelerCoulombCoefficient
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# CD-97 · Continuous quasiparticle kernels on the actual translated Fermi ball

In three dimensions, a collinear boost displaces the occupied ball by momentum `m*u`.
A raw axial kernel may depend continuously on the boost, radial momentum and
direction cosine. Spherical coordinates give the exact signed, Jacobian-weighted
change of occupied volume; angular normalization is by the solid angle `4π`.

Uniform continuity on a common compact band and the exact translated-ball geometry
give a uniform first-order remainder on all directions, for either sign of the boost.
Identifying the kernel trace on the unboosted Fermi surface removes the separate
zero-derivative shell-remainder hypothesis in the Galilean effective-mass argument.
The quasiparticle kernel, its Fermi-surface trace, and the two many-body Galilean
boost laws are physical model inputs. A microscopic derivation of those inputs is
outside the continuum occupation calculation.

Catalogue id: CD-97. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory Set Topology

namespace Coelestis.CondensedMatter

/-- Momentum space for the isotropic three-dimensional Fermi liquid. -/
abbrev LandauBoostMomentum := EuclideanSpace ℝ (Fin 3)

/-- The unit momentum axis for the collinear boost and quasiparticle. -/
def landauBoostAxis : LandauBoostMomentum := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- Raw kernel expressed in Cartesian momentum coordinates; the angular coordinate is totalized
at zero, which is immaterial for the volume integral. -/
def landauCartesianBoostKernel (K : ℝ → ℝ → ℝ → ℝ) (u : ℝ)
    (q : LandauBoostMomentum) : ℝ := K u ‖q‖ (q 0 / ‖q‖)

/-- The actual occupied-volume change, with an angular factor 1/(4π). -/
def landauContinuumOccupationChange (m pF : ℝ) (K : ℝ → ℝ → ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 / (4 * Real.pi)) *
    ((∫ q in Metric.closedBall ((m * u) • landauBoostAxis) pF, landauCartesianBoostKernel K u q) -
      (∫ q in Metric.closedBall (0 : LandauBoostMomentum) pF, landauCartesianBoostKernel K u q))

/-- The signed radial occupation change uses the physical radial Jacobian. -/
def landauContinuumRadialStrip (m pF : ℝ) (K : ℝ → ℝ → ℝ → ℝ) (u x : ℝ) : ℝ :=
  ∫ r in pF..landauBoostRadius m pF x u, r ^ 2 * K u r x

/-- The actual radial boundary, with a uniform quadratic remainder and a linear displacement
bound on all unit directions. -/
theorem landau_continuum_boost_geometry (m pF u : ℝ) (hpF : 0 < pF) (hu : |m * u| < pF / 2) :
    (∀ θ : LandauBoostMomentum, ‖θ‖ = 1 →
      ∀ r : ℝ, 0 ≤ r →
        (r • θ ∈ Metric.closedBall ((m * u) • landauBoostAxis) pF ↔
          r ≤ landauBoostRadius m pF (θ 0) u)) ∧
    ∀ x ∈ Icc (-1 : ℝ) 1,
      0 < landauBoostRadius m pF x u ∧
      |landauBoostRadius m pF x u - pF - m * u * x| ≤ (m * u) ^ 2 / pF ∧
      |landauBoostRadius m pF x u - pF| ≤ 2 * |m * u| := by
  sorry

/-- Angular averaging of the signed radial strip gives the actual normalized occupied-volume
change for both positive and negative boosts. -/
theorem landau_continuum_occupation_eq_shell (m pF u : ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (hpF : 0 < pF) (hu : |m * u| < pF / 2)
    (hK : Continuous (fun z : ℝ × ℝ × ℝ => K z.1 z.2.1 z.2.2)) :
    landauContinuumOccupationChange m pF K u =
      fermiSurfaceAverage (landauContinuumRadialStrip m pF K u) := by
  sorry

/-- Uniform first-order radial strip estimate, including the depleted side of the Fermi ball. -/
theorem landau_continuum_shell_uniform_remainder (m pF : ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (hm : 0 < m) (hpF : 0 < pF)
    (hK : Continuous (fun z : ℝ × ℝ × ℝ => K z.1 z.2.1 z.2.2)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ u in 𝓝 (0 : ℝ), ∀ x ∈ Icc (-1 : ℝ) 1,
      |landauContinuumRadialStrip m pF K u x - u * (m * x * (pF ^ 2 * K 0 pF x))| ≤
        ε * |u| := by
  sorry

/-- The derivative of the actual continuum interaction shell is its Fermi-surface moment. -/
theorem landau_continuum_occupation_derivative (m pF : ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (hm : 0 < m) (hpF : 0 < pF)
    (hK : Continuous (fun z : ℝ × ℝ × ℝ => K z.1 z.2.1 z.2.2)) :
    HasDerivAt (landauContinuumOccupationChange m pF K)
      (fermiSurfaceAverage (fun x => m * x * (pF ^ 2 * K 0 pF x))) 0 := by
  sorry

/-- For the continuum axial interaction model, the kernel trace and the supplied Galilean
boost laws imply the effective-mass relation through the derived shell derivative. -/
theorem landau_effective_mass_from_continuum_boost (m mstar pF P offset : ℝ) (N : ℕ)
    (K : ℝ → ℝ → ℝ → ℝ) (Fs ε E Eadded : ℝ → ℝ)
    (hm : 0 < m) (hmstar : 0 < mstar) (hpF : 0 < pF)
    (hK : Continuous (fun z : ℝ × ℝ × ℝ => K z.1 z.2.1 z.2.2))
    (hTrace : ∀ x ∈ Icc (-1 : ℝ) 1, pF ^ 2 * K 0 pF x = (pF / mstar) * Fs x)
    (hDispersion : HasDerivAt ε (pF / mstar) pF)
    (hBase : ∀ᶠ u in 𝓝 (0 : ℝ), E u = E 0 + P * u + (N : ℝ) * m / 2 * u ^ 2)
    (hAdded : ∀ᶠ u in 𝓝 (0 : ℝ),
      Eadded u = Eadded 0 + (P + pF) * u + ((N : ℝ) + 1) * m / 2 * u ^ 2)
    (hModel : ∀ᶠ u in 𝓝 (0 : ℝ), Eadded u - E u =
      offset + ε (pF + m * u) + landauContinuumOccupationChange m pF K u) :
    pF / m = pF / mstar + (pF / mstar) * fermiSurfaceAverage (fun x => Fs x * x) ∧
      mstar / m = 1 + landauF1 Fs / 3 := by
  sorry

end Coelestis.CondensedMatter
