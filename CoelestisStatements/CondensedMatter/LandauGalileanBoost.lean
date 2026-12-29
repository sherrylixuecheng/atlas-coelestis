import CoelestisStatements.CondensedMatter.LandauFermiLiquid
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# CD-97 · Galilean boost and the collinear Landau effective mass

In a three-dimensional isotropic liquid a boost of speed `u` shifts the
Fermi ball by momentum `m*u`. The radial boundary along a ray of angle
cosine `x` has first derivative `m*x`. In the linearized spin-symmetric Landau
description the change of the interaction contribution is the Fermi-surface
average of this displacement times `vF*Fs`.

Use the kinematic boost laws for the energies of the background and the
background with one extra quasiparticle of momentum `pF` along the boost.
The derivative of their difference is `pF`. Equating this with the derivative
of the dispersion plus the linear shell contribution gives the Galilean
identity used by `effectiveMass_galilean`. The zero-derivative remainder is
an explicit hypothesis on the linear shell approximation. Its microscopic
justification and the response to noncollinear or nonuniform boosts are
separate problems.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.CondensedMatter

/-- The forward radial boundary of the translated sphere near zero boost. -/
noncomputable def landauBoostRadius (m pF x u : ℝ) : ℝ :=
  m * u * x + Real.sqrt (pF ^ 2 - (m * u) ^ 2 * (1 - x ^ 2))

/-- Interaction energy shift from the linearized spin-symmetric Fermi shell. -/
noncomputable def landauBoostShell (m vF : ℝ) (Fs : ℝ → ℝ) (u : ℝ) : ℝ :=
  vF * fermiSurfaceAverage (fun x => Fs x * (m * u * x))

/-- The boost changes the Fermi radius at first order by the directional projection `m*x`. -/
theorem landau_boost_radius_derivative (m pF x : ℝ) (hpF : 0 < pF) :
    HasDerivAt (landauBoostRadius m pF x) (m * x) 0 := by
  sorry

/-- The two many-body boost laws and the first-order Landau shell law imply the mass relation. -/
theorem landau_effective_mass_from_boost (m mstar pF P : ℝ) (N : ℕ)
    (Fs ε E Eadded : ℝ → ℝ) (hm : 0 < m) (hmstar : 0 < mstar) (hpF : 0 < pF)
    (hDispersion : HasDerivAt ε (pF / mstar) pF)
    (hBase : ∀ᶠ u in 𝓝 (0 : ℝ), E u = E 0 + P * u + (N : ℝ) * m / 2 * u ^ 2)
    (hAdded : ∀ᶠ u in 𝓝 (0 : ℝ),
      Eadded u = Eadded 0 + (P + pF) * u + ((N : ℝ) + 1) * m / 2 * u ^ 2)
    (hShellRemainder : HasDerivAt (fun u => Eadded u - E u -
      (ε (pF + m * u) + landauBoostShell m (pF / mstar) Fs u)) 0 0) :
    pF / m = pF / mstar + (pF / mstar) * fermiSurfaceAverage (fun x => Fs x * x) ∧
      mstar / m = 1 + landauF1 Fs / 3 := by
  sorry

end Coelestis.CondensedMatter
