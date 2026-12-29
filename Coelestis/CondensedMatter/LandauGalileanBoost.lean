import Coelestis.CondensedMatter.LandauFermiLiquid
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
  unfold landauBoostRadius
  have hShift : HasDerivAt (fun u : ℝ => m * u) m 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul m
  have hSquare : HasDerivAt (fun u : ℝ => (m * u) ^ 2 * (1 - x ^ 2)) 0 0 := by
    simpa using (hShift.pow 2).mul_const (1 - x ^ 2)
  have hRadicand : HasDerivAt (fun u : ℝ => pF ^ 2 - (m * u) ^ 2 * (1 - x ^ 2)) 0 0 := by
    simpa using hSquare.const_sub (pF ^ 2)
  have hRoot : HasDerivAt
      (fun u : ℝ => √(pF ^ 2 - (m * u) ^ 2 * (1 - x ^ 2))) 0 0 := by
    simpa only [zero_div] using hRadicand.sqrt (by simpa using (pow_ne_zero 2 hpF.ne'))
  simpa only [Pi.add_def, add_zero] using (hShift.mul_const x).add hRoot

set_option maxHeartbeats 800000 in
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
  let s : ℝ := fermiSurfaceAverage (fun x => Fs x * x)
  have hId := hasDerivAt_id' (0 : ℝ)
  have hEnergy (G : ℝ → ℝ) (p k : ℝ)
      (hLaw : ∀ᶠ u in 𝓝 (0 : ℝ), G u = G 0 + p * u + k * u ^ 2) :
      HasDerivAt G p 0 := by
    have hPoly : HasDerivAt (fun u : ℝ => G 0 + p * u + k * u ^ 2) p 0 := by
      have hQuadratic : HasDerivAt (fun u : ℝ => k * u ^ 2) 0 0 := by
        simpa using (hId.pow 2).const_mul k
      have hLinear : HasDerivAt (fun u : ℝ => G 0 + p * u) p 0 := by
        simpa using (hId.const_mul p).const_add (G 0)
      simpa only [Pi.add_def, add_zero] using hLinear.add hQuadratic
    exact hPoly.congr_of_eventuallyEq hLaw
  have hBaseD := hEnergy E P ((N : ℝ) * m / 2) hBase
  have hAddedD := hEnergy Eadded (P + pF) (((N : ℝ) + 1) * m / 2) hAdded
  have hMomentum : HasDerivAt (fun u : ℝ => pF + m * u) m 0 := by
    simpa using (hId.const_mul m).const_add pF
  have hDispAt : HasDerivAt ε (pF / mstar) ((fun u : ℝ => pF + m * u) 0) := by
    simpa using hDispersion
  have hDispD : HasDerivAt (fun u => ε (pF + m * u)) ((pF / mstar) * m) 0 := by
    simpa only [Function.comp_def] using hDispAt.comp 0 hMomentum
  have hShell (u : ℝ) :
      landauBoostShell m (pF / mstar) Fs u = (pF / mstar) * (m * u * s) := by
    have hIntegrand : (fun x : ℝ => Fs x * (m * u * x)) = (fun x : ℝ => (m * u) * (Fs x * x)) :=
      funext (fun x => by ring)
    dsimp [landauBoostShell, s, fermiSurfaceAverage]
    rw [hIntegrand, intervalIntegral.integral_const_mul]
    ring
  have hShellD : HasDerivAt (landauBoostShell m (pF / mstar) Fs) ((pF / mstar) * (m * s)) 0 := by
    have hFun : landauBoostShell m (pF / mstar) Fs = fun u => (pF / mstar) * (m * u * s) :=
      funext hShell
    rw [hFun]
    simpa using (((hId.const_mul m).mul_const s).const_mul (pF / mstar))
  have hDifference : HasDerivAt (fun u => Eadded u - E u -
      (ε (pF + m * u) + landauBoostShell m (pF / mstar) Fs u))
      ((P + pF - P) - (pF / mstar * m + pF / mstar * (m * s))) 0 := by
    simpa only [Pi.sub_def, Pi.add_def] using (hAddedD.sub hBaseD).sub (hDispD.add hShellD)
  have hDerivative := hDifference.unique hShellRemainder
  have hGalilean : pF / m = pF / mstar + (pF / mstar) * s := by
    apply (div_eq_iff hm.ne').mpr
    linear_combination hDerivative
  exact ⟨hGalilean, effectiveMass_galilean m mstar pF Fs hm hmstar hpF hGalilean⟩

end Coelestis.CondensedMatter
