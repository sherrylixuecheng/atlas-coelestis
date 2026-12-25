import CoelestisStatements.SoftMatter.OnsagerSphericalQuadrupoleGain
import CoelestisStatements.SoftMatter.OnsagerQuadrupoleKernel
import CoelestisStatements.SoftMatter.OnsagerIsotropicKernel
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# PS-13 · A quadrupolar trial below its isotropic quadratic threshold

The dimensionless free-energy difference in the one-parameter density
1+t P₂ is its entropy minus the quadrupolar interaction gain αt²,
where α is cπL²D/160 for the prescribed hard-rod kernel. The positive
third isotropic moment of P₂ enters entropy with a negative coefficient.
An explicit upper bound on the fourth-order remainder gives a winning
positive trial at α=199/2000, below the quadrupolar quadratic threshold
1/10. Minimization of the entropy-to-amplitude ratio over amplitudes in
[0, 1/2] gives one coupling at which the isotropic state and an ordered trial
have equal free energy at fixed concentration. This is not two-phase
coexistence: no pressure or chemical-potential balance is shown, and 1/2 is a
cutoff (larger admissible amplitudes do better). Catalogue id: PS-47 (parent
PS-13). Global minimization over arbitrary orientation densities is separate.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open MeasureTheory Set

/-- Orientation entropy of a single quadrupolar trial relative to isotropy. -/
noncomputable def onsagerQuadrupoleEntropy (t : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1,
    (1 + t * onsagerTrialQuadrupole x) * Real.log (1 + t * onsagerTrialQuadrupole x) / 2

/-- Pair excluded volume of the quadrupolar family for hard rods of length L and diameter D. -/
noncomputable def onsagerQuadrupolePairAt (L D t : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (1 + t * onsagerTrialQuadrupole x) / 2 *
    (∫ θ in (0 : ℝ)..Real.pi, (2 * L ^ 2 * D * |Real.sin θ|) * (Real.sin θ / 2) *
      (1 + t * ((∫ φ in (0 : ℝ)..(2 * Real.pi), onsagerTrialQuadrupole
        (x * Real.cos θ + Real.sqrt (1 - x ^ 2) * Real.sin θ * Real.cos φ)) / (2 * Real.pi))))

/-- Cubic upper entropy bound with a uniform quartic remainder. -/
theorem onsager_scalar_entropy_upper (s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    (1 + s) * Real.log (1 + s) ≤ s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 6 := by
  sorry

/-- The integrated cubic term uses the exact third quadrupolar moment. -/
theorem onsager_quadrupole_entropy_upper (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    onsagerQuadrupoleEntropy t ≤ t ^ 2 / 10 - t ^ 3 / 105 + t ^ 4 / 30 := by
  sorry

/-- A positive quadrupolar trial wins strictly below the isotropic quadratic threshold. -/
theorem onsager_quadrupole_subspinodal :
    (199 / 2000 : ℝ) < 1 / 10 ∧
      onsagerQuadrupoleEntropy (1 / 10) - (199 / 2000) * (1 / 10) ^ 2 < 0 := by
  sorry

/-- The hard-rod quadratic gain is exact throughout the quadrupolar family. -/
theorem onsager_quadrupole_pair_at (L D t : ℝ) :
    onsagerQuadrupolePairAt L D t =
      Real.pi * L ^ 2 * D / 2 - (Real.pi * L ^ 2 * D / 80) * t ^ 2 := by
  sorry

/-- The explicit subthreshold trial lowers the actual hard-rod free energy. -/
theorem onsager_hard_rod_subspinodal (c L D : ℝ) (hC : c * (Real.pi * L ^ 2 * D) = 398 / 25) :
    c * (Real.pi * L ^ 2 * D) < 16 ∧
      onsagerQuadrupoleEntropy (1 / 10) + c / 2 * onsagerQuadrupolePairAt L D (1 / 10) <
        c / 2 * onsagerQuadrupolePairAt L D 0 := by
  sorry

/-- The cubic entropy polynomial is a lower bound on the same regular interval. -/
theorem onsager_scalar_entropy_lower (s : ℝ) (hs : s ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    s + s ^ 2 / 2 - s ^ 3 / 6 ≤ (1 + s) * Real.log (1 + s) := by
  sorry

/-- A matching lower estimate controls the entropy-to-amplitude ratio near isotropy. -/
theorem onsager_quadrupole_entropy_lower (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    t ^ 2 / 10 - t ^ 3 / 105 ≤ onsagerQuadrupoleEntropy t := by
  sorry

/-- At one coupling below `1/10`, the isotropic state and an ordered trial of amplitude in
`[1/100, 1/2]` have equal free energy and both minimize over amplitudes in `[0, 1/2]`. The name
is historical: this is not two-phase coexistence. -/
theorem onsager_quadrupole_coexistence :
    ∃ α t : ℝ, 0 < α ∧ α < 1 / 10 ∧ t ∈ Icc (1 / 100) (1 / 2) ∧
      onsagerQuadrupoleEntropy t - α * t ^ 2 = 0 ∧
      (∀ s ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ onsagerQuadrupoleEntropy s - α * s ^ 2) ∧
      (∀ s ∈ Ioo (0 : ℝ) (1 / 100), 0 < onsagerQuadrupoleEntropy s - α * s ^ 2) := by
  sorry

end Coelestis.SoftMatter
