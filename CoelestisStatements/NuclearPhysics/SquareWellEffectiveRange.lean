import CoelestisStatements.NuclearPhysics.DeuteronSquareWell
import CoelestisStatements.NuclearPhysics.EffectiveRange
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# NP-10 · S-wave effective range of an attractive spherical square well

The reduced radial wave is regular, with `u(0) = 0` and `u′(0) = 1`. For a well of depth `V₀`,
reduced mass `μ`, and radius `R`, its interior wave number satisfies `K² = κ² + k²`,
where `κ = √(2 μ V₀)/ħ` and the exterior energy is `ħ² k²/(2 μ)`. The free exterior
solution continues the interior value and derivative at `R`. Expressing it in the
unshifted sine and cosine basis gives the phase and the effective-range function.

The zero-energy intercept defines a finite scattering length when the exterior slope is
nonzero. When the slope vanishes the exterior is constant and the threshold resonant
case has vanishing inverse length. When the intercept itself is zero, the standard
effective-range expansion fails: `k² · k cot δ` tends to `6/R³`. All expansions concern
s waves of an exactly sharp well; higher partial waves and general potentials are outside
the claim. The two-sided punctured momentum filter is used for the even effective-range
function, extending the physical result at positive momentum.

Catalogue id: NP-10. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Asymptotics Filter Real Set Topology

/-- Interior wave number at exterior wave number `k`. -/
noncomputable def squareWellScatteringK (κ k : ℝ) : ℝ := Real.sqrt (κ ^ 2 + k ^ 2)

/-- Value at the edge of the interior wave normalized to unit initial derivative. -/
noncomputable def squareWellScatteringS (κ R k : ℝ) : ℝ :=
  R * Real.sinc (squareWellScatteringK κ k * R)

/-- Derivative of the normalized interior wave at the edge. -/
noncomputable def squareWellScatteringC (κ R k : ℝ) : ℝ :=
  Real.cos (squareWellScatteringK κ k * R)

/-- The regular reduced radial wave continued by the free Cauchy data at the edge. -/
noncomputable def squareWellScatteringWave (κ R k r : ℝ) : ℝ :=
  if r ≤ R then r * Real.sinc (squareWellScatteringK κ k * r) else
    squareWellScatteringS κ R k * Real.cos (k * (r - R)) +
      squareWellScatteringC κ R k * ((r - R) * Real.sinc (k * (r - R)))

/-- Radial derivative of the continued wave. -/
noncomputable def squareWellScatteringSlope (κ R k r : ℝ) : ℝ :=
  if r ≤ R then Real.cos (squareWellScatteringK κ k * r) else
    -(squareWellScatteringS κ R k * k * Real.sin (k * (r - R))) +
      squareWellScatteringC κ R k * Real.cos (k * (r - R))

/-- Coefficient of `sin(kr)/k` in the unshifted exterior basis. -/
noncomputable def squareWellScatteringN (κ R k : ℝ) : ℝ :=
  squareWellScatteringC κ R k * Real.cos (k * R) +
    k ^ 2 * squareWellScatteringS κ R k * (R * Real.sinc (k * R))

/-- Coefficient of `cos(kr)` in the unshifted exterior basis. -/
noncomputable def squareWellScatteringD (κ R k : ℝ) : ℝ :=
  squareWellScatteringS κ R k * Real.cos (k * R) -
    squareWellScatteringC κ R k * (R * Real.sinc (k * R))

/-- A phase representative modulo π from the actual exterior coefficients. -/
noncomputable def squareWellScatteringPhase (κ R k : ℝ) : ℝ :=
  if squareWellScatteringN κ R k = 0 then Real.pi / 2 else
    Real.arctan (k * squareWellScatteringD κ R k / squareWellScatteringN κ R k)

/-- The continued wave solves the reduced radial Schrödinger equation off the edge and has a
continuous first derivative through it. The origin fixes the solution's normalization. -/
theorem squareWell_scattering_solution {ħ μ V₀ R : ℝ}
    (hħ : 0 < ħ) (hμ : 0 < μ) (hV : 0 < V₀) (hR : 0 < R) (k : ℝ) :
    let κ := wellWaveNumber ħ μ V₀ 0
    let E := ħ ^ 2 * k ^ 2 / (2 * μ)
    squareWellScatteringWave κ R k 0 = 0 ∧ squareWellScatteringSlope κ R k 0 = 1 ∧
    Continuous (squareWellScatteringSlope κ R k) ∧
    (∀ r, HasDerivAt (squareWellScatteringWave κ R k) (squareWellScatteringSlope κ R k r) r) ∧
    ∀ r, r ≠ R → HasDerivAt (squareWellScatteringSlope κ R k)
      (2 * μ / ħ ^ 2 * (squareWellPotential V₀ R r - E) * squareWellScatteringWave κ R k r) r := by
  sorry

/-- The matched exterior coefficients give the nonzero normalized radial state's phase.
The ratio formula for `k cot δ` holds where its denominator is nonzero. -/
theorem squareWell_scattering_phase {κ R k : ℝ} (hκ : 0 < κ) (hk : k ≠ 0) :
    (∃ A : ℝ, A ≠ 0 ∧ ∀ r, R ≤ r → squareWellScatteringWave κ R k r =
      A * Real.sin (k * r + squareWellScatteringPhase κ R k)) ∧
    (squareWellScatteringD κ R k ≠ 0 →
      k * Real.cot (squareWellScatteringPhase κ R k) =
        squareWellScatteringN κ R k / squareWellScatteringD κ R k) := by
  sorry

/-- Outside the well, the zero-energy radial state is the line with slope `c` and intercept
`−c a` when `c ≠ 0`. At threshold resonance it is a nonzero constant. -/
theorem squareWell_zero_energy_exterior {κ R : ℝ} (hκ : 0 < κ) :
    let s := Real.sin (κ * R) / κ
    let c := Real.cos (κ * R)
    (∀ r, R ≤ r → squareWellScatteringWave κ R 0 r = s + c * (r - R)) ∧
    (c ≠ 0 → ∀ r, R ≤ r → squareWellScatteringWave κ R 0 r = c * (r - (R - s / c))) ∧
    (c = 0 → s ≠ 0) := by
  sorry

/-- The reciprocal length and effective range for every nonzero physical length, including
threshold resonance. If `c ≠ 0`, the length parameter equals `R − tan(κ R)/κ`.
If `c = 0`, the inverse length is zero and the range is `R`. The parameter `0` matches the
existing `HasEffectiveRange` convention for infinite physical scattering length. -/
theorem squareWell_hasEffectiveRange {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (hLength : Real.sin (κ * R) / κ ≠ R * Real.cos (κ * R)) :
    let c := Real.cos (κ * R)
    let invA := c / (R * c - Real.sin (κ * R) / κ)
    let rEff := R - R ^ 3 * invA ^ 2 / 3 - invA / κ ^ 2
    HasEffectiveRange (squareWellScatteringPhase κ R) invA⁻¹ rEff ∧
    (c ≠ 0 → invA⁻¹ = R - Real.tan (κ * R) / κ) ∧
    (c = 0 → invA = 0 ∧ rEff = R) := by
  sorry

/-- A zero physical scattering length produces a pole in `k cot δ`, rather than the zero inverse
length of a threshold resonance. The rescaled limit rules out an ordinary effective range. -/
theorem squareWell_zero_length_pole {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (hLength : Real.sin (κ * R) / κ = R * Real.cos (κ * R)) :
    Tendsto (fun k => k ^ 2 * (k * Real.cot (squareWellScatteringPhase κ R k)))
      (𝓝[≠] 0) (𝓝 (6 / R ^ 3)) ∧
    ¬ ∃ a rEff, HasEffectiveRange (squareWellScatteringPhase κ R) a rEff := by
  sorry

end Coelestis.NuclearPhysics
