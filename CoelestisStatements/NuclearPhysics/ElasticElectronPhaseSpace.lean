import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import CoelestisStatements.NuclearPhysics.ElasticElectronScattering

/-!
# NP-21 · Laboratory two-body phase space behind the Mott and Rosenbluth prefactor

**Theory.** In one-photon-exchange elastic scattering of a massless lepton (energy `E`) on a
target of mass `M` at rest, the lab cross section per solid angle is
`dσ/dΩ = |𝓜|² / (4 M E) · ∫ d|k′| |k′| / (16 π² E_{p′}) · δ(|k′| + E_{p′} − E − M)`:
the flux factor `4ME`, the Lorentz-invariant two-body phase space with the recoil momentum
integrated against `δ³`, and the remaining radial energy delta. Here `|k′| = x`, the recoil
energy is `E_{p′}(x) = √(M² + E² + x² − 2 E x cos θ)` and `cos θ = 1 − 2s`, `s = sin²(θ/2)`.
NP-21.2 and NP-21.3 supplied the result of this integration as the prefactor
`α² / (4 M² Q⁴) (E′/E)²` of `elasticBornCrossSection`. Here it is derived.

**Setting.** The radial energy delta is taken as the limit of the box nascent delta
`(2ε)⁻¹ 1{|f(x)| < ε}`, with `f(x) = x + E_{p′}(x) − E − M` the energy defect, over `x > 0`.
The invariant amplitude squared is `|𝓜|² = (4πα)² / Q⁴ · N` with `Q² = 2 k·k′` and `N` the
lepton–target tensor contraction (the numerator of NP-21.2/NP-21.3).

**Assumptions (explicit hypotheses).** `M > 0`, `E > 0`, `0 ≤ s ≤ 1` (for the cross sections
`0 < s`). The outgoing energy `E′ = E / (1 + 2Es/M)` and the transfer `k·k′ = 2EE′s` are not
assumed: `E′` is the root of the energy defect, and the shell relation of NP-21.2 follows.

**Proof sketch.** The energy defect is strictly increasing in `x` (because `E_{p′}(x) > |x − E cos θ|`)
and has the explicit inverse `x(y) = ((E+M+y)² − M² − E²) / (2 (E+M+y − E cos θ))`. For small `ε`
the box region is the interval `(x(−ε), x(ε))`, so the box integral is a symmetric difference
quotient of `t ↦ ∫ w` composed with `x(·)`; by the fundamental theorem of calculus and the chain
rule it tends to `w(E′) x′(0) = E′² / (16 π² M E)`.

**Not covered.** Spherical coordinates `d³k′ = x² dx dΩ` and the `δ³` integration over the recoil
momentum are taken as the setting; the δ-function is realised by box regularisation only; the
spin-½ target tensor remains supplied; two-photon exchange and Coulomb distortion.

Catalogue id: NP-21 (proposed NP-21.11–NP-21.14). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Filter Topology MeasureTheory Set

/-- Lab recoil energy `E_{p′} = √(M² + |k − k′|²)` for a massless lepton of incoming energy `E`
and outgoing energy `x` at `sin²(θ/2) = s`. -/
noncomputable def labRecoilEnergy (M E s x : ℝ) : ℝ :=
  Real.sqrt (M ^ 2 + E ^ 2 + x ^ 2 - 2 * E * x * (1 - 2 * s))

/-- Energy defect `x + E_{p′}(x) − E − M`; the elastic final state is its zero. -/
noncomputable def labEnergyDefect (M E s x : ℝ) : ℝ :=
  x + labRecoilEnergy M E s x - (E + M)

/-- Radial phase-space weight per solid angle:
`(2π)⁴ · x² / ((2π)³ 2x) · 1 / ((2π)³ 2E_{p′}) = x / (16 π² E_{p′})`. -/
noncomputable def labRadialWeight (M E s x : ℝ) : ℝ :=
  x / (16 * Real.pi ^ 2 * labRecoilEnergy M E s x)

/-- Box-regularised radial phase space per solid angle,
`(2ε)⁻¹ ∫_{x > 0, |f(x)| < ε} x / (16 π² E_{p′}(x)) dx`. -/
noncomputable def labPhaseSpaceBox (M E s ε : ℝ) : ℝ :=
  (2 * ε)⁻¹ *
    ∫ x in {x : ℝ | 0 < x ∧ |labEnergyDefect M E s x| < ε}, labRadialWeight M E s x

/-- Explicit inverse of the energy defect, `x(y)` with `f(x(y)) = y` for `y > −M`. -/
noncomputable def labDefectInverse (M E s y : ℝ) : ℝ :=
  ((E + M + y) ^ 2 - (M ^ 2 + E ^ 2)) / (2 * (E + M + y - E * (1 - 2 * s)))

/-- **Two-body phase space (proposed NP-21.11).** The box-regularised radial phase space per
solid angle tends to `E′² / (16 π² M E)` with `E′ = E / (1 + 2Es/M)`, the lab elastic energy. -/
theorem lab_two_body_phase_space (M E s : ℝ) (hM : 0 < M) (hE : 0 < E) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    Tendsto (labPhaseSpaceBox M E s) (𝓝[>] 0)
      (𝓝 ((E / (1 + 2 * E * s / M)) ^ 2 / (16 * Real.pi ^ 2 * M * E))) := by
  sorry

/-- **Born cross section from the two-body phase space (proposed NP-21.12).** Flux factor
`1/(4ME)`, `|𝓜|² = (4πα)²/Q⁴ · N` with `Q² = 2 k·k′`, and the phase-space limit give exactly
the lab prefactor of `elasticBornCrossSection`, at the elastic energy `E′` and transfer
`k·k′ = 2EE′s`. -/
theorem elastic_born_cross_section_of_phase_space (α M E s N : ℝ) (hM : 0 < M) (hE : 0 < E)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Tendsto (fun ε => (4 * Real.pi * α) ^ 2 /
        (2 * (2 * E * (E / (1 + 2 * E * s / M)) * s)) ^ 2 * N / (4 * M * E) *
          labPhaseSpaceBox M E s ε) (𝓝[>] 0)
      (𝓝 (elasticBornCrossSection α M E (E / (1 + 2 * E * s / M))
        (2 * E * (E / (1 + 2 * E * s / M)) * s) N)) := by
  sorry

/-- **Mott cross section from the two-body phase space (proposed NP-21.13).** With the elastic
energy and transfer derived rather than supplied, the phase-space limit of the spin-zero Born
cross section is the recoil-corrected Mott factor times `|F|²`. -/
theorem mott_spin_zero_cross_section_of_phase_space (α M E s formSq : ℝ) (hM : 0 < M)
    (hE : 0 < E) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    Tendsto (fun ε => (4 * Real.pi * α) ^ 2 /
        (2 * (2 * E * (E / (1 + 2 * E * s / M)) * s)) ^ 2 *
          (formSq * elasticChargeNumerator M E (E / (1 + 2 * E * s / M))
            (2 * E * (E / (1 + 2 * E * s / M)) * s)) / (4 * M * E) *
          labPhaseSpaceBox M E s ε) (𝓝[>] 0)
      (𝓝 (α ^ 2 / (4 * E ^ 2 * s ^ 2) * ((E / (1 + 2 * E * s / M)) / E) * (1 - s) *
        formSq)) := by
  sorry

/-- **Rosenbluth cross section from the two-body phase space (proposed NP-21.14).** The
phase-space limit of the spin-½ Born cross section, using the target tensor representative
`A J⊗J + G_M²(q⊗q − Q²g)` modulo longitudinal terms, is the Sachs form `K((1 − s)A + 2τ s G_M²)` of NP-21.3, which also
holds at backward scattering. -/
theorem rosenbluth_spin_half_cross_section_of_phase_space (α M E s GE GM : ℝ) (hM : 0 < M)
    (hE : 0 < E) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    let E' := E / (1 + 2 * E * s / M)
    let d := 2 * E * E' * s
    let τ := d / (2 * M ^ 2)
    let A := (GE ^ 2 + τ * GM ^ 2) / (1 + τ)
    let K := α ^ 2 / (4 * E ^ 2 * s ^ 2) * (E' / E)
    Tendsto (fun ε => (4 * Real.pi * α) ^ 2 / (2 * d) ^ 2 *
        (A * elasticChargeNumerator M E E' d + 8 * d ^ 2 * GM ^ 2) / (4 * M * E) *
          labPhaseSpaceBox M E s ε) (𝓝[>] 0)
      (𝓝 (K * ((1 - s) * A + 2 * τ * s * GM ^ 2))) := by
  sorry

end Coelestis.NuclearPhysics
