import CoelestisStatements.QuantumFieldTheory.QEDVacuumPolarizationBeta
import CoelestisStatements.QuantumFieldTheory.QEDPolarizationSpinTrace

/-!
# QF-144 · Cutoff removal in the scalar coefficient of the one-loop QED vacuum polarization

After Euclidean rotation and Feynman parametrization, the transverse scalar
uses the radial integral of u/(u+D)² with u the squared radial momentum.
At fixed positive denominator D, subtract the same cutoff integral at the
reference scale. At zero fermion mass, the two denominators are x(1−x) and
e^{2t}x(1−x). The cutoff remainder is uniformly bounded on the parameter
interval and vanishes pointwise. Thus the subtracted radial scalar gives
the logarithm used in the existing one-loop beta proof.
The diagrammatic trace, transverse projection and overall coefficient are
inputs from the reduction to this scalar integral.

The loop particle is a Dirac fermion: the weight x(1−x)/(2π²) comes from
the spinor trace. "Scalar" means the coefficient of the transverse tensor,
not scalar QED, whose weight would be (1−2x)²/(16π²).

Massive version: for fermion mass m > 0 and Euclidean momenta Q₁, Q₂ the
denominators are m² + x(1−x)Q_i², which stay ≥ m² on [0, 1]. The cutoff
integrand differs from log(D₂/D₁) by at most 2(D₁+D₂)/Λ, uniformly in x,
so the cutoff difference converges to the Feynman-parameter logarithm.
With Q₁ = 0 this is log(1 + x(1−x)Q²/m²), the standard one-loop result.
Massive Dirac-loop weight (QF-144.7–.10): the even trace of
(ℓ̸ − xq̸ + m)γⁱ(ℓ̸ + (1−x)q̸ + m)γʲ for distinct spatial currents is
8(ℓᵢℓⱼ − x(1−x)qᵢqⱼ) at every mass, and the centered Euclidean ball turns it into
the weight x(1−x)/(2π²) times the radial integral above.
Catalogue id QF-144 (related parent QF-13).
-/

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped Topology
namespace Coelestis.QuantumFieldTheory

/-- Squared-radius integral with a common UV cutoff. -/
noncomputable def qedRadialPolarization (D Λ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..Λ, u / (u + D) ^ 2

/-- Logarithmic and power terms of the radial cutoff integral. -/
theorem qed_radial_polarization_eval {D Λ : ℝ} (hD : 0 < D) (hΛ : 0 ≤ Λ) :
    qedRadialPolarization D Λ =
      Real.log (Λ + D) - Real.log D + D / (Λ + D) - 1 := by
  sorry

/-- A common cutoff subtraction yields the parameter logarithm. -/
theorem qed_radial_scale_subtraction {w : ℝ} (hw : 0 < w) (t : ℝ) :
    Tendsto (fun Λ => qedRadialPolarization w Λ -
      qedRadialPolarization (Real.exp (2 * t) * w) Λ) atTop (𝓝 (2 * t)) := by
  sorry

/-- The subtracted radial scalar integrates to the massless polarization logarithm.
The overall transverse trace normalization is the one used by QEDVacuumPolarizationBeta. -/
theorem qed_massless_polarization_cutoff_limit (t : ℝ) :
    Tendsto (fun n : ℕ => (1 / (2 * Real.pi ^ 2)) *
      ∫ x in Ioo (0 : ℝ) 1, x * (1 - x) *
        (qedRadialPolarization (x * (1 - x)) ((n : ℝ) + 1) -
          qedRadialPolarization (Real.exp (2 * t) * (x * (1 - x))) ((n : ℝ) + 1)))
      atTop (𝓝 (qedPolarizationLog t)) := by
  sorry

/-- The radial cutoff integral is continuous in a positive
Feynman-parameter denominator. -/
theorem qed_radial_polarization_continuousOn {s : Set ℝ} {D : ℝ → ℝ} {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hCont : ContinuousOn D s) (hPos : ∀ x ∈ s, 0 < D x) :
    ContinuousOn (fun x => qedRadialPolarization (D x) Λ) s := by
  sorry

/-- At cutoff Λ the subtracted radial integral differs from log(d₂/d₁) by at most 2(d₁+d₂)/Λ. -/
theorem qed_radial_subtraction_log_bound {d₁ d₂ Λ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hΛ : 0 < Λ) :
    |qedRadialPolarization d₁ Λ - qedRadialPolarization d₂ Λ - Real.log (d₂ / d₁)| ≤
      2 * (d₁ + d₂) / Λ := by
  sorry

/-- Massive version: for fermion mass `m > 0` and Euclidean momenta `Q₁`, `Q₂`, the cutoff
difference of the coefficient converges to the Feynman-parameter logarithm. -/
theorem qed_massive_polarization_cutoff_limit {m : ℝ} (hMass : 0 < m) (Q₁ Q₂ : ℝ) :
    Tendsto (fun Λ : ℝ => (1 / (2 * Real.pi ^ 2)) * ∫ x in (0 : ℝ)..1, x * (1 - x) *
        (qedRadialPolarization (m ^ 2 + x * (1 - x) * Q₁ ^ 2) Λ -
          qedRadialPolarization (m ^ 2 + x * (1 - x) * Q₂ ^ 2) Λ)) atTop
      (𝓝 ((1 / (2 * Real.pi ^ 2)) * ∫ x in (0 : ℝ)..1, x * (1 - x) *
        Real.log ((m ^ 2 + x * (1 - x) * Q₂ ^ 2) / (m ^ 2 + x * (1 - x) * Q₁ ^ 2)))) := by
  sorry

-- ==== appended: R-QF144 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## Massive fermion loop: weight `x(1-x)/(2π²)` from the Dirac trace

Both propagator numerators carry the fermion mass: after the Feynman shift they are
`ℓ̸ - x q̸ + m` and `ℓ̸ + (1-x) q̸ + m`. Averaging over `ℓ ↦ -ℓ` removes the terms
linear in `ℓ`; traces of three slashed vectors vanish (chirality anticommutes with
every slash), and the mass contributes `4 m² ⟪j, k⟫`, which is zero for two distinct
spatial currents. Thus the off-diagonal numerator is `8 (ℓᵢℓⱼ - x(1-x) qᵢqⱼ)` for every
mass. On the centered Euclidean ball the mixed moment vanishes by reflection and the
four-dimensional radial measure in squared radius `u` is `π² u du`, so with loop
measure `d⁴ℓ/(2π)⁴` the coefficient of `-qᵢqⱼ` is `x(1-x)/(2π²)` times the radial
integral of `u/(u+D)²`. With `D = m² + x(1-x)Q²` this is the integrand of QF-144.6.
Inputs not proved here: the Feynman shift of the loop momentum in the cutoff
integral and the Wick rotation (the Euclidean ball is the starting point), and the
transverse tensor decomposition (the off-diagonal component is divided by `-qᵢqⱼ`). -/

open Coelestis.ParticlePhysics
open scoped Lorentz.Vector

/-- Shifted massive fermion-loop numerator with two vector currents:
`tr((L - xQ + m) J (L + (1-x)Q + m) K)`. -/
noncomputable def qedMassiveShiftedPolarizationTrace (L Q J K : Matrix (Fin 4) (Fin 4) ℂ)
    (x m : ℂ) : ℂ :=
  Matrix.trace ((L - x • Q + m • 1) * J * (L + (1 - x) • Q + m • 1) * K)

/-- Real even numerator of the massive loop for two spatial basis currents. -/
noncomputable def qedMassiveOffDiagonalTrace (i j : Fin 3) (l q : Lorentz.Vector)
    (x m : ℝ) : ℝ :=
  let J := partonSlash (Lorentz.Vector.basis (Sum.inr i))
  let K := partonSlash (Lorentz.Vector.basis (Sum.inr j))
  ((qedMassiveShiftedPolarizationTrace (partonSlash l) (partonSlash q) J K x m +
    qedMassiveShiftedPolarizationTrace (-partonSlash l) (partonSlash q) J K x m) / 2).re

/-- Shifted Euclidean massive off-diagonal integral with loop measure `d⁴ℓ/(2π)⁴`,
divided by the off-diagonal component `-qᵢqⱼ` of the transverse tensor. `D` is the
Feynman denominator, physically `m² + x(1-x)Q²`. -/
noncomputable def qedMassiveEuclideanOffDiagonalScalar (i j : Fin 3) (q : Lorentz.Vector)
    (x m D Λ : ℝ) : ℝ :=
  ((∫ l in Metric.ball (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 3)) (Real.sqrt Λ),
    qedMassiveOffDiagonalTrace i j ((Lorentz.Vector.equivEuclid 3).symm l) q x m /
      (‖l‖ ^ 2 + D) ^ 2) / (2 * Real.pi) ^ 4) / (-(q (Sum.inr i) * q (Sum.inr j)))

/-- Even part of the shifted massive vacuum-polarization spin numerator in signature
(+,−,−,−): the massless numerator plus `4 m² ⟪j, k⟫`. -/
theorem qed_massive_polarization_dirac_trace (l q j k : Lorentz.Vector) (x m : ℝ) :
    (qedMassiveShiftedPolarizationTrace (partonSlash l) (partonSlash q) (partonSlash j)
      (partonSlash k) x m +
    qedMassiveShiftedPolarizationTrace (-partonSlash l) (partonSlash q) (partonSlash j)
      (partonSlash k) x m) / 2 =
      4 * ((⟪l, j⟫ₘ : ℂ) * ⟪l, k⟫ₘ - (⟪l, l⟫ₘ : ℂ) * ⟪j, k⟫ₘ +
        (⟪l, k⟫ₘ : ℂ) * ⟪j, l⟫ₘ) -
      4 * (x : ℂ) * (1 - x) *
        ((⟪q, j⟫ₘ : ℂ) * ⟪q, k⟫ₘ - (⟪q, q⟫ₘ : ℂ) * ⟪j, k⟫ₘ +
          (⟪q, k⟫ₘ : ℂ) * ⟪j, q⟫ₘ) +
      4 * (m : ℂ) ^ 2 * ⟪j, k⟫ₘ := by
  sorry

/-- For distinct spatial currents the mass term drops out of the even numerator. -/
theorem qed_massive_offDiagonal_trace {i j : Fin 3} (hij : i ≠ j) (l q : Lorentz.Vector)
    (x m : ℝ) :
    qedMassiveOffDiagonalTrace i j l q x m =
      8 * (l (Sum.inr i) * l (Sum.inr j) - x * (1 - x) * q (Sum.inr i) * q (Sum.inr j)) := by
  sorry

/-- Massive fermion loop: the off-diagonal Euclidean coefficient of the transverse tensor
has trace factor eight, angular factor `π²` and loop factor `(2π)⁻⁴`, i.e. weight
`x(1-x)/(2π²)` times the radial cutoff integral, for every fermion mass. -/
theorem qed_massive_euclidean_offDiagonal_scalar {i j : Fin 3} (hij : i ≠ j)
    (q : Lorentz.Vector) (hq : q (Sum.inr i) * q (Sum.inr j) ≠ 0)
    (x m : ℝ) {D Λ : ℝ} (hD : 0 < D) (hΛ : 0 ≤ Λ) :
    qedMassiveEuclideanOffDiagonalScalar i j q x m D Λ =
      (1 / (2 * Real.pi ^ 2)) * (x * (1 - x) * qedRadialPolarization D Λ) := by
  sorry

/-- Massive fermion loop, from the trace: in the zero-external-energy frame with Feynman
denominators `m² + x(1-x)|qₖ|²`, the cutoff difference of the trace-derived off-diagonal
coefficient, integrated over the Feynman parameter, tends to
`(1/(2π²)) ∫ x(1-x) log((m² + x(1-x)|q₂|²)/(m² + x(1-x)|q₁|²))`. -/
theorem qed_massive_offDiagonal_cutoff_limit {i j : Fin 3} (hij : i ≠ j) {m : ℝ}
    (hMass : 0 < m) (q₁ q₂ : Lorentz.Vector)
    (hq₁ : q₁ (Sum.inr i) * q₁ (Sum.inr j) ≠ 0) (hq₂ : q₂ (Sum.inr i) * q₂ (Sum.inr j) ≠ 0) :
    Tendsto (fun Λ : ℝ => ∫ x in (0 : ℝ)..1,
      (qedMassiveEuclideanOffDiagonalScalar i j q₁ x m
          (m ^ 2 + x * (1 - x) * ‖q₁.spatialPart‖ ^ 2) Λ -
        qedMassiveEuclideanOffDiagonalScalar i j q₂ x m
          (m ^ 2 + x * (1 - x) * ‖q₂.spatialPart‖ ^ 2) Λ)) atTop
      (𝓝 ((1 / (2 * Real.pi ^ 2)) * ∫ x in (0 : ℝ)..1, x * (1 - x) *
        Real.log ((m ^ 2 + x * (1 - x) * ‖q₂.spatialPart‖ ^ 2) /
          (m ^ 2 + x * (1 - x) * ‖q₁.spatialPart‖ ^ 2)))) := by
  sorry

end Coelestis.QuantumFieldTheory
