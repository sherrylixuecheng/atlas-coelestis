import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Physlib.Electromagnetism.Kinematics.GaugeTransformation
import Physlib.Electromagnetism.Dynamics.KineticTerm
import PhyslibAlpha.Particles.QED.Fields

/-!
# QF-60 · Smooth local U(1) covariance of the matter covariant derivative

Along a real coordinate, let Dψ = ψ′ + iq Aψ. For a differentiable real
gauge parameter χ, transform ψ to exp(−iqχ)ψ and A to A+χ′. The
differentiated phase cancels the added inhomogeneous term, leaving the
same phase multiplying Dψ. This concerns the matter term at a point and
does not assume a formal jet or a spacetime integral.

Spacetime supplement (QF-60.2–QF-60.4, appended 2026-12-25 by Claude Opus 5.5 medium for the QF-18
restore). On Physlib's `SpaceTime 3` with a Dirac spinor `ψ : SpaceTime 3 → (Fin 2 ⊕ Fin 2 → ℂ)`,
`D_μψ = ∂_μψ + i e A_μ ψ` with `A_μ = η_{μμ} A^μ`, and the Lagrangian density
`−F_{μν}F^{μν}/(4μ₀) + i ψ† γ⁰γ^μ D_μ ψ − m ψ† γ⁰ ψ` (Physlib's Maxwell `kineticTerm`,
PhyslibAlpha's chiral `kineticGamma` and `gammaMatrix`). Under `A ↦ gaugeTransform χ A`
(`A^μ + ∂^μχ`) and `ψ ↦ e^{−ieχ}ψ`, with `A` differentiable, `χ` real and `C²`, `ψ`
differentiable, `D_μψ` picks up the phase (QF-60.1 along each coordinate line), the Maxwell term
is unchanged (EL-07.1, `toFieldStrength_gaugeTransform`), and the density is invariant at every
point. Not covered: the action integral, boundary terms, and quantization.
-/

namespace Coelestis.QuantumFieldTheory

/-- The derivative of the gauge-transformed matter field has the U(1) covariant shift. -/
theorem qed_smooth_matter_covariance (q A : ℝ) (χ : ℝ → ℝ) (ψ : ℝ → ℂ)
    {t χdot : ℝ} {ψdot : ℂ} (hχ : HasDerivAt χ χdot t) (hψ : HasDerivAt ψ ψdot t) :
    deriv (fun x => Complex.exp (-(Complex.I * q) * (χ x : ℂ)) * ψ x) t +
      Complex.I * q * (A + χdot : ℝ) *
        (Complex.exp (-(Complex.I * q) * (χ t : ℂ)) * ψ t) =
      Complex.exp (-(Complex.I * q) * (χ t : ℂ)) * (ψdot + Complex.I * q * A * ψ t) := by
  sorry

/-! ## QF-18 restore (appended 2026-12-25, Claude Opus 5.5 medium): smooth U(1) gauge invariance
of the QED Lagrangian density on spacetime, from QF-60.1 and EL-07.1. -/

section QEDDensity

open Electromagnetism ElectromagneticPotential SpaceTime minkowskiMatrix ComplexConjugate

/-- `D_μ ψ = ∂_μ ψ + i e A_μ ψ` with `A_μ = η_{μμ} A^μ`. -/
noncomputable def qedCovDeriv (e : ℝ) (A : ElectromagneticPotential 3)
    (ψ : SpaceTime 3 → (Fin 2 ⊕ Fin 2 → ℂ)) (μ : Fin 1 ⊕ Fin 3) (x : SpaceTime 3) :
    Fin 2 ⊕ Fin 2 → ℂ :=
  fun β => ∂_ μ ψ x β + Complex.I * e * ((η μ μ * A x μ : ℝ) : ℂ) * ψ x β

/-- `ψ ↦ e^{-i e χ} ψ`. -/
noncomputable def qedGaugePhase (e : ℝ) (χ : SpaceTime 3 → ℝ)
    (ψ : SpaceTime 3 → (Fin 2 ⊕ Fin 2 → ℂ)) : SpaceTime 3 → (Fin 2 ⊕ Fin 2 → ℂ) :=
  fun x β => Complex.exp (-(Complex.I * e) * (χ x : ℂ)) * ψ x β

/-- The QED Lagrangian density `−F_{μν}F^{μν}/(4μ₀) + i ψ† γ⁰γ^μ D_μ ψ − m ψ† γ⁰ ψ`, with
Physlib's Maxwell term and the chiral γ matrices of PhyslibAlpha's QED jet Lagrangian. -/
noncomputable def qedLagrangianDensity (𝓕 : FreeSpace) (e m : ℝ)
    (A : ElectromagneticPotential 3)
    (ψ : SpaceTime 3 → (Fin 2 ⊕ Fin 2 → ℂ)) (x : SpaceTime 3) : ℂ :=
  (A.kineticTerm 𝓕 x : ℂ) +
    Complex.I * ∑ μ, ∑ α, ∑ β,
      QED.JetAlgebra.kineticGamma μ α β * (conj (ψ x α) * qedCovDeriv e A ψ μ x β) -
    (m : ℂ) * ∑ α, ∑ β,
      QED.JetAlgebra.gammaMatrix (Sum.inl 0) α β * (conj (ψ x α) * ψ x β)

/-- **QF-60.2 · Smooth U(1) covariance of the Dirac covariant derivative on spacetime.**
Obtained from QF-60.1 along each coordinate line. -/
theorem qedCovDeriv_gaugeTransform (e : ℝ) (A : ElectromagneticPotential 3)
    (χ : SpaceTime 3 → ℝ) (hχ : ContDiff ℝ 2 χ) (ψ : SpaceTime 3 → (Fin 2 ⊕ Fin 2 → ℂ))
    (hψ : Differentiable ℝ ψ) (μ : Fin 1 ⊕ Fin 3) (x : SpaceTime 3) (β : Fin 2 ⊕ Fin 2) :
    qedCovDeriv e (gaugeTransform χ A) (qedGaugePhase e χ ψ) μ x β =
      Complex.exp (-(Complex.I * e) * (χ x : ℂ)) * qedCovDeriv e A ψ μ x β := by
  sorry

/-- **QF-60.3.** Physlib's Maxwell term `−F_{μν}F^{μν}/(4μ₀)` is gauge invariant (EL-07.1). -/
theorem kineticTerm_gaugeTransform (𝓕 : FreeSpace) (A : ElectromagneticPotential 3)
    (hA : Differentiable ℝ A) (χ : SpaceTime 3 → ℝ) (hχ : ContDiff ℝ 2 χ) (x : SpaceTime 3) :
    (gaugeTransform χ A).kineticTerm 𝓕 x = A.kineticTerm 𝓕 x := by
  sorry

/-- **QF-60.4 · Smooth U(1) gauge invariance of the QED Lagrangian density.** -/
theorem qed_smooth_lagrangian_gauge_invariant (𝓕 : FreeSpace) (e m : ℝ)
    (A : ElectromagneticPotential 3) (hA : Differentiable ℝ A) (χ : SpaceTime 3 → ℝ)
    (hχ : ContDiff ℝ 2 χ) (ψ : SpaceTime 3 → (Fin 2 ⊕ Fin 2 → ℂ)) (hψ : Differentiable ℝ ψ)
    (x : SpaceTime 3) :
    qedLagrangianDensity 𝓕 e m (gaugeTransform χ A) (qedGaugePhase e χ ψ) x =
      qedLagrangianDensity 𝓕 e m A ψ x := by
  sorry

end QEDDensity

end Coelestis.QuantumFieldTheory
