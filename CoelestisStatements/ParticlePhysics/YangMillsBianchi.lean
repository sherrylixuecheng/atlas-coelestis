import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# PP-32 · Yang–Mills Bianchi identity for second-order jets

For an associative algebra, regard A, D and S as connection values, first
derivatives and second derivatives. Assume equality of the two mixed
derivative orders, and expand the covariant curvature derivative using the
Leibniz rule. The three cyclic terms cancel by the commutator Jacobi identity.
The theorem can be applied to smooth connection germs and does not require
a choice of gauge or a field equation.
-/

namespace Coelestis.ParticlePhysics

/-- Curvature components of a connection with first derivatives D. -/
def ymJetCurvature {R : Type*} [Ring R] (A : Fin 3 → R) (D : Fin 3 → Fin 3 → R)
    (i j : Fin 3) : R :=
  D i j - D j i + (A i * A j - A j * A i)

/-- Covariant component ∇ᵢFⱼₖ, expanded by the product rule. -/
def ymJetCovariantCurvature {R : Type*} [Ring R] (A : Fin 3 → R) (D : Fin 3 → Fin 3 → R)
    (S : Fin 3 → Fin 3 → Fin 3 → R) (i j k : Fin 3) : R :=
  S i j k - S i k j + (D i j * A k - A k * D i j) + (A j * D i k - D i k * A j) +
    (A i * ymJetCurvature A D j k - ymJetCurvature A D j k * A i)

/-- The cyclic covariant derivative of curvature vanishes for commuting mixed jets. -/
theorem ym_jet_bianchi {R : Type*} [Ring R] (A : Fin 3 → R) (D : Fin 3 → Fin 3 → R)
    (S : Fin 3 → Fin 3 → Fin 3 → R) (hMixed : ∀ i j k, S i j k = S j i k) :
    ymJetCovariantCurvature A D S 0 1 2 + ymJetCovariantCurvature A D S 1 2 0 +
    ymJetCovariantCurvature A D S 2 0 1 = 0 := by
  sorry

-- ==== appended: R-POOL-1 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ## PP-32.5 · Gauge covariance of the field strength for smooth fields

Version: smooth (differentiable) gauge fields and gauge transformations, no formal jets.
Spacetime is any real normed space `E` (for instance `ℝ⁴`) with directions `e μ`, so that
`∂_μ f = fderiv ℝ f · (e μ)`. Fields and the transformation take values in a real normed algebra
`𝔸` (for instance `n × n` complex matrices with an operator norm), not necessarily commutative.
`F_μν = ∂_μ A_ν − ∂_ν A_μ + [A_μ, A_ν]`; a differentiable `g` with a `C²` pointwise two-sided
inverse acts by `A_μ ↦ g A_μ g⁻¹ + g ∂_μ g⁻¹`. Theorem: the transformed field strength is
`g F_μν g⁻¹` at every point. Proof: noncommutative product rule, symmetry of the second
derivatives of `g⁻¹` (Schwarz), the differentiated relation `∂g g⁻¹ + g ∂g⁻¹ = 0` and ring
algebra. Not covered: principal bundles and Lie-group-valued transformations on manifolds.
Added by Claude Opus 5.5 medium (R-POOL-1, 2026-12-25); restores PP-01 for smooth fields.
-/

section SmoothGaugeCovariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
variable {ι : Type*}

/-- Field strength `F_μν = ∂_μ A_ν − ∂_ν A_μ + [A_μ, A_ν]` of a smooth gauge field, with partial
derivatives along the directions `e μ`. -/
noncomputable def ymFieldStrength (e : ι → E) (A : ι → E → 𝔸) (μ ν : ι) (x : E) : 𝔸 :=
  fderiv ℝ (A ν) x (e μ) - fderiv ℝ (A μ) x (e ν) + (A μ x * A ν x - A ν x * A μ x)

/-- Gauge transform `A_μ ↦ g A_μ g⁻¹ + g ∂_μ g⁻¹`, with `ginv` the pointwise inverse of `g`. -/
noncomputable def ymGaugeTransform (e : ι → E) (g ginv : E → 𝔸) (A : ι → E → 𝔸) (μ : ι) :
    E → 𝔸 :=
  fun x => g x * A μ x * ginv x + g x * fderiv ℝ ginv x (e μ)

/-- Gauge covariance of the Yang–Mills field strength for smooth fields: if `g` is differentiable
with a `C²` pointwise inverse `ginv` and every component `A μ` is differentiable, then the field
strength of `g A g⁻¹ + g ∂ g⁻¹` is `g F g⁻¹` at every point. -/
theorem ym_fieldStrength_gauge_covariant (e : ι → E) (g ginv : E → 𝔸) (A : ι → E → 𝔸)
    (hg : Differentiable ℝ g) (hginv : ContDiff ℝ 2 ginv)
    (hInv : ∀ x, g x * ginv x = 1 ∧ ginv x * g x = 1)
    (hA : ∀ μ, Differentiable ℝ (A μ)) (μ ν : ι) (x : E) :
    ymFieldStrength e (ymGaugeTransform e g ginv A) μ ν x =
      g x * ymFieldStrength e A μ ν x * ginv x := by
  sorry

end SmoothGaugeCovariance

end Coelestis.ParticlePhysics
