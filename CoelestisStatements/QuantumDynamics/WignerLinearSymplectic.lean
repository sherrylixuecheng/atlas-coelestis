import CoelestisStatements.QuantumDynamics.WignerFreeTransport

/-!
# QD-14 · Exact linear symplectic covariance of the continuum Wigner function

For one position and one momentum, any real matrix with determinant one is a
linear symplectic transformation. Factor it into physical momentum shears
and free drifts, using a preliminary unit drift when the upper-right entry
vanishes. The corresponding composition of quadratic phases and free
Schrödinger evolution implements the inverse phase-space pullback on the
Wigner function of every Schwartz state, for positive ħ and mass. The same
composition has a native Hilbert-space unitary extension.

This constructs an implementer for each matrix. A projective group action and
general Weyl-operator covariance are outside the statement.

Catalogue id: QD-14. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open QuantumMechanics SchwartzMap

namespace Coelestis.QuantumDynamics

/-- The actual Schwartz implementer of the matrix with rows `(a,b)` and
`(c,d)`. A free drift by `s` uses physical time `m*s`. -/
def continuumLinearSymplecticCore (ħ m a b c d : ℝ) :
    𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  let r : ℝ := if b = 0 then 1 else 0
  let B := b + a * r
  let D := d + c * r
  (continuumShearKick ħ ((D - 1) / B)).comp
    ((freeFlow ħ m (m * B)).comp
      ((continuumShearKick ħ ((a - 1) / B)).comp (freeFlow ħ m (m * (-r)))))

/-- Exact pointwise Wigner pullback by the inverse of the specified real
linear symplectic transformation, on every native Schwartz state. -/
theorem continuum_linear_symplectic_wigner (ħ m a b c d : ℝ)
    (hħ : 0 < ħ) (hm : 0 < m) (hDet : a * d - b * c = 1)
    (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    wigner ħ (continuumLinearSymplecticCore ħ m a b c d ψ) x p =
      wigner ħ ψ (d * x - b * p) (a * p - c * x) := by
  sorry

/-- The same concrete core implementer acts unitarily on the full native
one-dimensional Hilbert space, with the same Wigner pullback on its
embedded Schwartz wavefunctions. -/
theorem continuum_linear_symplectic_unitary (ħ m a b c d : ℝ)
    (hħ : 0 < ħ) (hm : 0 < m) (hDet : a * d - b * c = 1) :
    ∃ U : OneDimension.HilbertSpace ≃ₗᵢ[ℂ] OneDimension.HilbertSpace,
      (∀ ψ : 𝓢(ℝ, ℂ), U (OneDimension.HilbertSpace.schwartzIncl ψ) =
        OneDimension.HilbertSpace.schwartzIncl (continuumLinearSymplecticCore ħ m a b c d ψ)) ∧
      ∀ (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ),
        wigner ħ (continuumLinearSymplecticCore ħ m a b c d ψ) x p =
          wigner ħ ψ (d * x - b * p) (a * p - c * x) := by
  sorry

end Coelestis.QuantumDynamics
