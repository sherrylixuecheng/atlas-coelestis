import CoelestisStatements.Embedding.FrozenDensityEuler
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# EM-08 · Frozen-density Euler equation on three-dimensional position space

An active density minimizes the total energy at fixed electron number with a frozen
environment. The search domain records representability separately from nonnegativity
and particle number. Its local stability under compact smooth relative variations is
an explicit premise. Along such variations the energy derivatives are represented by
locally integrable density–potential pairings.

Number-preserving relative variations are two-sided, including at densities which
vanish. Subtracting a fixed smooth test with nonzero density-weighted integral turns
any compact smooth test into a number-preserving one. The fundamental lemma of the
calculus of variations yields the Euler equation almost everywhere where the active
density is positive. The nonadditive kinetic and exchange–correlation derivatives
are differences between the total and active functional derivatives.

This density equation is conditional on the supplied differential and domain
regularity. It gives no orbital equation or derivative equality on the zero-density
region. Catalogue id: EM-08. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Embedding

open Filter MeasureTheory Set
open scoped Topology ContDiff

abbrev FrozenPosition := EuclideanSpace ℝ (Fin 3)

/-- Active densities in the supplied representability domain with number `N`. -/
def frozenContinuumAdmissible (representable : Set (FrozenPosition → ℝ)) (N : ℝ) :
    Set (FrozenPosition → ℝ) :=
  {a | a ∈ representable ∧ Integrable a ∧ (∀ᵐ x, 0 ≤ a x) ∧ (∫ x, a x) = N}

/-- The density derivative represented by `v` along relative smooth directions based on `a`. -/
def frozenRelativeFirstVariation (a : FrozenPosition → ℝ) (F : (FrozenPosition → ℝ) → ℝ)
    (ρ v : FrozenPosition → ℝ) : Prop :=
  ∀ φ : FrozenPosition → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → (∫ x, φ x * a x) = 0 →
    HasDerivAt (fun t : ℝ => F (ρ + t • (φ * a))) (∫ x, φ x * (a x * v x)) 0

/-- The frozen embedding potential is the environment classical field and the two nonadditive
functional derivatives. -/
def frozenContinuumEmbeddingPotential
    (vB hB kA kAB xcA xcAB : FrozenPosition → ℝ) : FrozenPosition → ℝ :=
  fun x => vB x + hB x + (kAB x - kA x) + (xcAB x - xcA x)

/-- An admissible smooth relative variation of zero particle number stays nonnegative,
integrable, and at the same fixed number near its base point. -/
theorem frozen_continuum_variation_eventually_admissible
    (representable : Set (FrozenPosition → ℝ)) (N : ℝ) (a φ : FrozenPosition → ℝ)
    (ha : a ∈ frozenContinuumAdmissible representable N)
    (hφ : ContDiff ℝ ∞ φ) (hCompact : HasCompactSupport φ) (hNumber : (∫ x, φ x * a x) = 0)
    (hRepresentable : ∀ᶠ t : ℝ in 𝓝 0, a + t • (φ * a) ∈ representable) :
    ∀ᶠ t : ℝ in 𝓝 0, a + t • (φ * a) ∈ frozenContinuumAdmissible representable N := by
  sorry

/-- The nonadditive derivative is the difference of represented derivatives. The two
functions are allowed to be restrictions of the same search to different particle numbers. -/
theorem frozen_continuum_nonadditive_first_variation
    (FA FAB : (FrozenPosition → ℝ) → ℝ) (frozen : ℝ)
    (a b vA vAB : FrozenPosition → ℝ)
    (hA : frozenRelativeFirstVariation a FA a vA)
    (hAB : frozenRelativeFirstVariation a FAB (a + b) vAB)
    (hIntA : LocallyIntegrable (fun x => a x * vA x) volume)
    (hIntAB : LocallyIntegrable (fun x => a x * vAB x) volume) :
    frozenRelativeFirstVariation a (fun z => FAB (z + b) - FA z - frozen) a (vAB - vA) := by
  sorry

/-- The density-form Euler equation of frozen embedding holds almost everywhere in the
positive set of a fixed-number active minimizer. -/
theorem frozen_density_continuum_euler
    (representable : Set (FrozenPosition → ℝ)) (T XC C : (FrozenPosition → ℝ) → ℝ)
    (a b kA kAB xcA xcAB vA vB hA hB : FrozenPosition → ℝ) (N : ℝ)
    (ha : a ∈ frozenContinuumAdmissible representable N) (hN : 0 < N)
    (hRepresentable : ∀ φ : FrozenPosition → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ x * a x) = 0 → ∀ᶠ t : ℝ in 𝓝 0, a + t • (φ * a) ∈ representable)
    (hMin : ∀ z ∈ frozenContinuumAdmissible representable N,
      T (a + b) + XC (a + b) + C (a + b) ≤ T (z + b) + XC (z + b) + C (z + b))
    (hKinetic : frozenRelativeFirstVariation a T (a + b) kAB)
    (hXC : frozenRelativeFirstVariation a XC (a + b) xcAB)
    (hClassical : frozenRelativeFirstVariation a C (a + b) (vA + vB + hA + hB))
    (hKineticInt : LocallyIntegrable (fun x => a x * kAB x) volume)
    (hXCInt : LocallyIntegrable (fun x => a x * xcAB x) volume)
    (hClassicalInt : LocallyIntegrable (fun x => a x * (vA + vB + hA + hB) x) volume) :
    ∃ μ : ℝ, ∀ᵐ x, 0 < a x →
      kA x + xcA x + vA x + hA x +
        frozenContinuumEmbeddingPotential vB hB kA kAB xcA xcAB x = μ := by
  sorry

end Coelestis.Embedding
