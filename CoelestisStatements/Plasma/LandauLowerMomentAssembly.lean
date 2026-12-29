import LandauDamping.Book.PublicAssembly.IndependentConstruction
import LandauDamping.Book.PublicAssembly.SourcePositiveConclusion
import LandauDamping.Physical.StationaryCompetitor
import LandauDamping.Book.Independent.SourceZero

/-!
# PL-16 · Nonlinear Landau damping at the printed moment floor

For a real small analytic Schwartz equilibrium and a small smooth real periodic zero-mass
Gevrey perturbation with finite moment synthesis, construct one global classical solution
on the torus. The interaction has zero Fourier mode, conjugate symmetry, and inverse-square
decay. The radii are positive and ordered and the Gevrey exponent lies strictly between
one third and one. The solution has the weighted Fourier field bound and the quantitative
scattering bound through moment order `m - 1`.

The moment floor and the orders of the physical class are those in Bedrossian's Theorem 2.2
(arXiv:2609.16801). The positive-size construction and estimates are adapted from the
vendored Apache-2.0 LandauDamping source. The higher spatial derivative order used to
identify the constructed density coefficients imposes no extra velocity-moment cost.
The zero-size branch is the exact stationary Schwartz equilibrium. Uniqueness is a separate
result. Catalogue id: PL-16. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open LandauDamping LandauDamping.Limit LandauDamping.IndepMV
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox Filter
open scoped ComplexConjugate BigOperators Topology ContDiff

noncomputable section

/-- The constructed classical solution and quantitative damping and scattering estimates. -/
def LandauLowerMomentConclusion (d : ℕ) (W : (Fin d → ℤ) → ℂ) (s lam1 lam2 : ℝ)
    (m K L : ℕ) (C eps : ℝ) (f0 : EuclideanSpace ℝ (Fin d) → ℂ)
    (hin : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∃ (F : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (rhoHat : ℝ → (Fin d → ℤ) → ℂ) (Ehat : ℝ → (Fin d → ℤ) → Fin d → ℂ)
    (ginf : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ghat : ℝ → (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ginfhat : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ),
    (∀ T : ℝ, 0 < T → IndepMV.IsPhysicalCompetitor W T K L
      (((2 * Real.pi) ^ d : ℝ) * ∫ v, f0 v) F rhoHat Ehat) ∧
    (∀ x v, F 0 x v = f0 v + hin x v) ∧
    ContDiff ℝ ∞ (Function.uncurry ginf) ∧
    (∀ t : ℝ, 0 ≤ t → IsMomentSynthesisOn (m - 1) (ghat t)
      (transportProfile F f0 t)) ∧
    IsMomentSynthesisOn (m - 1) ginfhat ginf ∧
    (∀ t : ℝ, 0 ≤ t → ∀ alpha ∈ multiIdx d (m - 1),
      FiniteGevreyCoeff lam2 s (ghat t alpha)) ∧
    (∀ alpha ∈ multiIdx d (m - 1), FiniteGevreyCoeff lam2 s (ginfhat alpha)) ∧
    (∀ t : ℝ, 0 ≤ t → Summable (fun k : Fin d → ℤ =>
      ∑ j : Fin d, (gevWeight lam2 s k (t • freqVec k) * ‖Ehat t k j‖) ^ 2)) ∧
    (∀ t : ℝ, 0 ≤ t → fieldGevNormVec lam2 s t (Ehat t) ≤ C * eps) ∧
    ∀ t : ℝ, 0 ≤ t →
      (∑ alpha ∈ multiIdx d (m - 1),
        gevMixedNorm lam2 s (fun k eta => ghat t alpha k eta - ginfhat alpha k eta)) ≤
      C * eps * Real.exp (-((lam1 - lam2) / 10) * timeBracket t ^ s)

/-- The solution and estimates of the printed nonlinear damping theorem at the printed
moment and Sobolev orders. -/
theorem landau_lower_moment_exists
    (d : ℕ) (C_W s lam0 lam1 lam2 : ℝ) (M0 m : ℕ)
    (hd : 1 ≤ d) (hCW : 0 < C_W) (hsLower : 1 / 3 < s) (hsUpper : s < 1)
    (hlam2 : 0 < lam2) (hlam21 : lam2 < lam1) (hlam10 : lam1 < lam0)
    (hm : 3 * (d / 2) + 7 ≤ m) (hmM0 : m ≤ M0) :
    ∃ delta0 : ℝ, 0 < delta0 ∧
      ∀ B : ℝ, 0 ≤ B → B ≤ delta0 →
        ∃ epsStar C : ℝ, 0 < epsStar ∧ 0 < C ∧
          ∀ K L : ℕ, d / 2 + 2 ≤ K → d / 2 + 1 ≤ L → L + d / 2 + 2 ≤ m →
          ∀ W : (Fin d → ℤ) → ℂ,
            W 0 = 0 → (∀ k, W (-k) = star (W k)) →
            (∀ k, k ≠ 0 → ‖W k‖ ≤ C_W * IndepMV.freqNorm k ^ (-2 : ℝ)) →
            ∀ (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
              (f0hat : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ),
              (∀ v, star (f0 v) = f0 v) →
              IndepMV.IsVelMomentSynthesisOn M0 f0hat f0 →
              (∀ alpha ∈ IndepMV.multiIdx d M0, IndepMV.FiniteAnalyticCoeff lam0 (f0hat alpha)) →
              (∑ alpha ∈ IndepMV.multiIdx d M0, IndepMV.analyticVelNorm lam0 (f0hat alpha)) ≤ B →
              ∀ (hin : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
                (hinhat : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
                (D : IndepMV.SourceDatum m lam1 s hin hinhat),
                IndepMV.sourceDatumSize D ≤ epsStar → IndepMV.HasZeroTotalMass hin →
                LandauLowerMomentConclusion d W s lam1 lam2 m K L C
                  (IndepMV.sourceDatumSize D) f0 hin := by
  sorry

end
end Coelestis.Plasma
