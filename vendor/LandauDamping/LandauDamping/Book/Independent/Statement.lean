import LandauDamping.Book.Independent.SourceDatum
import LandauDamping.Book.Independent.PhysicalCompetitor

/-!
# The finite-moment public statement in Mathlib vocabulary

The import closure of this statement reaches only Mathlib. The construction and the comparator
are separate proofs. The velocity moment budget includes the approved loss needed to put the
constructed solution in the physical uniqueness class.
-/

namespace LandauDamping.IndepMV

open MeasureTheory
open scoped ContDiff

variable {d : ℕ}

/-- Finiteness of the displayed equilibrium analytic norm, before converting its integral to ℝ. -/
def FiniteAnalyticCoeff (lam : ℝ) (g : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  AEStronglyMeasurable g volume ∧
    (∫⁻ eta, ENNReal.ofReal ((analyticWeight lam eta * ‖g eta‖) ^ 2)) ≠ ⊤

/-- Equilibrium moment synthesis only through the displayed order. -/
def IsVelMomentSynthesisOn (N : ℕ)
    (a : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (f : EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ alpha ∈ multiIdx d N,
    IsVelSynthesis (a alpha) (fun v => ((velMonomial alpha v : ℝ) : ℂ) * f v)

/-- The public conclusions for one datum. The same solution belongs to the physical class on
 every finite forward horizon, is unique in that class, and satisfies both quantitative bounds.
 Moment synthesis is required only through `m - 1` and only at nonnegative times. -/
def MVConclusion (d : ℕ) (W : (Fin d → ℤ) → ℂ) (s lam1 lam2 : ℝ)
    (m K L : ℕ) (C eps : ℝ) (f0 : EuclideanSpace ℝ (Fin d) → ℂ)
    (hin : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∃ (F : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (rhoHat : ℝ → (Fin d → ℤ) → ℂ) (Ehat : ℝ → (Fin d → ℤ) → Fin d → ℂ)
    (ginf : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ghat : ℝ → (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (ginfhat : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ),
    (∀ T : ℝ, 0 < T → IsPhysicalCompetitor W T K L
      (((2 * Real.pi) ^ d : ℝ) * ∫ v, f0 v) F rhoHat Ehat) ∧
    (∀ x v, F 0 x v = f0 v + hin x v) ∧
    (∀ (T : ℝ), 0 < T →
      ∀ (F' : ℝ → (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
        (rhoHat' : ℝ → (Fin d → ℤ) → ℂ) (Ehat' : ℝ → (Fin d → ℤ) → Fin d → ℂ),
        IsPhysicalCompetitor W T K L
          (((2 * Real.pi) ^ d : ℝ) * ∫ v, f0 v) F' rhoHat' Ehat' →
        (∀ x v, F' 0 x v = f0 v + hin x v) →
        ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x v, F' t x v = F t x v) ∧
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

/-- The public proposition with constants uniform over potentials, equilibria, and perturbations.
The numerical analytic cap `B` is chosen before `epsStar` and `C`; the equilibrium is chosen
later. The class orders K and L are also chosen after the constants, which therefore do not
depend on them. The outer moment floor allows the smallest admitted L; each chosen L must
also fit the approved continuity budget. The exact perturbation size includes zero. The open
Gevrey range and the strengthened
integer class orders are the recorded scope restrictions. -/
def MVStatement (d : ℕ) (C_W s lam0 lam1 lam2 : ℝ) (M0 m : ℕ) : Prop :=
  1 ≤ d → 0 < C_W → 1 / 3 < s → s < 1 →
  0 < lam2 → lam2 < lam1 → lam1 < lam0 →
  max (3 * (d / 2) + 7) (2 * d + 4 + d / 2 + 2) ≤ m → m ≤ M0 →
  ∃ delta0 : ℝ, 0 < delta0 ∧
    ∀ B : ℝ, 0 ≤ B → B ≤ delta0 →
      ∃ epsStar C : ℝ, 0 < epsStar ∧ 0 < C ∧
        ∀ K L : ℕ, 5 * d + 6 ≤ K → 2 * d + 4 ≤ L →
          L + d / 2 + 2 ≤ m →
        ∀ W : (Fin d → ℤ) → ℂ,
          W 0 = 0 → (∀ k, W (-k) = star (W k)) →
          (∀ k, k ≠ 0 → ‖W k‖ ≤ C_W * freqNorm k ^ (-2 : ℝ)) →
          ∀ (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
            (f0hat : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d) → ℂ),
            (∀ v, star (f0 v) = f0 v) →
            IsVelMomentSynthesisOn M0 f0hat f0 →
            (∀ alpha ∈ multiIdx d M0, FiniteAnalyticCoeff lam0 (f0hat alpha)) →
            (∑ alpha ∈ multiIdx d M0, analyticVelNorm lam0 (f0hat alpha)) ≤ B →
            ∀ (hin : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ)
              (hinhat : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
              (D : SourceDatum m lam1 s hin hinhat),
              sourceDatumSize D ≤ epsStar → HasZeroTotalMass hin →
              MVConclusion d W s lam1 lam2 m K L C (sourceDatumSize D) f0 hin

end LandauDamping.IndepMV
