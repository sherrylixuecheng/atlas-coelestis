import CoelestisStatements.ParticlePhysics.AxialAnomalyFiniteModeWard
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# PP-73 · Distributional Euclidean axial Ward identity under ordered weak limits

On four-dimensional Euclidean coordinate space, smooth spinor modes solve the covariant
Dirac equation in a real Abelian potential. Test the PP-72 finite-mode identity against
compactly supported smooth functions. Coordinate integration by parts identifies the
divergence of the regular current distribution.

Next exhaust the modes at fixed positive heat time, then take the heat time to zero
from above. Separate weak convergence assumptions on the current components, the
pseudoscalar density and the chiral heat density suffice to pass the identity to the
limit. Mode completeness, the existence of these limits and the evaluation of the
limiting chiral density for variable backgrounds remain analytic obligations.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped BigOperators Distributions Matrix Topology

namespace Coelestis.ParticlePhysics
noncomputable section

local notation "Point₄" => (Fin 4 → ℝ)
local notation "AllPoints" => (⊤ : TopologicalSpace.Opens Point₄)
local notation "AxialDistribution" => 𝓓'(AllPoints, ℂ)
local notation "AxialTest" => 𝓓(AllPoints, ℝ)

variable {n s : Type*} [Fintype s]

/-- The regular distribution of a field on Euclidean coordinate space, with Lebesgue measure. -/
def abjRegularDistribution (f : Point₄ → ℂ) : AxialDistribution :=
  Distribution.ofFun AllPoints f volume ⊤

/-- Distributional divergence in the four coordinate directions. -/
def abjDistributionDivergence (J : Fin 4 → AxialDistribution) : AxialDistribution :=
  ∑ μ, Distribution.lineDerivCLM (Pi.single μ 1) (J μ)

/-- The finite resolvent-weighted axial current as a regular distribution. -/
def abjWardCurrent (modes : Finset n) (γ : Fin 4 → Matrix s s ℂ) (Γ : Matrix s s ℂ)
    (ψ : n → Point₄ → s → ℂ) (frequency : n → ℝ) (w : n → ℂ) (m : ℝ)
    (μ : Fin 4) : AxialDistribution :=
  abjRegularDistribution fun x =>
    ∑ k ∈ modes, (w k / ((m : ℂ) + Complex.I * (frequency k : ℂ))) *
      abjModeCurrent γ Γ (ψ k) μ x

/-- The finite resolvent-weighted pseudoscalar as a regular distribution. -/
def abjWardPseudoscalar (modes : Finset n) (Γ : Matrix s s ℂ)
    (ψ : n → Point₄ → s → ℂ) (frequency : n → ℝ) (w : n → ℂ) (m : ℝ) : AxialDistribution :=
  abjRegularDistribution fun x =>
    ∑ k ∈ modes, (w k / ((m : ℂ) + Complex.I * (frequency k : ℂ))) *
      abjModeChirality Γ (ψ k) x

/-- The finite weighted chiral density as a regular distribution. -/
def abjWardChiralDensity (modes : Finset n) (Γ : Matrix s s ℂ)
    (ψ : n → Point₄ → s → ℂ) (w : n → ℂ) : AxialDistribution :=
  abjRegularDistribution fun x => ∑ k ∈ modes, w k * abjModeChirality Γ (ψ k) x

/-- Euclidean Dirac heat weight at time `t` for an eigenvalue `i λ`. -/
def abjWardHeatWeight (frequency : n → ℝ) (t : ℝ) (k : n) : ℂ :=
  (Real.exp (-t * frequency k ^ 2) : ℂ)

/-- The exact finite-mode Ward identity is an equality of distributions. -/
theorem abj_finite_mode_distributional_ward (modes : Finset n)
    (γ : Fin 4 → Matrix s s ℂ) (Γ : Matrix s s ℂ)
    (hHerm : ∀ μ, (γ μ).IsHermitian) (hAnti : ∀ μ, γ μ * Γ = -(Γ * γ μ))
    (e : ℝ) (A : Fin 4 → Point₄ → ℝ) (ψ : n → Point₄ → s → ℂ) (frequency : n → ℝ)
    (w : n → ℂ) (m : ℝ) (hm : 0 < m)
    (hSmooth : ∀ k ∈ modes, ∀ j, ContDiff ℝ 1 (fun x => ψ k x j))
    (hMode : ∀ k ∈ modes, ∀ x,
      abjModeDirac γ e A (ψ k) x = (Complex.I * (frequency k : ℂ)) • ψ k x) :
    abjDistributionDivergence (abjWardCurrent modes γ Γ ψ frequency w m) -
      (2 * m) • abjWardPseudoscalar modes Γ ψ frequency w m =
      (-2 : ℝ) • abjWardChiralDensity modes Γ ψ w := by
  sorry

/-- Exhausting the modes before removing heat regularization preserves the weak identity. -/
theorem abj_ordered_weak_heat_limit {n : Type*}
    (γ : Fin 4 → Matrix s s ℂ) (Γ : Matrix s s ℂ)
    (hHerm : ∀ μ, (γ μ).IsHermitian) (hAnti : ∀ μ, γ μ * Γ = -(Γ * γ μ))
    (e : ℝ) (A : Fin 4 → Point₄ → ℝ) (ψ : n → Point₄ → s → ℂ) (frequency : n → ℝ)
    (m : ℝ) (hm : 0 < m) (hSmooth : ∀ k j, ContDiff ℝ 1 (fun x => ψ k x j))
    (hMode : ∀ k x, abjModeDirac γ e A (ψ k) x = (Complex.I * (frequency k : ℂ)) • ψ k x)
    (Jt : ℝ → Fin 4 → AxialDistribution) (Pt St : ℝ → AxialDistribution)
    (J : Fin 4 → AxialDistribution) (P S : AxialDistribution)
    (hJt : ∀ t > 0, ∀ μ (φ : AxialTest),
      Tendsto (fun modes : Finset n =>
        abjWardCurrent modes γ Γ ψ frequency (abjWardHeatWeight frequency t) m μ φ)
        atTop (𝓝 (Jt t μ φ)))
    (hPt : ∀ t > 0, ∀ φ : AxialTest,
      Tendsto (fun modes : Finset n =>
        abjWardPseudoscalar modes Γ ψ frequency (abjWardHeatWeight frequency t) m φ)
        atTop (𝓝 (Pt t φ)))
    (hSt : ∀ t > 0, ∀ φ : AxialTest,
      Tendsto (fun modes : Finset n =>
        abjWardChiralDensity modes Γ ψ (abjWardHeatWeight frequency t) φ)
        atTop (𝓝 (St t φ)))
    (hJ : ∀ μ (φ : AxialTest),
      Tendsto (fun t => Jt t μ φ) (𝓝[>] 0) (𝓝 (J μ φ)))
    (hP : ∀ φ : AxialTest, Tendsto (fun t => Pt t φ) (𝓝[>] 0) (𝓝 (P φ)))
    (hS : ∀ φ : AxialTest, Tendsto (fun t => St t φ) (𝓝[>] 0) (𝓝 (S φ))) :
    abjDistributionDivergence J - (2 * m) • P = (-2 : ℝ) • S := by
  sorry

end
end Coelestis.ParticlePhysics
