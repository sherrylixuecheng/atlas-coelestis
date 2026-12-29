import CoelestisStatements.ParticlePhysics.AxialAnomalySmearedWard
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# PP-74 · Positive-time exhaustion of the chiral heat density

For an enumerated family of Euclidean modes, assume a polynomial upper bound on the
index in terms of the squared frequency, as supplied by a polynomial counting bound
for a spectrum listed in increasing order of squared frequency. Assume separately
a local polynomial bound for the chirality densities on each compact set.

At each positive heat time, the exponential compensates both polynomial factors.
The pointwise heat sum defines a continuous density and the finite-mode distributions
converge to its regular distribution on every compactly supported smooth test.
This supplies the chiral-density exhaustion used in PP-73.2 for such families.
The spectral estimates for a concrete operator and the limit at zero heat time
are separate analytic requirements.
-/

set_option autoImplicit false

open Filter MeasureTheory
open scoped BigOperators Distributions Matrix Topology

namespace Coelestis.ParticlePhysics
noncomputable section

local notation "Point₄" => (Fin 4 → ℝ)
local notation "AllPoints" => (⊤ : TopologicalSpace.Opens Point₄)
local notation "AxialTest" => 𝓓(AllPoints, ℝ)

/-- A polynomial spectral index bound and local polynomial mode bounds suffice for
positive-time exhaustion of the chiral density against every test function. -/
theorem abj_chiral_heat_density_tendsto {s : Type*} [Fintype s]
    (Γ : Matrix s s ℂ) (ψ : ℕ → Point₄ → s → ℂ) (frequency : ℕ → ℝ)
    (t : ℝ) (ht : 0 < t) (B : ℝ) (hB : 0 < B) (d p : ℕ)
    (hSpectrum : ∀ k : ℕ, (k : ℝ) + 1 ≤ B * (1 + frequency k ^ 2) ^ d)
    (hContinuous : ∀ k j, Continuous (fun x => ψ k x j))
    (hChirality : ∀ K : Set Point₄, IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k x, x ∈ K →
        ‖abjModeChirality Γ (ψ k) x‖ ≤ C * (1 + frequency k ^ 2) ^ p) :
    ∀ φ : AxialTest, Tendsto (fun modes : Finset ℕ =>
      abjWardChiralDensity modes Γ ψ (abjWardHeatWeight frequency t) φ)
        atTop (𝓝 (abjRegularDistribution (fun x => ∑' k,
          abjWardHeatWeight frequency t k * abjModeChirality Γ (ψ k) x) φ)) := by
  sorry

end
end Coelestis.ParticlePhysics
