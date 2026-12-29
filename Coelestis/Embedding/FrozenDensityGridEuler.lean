import Coelestis.Embedding.FrozenDensityEuler
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# EM-08 · Density-form Euler equation on a finite grid

The particle number is the quadrature sum of the density against positive site weights.
The active density is a local minimizer on the nonnegative grid densities with this number,
and is strictly positive at each site. The environment density is fixed. The kinetic
functional and the remaining energy contributions have linear directional derivatives at
the relevant densities.

A number-preserving line stays admissible in a two-sided neighborhood of its base point.
Applying the directional Euler equation to these lines and reading the resulting linear
functional on coordinate vectors yields a common chemical potential. The nonadditive
kinetic derivative at each site is the kinetic derivative at the total density minus the
one at the active density.

Scope: real grid densities with only nonnegativity and particle number as constraints.
Continuum representability, minimizer existence, boundary stationarity and orbital
Kohn–Sham equations are outside this result.
Catalogue id: EM-08. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Embedding

open Filter Topology
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- Particle number obtained by quadrature on the density grid. -/
noncomputable def frozenGridNumber (w : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, w i • LinearMap.proj i

/-- Admissible active densities are nonnegative and have the prescribed particle number. -/
def frozenGridAdmissible (w : ι → ℝ) (N : ℝ) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ frozenGridNumber w x = N}

/-- A particle-number-preserving line through a positive grid density is locally admissible. -/
theorem frozen_grid_variation_eventually_admissible (w a η : ι → ℝ) (N : ℝ)
    (hPos : ∀ i, 0 < a i) (hNumber : frozenGridNumber w a = N)
    (hDirection : frozenGridNumber w η = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, a + t • η ∈ frozenGridAdmissible w N := by
  have hPositive : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < (a + t • η) i := by
    apply Filter.eventually_all.mpr
    intro i
    have hContinuous : ContinuousAt (fun t : ℝ => a i + t * η i) 0 :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt
    exact continuousAt_const.eventually_lt hContinuous (by simpa using hPos i)
  filter_upwards [hPositive] with t ht
  refine ⟨fun i => (ht i).le, ?_⟩
  rw [map_add, map_smul, hDirection, smul_zero, add_zero, hNumber]

/-- At a strictly positive fixed-number local minimum the density Euler equation holds at each
site. The derivative with respect to a site coordinate is divided by its quadrature weight. -/
theorem frozen_density_grid_euler [DecidableEq ι] (Ts G : (ι → ℝ) → ℝ)
    (w a b : ι → ℝ) (N : ℝ) (LA LAB LG : (ι → ℝ) →ₗ[ℝ] ℝ)
    (hWeight : ∀ i, 0 < w i) (hPos : ∀ i, 0 < a i) (hNumber : frozenGridNumber w a = N)
    (hA : ∀ η, HasDerivAt (fun t : ℝ => Ts (a + t • η)) (LA η) 0)
    (hAB : ∀ η, HasDerivAt (fun t : ℝ => Ts (a + b + t • η)) (LAB η) 0)
    (hG : ∀ η, HasDerivAt (fun t : ℝ => G (a + b + t • η)) (LG η) 0)
    (hMin : IsLocalMinOn (frozenEmbeddingEnergy Ts G b) (frozenGridAdmissible w N) a) :
    ∃ μ : ℝ, ∀ i : ι,
      (LA (Pi.single i 1) +
        deriv (fun t : ℝ => nonadditive Ts (a + t • Pi.single i 1) b) 0 +
        LG (Pi.single i 1)) / w i = μ := by
  have hLineMin : ∀ η, frozenGridNumber w η = 0 → ∀ᶠ t : ℝ in 𝓝 0,
      frozenEmbeddingEnergy Ts G b a ≤ frozenEmbeddingEnergy Ts G b (a + t • η) := by
    intro η hη
    have hContinuous : Continuous (fun t : ℝ => a + t • η) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hTendsto : Tendsto (fun t : ℝ => a + t • η) (𝓝 0)
        (𝓝[ frozenGridAdmissible w N ] a) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, frozen_grid_variation_eventually_admissible w a η N hPos hNumber hη⟩
      simpa using (hContinuous.continuousAt (x := (0 : ℝ))).tendsto
    exact hTendsto.eventually hMin
  obtain ⟨μ, hμ⟩ := frozen_density_euler Ts G (frozenGridNumber w) a b LA LAB LG
    (fun η _ => hA η) (fun η _ => hAB η) (fun η _ => hG η) hLineMin
  refine ⟨μ, fun i => ?_⟩
  have hSiteNumber : frozenGridNumber w (Pi.single i 1) = w i := by
    simp [frozenGridNumber, LinearMap.sum_apply, Pi.single_apply, mul_ite]
  have hNad := nonadditive_hasDerivAt Ts a b (Pi.single i 1)
    (hA (Pi.single i 1)) (hAB (Pi.single i 1))
  rw [hNad.deriv, hμ, hSiteNumber]
  exact mul_div_cancel_right₀ μ (hWeight i).ne'

end Coelestis.Embedding
