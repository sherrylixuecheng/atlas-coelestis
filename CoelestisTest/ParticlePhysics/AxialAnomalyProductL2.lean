import Coelestis.ParticlePhysics.AxialAnomalyProductL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for `ParticlePhysics.AxialAnomalyProductL2` (PP-10)

On `[0, 1]` with Lebesgue measure, the constant function `1` has `L²` norm `1`, and so does its
product `1 ⊗ 1` on `[0, 1]²`; the density theorems apply to concrete generating sets.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.ParticlePhysics.Test

/-- Lebesgue measure on the unit interval, a finite (probability) measure on `ℝ`. -/
noncomputable abbrev unitI : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)

/-- The constant function `1` in `L²([0, 1])`. -/
noncomputable def oneL2 : Lp ℂ 2 unitI :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top unitI Set.univ) (1 : ℂ)

/-- Known answer: `‖1‖_{L²[0,1]} = 1`. -/
theorem norm_oneL2 : ‖oneL2‖ = 1 := by
  rw [oneL2, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
  simp [unitI, Measure.real]

/-- Known answer: the product `1 ⊗ 1` on `[0, 1]²` has norm `1`. -/
example : ‖lpTensor oneL2 oneL2‖ = 1 := by
  rw [norm_lpTensor, norm_oneL2, one_mul]

/-- Known answer: `⟪1 ⊗ 1, 1 ⊗ 1⟫ = 1`. -/
example : inner ℂ (lpTensor oneL2 oneL2) (lpTensor oneL2 oneL2) = 1 := by
  rw [inner_lpTensor, inner_self_eq_norm_sq_to_K, norm_oneL2]
  simp

/-- Bilinearity at a concrete point: `(2 • 1) ⊗ 1 = 2 • (1 ⊗ 1)`. -/
example : lpTensor ((2 : ℂ) • oneL2) oneL2 = (2 : ℂ) • lpTensor oneL2 oneL2 :=
  lpTensor_smul_left 2 oneL2 oneL2

/-- An instance of the transfer theorem: taking `S = T = L²[0,1]` (whose spans are trivially
dense), the products `f ⊗ g` span a dense subspace of `L²([0,1]²)`. -/
example :
    (Submodule.span ℂ (Set.image2 lpTensor (Set.univ : Set (Lp ℂ 2 unitI))
      (Set.univ : Set (Lp ℂ 2 unitI)))).topologicalClosure = ⊤ :=
  lpTensor_span_dense_of_dense (by rw [Submodule.span_univ, Submodule.topologicalClosure_eq_top_iff,
      Submodule.top_orthogonal_eq_bot])
    (by rw [Submodule.span_univ, Submodule.topologicalClosure_eq_top_iff,
      Submodule.top_orthogonal_eq_bot])

/-- The density theorem itself on the unit square. -/
example :
    (Submodule.span ℂ (Set.range fun fg : Lp ℂ 2 unitI × Lp ℂ 2 unitI =>
      lpTensor fg.1 fg.2)).topologicalClosure = ⊤ :=
  lpTensor_span_dense

end Coelestis.ParticlePhysics.Test
