import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# CB-10 · Zero-flux regions and electron populations

In the quantum theory of atoms in molecules, a zero-flux boundary has vanishing outward
normal component of the electron-density gradient. For a supplied Cartesian box in three
dimensions the normal components are the signed coordinate partials. For a globally `C²`
density, the divergence theorem expresses the integral of the Laplacian as the sum of oriented
face integrals. Each term vanishes under the pointwise zero-flux hypothesis.

Independently, for a supplied finite family of measurable regions with volume-null overlaps
and an almost-everywhere cover of a target region, integrability of the density on the target
gives additivity of the region populations. This second result uses measure additivity alone.
The box calculation does not address curved or unbounded basins or singular gradients.
Neither result constructs gradient-flow basins or classifies their critical points.
-/

open MeasureTheory
open scoped BigOperators

namespace Coelestis.Bonding

/-- Cartesian components of the gradient of the density. -/
noncomputable def densityGradient (ρ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => fderiv ℝ ρ x (Pi.single i 1)

/-- The Laplacian is the sum of diagonal derivatives of the Cartesian gradient. -/
noncomputable def densityLaplacian (ρ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, fderiv ℝ (densityGradient ρ) x (Pi.single i 1) i

/-- **(CB-10.1)** Pointwise zero normal gradient on every face forces zero integrated
Laplacian on the box. -/
theorem integral_densityLaplacian_eq_zero_of_box_zeroFlux
    (ρ : (Fin 3 → ℝ) → ℝ) (a b : Fin 3 → ℝ) (hBox : a ≤ b)
    (hSmooth : ContDiff ℝ 2 ρ)
    (hZeroFlux : ∀ (i : Fin 3) (y : Fin 2 → ℝ),
      y ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove) →
        densityGradient ρ (Fin.insertNth i (a i) y) i = 0 ∧
        densityGradient ρ (Fin.insertNth i (b i) y) i = 0) :
    (∫ x in Set.Icc a b, densityLaplacian ρ x) = 0 := by
  have hDerivative : ContDiff ℝ 1 (fderiv ℝ ρ) :=
    (contDiff_succ_iff_fderiv.mp hSmooth).2.2
  have hGradient : ContDiff ℝ 1 (densityGradient ρ) := by
    refine contDiff_pi.mpr (fun i => ?_)
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).contDiff.comp hDerivative
  have hLaplacian : Continuous (densityLaplacian ρ) := by
    refine continuous_finsetSum _ (fun i _ => ?_)
    exact (continuous_apply i).comp
      ((ContinuousLinearMap.apply ℝ (Fin 3 → ℝ) (Pi.single i 1)).continuous.comp
        (hGradient.continuous_fderiv one_ne_zero))
  have hIntegrable : IntegrableOn (densityLaplacian ρ) (Set.Icc a b) :=
    hLaplacian.continuousOn.integrableOn_compact isCompact_Icc
  unfold densityLaplacian at hIntegrable ⊢
  rw [integral_divergence_of_hasFDerivAt_off_countable a b hBox
    (densityGradient ρ) (fderiv ℝ (densityGradient ρ)) ∅ Set.countable_empty
    hGradient.continuous.continuousOn
    (fun x _ => (hGradient.differentiable one_ne_zero x).hasFDerivAt) hIntegrable]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [setIntegral_congr_fun measurableSet_Icc (fun y hy => (hZeroFlux i y hy).2),
    setIntegral_congr_fun measurableSet_Icc (fun y hy => (hZeroFlux i y hy).1)]
  simp

/-- **(CB-10.2)** The electron populations of a finite measurable partition sum to the
population of the target region, allowing null overlaps and null discrepancies in coverage. -/
theorem sum_basin_populations {ι : Type*} [Fintype ι]
    (ρ : (Fin 3 → ℝ) → ℝ) (region : Set (Fin 3 → ℝ)) (basin : ι → Set (Fin 3 → ℝ))
    (hMeasurable : ∀ i, MeasurableSet (basin i))
    (hDisjoint : Pairwise (fun i j => AEDisjoint volume (basin i) (basin j)))
    (hCover : (⋃ i, basin i) =ᵐ[volume] region)
    (hIntegrable : IntegrableOn ρ region) :
    (∑ i, ∫ x in basin i, ρ x) = ∫ x in region, ρ x := by
  have hUnion := integral_iUnion_ae (fun i => (hMeasurable i).nullMeasurableSet)
    hDisjoint (hIntegrable.congr_set_ae hCover)
  rw [tsum_fintype, setIntegral_congr_set hCover] at hUnion
  exact hUnion.symm

end Coelestis.Bonding
