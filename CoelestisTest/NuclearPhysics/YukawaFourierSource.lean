import Coelestis.NuclearPhysics.YukawaFourierSource
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! NP-05 · Point-source and massive-propagator checks. -/

set_option autoImplicit false

namespace CoelestisTest.NuclearPhysics

open Coelestis.NuclearPhysics MeasureTheory
open scoped FourierTransform Laplacian SchwartzMap ContDiff

/-- The Fourier value at zero is the full spatial integral, `g/m²`. -/
example : 𝓕 (yukawaKernelThree 2 2) 0 = (1 / 2 : ℂ) := by
  rw [yukawa_kernel_three_fourier 2 (by norm_num : (0 : ℝ) < 2)]
  norm_num

/-- A compactly supported smooth bump with value one detects the nonzero source of strength two. -/
example : ∃ φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ), φ 0 = 1 ∧
    (∫ x, yukawaKernelThree 2 1 x * (-(Δ φ) x + (1 : ℝ) • φ x)) = 2 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 2, by norm_num, by norm_num⟩
  let B : EuclideanSpace ℝ (Fin 3) → ℂ := fun x => ((b x : ℝ) : ℂ)
  have hc : HasCompactSupport B := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hd : ContDiff ℝ ∞ B := Complex.ofRealCLM.contDiff.comp (b.contDiff (n := ⊤))
  let φ := hc.toSchwartzMap hd
  have hφ : φ 0 = 1 := by
    change (b 0 : ℂ) = 1
    simp [b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]
  refine ⟨φ, hφ, ?_⟩
  simpa [hφ] using yukawa_kernel_three_weak_source 2 (by norm_num : (0 : ℝ) < 1) φ

end CoelestisTest.NuclearPhysics
