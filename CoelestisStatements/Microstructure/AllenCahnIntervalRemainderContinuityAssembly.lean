import CoelestisStatements.Microstructure.AllenCahnIntervalFrozenRemainder
import CoelestisStatements.Microstructure.AllenCahnIntervalTrace
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# MK-14 · Joint continuity of the frozen-source remainder

For a force that is three-quarter Hölder in Fourier `L²`, each
Laplacian-applied frozen remainder coefficient is uniformly bounded by
a multiple of `|k|^(-3/2)`. The coefficient is continuous in time and the
summable majorant makes the Fourier reconstruction jointly continuous.
In particular, the reconstruction has value zero at the initial time.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle
open scoped ENNReal NNReal Topology Interval

namespace Coelestis.Microstructure

/-- A three-quarter Hölder force has a jointly continuous Fourier
representative for its Laplacian-applied frozen-source remainder. -/
theorem allenCahn_interval_frozen_remainder_continuous (ell T B : ℝ) (hEll : 0 < ell)
    (hT : 0 ≤ T) (hB : 0 ≤ B) (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g)
    (hHolder : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      ‖g s - g t‖ ≤ B * (t - s) ^ (3 / 4 : ℝ)) :
    ∃ W : C(Icc (0 : ℝ) T × AddCircle (2 : ℝ), ℂ),
      (∀ x, W (⟨0, ⟨le_rfl, hT⟩⟩, x) = 0) ∧
      ∀ (t : Icc (0 : ℝ) T) (k : ℤ),
        AddCircle.fourierCoeff (fun x => W (t, x)) k =
          let decay := ((k : ℝ) * Real.pi / ell) ^ 2
          ∫ s in 0..(t : ℝ), (decay : ℂ) * (Real.exp (-decay * ((t : ℝ) - s)) : ℂ) *
            (allenCahnIntervalFourier (g s) k - allenCahnIntervalFourier (g t) k) := by
  sorry

end Coelestis.Microstructure
