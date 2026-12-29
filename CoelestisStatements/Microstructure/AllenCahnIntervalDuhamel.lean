import PDE.Parabolic.Heat.Spectral.L2Evolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# MK-14 · Forced interval heat evolution in Fourier `L²`

Use the verified PDEAtlas Hilbert spectral heat construction on the
period-two Fourier circle. The odd real sector represents Dirichlet
interval data. For physical interval length `ell`, the heat
eigenvalues are `(k π / ell)^2` in the normalized interval
coordinate. The causal Bochner integral gives the zero-initial-data
response to a continuous force. Its mode formula, norm estimate,
continuity, and preservation of the odd real sector give the
linear input for a mild contraction.

The construction concerns the linear forced equation in `L²`.
Classical traces of the forced solution and a nonlinear fixed point
require further arguments.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal NNReal Topology Interval ComplexConjugate

namespace Coelestis.Microstructure

/-- Fourier `L²` space containing the odd extensions of interval data. -/
noncomputable abbrev AllenCahnIntervalL2 := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))

/-- Time advance of the interval heat equation, represented in the Fourier circle. -/
noncomputable def allenCahnIntervalHeat (ell t : ℝ) (f : AllenCahnIntervalL2) : AllenCahnIntervalL2 :=
  HeatEquation.spectralHeatEvolution AddCircle.fourierBasis
    (fun k : ℤ => ((k : ℝ) * Real.pi / ell) ^ 2) (fun _ => sq_nonneg _) f t.toNNReal

/-- Causal heat response to a continuous force with zero initial condition. -/
noncomputable def allenCahnIntervalDuhamel (ell : ℝ) (g : ℝ → AllenCahnIntervalL2)
    (t : ℝ) : AllenCahnIntervalL2 :=
  ∫ s in 0..t, allenCahnIntervalHeat ell (t - s) (g s)

/-- Fourier coordinates of an interval state in its period-two representation. -/
noncomputable def allenCahnIntervalFourier (v : AllenCahnIntervalL2) (k : ℤ) : ℂ :=
  AddCircle.fourierBasis.repr v k

/-- The forced heat trajectory is continuous on each nonnegative closed
time interval and has zero initial value. -/
theorem allenCahn_interval_duhamel_continuous (ell T : ℝ) (g : ℝ → AllenCahnIntervalL2)
    (hg : Continuous g) :
    ContinuousOn (allenCahnIntervalDuhamel ell g) (Icc 0 T) ∧
      allenCahnIntervalDuhamel ell g 0 = 0 := by
  sorry

/-- At time `t` the force-to-state map has norm at most `t` for the
supremum norm of the forcing history. -/
theorem allenCahn_interval_duhamel_sub_le (ell t C : ℝ) (ht : 0 ≤ t)
    (g h : ℝ → AllenCahnIntervalL2) (hg : Continuous g) (hh : Continuous h)
    (hBound : ∀ s ∈ Icc 0 t, ‖g s - h s‖ ≤ C) :
    ‖allenCahnIntervalDuhamel ell g t - allenCahnIntervalDuhamel ell h t‖ ≤ C * t := by
  sorry

/-- Each Fourier coordinate of the response is the scalar causal
integral with its own heat damping factor. -/
theorem allenCahn_interval_duhamel_mode (ell t : ℝ) (ht : 0 ≤ t)
    (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g) (k : ℤ) :
    allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k =
      ∫ s in 0..t, (Real.exp (-((k : ℝ) * Real.pi / ell) ^ 2 * (t - s)) : ℂ) *
        allenCahnIntervalFourier (g s) k := by
  sorry

/-- The forced response preserves the antisymmetric imaginary Fourier
coordinates of real sine data. -/
theorem allenCahn_interval_duhamel_odd_real (ell t : ℝ) (ht : 0 ≤ t)
    (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g)
    (hOdd : ∀ s ∈ Icc 0 t, ∀ k,
      allenCahnIntervalFourier (g s) (-k) = -allenCahnIntervalFourier (g s) k)
    (hReal : ∀ s ∈ Icc 0 t, ∀ k,
      conj (allenCahnIntervalFourier (g s) k) = -allenCahnIntervalFourier (g s) k) :
    ∀ k, allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) (-k) =
        -allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k ∧
      conj (allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k) =
        -allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k := by
  sorry

end Coelestis.Microstructure
