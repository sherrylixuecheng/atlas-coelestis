import CoelestisStatements.Microstructure.AllenCahnIntervalTrace
import CoelestisStatements.Microstructure.AllenCahnIntervalFrozenRemainder
import CoelestisStatements.Microstructure.AllenCahnIntervalDirichletReconstruction
import CoelestisStatements.Microstructure.AllenCahnIntervalAbsoluteSine
import Mathlib.Analysis.PSeries

/-!
# MK-14 · Fixed-time classical spatial regularity of forced heat

At a positive time, freeze the source in the causal heat formula.
The frozen remainder and the heat-evolved frozen force both have
absolutely summable Fourier coordinates. If the source at that time
has a continuous real odd representative, the candidate spatial
second derivative therefore also has a continuous representative.
Its sine coefficients identify the profile with the classical
Dirichlet inverse.

The statement is fixed in time. It needs a half-Hölder forcing history
in Fourier `L²` and a continuous representative of the source at
the selected time. Joint continuity of the second spatial derivative,
the first time derivative, and initial-time compatibility remain
separate regularity arguments.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set AddCircle PDE.Analysis.Fourier.SineSeries
open scoped ENNReal Topology Interval ComplexConjugate

namespace Coelestis.Microstructure

local notation "heatDecay" => fun ell : ℝ => fun k : ℤ => ((k : ℝ) * Real.pi / ell) ^ 2

/-- A continuous real odd source at a positive time gives a classical
second spatial derivative of the forced interval profile at that time. -/
theorem allenCahn_interval_duhamel_spatial_c2 (ell T B t : ℝ) (hEll : 0 < ell)
    (hB : 0 ≤ B) (ht : t ∈ Ioc 0 T)
    (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g)
    (hOdd : ∀ s ∈ Icc 0 T, ∀ k,
      allenCahnIntervalFourier (g s) (-k) = -allenCahnIntervalFourier (g s) k)
    (hReal : ∀ s ∈ Icc 0 T, ∀ k,
      conj (allenCahnIntervalFourier (g s) k) = -allenCahnIntervalFourier (g s) k)
    (hHolder : ∀ s ∈ Icc 0 T, ∀ r ∈ Icc 0 T, s ≤ r → ‖g s - g r‖ ≤ B * Real.sqrt (r - s))
    (G : C(AddCircle (2 : ℝ), ℂ))
    (hG : ContinuousMap.toLp 2 haarAddCircle ℂ G = g t)
    (hGOdd : ∀ x, G (-x) = -G x) (hGReal : ∀ x, (G x).im = 0) :
    ∃ U J : C(AddCircle (2 : ℝ), ℂ),
      ContinuousMap.toLp 2 haarAddCircle ℂ U = allenCahnIntervalDuhamel ell g t ∧
      (∀ k, AddCircle.fourierCoeff J k =
        -(heatDecay ell k : ℂ) * allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g t) k) ∧
      (∀ x, (U x).im = 0 ∧ (J x).im = 0) ∧
      ContDiffOn ℝ 2 (fun x : ℝ => (U (x : AddCircle (2 : ℝ))).re) (Icc 0 1) ∧
      EqOn (deriv (deriv (fun x : ℝ => (U (x : AddCircle (2 : ℝ))).re)))
        (fun x : ℝ => ell ^ 2 * (J (x : AddCircle (2 : ℝ))).re) (Ioo 0 1) := by
  sorry

end Coelestis.Microstructure
