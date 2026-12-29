import CoelestisStatements.CondensedMatter.TKNNKuboChern
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# CD-12 · Single-band TKNN quantization with opposite-edge phases

A normalized C² eigenvector on the Brillouin-zone square has opposite edges
identified by phases exp(i α(y)) and exp(i β(x)). The Berry curvature uses
the orientation (x, y) and convention A = −Im ⟨φ, dφ⟩. The flux is the
endpoint change of β minus that of α. The two paths to the upper-right
corner give the same vector, placing the flux in 2πℤ. For a single isolated
filled band whose pointwise eigenvector derivatives agree with this gauge,
the finite-band interband Kubo formula then gives the Hall conductance in
units of e²/h. The theorem takes the square gauge and real phase lifts as
data. Construction of these data from a gapped projector and derivation of
the interband Kubo formula from time-dependent response remain separate.
-/

set_option autoImplicit false

open MeasureTheory Set BerryGeometry

namespace Coelestis.CondensedMatter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Berry curvature of a normalized eigenvector in the positively oriented momentum axes. -/
noncomputable def tknnFrameCurvature (φ : ℝ × ℝ → H) (k : ℝ × ℝ) : ℝ :=
  -2 * (inner ℂ (fderiv ℝ φ k (1, 0)) (fderiv ℝ φ k (0, 1))).im

/-- Opposite-edge phases determine the Berry flux, which is an integer multiple of 2π. -/
theorem tknn_frame_flux_integer (φ : ℝ × ℝ → H) (α β : ℝ → ℝ)
    (hSmooth : ContDiff ℝ 2 φ) (hNorm : ∀ k, ‖φ k‖ = 1)
    (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    (hRight : ∀ y : ℝ, φ (2 * Real.pi, y) = Complex.exp ((α y : ℂ) * Complex.I) • φ (0, y))
    (hTop : ∀ x : ℝ, φ (x, 2 * Real.pi) = Complex.exp ((β x : ℂ) * Complex.I) • φ (x, 0)) :
    ∃ C : ℤ,
      (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi),
        tknnFrameCurvature φ (x, y)) = 2 * Real.pi * C ∧
      (β (2 * Real.pi) - β 0) - (α (2 * Real.pi) - α 0) = 2 * Real.pi * C := by
  sorry

/-- The interband Kubo formula for a single isolated filled band is quantized
when its eigenbasis data agree with a smooth square gauge with opposite-edge phases. -/
theorem tknn_kuboHallConductance_integer_of_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    [CompleteSpace H] (e hbar : ℝ)
    (data : ℝ × ℝ → PointwiseEigenbasisData (Fin 2) ι H) (n : ι)
    (hSelf : ∀ k ρ, IsSelfAdjoint ((data k).hamiltonianDerivative ρ))
    (hIsolated : ∀ k m, m ≠ n → (data k).energy m ≠ (data k).energy n)
    (φ : ℝ × ℝ → H) (α β : ℝ → ℝ)
    (hSmooth : ContDiff ℝ 2 φ)
    (hFrame : ∀ k, (data k).eigenbasis n = φ k)
    (hDx : ∀ k, (data k).eigenvectorDerivative 0 n = fderiv ℝ φ k (1, 0))
    (hDy : ∀ k, (data k).eigenvectorDerivative 1 n = fderiv ℝ φ k (0, 1))
    (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β)
    (hRight : ∀ y : ℝ, φ (2 * Real.pi, y) = Complex.exp ((α y : ℂ) * Complex.I) • φ (0, y))
    (hTop : ∀ x : ℝ, φ (x, 2 * Real.pi) = Complex.exp ((β x : ℂ) * Complex.I) • φ (x, 0)) :
    ∃ C : ℤ, occupiedChernIntegral data {n} = C ∧
      kuboHallConductance e hbar data {n} = e ^ 2 / (2 * Real.pi * hbar) * C := by
  sorry

end Coelestis.CondensedMatter
