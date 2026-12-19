import CoelestisStatements.SolidElectronic.WannierStripDecay
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# BS-10 · A periodic holomorphic gauge from a fixed projector column

For a finite number of orbitals, consider a periodic holomorphic matrix P on a
closed complex strip, idempotent there and Hermitian on the real axis. A fixed
diagonal entry has real part at least δ > 0 on the strip. Dividing that column
by the principal square root of its diagonal entry constructs a holomorphic
periodic vector in the range, normalized on the real axis. In rank one, the
vector spans the band there. A boundary bound on the raw column gives an
explicit exponential bound for its Wannier coefficients. Constructing P from
a gapped Hamiltonian and handling bands with no single globally overlapping
orbital are separate problems.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Complex
open scoped BigOperators ComplexConjugate Matrix

variable {m : Type*} [Fintype m]

/-- Gauge obtained by projecting a fixed orbital and using the principal square root to normalize. -/
noncomputable def wannierProjectorGauge (P : ℂ → Matrix m m ℂ) (j : m)
    (z : ℂ) (i : m) : ℂ :=
  P z i j / Complex.sqrt (P z j j)

/-- The gauge lies in the range of an idempotent projector. -/
theorem wannierProjectorGauge_mulVec (P : ℂ → Matrix m m ℂ) (j : m) (z : ℂ)
    (hIdem : P z * P z = P z) :
    (P z).mulVec (wannierProjectorGauge P j z) = wannierProjectorGauge P j z := by
  sorry

/-- For a Hermitian projector the real-axis gauge has squared norm one. -/
theorem wannierProjectorGauge_norm_sq (P : ℂ → Matrix m m ℂ) (j : m) (x : ℝ)
    (hIdem : P x * P x = P x)
    (hHerm : ∀ i k, conj (P x i k) = P x k i) (hPos : 0 < (P x j j).re) :
    ∑ i, ‖wannierProjectorGauge P j x i‖ ^ 2 = 1 := by
  sorry

/-- The fixed-column gauge is periodic and holomorphic when the diagonal stays
in the right half-plane of the strip, and its Fourier coefficients decay. -/
theorem wannierProjectorGauge_exponential (P : ℂ → Matrix m m ℂ) (j : m)
    {a δ M : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hPer : Function.Periodic P (2 * Real.pi : ℂ))
    (hHol : ∀ i k, DifferentiableOn ℂ (fun z => P z i k) {z | |z.im| ≤ a})
    (hRe : ∀ z : ℂ, |z.im| ≤ a → δ ≤ (P z j j).re)
    (hBound : ∀ (x y : ℝ) (i : m), |y| = a → ‖P (x + y * I) i j‖ ≤ M)
    (i : m) (n : ℤ) :
    ‖wannierStripCoeff (fun z => wannierProjectorGauge P j z i) n‖ ≤
      (M / Real.sqrt δ) * Real.exp (-a * |(n : ℝ)|) := by
  sorry

end Coelestis.SolidElectronic
