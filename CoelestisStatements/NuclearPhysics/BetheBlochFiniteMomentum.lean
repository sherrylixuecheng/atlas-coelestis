import CoelestisStatements.NuclearPhysics.BetheBlochSpectralDipole
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# NP-20 · Finite-momentum longitudinal Born response in a coordinate model

Each electron has a real position projected along a fixed direction on a finite configuration
space. The supplied vectors describe ground and excited channels in that coordinate basis.
Their off-diagonal overlaps vanish. The transition density is the actual matrix element of
the sum of the diagonal plane waves, with real wave number `s = |q|/ħ`. Expanding their phases
gives the same total Cartesian dipole used by the oscillator model.

The scalar unit-circle chord estimate bounds the amplitude remainder by the second absolute
transition moment times `|s|²`. A first-moment bound for both amplitudes gives a cubic error
for their squared form factors. With `Q = |q|²/(2m)`, this yields an integrable `1/√Q` majorant
for the longitudinal Rutherford-weighted difference. The stated bound retains each lower
recoil endpoint. These estimates apply to a fixed projected direction. Using this scalar model
for a full angular stopping integral requires a separate direction-independence or angular
reduction argument. The transverse current, hard-kernel accuracy and continuum channels are
outside this result. The plane-wave response and its dipole limit use the conventions in
<https://jila.colorado.edu/~ajsh/courses/astr5110_22/notes/collide.pdf>, §5.

Catalogue id: NP-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open scoped BigOperators Interval

/-- A projected real coordinate observable in the supplied energy-state basis. -/
noncomputable def betheCoordinatePosition {ι σ : Type*} [Fintype σ]
    (basis : σ → ι → ℂ) (x : σ → ℝ) : Matrix ι ι ℂ :=
  fun n g => ∑ a, (star (basis a n) * basis a g) * (x a : ℂ)

/-- Matrix element of the sum of the exact plane-wave density operators. -/
noncomputable def betheCoordinateDensity {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : σ → ι → ℂ) (x : κ → σ → ℝ) (n g : ι) (s : ℝ) : ℂ :=
  ∑ k, ∑ a, (star (basis a n) * basis a g) * Complex.exp (Complex.I * ((s * x k a : ℝ) : ℂ))

/-- Absolute transition moment from electron positions and the channel overlap coefficients. -/
noncomputable def betheCoordinateMoment {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : σ → ι → ℂ) (x : κ → σ → ℝ) (n g : ι) (p : ℕ) : ℝ :=
  ∑ k, ∑ a, ‖star (basis a n) * basis a g‖ * |x k a| ^ p

/-- Off-diagonal plane-wave amplitude has the total position matrix element as its linear term. -/
theorem bethe_coordinate_density_sub_dipole_bound {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : σ → ι → ℂ) (x : κ → σ → ℝ) (n g : ι) (s : ℝ)
    (hOrth : ∑ a, star (basis a n) * basis a g = 0) :
    let D : Matrix ι ι ℂ := ∑ k, betheCoordinatePosition basis (x k)
    ‖betheCoordinateDensity basis x n g s - (s : ℂ) * Complex.I * D n g‖ ≤
      |s| ^ 2 * betheCoordinateMoment basis x n g 2 := by
  sorry

/-- The per-electron squared form factor differs from its dipole value by a cubic error. -/
theorem bethe_coordinate_form_sq_sub_dipole_bound {ι κ σ : Type*}
    [Fintype κ] [Fintype σ]
    (basis : σ → ι → ℂ) (x : κ → σ → ℝ) (n g : ι) (mass ħ Q : ℝ)
    (hOrth : ∑ a, star (basis a n) * basis a g = 0) :
    let s := Real.sqrt (2 * mass * Q) / ħ
    let D : Matrix ι ι ℂ := ∑ k, betheCoordinatePosition basis (x k)
    |Complex.normSq (betheCoordinateDensity basis x n g s) / (Fintype.card κ : ℝ) -
        betheDipoleFormSq mass ħ (Fintype.card κ) (D n g) Q| ≤
      2 * |s| ^ 3 * betheCoordinateMoment basis x n g 1 *
        betheCoordinateMoment basis x n g 2 / (Fintype.card κ : ℝ) := by
  sorry

/-- In the existing longitudinal Born integral the exact density differs from its dipole
approximation by at most the integrated first- and second-moment estimate. -/
theorem bethe_coordinate_soft_loss_sub_dipole_bound {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [Nonempty κ]
    (basis : σ → ι → ℂ) (x : κ → σ → ℝ) (g : ι)
    (energy qMin : {n : ι // n ≠ g} → ℝ) (prefactor mass ħ cutoff : ℝ)
    (hOrth : ∀ n : {n : ι // n ≠ g}, ∑ a, star (basis a n) * basis a g = 0)
    (hEnergy : ∀ n, 0 ≤ energy n) (hMin : ∀ n, 0 < qMin n)
    (hRange : ∀ n, qMin n ≤ cutoff) (hMass : 0 < mass) (hPlanck : 0 < ħ)
    (hPrefactor : 0 ≤ prefactor) :
    let D : Matrix ι ι ℂ := ∑ k, betheCoordinatePosition basis (x k)
    let exactForm := fun (n : {n : ι // n ≠ g}) Q =>
      Complex.normSq (betheCoordinateDensity basis x n g (Real.sqrt (2 * mass * Q) / ħ)) /
        (Fintype.card κ : ℝ)
    let dipoleForm := fun (n : {n : ι // n ≠ g}) Q =>
      betheDipoleFormSq mass ħ (Fintype.card κ) (D n g) Q
    |betheBornSoftLoss prefactor cutoff energy qMin exactForm -
        betheBornSoftLoss prefactor cutoff energy qMin dipoleForm| ≤
      ∑ n, energy n *
        (prefactor * (Real.sqrt (2 * mass) / ħ) ^ 3 *
          betheCoordinateMoment basis x n g 1 * betheCoordinateMoment basis x n g 2 /
          (Fintype.card κ : ℝ) * (2 * (Real.sqrt cutoff - Real.sqrt (qMin n)))) := by
  sorry

end Coelestis.NuclearPhysics
