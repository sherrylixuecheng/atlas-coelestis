import CoelestisStatements.Thermodynamics.CoolingJointResources
import Mathlib

/-!
# TH-40 · An explicit integer work ladder

Lift a finite unitary to the two-sided integer work ladder. The energy
sector label is conserved and every sector carries the same unitary.
Both row and column orthogonality are checked on the product basis.
For a sharp work input, summing out the ladder gives the original
unistochastic transition. A bound on the absolute displacement for
nonzero amplitudes therefore implies the work and volume constraints.
This is an ideal translation-invariant ladder, not a general battery.
-/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

variable {X : Type*}

noncomputable def coolingLadder (e : X → ℤ) (U : Matrix X X ℂ)
    (y : X) (m : ℤ) (x : X) (n : ℤ) : ℂ :=
  if e y + m = e x + n then U y x else 0

theorem cooling_ladder_translation (e : X → ℤ) (U : Matrix X X ℂ)
    (y : X) (m : ℤ) (x : X) (n r : ℤ) :
    coolingLadder e U y (m+r) x (n+r) = coolingLadder e U y m x n := by
  sorry

theorem cooling_ladder_marginal (e : X → ℤ) (U : Matrix X X ℂ)
    (y x : X) (n : ℤ) :
    (∑' m : ℤ, Complex.normSq (coolingLadder e U y m x n)) = Complex.normSq (U y x) := by
  sorry

variable [Fintype X] [DecidableEq X]

theorem cooling_ladder_columns (e : X → ℤ) (U : Matrix X X ℂ)
    (hu : U ∈ Matrix.unitaryGroup X ℂ) (x z : X) (n l : ℤ) :
    (∑ y, ∑' m : ℤ, star (coolingLadder e U y m x n) * coolingLadder e U y m z l) =
      if (x,n) = (z,l) then 1 else 0 := by
  sorry

theorem cooling_ladder_rows (e : X → ℤ) (U : Matrix X X ℂ)
    (hu : U ∈ Matrix.unitaryGroup X ℂ) (y z : X) (m l : ℤ) :
    (∑ x, ∑' n : ℤ, coolingLadder e U y m x n * star (coolingLadder e U z l x n)) =
      if (y,m) = (z,l) then 1 else 0 := by
  sorry

variable {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]

theorem cooling_ladder_temperature {N : ℕ} (β Δ W J T : ℝ)
    (ε : Fin N → ι → ℝ) (lo : Fin N → ℝ) (e : Bool × ι → ℤ)
    (U : Matrix (Bool × ι) (Bool × ι) ℂ) (n : ℤ)
    (hu : U ∈ Matrix.unitaryGroup (Bool × ι) ℂ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT : 0 < T)
    (he : ∀ j i, lo j ≤ ε j i ∧ ε j i ≤ lo j + J)
    (hgrid : ∀ x, (e x : ℝ) = coolingJointEnergy Δ (fun i => ∑ j, ε j i) x)
    (hw : ∀ y m x, coolingLadder e U y m x n ≠ 0 → |(m : ℝ) - n| ≤ W)
    (hg : coolingExcitedPopulation β Δ (fun i => ∑ j, ε j i)
      (Matrix.of fun y x => ∑' m : ℤ, Complex.normSq (coolingLadder e U y m x n)) =
      Real.exp (-Δ/T) / (1 + Real.exp (-Δ/T))) :
    Δ / T ≤ min (β * (Δ + N*J)) (β*W + Real.log (1 + Real.exp (β*Δ))) := by
  sorry

/-! Finite-model assembly of the explicit integer work ladder. -/
theorem cooling_ladder_finite_resource_bound
    {N : ℕ} (β Δ W J T : ℝ)
    (ε : Fin N → ι → ℝ) (lo : Fin N → ℝ) (e : Bool × ι → ℤ)
    (U : Matrix (Bool × ι) (Bool × ι) ℂ) (n : ℤ)
    (hu : U ∈ Matrix.unitaryGroup (Bool × ι) ℂ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT : 0 < T)
    (he : ∀ j i, lo j ≤ ε j i ∧ ε j i ≤ lo j + J)
    (hgrid : ∀ x, (e x : ℝ) = coolingJointEnergy Δ (fun i => ∑ j, ε j i) x)
    (hw : ∀ y m x, coolingLadder e U y m x n ≠ 0 → |(m : ℝ) - n| ≤ W)
    (hg : coolingExcitedPopulation β Δ (fun i => ∑ j, ε j i)
      (Matrix.of fun y x => ∑' m : ℤ, Complex.normSq (coolingLadder e U y m x n)) =
      Real.exp (-Δ/T) / (1 + Real.exp (-Δ/T))) :
    Δ / T ≤ min (β * (Δ + N*J)) (β*W + Real.log (1 + Real.exp (β*Δ))) := by
  sorry

theorem cooling_ladder_finite_gibbs_resource_bound
    {N : ℕ} (β Δ W J T : ℝ)
    (ε : Fin N → ι → ℝ) (lo : Fin N → ℝ) (e : Bool × ι → ℤ)
    (U : Matrix (Bool × ι) (Bool × ι) ℂ) (n : ℤ)
    (hu : U ∈ Matrix.unitaryGroup (Bool × ι) ℂ)
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT : 0 < T)
    (he : ∀ j i, lo j ≤ ε j i ∧ ε j i ≤ lo j + J)
    (hgrid : ∀ x, (e x : ℝ) = coolingJointEnergy Δ (fun i => ∑ j, ε j i) x)
    (hw : ∀ y m x, coolingLadder e U y m x n ≠ 0 → |(m : ℝ) - n| ≤ W)
    (hg : coolingExcitedPopulation β Δ (fun i => ∑ j, ε j i)
      (Matrix.of fun y x => ∑' m : ℤ, Complex.normSq (coolingLadder e U y m x n)) =
      Real.exp (-Δ/T) / (1 + Real.exp (-Δ/T))) :
    Δ / T ≤ min (β * (Δ + N*J)) (β*W + Real.log (1 + Real.exp (β*Δ))) := by
  sorry

end Coelestis.Thermodynamics
