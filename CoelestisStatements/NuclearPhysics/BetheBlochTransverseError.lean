import CoelestisStatements.NuclearPhysics.BetheBlochBondCurrent

/-!
# NP-20 · Finite-wave-number error in the transverse Born interval

The momentum direction and the one polarization selected by the transverse projectile
velocity are paired. The estimate is uniform over pairs of unit directions, so it
also applies to a joint orientation law supported on perpendicular pairs. The
polarization marginal for isotropic targets is normalized Euclidean surface measure.
No independence of the paired directions is used.

A radius bound `R` controls the phase at every point of each straight bond. The
transition size `W` is the sum of absolute hopping matrix coefficients times the bond
lengths. The unit-circle chord bound gives a current difference at most `R W |s|`
and a square difference at most `2 R W² |s|`. In the small-recoil Coulomb-gauge Born
weight, `Q - E²/(2mc²) ≥ (1-β²) Q` on the transverse interval. The resulting majorant
is proportional to `E Q^(-3/2)` and integrates from positive `Qmin` to the finite cutoff.
The potentially large factor `E / √Qmin` equals `√(2m) speed` for positive gaps.
The reference loss uses the actual isotropic Cartesian oscillator-strength average
and the existing finite transverse kernel.

The same small-recoil coupling as in `BetheBlochBondCurrent` is used. Hard-transfer
matching, accuracy of that coupling beyond leading recoil order, magnetic spin
currents, and continuum channels remain outside this finite-coordinate model.

Catalogue id: NP-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Matrix MeasureTheory Filter Metric
open scoped BigOperators Interval Topology RealInnerProductSpace

/-- Sum of absolute energy-transition hopping coefficients weighted by bond lengths. -/
noncomputable def betheBondTransitionSize {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3))
    (n g : ι) (ħ : ℝ) : ℝ :=
  ∑ b, ∑ a, ‖star (basis a n) * (Complex.I / (ħ : ℂ) * H a b) * basis b g‖ *
    ∑ k, ‖x k b - x k a‖

/-- Current projected onto the second direction, per target electron after squaring.
The first direction determines the Fourier phase. -/
noncomputable def betheFrameCurrentSq {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3))
    (n g : ι) (ħ : ℝ) (p : BetheDirection × BetheDirection) (s : ℝ) : ℝ :=
  Complex.normSq (betheCoordinateTransition basis
    (betheBondCurrent H (fun k a => betheProjectedPosition p.1 (x k a))
      (fun k a => betheProjectedPosition p.2 (x k a)) ħ s) n g) / (Fintype.card κ : ℝ)

/-- Energy-weighted small-recoil transverse Born factor multiplying the current square. -/
noncomputable def betheTransverseBornFactor (prefactor mass speed c E Q : ℝ) : ℝ :=
  prefactor / 2 * E * ((speed ^ 2 - E ^ 2 / (2 * mass * Q)) / c ^ 4) /
    (Q - E ^ 2 / (2 * mass * c ^ 2)) ^ 2

/-- Every directional current square has a linear finite-wave-number error bound. -/
theorem bethe_frame_current_sq_sub_dipole_bound {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3))
    (n g : ι) (ħ R s : ℝ) (p : BetheDirection × BetheDirection)
    (hR : 0 ≤ R) (hRadius : ∀ k a, ‖x k a‖ ≤ R) :
    |betheFrameCurrentSq basis H x n g ħ p s - betheFrameCurrentSq basis H x n g ħ p 0| ≤
      2 * R * betheBondTransitionSize basis H x n g ħ ^ 2 * |s| / (Fintype.card κ : ℝ) := by
  sorry

/-- Averaging over paired directions preserves the uniform error and identifies the exact
dipole reference using the isotropic polarization marginal. -/
theorem bethe_frame_mean_current_sq_sub_dipole_bound {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3))
    (e : ι → ℝ) (n g : ι) (mass ħ R s : ℝ) (μ : Measure (BetheDirection × BetheDirection))
    [IsProbabilityMeasure μ]
    (hPolarization : μ.map Prod.snd =
      ENNReal.ofReal ((4 * Real.pi)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    (hMass : mass ≠ 0) (hH : H.IsHermitian)
    (hEigen : H * basis = basis * diagonal (fun j => (e j : ℂ)))
    (hR : 0 ≤ R) (hRadius : ∀ k a, ‖x k a‖ ≤ R) :
    let weight := (∑ j : Fin 3, Coelestis.Spectroscopy.oscillatorStrength mass ħ e
      (∑ k, betheCoordinatePosition basis (fun a => x k a j)) g n) / 3 / (Fintype.card κ : ℝ)
    |(∫ p, betheFrameCurrentSq basis H x n g ħ p s ∂μ) -
        (e n - e g) / (2 * mass) * weight| ≤
      2 * R * betheBondTransitionSize basis H x n g ħ ^ 2 * |s| / (Fintype.card κ : ℝ) := by
  sorry

/-- The finite transverse recoil integral of the exact bond current differs from the
dipole transverse kernel by an explicit integrable error on the positive recoil band. -/
theorem bethe_frame_transverse_loss_sub_dipole_bound {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq σ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3))
    (e : ι → ℝ) (n g : ι) (prefactor mass speed c ħ R cutoff : ℝ)
    (μ : Measure (BetheDirection × BetheDirection)) [IsProbabilityMeasure μ]
    (hPolarization : μ.map Prod.snd =
      ENNReal.ofReal ((4 * Real.pi)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    (hMass : 0 < mass) (hSpeed : 0 < speed) (hLight : speed < c) (hPlanck : 0 < ħ)
    (hGap : e g < e n) (hRange : (e n - e g) ^ 2 / (2 * mass * speed ^ 2) ≤ cutoff)
    (hH : H.IsHermitian) (hEigen : H * basis = basis * diagonal (fun j => (e j : ℂ)))
    (hPrefactor : 0 ≤ prefactor) (hR : 0 ≤ R) (hRadius : ∀ k a, ‖x k a‖ ≤ R) :
    let E := e n - e g
    let qMin := E ^ 2 / (2 * mass * speed ^ 2)
    let b := (speed / c) ^ 2
    let weight := (∑ j : Fin 3, Coelestis.Spectroscopy.oscillatorStrength mass ħ e
      (∑ k, betheCoordinatePosition basis (fun a => x k a j)) g n) / 3 / (Fintype.card κ : ℝ)
    let W := betheBondTransitionSize basis H x n g ħ
    |(∫ Q in qMin..cutoff, betheTransverseBornFactor prefactor mass speed c E Q *
        ∫ p, betheFrameCurrentSq basis H x n g ħ p (Real.sqrt (2 * mass * Q) / ħ) ∂μ) -
      prefactor / 2 * weight * (∫ t in qMin / cutoff..1, betheTransverseDipoleKernel b t)| ≤
      (prefactor / 2 * E * (speed ^ 2 / c ^ 4) *
        (2 * R * W ^ 2 * (Real.sqrt (2 * mass) / ħ) / (Fintype.card κ : ℝ)) /
        (1 - b) ^ 2) * (2 * ((Real.sqrt qMin)⁻¹ - (Real.sqrt cutoff)⁻¹)) := by
  sorry

end Coelestis.NuclearPhysics
