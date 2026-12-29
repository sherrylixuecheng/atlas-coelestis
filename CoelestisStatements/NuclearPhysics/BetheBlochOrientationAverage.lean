import CoelestisStatements.NuclearPhysics.BetheBlochFiniteMomentum
import CoelestisStatements.Elasticity.KelvinSurfaceMoment
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# NP-20 · Isotropic target orientations in the finite-momentum Born model

At a fixed recoil magnitude the transfer direction in the target frame is averaged over
the Euclidean unit sphere with probability element `dΩ/(4π)`. This models isotropically
oriented targets with orientation-independent excitation energies and recoil endpoints.
For a fixed target the kinematically accessible directions at a given energy and recoil
are constrained by the projectile velocity. The sphere here averages target orientations.

Project each Cartesian electron position on the direction, apply the finite-momentum
estimate, and bound the projected moments by the absolute radial moments. The same bound
survives orientation averaging. The actual surface second moments give the arithmetic mean
of the three Cartesian oscillator strengths, including complex transition amplitudes. If
each Cartesian sum has its TRK value, the isotropic per-electron sum is one. The microscopic
transverse current, hard-kernel accuracy and continuum response remain outside this model.

Catalogue id: NP-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open MeasureTheory Metric
open scoped BigOperators Interval RealInnerProductSpace

noncomputable abbrev BetheDirection := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The normalized Euclidean surface average over target-frame directions. -/
noncomputable def betheSphereMean (f : BetheDirection → ℝ) : ℝ :=
  (∫ u, f u ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) / (4 * Real.pi)

/-- Projection of an electron coordinate onto a target-frame direction. -/
noncomputable def betheProjectedPosition (u : BetheDirection) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ⟪u.val, x⟫

/-- Orientation-independent absolute moments of the coordinate-basis transition. -/
noncomputable def betheRadialTransitionMoment {ι κ σ : Type*} [Fintype κ] [Fintype σ]
    (basis : σ → ι → ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3)) (n g : ι) (p : ℕ) : ℝ :=
  ∑ k, ∑ a, ‖star (basis a n) * basis a g‖ * ‖x k a‖ ^ p

/-- The longitudinal loss estimate survives normalized orientation averaging with the same
recoil endpoints and with radial moments in place of their directional counterparts. -/
theorem bethe_orientation_averaged_soft_loss_bound {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [Nonempty κ]
    (basis : σ → ι → ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3)) (g : ι)
    (energy qMin : {n : ι // n ≠ g} → ℝ) (prefactor mass ħ cutoff : ℝ)
    (hOrth : ∀ n : {n : ι // n ≠ g}, ∑ a, star (basis a n) * basis a g = 0)
    (hEnergy : ∀ n, 0 ≤ energy n) (hMin : ∀ n, 0 < qMin n) (hRange : ∀ n, qMin n ≤ cutoff)
    (hMass : 0 < mass) (hPlanck : 0 < ħ) (hPrefactor : 0 ≤ prefactor) :
    let position := fun (u : BetheDirection) k a => betheProjectedPosition u (x k a)
    let exactLoss := fun u => betheBornSoftLoss prefactor cutoff energy qMin
      (fun n Q => Complex.normSq
        (betheCoordinateDensity basis (position u) n g (Real.sqrt (2 * mass * Q) / ħ)) /
        (Fintype.card κ : ℝ))
    let dipoleLoss := fun u => betheBornSoftLoss prefactor cutoff energy qMin
      (fun n Q => betheDipoleFormSq mass ħ (Fintype.card κ)
        ((∑ k, betheCoordinatePosition basis (position u k)) n g) Q)
    |betheSphereMean exactLoss - betheSphereMean dipoleLoss| ≤
      ∑ n, energy n *
        (prefactor * (Real.sqrt (2 * mass) / ħ) ^ 3 *
          betheRadialTransitionMoment basis x n g 1 * betheRadialTransitionMoment basis x n g 2 /
          (Fintype.card κ : ℝ) * (2 * (Real.sqrt cutoff - Real.sqrt (qMin n)))) := by
  sorry

/-- For the actual Euclidean surface measure, the directional oscillator strength is
averaged by taking one third of the sum of the three Cartesian strengths. -/
theorem bethe_orientation_averaged_oscillator_strength {ι κ σ : Type*}
    [Fintype κ] [Fintype σ]
    (basis : σ → ι → ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3)) (e : ι → ℝ)
    (g n : ι) (mass ħ : ℝ) :
    betheSphereMean (fun u =>
      Coelestis.Spectroscopy.oscillatorStrength mass ħ e
        (∑ k, betheCoordinatePosition basis (fun a => betheProjectedPosition u (x k a))) g n) =
      (∑ j : Fin 3, Coelestis.Spectroscopy.oscillatorStrength mass ħ e
        (∑ k, betheCoordinatePosition basis (fun a => x k a j)) g n) / 3 := by
  sorry

/-- The isotropic normalized strengths sum to one when the three Cartesian strengths
each satisfy the TRK electron-count sum rule. -/
theorem bethe_orientation_averaged_weights_sum {ι κ σ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [Nonempty κ] [Fintype σ]
    (basis : σ → ι → ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3)) (e : ι → ℝ)
    (g : ι) (mass ħ : ℝ)
    (hCartesian : ∀ j : Fin 3, ∑ n : {n : ι // n ≠ g},
      Coelestis.Spectroscopy.oscillatorStrength mass ħ e
        (∑ k, betheCoordinatePosition basis (fun a => x k a j)) g n = (Fintype.card κ : ℝ)) :
    ∑ n : {n : ι // n ≠ g}, betheSphereMean (fun u =>
      Coelestis.Spectroscopy.oscillatorStrength mass ħ e
        (∑ k, betheCoordinatePosition basis (fun a => betheProjectedPosition u (x k a))) g n) /
      (Fintype.card κ : ℝ) = 1 := by
  sorry

end Coelestis.NuclearPhysics
