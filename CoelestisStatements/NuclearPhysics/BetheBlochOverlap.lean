import CoelestisStatements.NuclearPhysics.BetheBlochHardRecoil
import CoelestisStatements.NuclearPhysics.BetheBlochOrientationAverage

/-!
# NP-20 · Controlled overlap of finite-coordinate soft loss and free recoil

Use the same spatial recoil coordinate `Q = |q|²/(2m)` for both branches.
The hard branch uses the free-electron kinetic transfer
`T = √(m²+2mQ)−m`, its exact Born numerator, and the Jacobian
`dT/dQ`. The entire overlap band lies below the true two-body endpoint.
The longitudinal soft branch is the isotropic average of the exact
finite-coordinate plane-wave response. Every channel is open throughout
the band. Its dipole approximation integrates to the Rutherford
logarithm by the actual normalized Cartesian average and the TRK sums.

The difference between the two band integrals is bounded by the proven
finite-momentum longitudinal error plus the hard Born and change-of-recoil
error integrated over the band. The estimate concerns an explicitly
supplied band and the longitudinal branch. It does not establish a scale
separation for a given absorber, a free impulse limit for bound electrons,
or control spin or continuum corrections outside the model.

Catalogue id: NP-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Matrix MeasureTheory Metric
open scoped BigOperators Interval RealInnerProductSpace

/-- The energy-weighted hard spectrum after transformation from electron
kinetic energy to spatial recoil. The physical two-body endpoint is enforced. -/
noncomputable def betheSpatialHardMomentDensity (prefactor M m E Q : ℝ) : ℝ :=
  let W := betheFreeRecoilMax M m E
  let T := Real.sqrt (m ^ 2 + 2 * m * Q) - m
  if Q ≤ W + W ^ 2 / (2 * m) then
    (T * betheExactHardTransfer prefactor M m E T) / (1 + T / m)
  else 0

/-- On a common recoil band the signed hard deviation from the Rutherford
first moment is nonnegative and has a linear band-width bound. -/
theorem bethe_spatial_hard_integral_rutherford_bound
    (prefactor M m E a b : ℝ)
    (hPrefactor : 0 ≤ prefactor) (hM : 0 < M) (hm : 0 < m) (hEnergy : M < E)
    (ha : 0 < a) (hab : a ≤ b)
    (hUpper : b ≤ betheFreeRecoilMax M m E + betheFreeRecoilMax M m E ^ 2 / (2 * m)) :
    let diff := prefactor / 2 * Real.log (b / a) -
      ∫ Q in a..b, betheSpatialHardMomentDensity prefactor M m E Q
    0 ≤ diff ∧ diff ≤
      prefactor / 2 * (1 / (2 * m) + (M ^ 2 + 2 * m * E) / (2 * m * E ^ 2)) * (b - a) := by
  sorry

/-- Quantitative longitudinal soft–hard comparison in a finite-coordinate target
on the same spatial recoil band, without a hypothesis of matching. -/
theorem bethe_longitudinal_soft_hard_overlap_bound {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [Nonempty κ]
    (basis : σ → ι → ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3)) (e : ι → ℝ) (g : ι)
    (prefactor M m E ħ a b : ℝ)
    (hPrefactor : 0 ≤ prefactor) (hM : 0 < M) (hm : 0 < m) (hEnergy : M < E)
    (hPlanck : 0 < ħ) (ha : 0 < a) (hab : a ≤ b)
    (hUpper : b ≤ betheFreeRecoilMax M m E + betheFreeRecoilMax M m E ^ 2 / (2 * m))
    (hGround : ∀ n, n ≠ g → e g < e n)
    (hOpen : ∀ n, n ≠ g → (e n - e g) ^ 2 / (2 * m * ((E ^ 2 - M ^ 2) / E ^ 2)) ≤ a)
    (hOrth : ∀ n : {n : ι // n ≠ g}, ∑ r, star (basis r n) * basis r g = 0)
    (hCartesian : ∀ j : Fin 3, ∑ n : {n : ι // n ≠ g},
      Coelestis.Spectroscopy.oscillatorStrength m ħ e
        (∑ k, betheCoordinatePosition basis (fun r => x k r j)) g n = (Fintype.card κ : ℝ)) :
    let energy := fun n : {n : ι // n ≠ g} => e n - e g
    let position := fun (u : BetheDirection) k r => betheProjectedPosition u (x k r)
    let exactSoft := betheSphereMean (fun u => betheBornSoftLoss prefactor b energy (fun _ => a)
      (fun n Q => Complex.normSq
        (betheCoordinateDensity basis (position u) n g (Real.sqrt (2 * m * Q) / ħ)) /
          (Fintype.card κ : ℝ)))
    |exactSoft - (∫ Q in a..b, betheSpatialHardMomentDensity prefactor M m E Q)| ≤
      (∑ n, energy n *
        (prefactor * (Real.sqrt (2 * m) / ħ) ^ 3 *
          betheRadialTransitionMoment basis x n g 1 * betheRadialTransitionMoment basis x n g 2 /
          (Fintype.card κ : ℝ) * (2 * (Real.sqrt b - Real.sqrt a)))) +
      prefactor / 2 * (1 / (2 * m) + (M ^ 2 + 2 * m * E) / (2 * m * E ^ 2)) * (b - a) := by
  sorry

end Coelestis.NuclearPhysics
