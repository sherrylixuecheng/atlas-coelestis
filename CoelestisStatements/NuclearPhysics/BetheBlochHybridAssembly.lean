import CoelestisStatements.NuclearPhysics.BetheBlochOverlap
import CoelestisStatements.NuclearPhysics.BetheBlochTransverseCutoff
import CoelestisStatements.NuclearPhysics.BetheBlochTransverseError

/-!
# NP-20 · Bethe–Bloch estimate for the finite-coordinate/free-electron hybrid

Use units with `c = 1`. Split the loss at a common spatial recoil `Q_c`. The exact
finite-coordinate longitudinal density and the exact straight-bond transverse current
are integrated up to `Q_c`, using the leading Born couplings. The hard integral is in
the same spatial recoil variable, with the exact free-electron kinetic energy and
Jacobian. Its equivalent lower kinetic threshold is
`τ = √(m²+2mQ_c)−m`. The reciprocal endpoint in the transverse integral is
`Qmin/Q_c`. The conventional soft suppression is included as the below-threshold
continuation of the free-electron spin-zero-projectile kernel after subtracting its
Rutherford part.

The error budget includes the finite-momentum longitudinal and transverse estimates,
the omitted tail of the extended transverse integral, the finite-mass hard numerator
correction, and a recoil-coordinate correction. The statewise canonical conditions
for the same Hamiltonian and coordinate matrices derive the Cartesian TRK sums,
so the isotropic strengths are normalized by the electron count. Momentum and polarization axes are paired in the transverse law; both
marginals are normalized Euclidean surface measure.

This is a quantitative estimate for the specified hybrid. Use of the stationary free
electron above the cutoff and of the leading Born couplings is a model input. A
microscopic bound-to-free impulse limit, material-dependent applicability of the
cutoff, spin terms beyond the chosen kernel, and continuum oscillator channels are
outside the result.

Catalogue id: NP-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Matrix MeasureTheory Metric
open scoped BigOperators Interval RealInnerProductSpace

/-- Statewise canonical data for the actual coordinate Hamiltonian in its energy basis.
For each Cartesian direction, the remaining Hamiltonian terms commute with that
direction's electron positions. The commutators are imposed only on the ground
state and its position images. -/
def BetheCartesianCanonicalData {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq κ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3))
    (g : ι) (m ħ : ℝ) : Prop :=
  ∀ d : Fin 3,
    let X := fun k => betheCoordinatePosition basis (fun a => x k a d)
    ∃ (mom : κ → Matrix ι ι ℂ) (U : Matrix ι ι ℂ),
      (∀ k, (mom k).IsHermitian) ∧
      (∀ k, U * X k = X k * U) ∧
      (betheCoordinateTransition basis H =
        ∑ k, ((1 / (2 * m) : ℝ) : ℂ) • (mom k * mom k) + U) ∧
      (∀ k j i, ⁅X k, mom j⁆ i g =
        (if k = j then Complex.I * ħ else 0) * (1 : Matrix ι ι ℂ) i g) ∧
      (∀ k j l i, (⁅X k, mom j⁆ * X l) i g =
        (if k = j then Complex.I * ħ else 0) * X l i g)

/-- In the supplied orthonormal energy basis, the same coordinate Hamiltonian
gives the Cartesian oscillator sums by the statewise TRK theorem. -/
theorem bethe_hybrid_cartesian_strength_sum {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq κ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3))
    (e : ι → ℝ) (g : ι) (m ħ : ℝ) (d : Fin 3)
    (hm : m ≠ 0) (hPlanck : ħ ≠ 0) (hBasis : basisᴴ * basis = 1)
    (hEigen : H * basis = basis * diagonal (fun j => (e j : ℂ)))
    (hCanonical : BetheCartesianCanonicalData basis H x g m ħ) :
    (∑ n : {n : ι // n ≠ g}, Coelestis.Spectroscopy.oscillatorStrength m ħ e
      (∑ k, betheCoordinatePosition basis (fun a => x k a d)) g n) = (Fintype.card κ : ℝ) := by
  sorry

/-- The exact spatial hard integral and its kinetic version have the same value,
including the recoil Jacobian and the finite two-body endpoint. -/
theorem bethe_hybrid_hard_change_of_recoil (prefactor M m E τ : ℝ)
    (hm : 0 < m) (hτ : 0 < τ) (hRange : τ ≤ betheFreeRecoilMax M m E) :
    let W := betheFreeRecoilMax M m E
    (∫ Q in (τ + τ ^ 2 / (2 * m))..(W + W ^ 2 / (2 * m)),
      betheSpatialHardMomentDensity prefactor M m E Q) =
      (∫ T in τ..W, T * betheExactHardTransfer prefactor M m E T) := by
  sorry

/-- The hybrid microscopic soft response and exact free hard recoil are within an
explicit five-term error budget of the uncorrected Bethe–Bloch mass stopping power. -/
theorem bethe_bloch_hybrid_error_bound {ι κ σ : Type*}
    [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq ι] [DecidableEq κ]
    [DecidableEq σ] [Nonempty κ]
    (basis : Matrix σ ι ℂ) (H : Matrix σ σ ℂ) (x : κ → σ → EuclideanSpace ℝ (Fin 3))
    (e : ι → ℝ) (g : ι) (K z A M m E β ħ R Qc ρ : ℝ)
    (μ : Measure (BetheDirection × BetheDirection)) [IsProbabilityMeasure μ]
    (hMomentum : μ.map Prod.fst =
      ENNReal.ofReal ((4 * Real.pi)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    (hPolarization : μ.map Prod.snd =
      ENNReal.ofReal ((4 * Real.pi)⁻¹) • (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    (hFrame : ∀ᵐ p ∂μ, ⟪p.1.val, p.2.val⟫ = 0)
    (hK : 0 ≤ K) (hA : 0 < A) (hM : 0 < M) (hm : 0 < m) (hEnergy : M < E)
    (hβ : 0 < β ∧ β < 1) (hOnShell : β ^ 2 = (E ^ 2 - M ^ 2) / E ^ 2)
    (hPlanck : 0 < ħ) (hR : 0 ≤ R) (hRadius : ∀ k a, ‖x k a‖ ≤ R) (hQc : 0 < Qc)
    (hHardRange : Qc ≤ betheFreeRecoilMax M m E + betheFreeRecoilMax M m E ^ 2 / (2 * m))
    (hRho : ρ ≤ 1)
    (hEndpoint : ∀ n, n ≠ g → (e n - e g) ^ 2 / (2 * m * β ^ 2) / Qc ≤ ρ)
    (hGround : ∀ n, n ≠ g → e g < e n)
    (hBasis : basisᴴ * basis = 1)
    (hH : H.IsHermitian) (hEigen : H * basis = basis * diagonal (fun j => (e j : ℂ)))
    (hCanonical : BetheCartesianCanonicalData basis H x g m ħ) :
    let gap := fun n : {n : ι // n ≠ g} => e n - e g
    let qMin := fun n => gap n ^ 2 / (2 * m * β ^ 2)
    let weight := fun n : {n : ι // n ≠ g} =>
      (∑ j : Fin 3, Coelestis.Spectroscopy.oscillatorStrength m ħ e
        (∑ k, betheCoordinatePosition basis (fun a => x k a j)) g n) / 3 / (Fintype.card κ : ℝ)
    let P := betheMassPrefactor K z (Fintype.card κ : ℝ) A β
    let W := betheFreeRecoilMax M m E
    let τ := Real.sqrt (m ^ 2 + 2 * m * Qc) - m
    let longitudinal := betheSphereMean (fun u => betheBornSoftLoss P Qc gap qMin
      (fun n Q => Complex.normSq
        (betheCoordinateDensity basis (fun k a => betheProjectedPosition u (x k a)) n g
          (Real.sqrt (2 * m * Q) / ħ)) / (Fintype.card κ : ℝ)))
    let transverse := ∑ n, ∫ Q in qMin n..Qc, betheTransverseBornFactor P m β 1 (gap n) Q *
      ∫ p, betheFrameCurrentSq basis H x n g ħ p (Real.sqrt (2 * m * Q) / ħ) ∂μ
    let suppression := ∫ T in (0 : ℝ)..τ,
      T * (betheExactHardTransfer P M m E T - P / 2 / T ^ 2)
    let hard := ∫ Q in Qc..(W + W ^ 2 / (2 * m)), betheSpatialHardMomentDensity P M m E Q
    let standard := P *
      (Real.log (2 * m * β ^ 2 * (1 / (1 - β ^ 2)) * W / betheMeanExcitation weight gap ^ 2) / 2 -
        β ^ 2)
    let longErr := ∑ n, gap n *
      (P * (Real.sqrt (2 * m) / ħ) ^ 3 *
        betheRadialTransitionMoment basis x n g 1 * betheRadialTransitionMoment basis x n g 2 /
        (Fintype.card κ : ℝ) * (2 * (Real.sqrt Qc - Real.sqrt (qMin n))))
    let transErr := ∑ n : {n : ι // n ≠ g}, let B := betheBondTransitionSize basis H x n g ħ
      (P / 2 * gap n * β ^ 2 *
        (2 * R * B ^ 2 * (Real.sqrt (2 * m) / ħ) / (Fintype.card κ : ℝ)) /
        (1 - β ^ 2) ^ 2) * (2 * ((Real.sqrt (qMin n))⁻¹ - (Real.sqrt Qc)⁻¹))
    let tailErr := P / 2 * ((β ^ 2) ^ 2 * ρ / (1 - β ^ 2 * ρ))
    |longitudinal + transverse + suppression + hard - standard| ≤
      longErr + transErr + tailErr + P / 2 * (τ / (2 * m)) + P / 2 * (m * W / (2 * E ^ 2)) := by
  sorry

end Coelestis.NuclearPhysics
