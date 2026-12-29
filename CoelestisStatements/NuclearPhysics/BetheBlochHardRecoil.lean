import CoelestisStatements.NuclearPhysics.BetheBloch
import CoelestisStatements.NuclearPhysics.ElasticElectronLabKinematics
import CoelestisStatements.NuclearPhysics.ElasticSpinHalfTargetTensor

/-!
# NP-20 · Finite-mass free-electron hard recoil

Use natural units `c = 1`. A point spin-zero projectile of mass `M` and total
laboratory energy `E` scatters elastically on a stationary free electron of mass
`m`. On-shell laboratory kinematics give
`W = 2m(E²−M²)/(M²+m²+2mE)` for the maximal kinetic transfer. The exact
Dirac spin average for a point electron and the scalar projectile current
`p+p′` gives the normalized Born numerator
`1 − (M²+2mE)T/(2mE²)`. The overall hard-collision prefactor is the same
input as in NP-20.1, as appropriate to the invariant Born transfer spectrum
with its `1/T²` photon factor and transfer-independent flux.

At this finite endpoint the conventional NP-20 kernel differs by the
electron-mass term `+mT/(2E²)` in the normalized numerator. The correction to
the first moment is exactly proportional to the length of the hard interval.
This quantifies use of the conventional heavy-projectile numerator (PDG
2022, §34, Eqs. 34.1 and 34.4,
<https://pdg.lbl.gov/2022/reviews/rpp2022-rev-passage-particles-matter.pdf>).
The final result also bounds the difference on a common spatial-recoil axis:
`Q = T + T²/(2m)` and `dT/dQ = 1/(1+T/m)`. These are free-electron
statements. A hard impulse limit for bound electrons, continuum channels,
and corrections beyond one-photon exchange are outside this model.

Catalogue id: NP-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Matrix MeasureTheory
open scoped Lorentz.Vector Interval

/-- Maximum kinetic energy transfer to the stationary electron. -/
noncomputable def betheFreeRecoilMax (M m E : ℝ) : ℝ :=
  2 * m * (E ^ 2 - M ^ 2) / (M ^ 2 + m ^ 2 + 2 * m * E)

/-- Free-electron hard transfer kernel with the exact finite-mass numerator. -/
noncomputable def betheExactHardTransfer (prefactor M m E T : ℝ) : ℝ :=
  prefactor / 2 * (1 - (M ^ 2 + 2 * m * E) / (2 * m * E ^ 2) * T) / T ^ 2

/-- In the lab scattering plane, the two outgoing mass shells are attainable at
kinetic transfer `T ≥ 0` exactly up to the finite recoil endpoint. -/
theorem bethe_free_recoil_attainable_iff (M m E P T : ℝ)
    (hM : 0 < M) (hm : 0 < m) (hEnergy : M < E) (hP : 0 < P)
    (hMomentum : P ^ 2 = E ^ 2 - M ^ 2) (hT : 0 ≤ T) :
    (∃ x z : ℝ,
      let k' := labFourVector (m + T) x 0 z
      let p' := labFourVector (E - T) (-x) 0 (P - z)
      ⟪k', k'⟫ₘ = m ^ 2 ∧ ⟪p', p'⟫ₘ = M ^ 2 ∧ M ≤ E - T) ↔
      T ≤ betheFreeRecoilMax M m E := by
  sorry

/-- The physical electron spin average contracted with the scalar projectile
current derives the exact hard numerator from four-momentum conservation. -/
theorem bethe_free_electron_spin_numerator (p k k' : Lorentz.Vector)
    (M m E T : ℝ) (U V : Matrix (Fin 4) (Fin 2) ℂ) (hm : 0 < m) (hT : 0 ≤ T)
    (hp : ⟪p, p⟫ₘ = M ^ 2) (hIncoming : ⟪k, k⟫ₘ = m ^ 2) (hOutgoing : ⟪k', k'⟫ₘ = m ^ 2)
    (hProjectile : ⟪p + k - k', p + k - k'⟫ₘ = M ^ 2)
    (hEnergy : ⟪k, p⟫ₘ = m * E) (hTransfer : ⟪k, k'⟫ₘ = m * (m + T))
    (hU : ElasticMassiveSpinPair m k U) (hV : ElasticMassiveSpinPair m k' V) :
    let J := p + (p + k - k')
    elasticTargetSpinAverage m 1 0 k k' J J U V =
      ((16 * m ^ 2 * E ^ 2 - 8 * m * (M ^ 2 + 2 * m * E) * T : ℝ) : ℂ) := by
  sorry

/-- The exact finite-mass kernel exceeds the conventional NP-20 kernel by the
electron-mass term in the first-energy-moment density. -/
theorem bethe_exact_hard_kernel_sub (prefactor M m E beta T : ℝ)
    (hM : 0 < M) (hm : 0 < m) (hEnergy : M < E) (hT : 0 < T)
    (hBeta : beta ^ 2 = (E ^ 2 - M ^ 2) / E ^ 2) :
    T * betheExactHardTransfer prefactor M m E T -
      T * betheHardTransfer prefactor beta (betheFreeRecoilMax M m E) T =
      prefactor / 2 * (m / (2 * E ^ 2)) := by
  sorry

/-- The electron-mass correction integrates on the actual hard recoil interval. -/
theorem bethe_exact_hard_moment_sub (prefactor M m E beta cutoff : ℝ)
    (hM : 0 < M) (hm : 0 < m) (hEnergy : M < E) (hCutoff : 0 < cutoff)
    (hRange : cutoff ≤ betheFreeRecoilMax M m E)
    (hBeta : beta ^ 2 = (E ^ 2 - M ^ 2) / E ^ 2) :
    let W := betheFreeRecoilMax M m E
    (∫ T in cutoff..W, T * betheExactHardTransfer prefactor M m E T) -
      (∫ T in cutoff..W, T * betheHardTransfer prefactor beta W T) =
        prefactor / 2 * (m / (2 * E ^ 2)) * (W - cutoff) := by
  sorry

/-- The exact free-electron transfer spectrum on the spatial recoil axis differs
from the longitudinal Rutherford first-moment density by a bounded amount. -/
theorem bethe_spatial_recoil_hard_overlap_bound (prefactor M m E T : ℝ)
    (hPrefactor : 0 ≤ prefactor) (hM : 0 < M) (hm : 0 < m) (hEnergy : M < E) (hT : 0 < T) :
    let Q := T + T ^ 2 / (2 * m)
    let hard := (T * betheExactHardTransfer prefactor M m E T) / (1 + T / m)
    0 ≤ prefactor / 2 / Q - hard ∧
      prefactor / 2 / Q - hard ≤
        prefactor / 2 * (1 / (2 * m) + (M ^ 2 + 2 * m * E) / (2 * m * E ^ 2)) := by
  sorry

end Coelestis.NuclearPhysics
