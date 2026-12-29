import Coelestis.NuclearPhysics.BetheBloch
import Coelestis.NuclearPhysics.ElasticElectronLabKinematics
import Coelestis.NuclearPhysics.ElasticSpinHalfTargetTensor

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
  let S := M ^ 2 + m ^ 2 + 2 * m * E
  have hE := hM.trans hEnergy
  have hS : 0 < S := by unfold S; positivity
  change _ ↔ T ≤ 2 * m * (E ^ 2 - M ^ 2) / S
  rw [← hMomentum, le_div_iff₀ hS]
  constructor
  · rintro ⟨x, z, hk, hp, _⟩
    simp only [lab_four_vector_minkowski] at hk hp
    have hxz : x ^ 2 + z ^ 2 = T ^ 2 + 2 * m * T := by nlinarith only [hk]
    have hPz : P * z = (E + m) * T := by nlinarith only [hp, hxz, hMomentum]
    have hAvail : (E + m) ^ 2 * T ^ 2 ≤ P ^ 2 * (T ^ 2 + 2 * m * T) := calc
      _ = (P * z) ^ 2 := by rw [hPz, mul_pow]
      _ = P ^ 2 * z ^ 2 := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith only [hxz, sq_nonneg x]) (sq_nonneg _)
    rcases hT.eq_or_lt with hZero | hTpos
    · simp only [← hZero, zero_mul]
      positivity
    have hFact : T * (T * S - 2 * m * P ^ 2) ≤ 0 := by
      calc
        _ = (E + m) ^ 2 * T ^ 2 - P ^ 2 * (T ^ 2 + 2 * m * T) := by
          unfold S
          rw [hMomentum]
          ring
        _ ≤ 0 := sub_nonpos.mpr hAvail
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hFact hTpos)
  · intro hRange
    let z := (E + m) * T / P
    let r := T ^ 2 + 2 * m * T - z ^ 2
    have hr : 0 ≤ r := by
      apply nonneg_of_mul_nonneg_left _ (pow_pos hP 2)
      calc
        0 ≤ T * (2 * m * P ^ 2 - T * S) := mul_nonneg hT (sub_nonneg.mpr hRange)
        _ = r * P ^ 2 := by
          unfold r z S
          field_simp [hP.ne']
          rw [hMomentum]
          ring
    let x := Real.sqrt r
    have hx : x ^ 2 = r := Real.sq_sqrt hr
    have hPz : P * z = (E + m) * T := by unfold z; field_simp [hP.ne'] <;> ring
    have hAvail : T * S ≤ (E - M) * S := calc
      _ ≤ 2 * m * P ^ 2 := hRange
      _ ≤ _ := by
        have hDifference : (E - M) * S - 2 * m * P ^ 2 = (E - M) * (M - m) ^ 2 := by
          unfold S
          rw [hMomentum]
          ring
        linarith [mul_nonneg (sub_nonneg.mpr hEnergy.le) (sq_nonneg (M - m))]
    refine ⟨x, z, ?_, ?_, ?_⟩
    · rw [lab_four_vector_minkowski]
      have hx' : x * x = r := by rw [← pow_two, hx]
      rw [hx']
      unfold r
      ring
    · rw [lab_four_vector_minkowski]
      unfold r at hx
      nlinarith only [hx, hPz, hMomentum]
    · have := (mul_le_mul_iff_left₀ hS).mp hAvail
      linarith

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
  intro J
  let q := k' - k
  have hk'k : ⟪k', k⟫ₘ = m * (m + T) := by
    rw [Lorentz.Vector.minkowskiProduct_symm k' k, hTransfer]
  have hpk : ⟪p, k⟫ₘ = m * E := by
    rw [Lorentz.Vector.minkowskiProduct_symm p k, hEnergy]
  have hk'p : ⟪k', p⟫ₘ = m * E - m * T := by
    have hShell : ⟪k + p - k', k + p - k'⟫ₘ = M ^ 2 := by
      simpa only [add_comm k p] using hProjectile
    rw [elastic_recoil_minkowski_sq, hIncoming, hOutgoing, hp, hEnergy, hTransfer] at hShell
    linarith
  have hpk' : ⟪p, k'⟫ₘ = m * E - m * T := by rw [Lorentz.Vector.minkowskiProduct_symm p k', hk'p]
  have hq : ⟪q, q⟫ₘ = -2 * m * T := by
    simp only [q, map_sub, ContinuousLinearMap.sub_apply, hIncoming, hOutgoing, hk'k, hTransfer]
    ring
  have hqJ : ⟪q, J⟫ₘ = 0 := by
    simp only [q, J, map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      hIncoming, hOutgoing, hk'k, hTransfer, hp, hEnergy, hk'p, hpk, hpk']
    ring
  have hkJ : ⟪k + k', J⟫ₘ = 4 * m * E - 2 * m * T := by
    simp only [J, map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      hIncoming, hOutgoing, hk'k, hTransfer, hp, hEnergy, hk'p, hpk, hpk']
    ring
  have hJJ : ⟪J, J⟫ₘ = 4 * M ^ 2 + 2 * m * T := by
    simp only [J, map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      hIncoming, hOutgoing, hk'k, hTransfer, hp, hEnergy, hk'p, hpk, hpk']
    ring
  have hq' : ⟪k' - k, k' - k⟫ₘ = -2 * m * T := hq
  have hqJ' : ⟪k' - k, J⟫ₘ = 0 := hqJ
  have hQ : ⟪k' - k, k' - k⟫ₘ ≤ 0 := by
    rw [hq']
    linarith only [mul_nonneg hm.le hT]
  have hSachs := elastic_target_spin_average_eq_sachs m 1 0 k k' J J U V hm hIncoming hOutgoing
    hQ hU hV
  dsimp only at hSachs
  have hTau : 1 + -⟪k' - k, k' - k⟫ₘ / (4 * m ^ 2) ≠ 0 := by
    have hNonneg : 0 ≤ -⟪k' - k, k' - k⟫ₘ / (4 * m ^ 2) :=
      div_nonneg (neg_nonneg.mpr hQ) (by positivity)
    positivity
  rw [hSachs]
  apply Complex.ofReal_inj.mpr
  simp only [mul_zero, sub_zero, add_zero, one_pow, mul_one, one_mul, hqJ', hq', hkJ, hJJ]
  have hDenom : (1 + -(-2 * m * T) / (4 * m ^ 2)) ≠ 0 := by
    simpa only [hq'] using hTau
  rw [div_self hDenom]
  ring

/-- The exact finite-mass kernel exceeds the conventional NP-20 kernel by the
electron-mass term in the first-energy-moment density. -/
theorem bethe_exact_hard_kernel_sub (prefactor M m E beta T : ℝ)
    (hM : 0 < M) (hm : 0 < m) (hEnergy : M < E) (hT : 0 < T)
    (hBeta : beta ^ 2 = (E ^ 2 - M ^ 2) / E ^ 2) :
    T * betheExactHardTransfer prefactor M m E T -
      T * betheHardTransfer prefactor beta (betheFreeRecoilMax M m E) T =
      prefactor / 2 * (m / (2 * E ^ 2)) := by
  have hE := hM.trans hEnergy
  have hDelta : 0 < E ^ 2 - M ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hEnergy) (add_pos hE hM)]
  have hS : 0 < M ^ 2 + m ^ 2 + 2 * m * E := by positivity
  unfold betheExactHardTransfer betheHardTransfer betheFreeRecoilMax
  rw [hBeta]
  field_simp [hm.ne', hE.ne', hT.ne', hDelta.ne', hS.ne'] <;> ring

/-- The electron-mass correction integrates on the actual hard recoil interval. -/
theorem bethe_exact_hard_moment_sub (prefactor M m E beta cutoff : ℝ)
    (hM : 0 < M) (hm : 0 < m) (hEnergy : M < E) (hCutoff : 0 < cutoff)
    (hRange : cutoff ≤ betheFreeRecoilMax M m E)
    (hBeta : beta ^ 2 = (E ^ 2 - M ^ 2) / E ^ 2) :
    let W := betheFreeRecoilMax M m E
    (∫ T in cutoff..W, T * betheExactHardTransfer prefactor M m E T) -
      (∫ T in cutoff..W, T * betheHardTransfer prefactor beta W T) =
        prefactor / 2 * (m / (2 * E ^ 2)) * (W - cutoff) := by
  intro W
  have hPos (T : ℝ) (hT : T ∈ Set.uIcc cutoff W) : 0 < T := by
    rw [Set.uIcc_of_le hRange] at hT
    exact hCutoff.trans_le hT.1
  have hNew : IntervalIntegrable (fun T => T * betheExactHardTransfer prefactor M m E T)
      volume cutoff W := by
    have hNum : Continuous (fun T : ℝ => prefactor / 2 *
        (1 - (M ^ 2 + 2 * m * E) / (2 * m * E ^ 2) * T)) :=
      continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))
    exact (continuousOn_id.mul (hNum.continuousOn.div (continuous_id.pow 2).continuousOn
      (fun T hT => pow_ne_zero 2 (hPos T hT).ne'))).intervalIntegrable
  have hOld : IntervalIntegrable (fun T => T * betheHardTransfer prefactor beta W T)
      volume cutoff W := by
    have hNum : Continuous (fun T : ℝ => prefactor / 2 * (1 - beta ^ 2 * T / W)) :=
      continuous_const.mul (continuous_const.sub ((continuous_const.mul continuous_id).div_const W))
    exact (continuousOn_id.mul (hNum.continuousOn.div (continuous_id.pow 2).continuousOn
      (fun T hT => pow_ne_zero 2 (hPos T hT).ne'))).intervalIntegrable
  rw [← intervalIntegral.integral_sub hNew hOld]
  calc
    _ = ∫ _ : ℝ in cutoff..W, prefactor / 2 * (m / (2 * E ^ 2)) := by
      apply intervalIntegral.integral_congr
      intro T hT
      exact bethe_exact_hard_kernel_sub prefactor M m E beta T hM hm hEnergy (hPos T hT) hBeta
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- The exact free-electron transfer spectrum on the spatial recoil axis differs
from the longitudinal Rutherford first-moment density by a bounded amount. -/
theorem bethe_spatial_recoil_hard_overlap_bound (prefactor M m E T : ℝ)
    (hPrefactor : 0 ≤ prefactor) (hM : 0 < M) (hm : 0 < m) (hEnergy : M < E) (hT : 0 < T) :
    let Q := T + T ^ 2 / (2 * m)
    let hard := (T * betheExactHardTransfer prefactor M m E T) / (1 + T / m)
    0 ≤ prefactor / 2 / Q - hard ∧
      prefactor / 2 / Q - hard ≤
        prefactor / 2 * (1 / (2 * m) + (M ^ 2 + 2 * m * E) / (2 * m * E ^ 2)) := by
  intro Q hard
  let A := (M ^ 2 + 2 * m * E) / (2 * m * E ^ 2)
  let D := (1 + T / (2 * m)) * (1 + T / m)
  have hE := hM.trans hEnergy
  have hA : 0 ≤ A := by unfold A; positivity
  have h1 : 1 ≤ 1 + T / (2 * m) := by linarith [show 0 ≤ T / (2 * m) by positivity]
  have h2 : 1 ≤ 1 + T / m := by linarith [show 0 ≤ T / m by positivity]
  have hD : 1 ≤ D := by
    unfold D
    simpa using mul_le_mul h1 h2 (zero_le_one : (0 : ℝ) ≤ 1) (zero_le_one.trans h1)
  have hEq : prefactor / 2 / Q - hard =
      prefactor / 2 * ((1 / (2 * m)) / D + A / (1 + T / m)) := by
    unfold Q hard betheExactHardTransfer A D
    have hQ : 0 < T + T ^ 2 / (2 * m) := by positivity
    field_simp [hQ.ne', hT.ne', hm.ne', hE.ne',
      (lt_of_lt_of_le zero_lt_one h1).ne', (lt_of_lt_of_le zero_lt_one h2).ne'] <;> ring
  rw [hEq]
  have hDpos := zero_lt_one.trans_le hD
  have h2pos := zero_lt_one.trans_le h2
  refine ⟨by positivity, ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hDivide {v d : ℝ} (hv : 0 ≤ v) (hd : 1 ≤ d) : v / d ≤ v := by
    simpa only [div_one] using div_le_div_of_nonneg_left hv zero_lt_one hd
  exact add_le_add (hDivide (by positivity) hD) (hDivide hA h2)

end Coelestis.NuclearPhysics
