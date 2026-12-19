import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# NP-20 · Uncorrected Bethe–Bloch stopping power

Use the first-Born model of electronic collisions of a fast, heavy, spin-zero
point projectile with charge number z and speed βc in a homogeneous absorber.
Energies are in MeV, A is the molar mass in g/mol, Z is the atomic number, and
K = 4π N_A r_e² m_e c² is in MeV cm²/mol. With areal mass x in g/cm²,
the mass stopping power is −dE/dx in MeV cm²/g. Multiplication by mass density
ρ in g/cm³ gives linear stopping power in MeV/cm.

The independent inputs are a restricted stopping law below an energy-transfer
cutoff and the spin-zero free-electron transfer spectrum above it (PDG,
"Passage of Particles Through Matter", Eqs. 34.9 and 34.11 with δ = 0).
The model uses the cutoff in the regime well above binding energies. The
logarithmic mean of the excitation energies uses a finite normalized
oscillator-strength spectrum with nonnegative weights. The energy R is 2mₑc² β²γ², and W is the
kinematic maximum R/(1 + 2γmₑ/M + (mₑ/M)²); the identity is parametric in
these positive energies. Integrating the first moment of the transfer
spectrum cancels the cutoff in the restricted law. The microscopic
scattering and restricted laws are inputs, as are the kinematic energies.
Shell, density, higher-Born, radiative, and nuclear stopping corrections
are outside the model.
-/

namespace Coelestis.NuclearPhysics

open scoped BigOperators Interval

/-- The excitation energy I is the oscillator-strength-weighted geometric mean. -/
noncomputable def betheMeanExcitation {ι : Type*} [Fintype ι]
    (weight energy : ι → ℝ) : ℝ :=
  Real.exp (∑ i, weight i * Real.log (energy i))

/-- The coefficient of the dimensionless Bethe stopping number. -/
noncomputable def betheMassPrefactor (K z Z A beta : ℝ) : ℝ :=
  K * z ^ 2 * (Z / A) / beta ^ 2

/-- Number density of hard transfers per unit energy and unit areal mass. -/
noncomputable def betheHardTransfer (prefactor beta transferMax transfer : ℝ) : ℝ :=
  (prefactor / 2) * (1 - beta ^ 2 * transfer / transferMax) / transfer ^ 2

/-- First energy moment of the spin-zero hard-collision spectrum. -/
theorem bethe_hard_transfer_moment (prefactor beta cutoff transferMax : ℝ)
    (hCutoff : 0 < cutoff) (hRange : cutoff ≤ transferMax) :
    (∫ T in cutoff..transferMax, T * betheHardTransfer prefactor beta transferMax T) =
      prefactor / 2 *
        (Real.log (transferMax / cutoff) - beta ^ 2 * (1 - cutoff / transferMax)) := by
  have hMax : 0 < transferMax := hCutoff.trans_le hRange
  have hTransferNe (T : ℝ) (hT : T ∈ [[cutoff, transferMax]]) : T ≠ 0 := by
    rw [Set.uIcc_of_le hRange] at hT
    exact (hCutoff.trans_le hT.1).ne'
  have hInv : IntervalIntegrable (fun T : ℝ => 1 / T) MeasureTheory.volume cutoff transferMax :=
    (continuousOn_const.div continuousOn_id hTransferNe).intervalIntegrable
  have hConst : IntervalIntegrable (fun _ : ℝ => beta ^ 2 / transferMax)
      MeasureTheory.volume cutoff transferMax := intervalIntegrable_const
  calc
    _ = ∫ T in cutoff..transferMax, prefactor / 2 * (1 / T - beta ^ 2 / transferMax) := by
      apply intervalIntegral.integral_congr
      intro T hT
      unfold betheHardTransfer
      field_simp [hTransferNe T hT, hMax.ne']
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hInv hConst,
        integral_one_div_of_pos hCutoff hMax, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      field_simp [hMax.ne']

/-- Combining the restricted oscillator law with the hard first moment gives
the total mass stopping power. The oscillator weights sum to one. -/
theorem bethe_bloch_mass_stopping {ι : Type*} [Fintype ι]
    (weight energy : ι → ℝ) (K z Z A beta recoilScale transferMax cutoff restricted : ℝ)
    (hWeightSum : ∑ i, weight i = 1)
    (hEnergy : ∀ i, 0 < energy i)
    (hRecoilScale : 0 < recoilScale)
    (hCutoff : 0 < cutoff) (hRange : cutoff ≤ transferMax)
    (hRestricted :
      restricted = betheMassPrefactor K z Z A beta / 2 *
        (∑ i, weight i *
          (Real.log (recoilScale * cutoff / energy i ^ 2) -
            beta ^ 2 * (1 + cutoff / transferMax)))) :
    restricted +
      (∫ T in cutoff..transferMax,
        T * betheHardTransfer (betheMassPrefactor K z Z A beta) beta transferMax T) =
      betheMassPrefactor K z Z A beta *
        (Real.log (recoilScale * transferMax / betheMeanExcitation weight energy ^ 2) / 2 -
          beta ^ 2) := by
  have hMax : 0 < transferMax := hCutoff.trans_le hRange
  have hScaleCutoff : 0 < recoilScale * cutoff := mul_pos hRecoilScale hCutoff
  have hScaleMax : 0 < recoilScale * transferMax := mul_pos hRecoilScale hMax
  have hMean : 0 < betheMeanExcitation weight energy := Real.exp_pos _
  have hLog (i : ι) :
      Real.log (recoilScale * cutoff / energy i ^ 2) =
        Real.log (recoilScale * cutoff) - 2 * Real.log (energy i) := by
    rw [Real.log_div hScaleCutoff.ne' (pow_ne_zero _ (hEnergy i).ne'), Real.log_pow]
    norm_num
  have hSoft :
      (∑ i, weight i *
        (Real.log (recoilScale * cutoff / energy i ^ 2) -
          beta ^ 2 * (1 + cutoff / transferMax))) =
        Real.log (recoilScale * cutoff) -
          2 * Real.log (betheMeanExcitation weight energy) -
          beta ^ 2 * (1 + cutoff / transferMax) := by
    simp_rw [hLog, sub_sub, mul_sub, mul_add, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, hWeightSum, one_mul]
    simp_rw [show ∀ i, weight i * (2 * Real.log (energy i)) =
        2 * (weight i * Real.log (energy i)) from fun i => by ring, ← Finset.mul_sum]
    rw [betheMeanExcitation, Real.log_exp]
  rw [hRestricted, hSoft, bethe_hard_transfer_moment _ _ _ _ hCutoff hRange,
    Real.log_div hMax.ne' hCutoff.ne',
    Real.log_div hScaleMax.ne' (pow_ne_zero _ hMean.ne'), Real.log_pow,
    Real.log_mul hRecoilScale.ne' hCutoff.ne', Real.log_mul hRecoilScale.ne' hMax.ne']
  push_cast
  ring

end Coelestis.NuclearPhysics
