import Coelestis.NuclearPhysics.BetheBloch

/-!
# NP-20 · Restricted Bethe law from a finite oscillator model

Theory: Bethe's soft-collision (restricted) stopping law below an energy-transfer cutoff.
For a finite oscillator spectrum, oscillator `i` has normalized strength `w_i` and excitation
energy `E_i > 0`. In the first-Born dipole picture its longitudinal (Coulomb) contribution is
`(P/2) w_i ∫ dQ/Q` from the minimum recoil energy `Q_min,i = E_i²/R_L`, `R_L = 2mₑc²β²`, up to
the cutoff. The relativistic transverse (virtual-photon) contribution is `(P/2)(ln γ² - β²)`,
and the spin-zero suppression of close collisions below the cutoff is
`-(P/2) β² ∫₀^cutoff dT/W`, with `W` the kinematic maximum transfer.

Setting and assumptions: `Σ w_i = 1`, `E_i > 0`, `R_L > 0`, `γ² > 0`, cutoff `> 0`. The
integrand `1/Q`, the lower limit `E_i²/R_L` and the transverse term are explicit model inputs;
the theorem derives the logarithms and their combination.

Version: this replaces the input `hRestricted` of NP-20.2 by the three-term oscillator model, with
`recoilScale = R_L γ²`, and then recovers the full uncorrected Bethe–Bloch mass stopping power.

Proof sketch: `∫_{E²/R_L}^{c} dQ/Q = ln(R_L c/E²)`; the spin integral is `c/W`; split
`ln(R_L γ² c/E²) = ln(R_L c/E²) + ln γ²` and use `Σ w_i = 1`. Then apply NP-20.2.

Not covered: the derivation of the `dQ/Q` kernel from generalized oscillator strengths and the
Bethe sum rule, the minimum-recoil kinematics, and the transverse term (Fano 1963); density,
shell, Barkas and higher Born corrections.

Catalogue id: NP-20 (proposed NP-20.3–NP-20.5). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open scoped BigOperators Interval

/-- Longitudinal soft-collision loss below the cutoff for a finite oscillator spectrum. -/
noncomputable def betheLongitudinalSoft {ι : Type*} [Fintype ι]
    (prefactor recoilLong cutoff : ℝ) (weight energy : ι → ℝ) : ℝ :=
  prefactor / 2 * ∑ i, weight i * ∫ Q in (energy i ^ 2 / recoilLong)..cutoff, 1 / Q

/-- Spin-zero suppression of the transfers below the cutoff. -/
noncomputable def betheSoftSpinCorrection (prefactor beta transferMax cutoff : ℝ) : ℝ :=
  -(prefactor / 2) * beta ^ 2 * ∫ _T in (0 : ℝ)..cutoff, 1 / transferMax

/-- Each oscillator contributes the Bethe logarithm `ln(R_L c / E_i²)`. -/
theorem bethe_longitudinal_soft_eq {ι : Type*} [Fintype ι]
    (prefactor recoilLong cutoff : ℝ) (weight energy : ι → ℝ)
    (hEnergy : ∀ i, 0 < energy i) (hRecoilLong : 0 < recoilLong) (hCutoff : 0 < cutoff) :
    betheLongitudinalSoft prefactor recoilLong cutoff weight energy =
      prefactor / 2 * ∑ i, weight i * Real.log (recoilLong * cutoff / energy i ^ 2) := by
  unfold betheLongitudinalSoft
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_one_div_of_pos (div_pos (pow_pos (hEnergy i) 2) hRecoilLong) hCutoff,
    div_div_eq_mul_div, mul_comm cutoff recoilLong]

/-- The spin-zero correction below the cutoff is `-(P/2) β² c/W`. -/
private theorem bethe_soft_spin_correction_eq (prefactor beta transferMax cutoff : ℝ) :
    betheSoftSpinCorrection prefactor beta transferMax cutoff =
      -(prefactor / 2) * beta ^ 2 * (cutoff / transferMax) := by
  unfold betheSoftSpinCorrection
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

/-- The three-term oscillator model gives the restricted Bethe law used as `hRestricted`
in NP-20.2, with recoil scale `R_L γ²`. -/
theorem bethe_restricted_of_oscillators {ι : Type*} [Fintype ι]
    (weight energy : ι → ℝ) (prefactor beta recoilLong gammaSq transferMax cutoff : ℝ)
    (hWeightSum : ∑ i, weight i = 1) (hEnergy : ∀ i, 0 < energy i)
    (hRecoilLong : 0 < recoilLong) (hGammaSq : 0 < gammaSq) (hCutoff : 0 < cutoff) :
    betheLongitudinalSoft prefactor recoilLong cutoff weight energy +
        prefactor / 2 * (Real.log gammaSq - beta ^ 2) +
        betheSoftSpinCorrection prefactor beta transferMax cutoff =
      prefactor / 2 *
        (∑ i, weight i *
          (Real.log (recoilLong * gammaSq * cutoff / energy i ^ 2) -
            beta ^ 2 * (1 + cutoff / transferMax))) := by
  rw [bethe_longitudinal_soft_eq prefactor recoilLong cutoff weight energy hEnergy hRecoilLong
    hCutoff, bethe_soft_spin_correction_eq]
  have hLog (i : ι) : Real.log (recoilLong * gammaSq * cutoff / energy i ^ 2) =
      Real.log (recoilLong * cutoff / energy i ^ 2) + Real.log gammaSq := by
    rw [← Real.log_mul
      (div_pos (mul_pos hRecoilLong hCutoff) (pow_pos (hEnergy i) 2)).ne' hGammaSq.ne']
    congr 1
    ring
  simp_rw [hLog]
  have hSplit : ∀ i, weight i * (Real.log (recoilLong * cutoff / energy i ^ 2) +
      Real.log gammaSq - beta ^ 2 * (1 + cutoff / transferMax)) =
      weight i * Real.log (recoilLong * cutoff / energy i ^ 2) +
        weight i * (Real.log gammaSq - beta ^ 2 * (1 + cutoff / transferMax)) :=
    fun i => by ring
  rw [Finset.sum_congr rfl (fun i _ => hSplit i), Finset.sum_add_distrib, ← Finset.sum_mul,
    hWeightSum, one_mul]
  ring

/-- Uncorrected Bethe–Bloch mass stopping power from the oscillator model: the restricted law
is no longer an input. -/
theorem bethe_bloch_mass_stopping_of_oscillators {ι : Type*} [Fintype ι]
    (weight energy : ι → ℝ) (K z Z A beta recoilLong gammaSq transferMax cutoff : ℝ)
    (hWeightSum : ∑ i, weight i = 1) (hEnergy : ∀ i, 0 < energy i)
    (hRecoilLong : 0 < recoilLong) (hGammaSq : 0 < gammaSq)
    (hCutoff : 0 < cutoff) (hRange : cutoff ≤ transferMax) :
    (betheLongitudinalSoft (betheMassPrefactor K z Z A beta) recoilLong cutoff weight energy +
        betheMassPrefactor K z Z A beta / 2 * (Real.log gammaSq - beta ^ 2) +
        betheSoftSpinCorrection (betheMassPrefactor K z Z A beta) beta transferMax cutoff) +
      (∫ T in cutoff..transferMax,
        T * betheHardTransfer (betheMassPrefactor K z Z A beta) beta transferMax T) =
      betheMassPrefactor K z Z A beta *
        (Real.log (recoilLong * gammaSq * transferMax /
          betheMeanExcitation weight energy ^ 2) / 2 - beta ^ 2) :=
  bethe_bloch_mass_stopping weight energy K z Z A beta (recoilLong * gammaSq) transferMax cutoff
    _ hWeightSum hEnergy (mul_pos hRecoilLong hGammaSq) hCutoff hRange
    (bethe_restricted_of_oscillators weight energy _ beta recoilLong gammaSq transferMax cutoff
      hWeightSum hEnergy hRecoilLong hGammaSq hCutoff)

end Coelestis.NuclearPhysics
